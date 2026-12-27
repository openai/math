module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Maxwell.Tray
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.ApiLength

/-!
# Uniform tail estimates on finite batches

And convergence of one Reynolds copy by projection inequalities.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad

namespace Maxwell

open World Sky Info CAT

variable {S : World}

/-! ## Costs of classical shuffles -/

section
variable {X Y A : Type} [Finite X] [Nonempty X] [Finite Y] [AddCommGroup Y]


lemma stable_wobble (e : Equiv.Perm X) (b : ℝ) :
    W.Stable {x : S.Sky X | x.wobble e ≤ b} := by
  refine ⟨isClosed_le (continuous_wobble e) continuous_const, ⟨?_⟩, ?_⟩
  · intro t ht x y hx hy
    simp only [_root_.Set.mem_ofPred_eq] at *
    exact (wobble_mix x y e ht).trans ((add_le_add
      (mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr ht.2))
      (mul_le_mul_of_nonneg_left hy ht.1)).trans (by linarith))
  · intro x hx h
    exact (wobble_center hx e).trans (Real.circleAverage_mono_on_of_le_circle
      (((continuous_wobble e).comp_continuousOn hx).circleIntegrable zero_le_one)
      (by rw [abs_one]; exact fun _ hz => h hz))

lemma stable_disp_left (f : X → Y) (y : S.Sky Y) (b : ℝ) :
    W.Stable {x : S.Sky X | x.disp f y ≤ b} :=
  (stable_wobble (shear f) b).preimage_iso
    (preserves_ten.preserves_left y) (isTensor.isometry_left y)

lemma stable_disp_right (f : X → Y) (x : S.Sky X) (b : ℝ) :
    W.Stable {y | x.disp f y ≤ b} :=
  (stable_wobble (shear f) b).preimage_iso
    (preserves_ten.preserves_right x) (isTensor.isometry_right x)

lemma disp_left (x z : S.Sky X) (f : X → Y) (y : S.Sky Y) :
    x.disp f y ≤ z.disp f y + 2*dist x z := by simpa using disp_le x y f z y

lemma disp_right (x : S.Sky X) (f : X → Y) (y z : S.Sky Y) :
    x.disp f y ≤ x.disp f z + 2*dist y z := by simpa using disp_le x y f x z

lemma wobble_read (f : X → A) (e : Equiv.Perm X) :
    (S.read f 0 1).wobble e ≤ 2 * √(given (f ∘ e.symm) f) := by
  rw [wobble,S.perm_read _ _ zero_le_one]
  apply (S.dist_read_le f (f ∘ e.symm) zero_le_one).trans
  have h : given f (f ∘ e.symm) = given (f ∘ e.symm) f := by
    rw [given,given,shannon_swap,sub_right_inj]; exact shannon_relabel _ _
  rw [h]; exact le_of_eq (by ring)

lemma read_cold (g : Y → A) (f : X → Y) :
    (S.beacon X 0).disp f (S.read g 0 1) ≤
      2 * √(given (fun p : X × Y => g (p.2 + f p.1)) (g ∘ Prod.snd)) := by
  rw [disp_eq, ← S.read_const () zero_le_one, ← S.read_prod _ _ zero_le_one,
    S.read_congr (g := g ∘ Prod.snd) (by simp [Prod.map]) zero_le_one]
  exact wobble_read ..

lemma read_hot (g : X → A) (f : X → Y) :
    (S.read g 0 1).disp f (S.beacon Y 1) ≤ 2 * √(given f g) := by
  have hp : (S.read (both f g) 0 1).Push f (S.beacon Y 1) :=
    supplies_iff_push.mp ((read_supplies _ zero_le_one).mono
      (fun _ _ h => congrArg Prod.fst h))
  have hd : Determines (both f g) g := fun _ _ h => congrArg Prod.snd h
  apply (disp_left _ (S.read (both f g) 0 1) _ _).trans
  rw [hp.disp,zero_add]
  gcongr
  exact Real.le_sqrt_of_sq_le (by
    rw [dist_comm, S.dist_read_determines zero_le_one hd]; simp [given])

variable {P : Type} [Finite P] [AddCommGroup P]

lemma stir_disp (f : X → Y) (d : P → Y) (x : S.Sky X) (y : S.Sky Y) :
    x.disp (fun a => (f a,0)) (stir d ◂ₛ pool P y) = x.disp f y := by
  symm
  rw [← disp_inl x y (S.beacon P 1) f,disp_eq,disp_eq]
  refine wobble_rewire ((Equiv.refl _).prodCongr (stir d)) ?_ ?_
  · rw [perm_prodCongr,perm_refl]; rfl
  · simp [sub_add_eq_add_sub]

lemma disp_reynolds (x : S.Sky X) (f : X → Y) (y : S.Sky Y) :
    x.disp f (y.reynolds 1) ≤ x.disp f y := by
  refine via_pool y fun P _ _ =>
    ⟨_, stable_disp_right (fun a => (f a, (0 : P))) x (x.disp f y), ?_, ?_⟩
  · intro z hz
    calc
      _ = x.disp (fun a => (f a,0)) (pool P (y.reynolds 1)) := (disp_inl ..).symm
      _ ≤ _ := (disp_right _ _ _ z).trans (add_le_add hz le_rfl)
  · exact fun d => (stir_disp ..).le

end

lemma reynolds_disp {X Y : Type} [Finite X] [AddCommGroup X] [Finite Y] [AddCommGroup Y]
    (x : S.Sky X) (f : X → Y) (y : S.Sky Y) {b : ℝ}
    (h : ∀ (P : Type) [Finite P] [AddCommGroup P] (d : P → X),
      (pool P x).disp (fun p => f (p.1 + d p.2)) y ≤ b) :
    (x.reynolds 1).disp f y ≤ b := by
  refine via_pool x fun P _ _ =>
    ⟨_, stable_disp_left (fun p : X × P => f p.1) y b, ?_, ?_⟩
  · intro z hz
    calc
      _ = (pool P (x.reynolds 1)).disp (fun p => f p.1) y := (disp_fst ..).symm
      _ ≤ _ := (disp_left _ z _ _).trans (add_le_add hz le_rfl)
  · intro d
    simpa [perm_disp] using h P d

/-! ## Temperature -/

def rate (α : Type) [Fintype α] := max 16 (2 * √(16 * (Fintype.card α : ℝ)))

variable {α I : Type} [Fintype α] [Fintype I]
variable {R N : ℕ} {v : S.Sky (Narrow α R)}

lemma rate_ge : 16 ≤ rate α := le_max_left ..

lemma batch_low [Nonempty α] (hv : v ∈ S.readHull _) (h : R ≤ N)
    {j : ℤ} (hj : (j : ℝ) ≤ -2 * R)
    {X : Type} [Finite X] [Nonempty X] (s : X → I × α → ℝ)
    (hs : ∀ x, s x ∈ dyPi (fun _ => -N))
    (hb : ∀ x, size (s x) ≤ (2*2^j)*scale (I × α)) :
    (S.beacon X 0).disp (fun x => Labels.encode (window (I × α) N) (s x))
      (batch I v N) ≤ decay (rate α) (-2 * R - j) * scale (I × α) := by
  rw [batch]
  apply (disp_reynolds ..).trans
  apply tray_induction hv h (stable_disp_right ..)
  intro A f
  exact (read_cold ..).trans (ent_decay (sub_nonneg.mpr hj) (by positivity)
    (low hs f (by exact_mod_cast hj) hb) rate_ge (le_max_right ..))

lemma batch_high [DecidableEq (I × α)] (hv : v ∈ S.readHull _) (h : R ≤ N)
    {j : ℤ} (hj : 0 ≤ j) {p : Equiv.Perm (Wide (I × α) N)}
    {g : Matrix (I × α) (I × α) ℝ} (hg : op g ≤ 2)
    (hp : Route p g N (j+1) 1) (m : I × α → ZMod 2) :
    (p ◂ₛ batch I v N).warmCost 1 j m ≤ decay (rate α) j * scale (I × α) := by
  rw [warmCost, perm_disp, batch]
  refine reynolds_disp _ _ _ ?_
  intro P _ _ d
  apply tray_pool_induction hv h (stable_disp_left ..)
  intro A f
  refine (read_hot ..).trans (ent_decay (C := 7) (by exact_mod_cast hj) (by norm_num)
    ?_ rate_ge ((show (2:ℝ)*√7 ≤ 16 by
      rw [← sq_le_sq₀ (by positivity) (by positivity),mul_pow]; norm_num).trans rate_ge))
  exact ((stats_base f).given_anti _).trans (hp.high hj hg d m)

section
variable {b : α → Band} {x : S.Sky (Labels b)} {k h : ℝ}

lemma fast_flat {d : ℝ} (hk : 16 ≤ k) (hd : d ≤ 0) :
    2 ≤ decay k d := by
  simp [decay,max_eq_left hd]; linarith

lemma warm_of_high (hx : x.BoundedBy .unit) (hk : 16 ≤ k)
    (w : ∀ j : ℤ, 0 ≤ j → ∀ m, x.warmCost 1 j m ≤ decay k j * scale α) :
    x.Warm 1 k 0 := by
  intro j m
  rw [sub_zero]
  rcases le_total 0 j with hj | hj
  · rw [Nat.card_eq_fintype_card]; exact w j hj m
  · exact (warmCost_bound hx ..).trans
      (mul_le_mul_of_nonneg_right (fast_flat hk (by exact_mod_cast hj)) (by positivity))

lemma cool_of_low (hx : x.BoundedBy .unit) (hk : 16 ≤ k)
    (c : ∀ j : ℤ, (j:ℝ) ≤ h →
      ∀ (s : (α → ZMod 2) → α → ℝ), (∀ u, s u ∈ dyPi (Labels.lo b)) →
        (∀ u, size (s u) ≤ 2^j * scale α) →
        (S.beacon _ 0).disp (fun u => Labels.encode b (s u)) x ≤ decay k (h-j) * scale α) :
    x.Cool 0 k h := by
  intro j m
  rcases le_total (j : ℝ) h with hj | hj
  · rw [Nat.card_eq_fintype_card]
    simpa only [Labels.encode_decode,coolCost,scale] using c j hj
      (fun u => Labels.decode b (Labels.stride b j m u))
      (fun _ _ => Band.decode_grid ..)
      (fun _ => size_le_scale_mul (by positivity) (fun _ => Labels.tiny_stride ..))
  · exact (coolCost_bound hx ..).trans
      (mul_le_mul_of_nonneg_right (fast_flat hk (sub_nonpos.mpr hj)) (by positivity))

end

lemma batch_cool [Nonempty α] (hv : v ∈ S.readHull _) (h : R ≤ N) :
    (batch I v N).Cool 0 (rate α) (-2 * R) := by
  refine cool_of_low (batch_caps hv h) rate_ge fun j hj s hs hb =>
    batch_low hv h hj s hs fun u => (hb u).trans ?_
  have := scale_nonneg (I × α)
  gcongr
  exact le_mul_of_one_le_left (by positivity) (by norm_num)

lemma batch_warm (hv : v ∈ S.readHull _) (h : R ≤ N) :
    (batch I v N).Warm 1 (rate α) 0 := by
  classical
  apply warm_of_high (batch_caps hv h) rate_ge
  intro j hj m
  by_cases hj' : j+1 ≤ N
  · simpa using batch_high hv h hj (op_one.trans (by norm_num))
      ((Route.id N).mono le_rfl hj' zero_le_one) m
  · have he : ¬ Band.single j ≤ Band.symm N := fun k => hj' k.2
    have hz : Labels.toggle (window (I × α) N) j m = fun _ => 0 := by
      funext x i
      simp [Labels.toggle,window,Band.bit_absent he]
    rw [warmCost,hz,disp_zero]
    exact mul_nonneg (by unfold decay; positivity) (scale_nonneg _)

lemma recover_heart (v : S.Sky (Narrow α R)) (N : ℕ) :
    heart v N =
      EquivLike.toEquiv (Labels.relabel (Equiv.uniqueProd α Unit) (window α N)) ◂ₛ
        batch Unit v N := by
  rw [batch_eq]
  apply tag_ext
  erw [tag_perm, multiBand, tag_perm, tag_multi, Fintype.prod_unique]
  rfl

lemma heart_cool [Nonempty α] (hv : v ∈ S.readHull _) (h : R ≤ N) :
    (heart v N).Cool 0 (rate α) (-2 * R) := by
  rw [recover_heart]
  exact Cool.relabel _ _ (batch_cool hv h)

lemma heart_warm (hv : v ∈ S.readHull _) (h : R ≤ N) :
    (heart v N).Warm 1 (rate α) 0 := by
  rw [recover_heart]
  exact Warm.relabel _ _ (batch_warm hv h)

/-! ## Cauchy -/

open _root_.Filter Filter Topology Ambient
variable {M : ℕ}

def coreSeq (v : S.Sky (Narrow α R)) (N : ℕ) :=
  insertBand .unit (heart v N)

def load (v : S.Sky (Narrow α R)) (N : ℕ) :=
  dist (pour v N) (heart v N)^2

omit [Fintype α] in
lemma window_mono (h : M ≤ N) : window α M ≤ window α N :=
  fun _ => ⟨by simpa [window], by simpa [window]⟩

omit [Fintype α] in
lemma zero_window : Labels.nil (fun _ => 0) ≤ window α N :=
  fun _ => ⟨by simp [window,Labels.nil,Labels.make], by simp [window,Labels.nil,Labels.make]⟩

lemma restrict_pour (v : S.Sky (Narrow α R)) (h : R ≤ M) (mn : M ≤ N) :
    (pour v N).restrict (window α M) = pour v M := by
  rw [pour, ← expand_expand (window_mono mn) (seed_le h),
    restrict_expand le_rfl (window_mono mn), restrict_self, pour]

lemma step_load (hv : v ∈ S.readHull _) (h : R ≤ M) (mn : M ≤ N) :
    load v M + dist (heart v M) ((heart v N).restrict (window α M)) ^ 2 ≤ load v N := by
  have p := (nearest_reynolds (pour v M) 1).pyth
    (caps_restrict (window_mono mn) (heart_caps hv (h.trans mn))).upper
  apply p.trans
  rw [load, ← restrict_pour v h mn]
  exact pow_le_pow_left₀ dist_nonneg (dist_restrict_le (window_mono mn) ..) _

def weak (α : Type) [Fintype α] (R : ℕ) := decay.pull 1 (2 * R) (rate α)

variable [Nonempty α]

lemma weak_rates (hv : v ∈ S.readHull _) (h : R ≤ N) :
    (heart v N).Cool 0 (weak α R) 0 ∧ (heart v N).Warm 1 (weak α R) 0 :=
  ⟨fun j m => (heart_cool hv h j m).trans (mul_le_mul_of_nonneg_right
    (decay.shift _ (2 * R) (by linarith)) (Real.sqrt_nonneg _)),
   fun j m => (heart_warm hv h j m).trans (mul_le_mul_of_nonneg_right
    (decay.shift _ (2 * R) (by linarith)) (Real.sqrt_nonneg _))⟩

def peel (α : Type) [Fintype α] (R M : ℕ) :=
  8 * decay (decay.total (weak α R)) M * √(Nat.card α)

omit [Nonempty α] in
lemma peel_zero : Tendsto (peel α R) atTop (𝓝 0) := by
  simpa only [mul_zero,zero_mul] using!
    (((decay_tendsto (decay.total (weak α R))).comp tendsto_natCast_atTop_atTop).const_mul
      8).mul_const (√(Nat.card α))

lemma bounded_load (hv : v ∈ S.readHull _) :
    ∃ b, ∀ N ≥ R, load v N ≤ b := by
  refine ⟨(dist (insertBand .unit v) (S.step .unit α 0) +
    8 * max 1 (decay.total (weak α R)) * √(Nat.card α)) ^ 2, fun N h => ?_⟩
  obtain ⟨hc,hw⟩ := weak_rates hv h
  refine pow_le_pow_left₀ dist_nonneg ((dist_triangle_right _ _ (S.stepBand .unit _ 0)).trans
    (add_le_add ?_ (dist_step (heart_caps hv h) (by simpa) (by simpa)))) _
  rw [← dist_insertBand Span.unit, insertBand_stepBand _ _ zero_window,
    pour, insertBand_expand (seed_le h)]

lemma near_core (hv : v ∈ S.readHull _) (h : R ≤ M) (mn : M ≤ N) :
    dist (coreSeq v N) (coreSeq v M) ≤ peel α R M + √(load v N - load v M) := by
  let z := (heart v N).restrict (window α M)
  refine (dist_triangle_right _ _ (insertBand .unit z)).trans (add_le_add ?_ ?_)
  · obtain ⟨hc,hw⟩ := weak_rates hv (h.trans mn)
    rw [coreSeq, ← insertBand_expand (window_mono mn) _ z, dist_insertBand]
    simpa only [sub_zero] using!
      (peel_window (heart_caps hv (h.trans mn)) (by simpa) hw
        (by positivity) le_rfl (window_mono mn)).1
  · rw [coreSeq, dist_insertBand]
    exact Real.le_sqrt_of_sq_le (le_sub_left_of_add_le (step_load hv h mn))

lemma cauchy (hv : v ∈ S.readHull _) : CauchySeq (coreSeq v) := by
  obtain ⟨b,hb⟩ := bounded_load hv
  refine Metric.cauchySeq_iff'.mpr fun ε hε => ?_
  obtain ⟨B,hB⟩ := eventually_atTop.mp ((eventually_ge_atTop R).and
    ((peel_zero (α := α) (R := R)).eventually (gt_mem_nhds (half_pos hε))))
  let L := (load v) '' Set.Ici B
  have hL : BddAbove L := by
    refine ⟨b, ?_⟩
    rintro _ ⟨n,hn,rfl⟩
    exact hb n (hB n hn).1
  obtain ⟨_,⟨M,hm,rfl⟩,hM⟩ := exists_lt_of_lt_csSup
    (show L.Nonempty from ⟨_,B,Set.self_mem_Ici,rfl⟩)
    (sub_lt_self _ (show 0 < (ε/2)^2 by positivity))
  refine ⟨M, fun N mn => (near_core hv (hB M hm).1 mn).trans_lt ?_⟩
  refine (add_lt_add_of_lt_of_le (hB M hm).2 ?_).trans_eq (add_halves ε)
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  have := le_csSup hL (show load v N ∈ L from ⟨N,le_trans hm mn,rfl⟩)
  linarith

/-- A Pad limit of finite Reynolds projections. -/
def IsCore (v : S.Sky (Narrow α R)) (w : S.Pad .unit α) : Prop :=
  w.Rated (heart v)

theorem core_exists (hv : v ∈ S.readHull _) : ∃ w, IsCore v w := by
  obtain ⟨z,hz⟩ := cauchySeq_tendsto_of_complete (cauchy hv)
  have hc : z.Conv (heart v) := ⟨tendsto_window _,hz⟩
  obtain ⟨w,_,h⟩ := Pad.rated_exists hc
    ((eventually_ge_atTop R).mono (fun _ => heart_caps hv))
    ((eventually_ge_atTop R).mono (fun _ => weak_rates hv))
  exact ⟨w,h⟩

omit [Nonempty α]

variable {w : S.Pad .unit α}

lemma IsCore.len (hw : IsCore v w) : w.len ≤ v.len :=
  le_of_tendsto (Pad.Rated.len_lim hw) ((eventually_ge_atTop R).mono (fun _ => netLen_heart v))

lemma IsCore.many (hw : IsCore v w) :
    (Pad.multi (fun _ : I => w)).val.Conv (batch I v) := by
  rw [Pad.val_multi, show batch I v = _ from funext (batch_eq v)]
  exact Ambient.Conv.multi _ (fun _ => (show w.Rated (heart v) from hw).toConv)

end Maxwell
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
