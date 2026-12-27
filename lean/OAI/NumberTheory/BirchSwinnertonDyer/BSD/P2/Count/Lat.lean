module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Count.Span
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.CountCat.FromGroup
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Linear.Pivot

/-!
# Lattices in finite-place slots

We work in *unit* coordinates, normalized by dividing literal vectors by
`rho`. `slotLat` takes a sequence of additive subgroups of the vector space,
first intersects with unit ball, then reduces mod tail. This realizes
the desired calculus of finite reduction lattices. In particular meets are
preserved for lattices containing the reduction kernel. For vector spaces
this agrees with `slotSpan`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Filter _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P2.Count

open CountCat SharedCat

variable {σ : Scale} (c : Coords σ) (F : Level) (v : FPlace F)

/-- Families of additive subgroups of coordinate spaces. -/
abbrev Lats := ∀ n, AddSubgroup (c n → v.Completion)

/-- Diagonal box; exponents are depths, so positive means smaller. -/
def latBall (t : ∀ n, c n → ℝ) : Lats c F v := fun n =>
  { carrier := {x | ∀ j, ‖x j‖ ≤ σ.rad n (-(t n j))}
    zero_mem' := fun _ => by simpa using (σ.rad_pos ..).le
    add_mem' := fun hx hy j =>
      (IsUltrametricDist.norm_add_le_max ..).trans (max_le (hx j) (hy j))
    neg_mem' := fun hx j => (norm_neg _).trans_le (hx j) }

/-- Uniform-depth diagonal box. -/
def latDepth (t : ℝ) : Lats c F v := latBall c F v (fun _ _ => t)

/-- Clip to the integral unit ball. -/
def latClip (U : Lats c F v) : Lats c F v := latDepth c F v 0 ⊓ U

def latVal (n : ℕ) : (c n → LocalInt v.Completion) →+ (c n → v.Completion) :=
  ⟨⟨fun x j => x j, rfl⟩, fun _ _ => rfl⟩

variable (h d : ℝ)

/-- Reduction of integral part, termwise. -/
def latGroup (U : Lats c F v) (n : ℕ) : AddSubgroup (slot c F (.finite v) h d n) :=
  ((U n).comap (latVal c F v n)).map (reduceSlot c F v h d n)

/-- Lattice subgroup as slot subobject. -/
def slotLat (U : Lats c F v) : Subobject (slot c F (.finite v) h d) :=
  (slot c F (.finite v) h d).fromGroup (latGroup c F v h d U)

theorem size_slotLat (U : Lats c F v) :
    size (slotLat c F v h d U) =
      (rate σ fun n => Nat.card (latGroup c F v h d U n)).toReal :=
  size_fromGroup ..

/-- Scale a list by `rho`. -/
def inflate {I : ℕ → Type} (x : Lists I c v.Completion) : Lists I c v.Completion :=
  fun n i => rho F v (σ.k n) h • x n i

variable {c F v h d}

theorem mem_latBall {t : ∀ n, c n → ℝ} {n : ℕ} {x} :
    x ∈ latBall c F v t n ↔ ∀ j, ‖x j‖ ≤ σ.rad n (-(t n j)) := Iff.rfl

theorem mem_latDepth {n : ℕ} {x} :
    x ∈ latDepth c F v d n ↔ ∀ j, ‖x j‖ ≤ σ.rad n (-d) := Iff.rfl

theorem mem_latDepth_zero {n : ℕ} {x} :
    x ∈ latDepth c F v 0 n ↔ ∀ j, ‖x j‖ ≤ 1 := by simp [mem_latDepth]

theorem latDepth_anti : Antitone (latDepth c F v) :=
  fun _ _ he _ _ hx j => (hx j).trans (σ.rad_mono _ (neg_le_neg he))

theorem latVal_unit {n : ℕ} (x) : latVal c F v n x ∈ latDepth c F v 0 n :=
  mem_latDepth_zero.mpr fun j => (x j).2

variable {U V : Lats c F v} {I : Index}

theorem mem_latClip {n : ℕ} {x} :
    x ∈ latClip c F v U n ↔ x ∈ latDepth c F v 0 n ∧ x ∈ U n := Iff.rfl

theorem inflate_bound_of_depth {x : Lists I c v.Completion} {t : ℝ}
    (hx : ∀ᶠ n in σ.f, ∀ i, x n i ∈ latDepth c F v t n) :
    LocalBB σ (h-t) (inflate c F v h x) := by
  refine LocalBound.of_exact (hx.mono fun n hx ⟨i,j⟩ => ?_)
  change ‖rho F v _ _ * x n i j‖ ≤ _
  rw [norm_mul, sub_eq_add_neg, σ.rad_add]
  exact mul_le_mul (norm_rho_le ..) (hx i j) (norm_nonneg _) (σ.rad_pos ..).le

theorem inflate_bound {x : Lists I c v.Completion}
    (hx : ∀ᶠ n in σ.f, ∀ i, x n i ∈ latDepth c F v 0 n) :
    LocalBB σ h (inflate c F v h x) := by
  simpa only [sub_zero] using inflate_bound_of_depth (h := h) hx

theorem inflate_bound' {x : Lists I c v.Completion}
    (hx : ∀ n i, x n i ∈ latClip c F v U n) :
    LocalBB σ h (inflate c F v h x) :=
  inflate_bound (.of_forall fun n i => (hx n i).1)

theorem slotRead_in_lat {x : Lists I c v.Completion}
    (hx : ∀ᶠ n in σ.f, ∀ i, x n i ∈ latClip c F v U n) :
    In (slotRead c F (.finite v) h d I (inflate c F v h x)) (slotLat c F v h d U) := by
  classical
  let y : Lists I c (LocalInt v.Completion) := fun n i j =>
    if h : ‖x n i j‖ ≤ 1 then ⟨x n i j, h⟩ else 0
  have he : ∀ᶠ n in σ.f, ∀ i, latVal c F v n (y n i) = x n i := by
    filter_upwards [hx] with n hn i
    funext j; simp [latVal, y, mem_latDepth_zero.mp (hn i).1]
  have he' :
      slotRead c F (.finite v) h d I (inflate c F v h x) =
      slotRead c F (.finite v) h d I (fun n i => scaleSlot c F v h n (y n i)) := by
    refine (slotRead_eq (F := F) (v := .finite v) (inflate_bound (hx.mono fun n h i => (h i).1)) (scaleSlot_bound c F v h y)).mpr
      (Near.zero.congr (he.mono fun n he => ?_))
    funext i
    change 0 = _ • x n i - _
    rw [←he]
    exact (sub_self _).symm
  rw [he', slotRead_finite]
  apply test_in_fromGroup
  filter_upwards [hx, he] with n hx he i
  exact ⟨_, show latVal c F v n (y n i) ∈ U n by rw [he]; exact (hx i).2, rfl⟩

theorem in_slotLat {z : (slot c F (.finite v) h d).Test I} :
    In z (slotLat c F v h d U) ↔
      ∃ x, (∀ n i, x n i ∈ latClip c F v U n) ∧
        slotRead c F (.finite v) h d I (inflate c F v h x) = z := by
  refine ⟨?_, by rintro ⟨x,hx,rfl⟩; exact slotRead_in_lat (.of_forall hx)⟩
  rw [slotLat, in_fromGroup]
  rintro ⟨w,hw,rfl⟩
  have : ∀ n i, ∃ y, latVal c F v n y ∈ U n ∧ reduceSlot c F v h d n y = w n i := hw
  choose y hy he using this
  rw [← show _ = w from funext fun n => funext (he n)]
  exact ⟨fun n i => latVal c F v n (y n i),
    fun n i => ⟨latVal_unit _,hy n i⟩, slotRead_finite c F v h d I y⟩

theorem slotLat_le_of_clip (he : ∀ᶠ n in σ.f, latClip c F v U n ≤ V n) :
    slotLat c F v h d U ≤ slotLat c F v h d V := by
  refine le_of_in fun _ z hz => ?_
  obtain ⟨x,hx,rfl⟩ := in_slotLat.mp hz
  exact slotRead_in_lat (he.mono fun n he i => ⟨(hx n i).1, he (hx n i)⟩)

theorem slotLat_mono (he : ∀ᶠ n in σ.f, U n ≤ V n) :
    slotLat c F v h d U ≤ slotLat c F v h d V :=
  slotLat_le_of_clip (he.mono fun _ he _ hx => he hx.2)

theorem slotLat_congr (he : ∀ᶠ n in σ.f, U n = V n) :
    slotLat c F v h d U = slotLat c F v h d V :=
  le_antisymm (slotLat_mono (he.mono fun _ h => h.le)) (slotLat_mono (he.mono fun _ h => h.ge))

@[simp] theorem slotLat_clip : slotLat c F v h d (latClip c F v U) = slotLat c F v h d U :=
  le_antisymm (slotLat_mono (.of_forall fun _ _ hx => hx.2))
    (slotLat_le_of_clip (.of_forall fun _ => le_rfl))

@[simp] theorem slotLat_top : slotLat c F v h d ⊤ = ⊤ := by
  rw [slotLat, ← fromGroup_top]
  congr 1
  ext n z
  exact ⟨fun _ => trivial, fun _ => ⟨_, trivial, reduce_lift ..⟩⟩

@[simp] theorem slotLat_unit : slotLat c F v h d (latDepth c F v 0) = ⊤ := by
  rw [← slotLat_clip (U := ⊤) |>.trans slotLat_top]
  simp only [latClip, inf_top_eq]

theorem slotLat_eq_bot (he : ∀ᶠ n in σ.f, latClip c F v U n ≤ latDepth c F v d n) :
    slotLat c F v h d U = ⊥ := by
  refine bot_unique (le_of_in fun _ z hz => ?_)
  obtain ⟨x,hx,rfl⟩ := in_slotLat.mp hz
  rw [in_bot, slotRead_eq_zero (inflate_bound' hx)]
  exact Near.of_bound (inflate_bound_of_depth (he.mono fun n he i => he (hx n i)))

@[simp] theorem slotLat_bot : slotLat c F v h d ⊥ = ⊥ :=
  slotLat_eq_bot (.of_forall fun n _ hx => (show (⊥ : Lats c F v) ≤ latDepth c F v d from bot_le) n hx.2)

theorem slotLat_sup (hu : ∀ᶠ n in σ.f, U n ≤ latDepth c F v 0 n) :
    slotLat c F v h d (U ⊔ V) = slotLat c F v h d U ⊔ slotLat c F v h d V := by
  have rev : _ ≤ slotLat c F v h d (U ⊔ V) := sup_le
    (slotLat_mono (.of_forall fun n => (le_sup_left (a := U) (b := V)) n))
    (slotLat_mono (.of_forall fun n => (le_sup_right (a := U) (b := V)) n))
  refine le_antisymm ?_ rev
  unfold slotLat
  rw [← fromGroup_sup]
  apply fromGroup_mono
  filter_upwards [hu] with n hu _ hx
  obtain ⟨x,hx,rfl⟩ := hx
  obtain ⟨y,hy,z,hz,e⟩ := AddSubgroup.mem_sup.mp
    (show latVal c F v n x ∈ U n ⊔ V n from hx)
  let w : c n → LocalInt v.Completion :=
    fun j => ⟨y j, mem_latDepth_zero.mp (hu hy) j⟩
  refine AddSubgroup.mem_sup.mpr ⟨_, ⟨w,hy,rfl⟩, _, ⟨x-w,?_,rfl⟩, by rw [←map_add, add_sub_cancel]⟩
  change latVal c F v n (x - w) ∈ V n
  rw [map_sub, ←e, show latVal c F v n w = y from rfl, add_sub_cancel_left]
  exact hz

theorem tail_radius_le (F : Level) (v : FPlace F) (k : ℕ) (d : ℝ) :
    ((v.p : ℕ) : ℝ)⁻¹ ^ tailLog F v k d ≤ Real.exp (k * (-d)) := by
  have hp : 0 < ((v.p : ℕ) : ℝ) := by exact_mod_cast v.p.property.pos
  rw [←Real.log_le_iff_le_exp (by positivity), Real.log_pow, Real.log_inv, mul_neg, mul_neg,
    neg_le_neg_iff]
  exact (mul_le_mul_of_nonneg_left (le_posPart d) (Nat.cast_nonneg _)).trans (tailLog_bounds ..).1

theorem latVal_sub_depth {n : ℕ} {x y}
    (he : reduceSlot c F v h d n x = reduceSlot c F v h d n y) :
    latVal c F v n x - latVal c F v n y ∈ latDepth c F v d n := by
  intro j
  apply le_trans _ (tail_radius_le F v (σ.k n) d)
  exact (reduce_eq ..).mp he j

theorem slotLat_inf (hu : ∀ᶠ n in σ.f, latDepth c F v d n ≤ U n) :
    slotLat c F v h d (U ⊓ V) = slotLat c F v h d U ⊓ slotLat c F v h d V := by
  refine le_antisymm (le_inf
    (slotLat_mono (.of_forall fun _ _ hx => hx.1))
    (slotLat_mono (.of_forall fun _ _ hx => hx.2))) ?_
  unfold slotLat
  rw [← fromGroup_inf]
  apply fromGroup_mono
  filter_upwards [hu] with n hu _ hx
  obtain ⟨⟨x,hx,rfl⟩,⟨y,hy,e⟩⟩ := hx
  refine ⟨y,⟨?_,hy⟩,e⟩
  simpa using (U n).add_mem (hu (latVal_sub_depth e)) hx

theorem slotLat_shorten {d' : ℝ} (hd : d' ≤ d) :
    (slotLat c F v h d U).push (slotComp c F (.finite v) h d h d') =
      slotLat c F v h d' U := by
  apply eq_of_in
  intro I z
  rw [in_push, in_slotLat]
  constructor
  · rintro ⟨w,hw,rfl⟩
    obtain ⟨x,hx,rfl⟩ := in_slotLat.mp hw
    exact ⟨x, hx, (slotComp_read le_rfl (sub_le_sub_left hd h) (inflate_bound' hx)).symm⟩
  · rintro ⟨x,hx,rfl⟩
    exact ⟨_, slotRead_in_lat (.of_forall hx),
      slotComp_read le_rfl (sub_le_sub_left hd h) (inflate_bound' hx)⟩

section push

variable {c' : Coords σ} {h' d' : ℝ} {M : Mat c c' v.Completion} {W : Lats c' F v}

/-- Normalization factor between unit coordinates at two heights. -/
def ratio (σ : Scale) (F : Level) (v : FPlace F) (h h' : ℝ) (n : ℕ) : v.Completion :=
  rho F v (σ.k n) h / rho F v (σ.k n) h'

@[simp] theorem ratio_refl (σ : Scale) (F : Level) (v : FPlace F) (h : ℝ) (n : ℕ) :
    ratio σ F v h h n = 1 := div_self (rho_ne_zero _ _ _ _)

private theorem slotMap_inflate (hM : Safe σ h d h' d' M) {x y}
    (hx : LocalBB σ h (inflate c F v h x)) (hy : LocalBB σ h' (inflate c' F v h' y))
    (he : ∀ᶠ n in σ.f, ∀ i, ratio σ F v h h' n • (M n).mulVec (x n i) = y n i) :
    app I (slotMap c c' F (.finite v) h d h' d' M)
        (slotRead c F (.finite v) h d I (inflate c F v h x)) =
      slotRead c' F (.finite v) h' d' I (inflate c' F v h' y) := by
  rw [slotMap_read hM hx, slotRead_eq (hM.run hx) hy]
  apply Near.zero.congr
  filter_upwards [he] with n he
  funext i
  change 0 = (M n).mulVec (_ • x n i) - _ • y n i
  rw [Matrix.mulVec_smul, ←he, smul_smul, ratio, mul_div_cancel₀ _ (rho_ne_zero _ _ _ _), sub_self]

theorem slotLat_push_le (hM : Safe σ h d h' d' M)
    (he : ∀ᶠ n in σ.f, ∀ x ∈ latClip c F v U n,
      ratio σ F v h h' n • (M n).mulVec x ∈ latClip c' F v W n) :
    (slotLat c F v h d U).push (slotMap c c' F (.finite v) h d h' d' M) ≤
      slotLat c' F v h' d' W := by
  refine le_of_in fun I z hz => ?_
  obtain ⟨w,hw,rfl⟩ := in_push.mp hz
  obtain ⟨x,hx,rfl⟩ := in_slotLat.mp hw
  let y n i := ratio σ F v h h' n • (M n).mulVec (x n i)
  have hy : ∀ᶠ n in σ.f, ∀ i, y n i ∈ latClip c' F v W n :=
    he.mono fun n he i => he _ (hx n i)
  rw [slotMap_inflate (y := y) hM (inflate_bound' hx)
    (inflate_bound (hy.mono fun n h i => (h i).1)) (.of_forall fun _ _ => rfl)]
  exact slotRead_in_lat hy

theorem slotLat_le_push (hM : Safe σ h d h' d' M)
    (he : ∀ᶠ n in σ.f, ∀ y ∈ latClip c' F v W n,
      ∃ x ∈ latClip c F v U n, ratio σ F v h h' n • (M n).mulVec x = y) :
    slotLat c' F v h' d' W ≤
      (slotLat c F v h d U).push (slotMap c c' F (.finite v) h d h' d' M) := by
  refine le_of_in fun I z hz => ?_
  obtain ⟨y,hy,rfl⟩ := in_slotLat.mp hz
  obtain ⟨s,hs,he⟩ := eventually_iff_exists_mem.mp he
  have : ∀ n i, ∃ x ∈ latClip c F v U n,
      n ∈ s → ratio σ F v h h' n • (M n).mulVec x = y n i := by
    intro n i
    by_cases hn : n ∈ s
    · simpa [hn] using he n hn _ (hy n i)
    · exact ⟨_, (latClip c F v U n).zero_mem, fun h => False.elim (hn h)⟩
  choose x hx e using this
  refine in_push.mpr ⟨_, slotRead_in_lat (.of_forall hx),
    slotMap_inflate hM (inflate_bound' hx) (inflate_bound' hy) ?_⟩
  filter_upwards [hs] with n hn i
  exact e n i hn

end push

/-- An integral matrix preserves the depth balls. -/
theorem mulVec_mem_latDepth {c' : Coords σ} {n : ℕ} {t : ℝ}
    {M : Matrix (c' n) (c n) v.Completion} (hM : ∀ i j, ‖M i j‖ ≤ 1)
    {x} (hx : x ∈ latDepth c F v t n) :
    M.mulVec x ∈ latDepth c' F v t n := by
  intro i
  refine Finset.sum_induction (fun j => M i j * x j) (fun z => ‖z‖ ≤ σ.rad n (-t))
    (fun _ _ ha hb => (IsUltrametricDist.norm_add_le_max ..).trans (max_le ha hb))
    (by simpa using (σ.rad_pos n (-t)).le) (fun j _ => ?_)
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hM ..)).trans (hx j)

theorem safe_integral {c' : Coords σ} {M : Mat c c' v.Completion}
    (hM : ∀ᶠ n in σ.f, ∀ i j, ‖M n i j‖ ≤ 1) :
    Safe σ h d h d M := by
  apply Safe.of_shorter _ le_rfl
  intro ε hε
  exact hM.mono fun n hn ⟨i,j⟩ => (hn i j).trans (by rw [←σ.rad_zero n]; exact σ.rad_mono n (by linarith))

theorem slotLat_push_integral {c' : Coords σ} {M : Mat c c' v.Completion}
    (hM : ∀ᶠ n in σ.f, ∀ i j, ‖M n i j‖ ≤ 1) :
    (slotLat c F v h d U).push (slotMap c c' F (.finite v) h d h d M) =
      slotLat c' F v h d (fun n =>
        (latClip c F v U n).map (M n).mulVecLin.toAddMonoidHom) := by
  apply le_antisymm
  · apply slotLat_push_le (safe_integral hM)
    filter_upwards [hM] with n hn x hx
    rw [ratio_refl, one_smul]
    exact ⟨mulVec_mem_latDepth hn hx.1, _, hx, rfl⟩
  · apply slotLat_le_push (safe_integral hM)
    refine .of_forall fun n y hy => ?_
    simp only [ratio_refl, one_smul]
    exact hy.2

theorem slotLat_span (W : Spaces c v.Completion) :
    slotLat c F v h d (fun n => (W n).toAddSubgroup) = slotSpan c F (.finite v) h d W := by
  apply le_antisymm
  · refine le_of_in fun _ z hz => ?_
    obtain ⟨x,hx,rfl⟩ := in_slotLat.mp hz
    exact slotRead_in_span (inflate_bound' hx)
      (.of_forall fun n i => (W n).smul_mem _ (hx n i).2)
  let b n := Linear.pivot (W n)
  let M : Mat c c v.Completion := fun n => (b n).cols * (b n).pick
  have hu : ∀ n i j, ‖M n i j‖ ≤ 1 := by
    intro n i j
    dsimp only [M]
    rw [Matrix.mul_apply]
    refine Finset.sum_induction _ (fun z => ‖z‖ ≤ 1)
      (fun _ _ ha hb => (IsUltrametricDist.norm_add_le_max ..).trans (max_le ha hb))
      (by simp) (fun k _ => ?_)
    rw [norm_mul]
    exact _root_.le_trans (_root_.mul_le_of_le_one_left (norm_nonneg _) ((b n).norm_le ..)) ((b n).norm_pick ..)
  have hm : Safe σ h d h d M := safe_integral (.of_forall hu)
  apply le_trans (b := (slotLat c F v h d ⊤).push (slotMap c c F (.finite v) h d h d M))
  · rw [slotLat_top]
    refine le_of_in fun _ z hz => in_push.mpr ⟨z,in_top,?_⟩
    obtain ⟨x,hx,hxW,rfl⟩ := in_slotSpan.mp hz
    have he : run M x = x := by
      funext n i
      dsimp only [run, M]
      rw [← Matrix.mulVec_mulVec, (b n).pick_mulVec, (b n).cols_mulVec_pick _ (hxW n i)]
    rw [slotMap_read hm hx, he]
  · apply slotLat_push_le hm
    refine .of_forall fun n x hx => ?_
    rw [ratio_refl, one_smul]
    refine ⟨mulVec_mem_latDepth (hu n) hx.1, ?_⟩
    dsimp only [M]
    rw [← Matrix.mulVec_mulVec]
    exact (b n).cols_mulVec_mem _

end BSD.P2.Count

end OAI.NumberTheory.BirchSwinnertonDyer
