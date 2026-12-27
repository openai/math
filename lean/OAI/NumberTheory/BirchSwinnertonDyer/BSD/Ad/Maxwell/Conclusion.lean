module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Maxwell.Sampler
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Maxwell.Rotate
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Analytic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Sky.Listen

/-!
# The phase estimate and Maxwell sampler conclusion

Test the Maxwell state in a fixed frame by simple fractional probes and
symmetric frequencies.

After lifting to many copies we can test appropriately routed batches with
joint probe fields and balanced frequencies. The routed field contains:

* Unitary rotation of input probes. Cost by dither (white frequencies).
* Carry. Cost by entropy conditional on hot part, and drift.
* Tiny. Cost by continuity on lower-capped states (number of copies held fixed).

Cost bounds for the entire joint test are stable through convex mixing
and through Reynolds projection with pool. The carry cost uses W-induction.

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad

namespace Maxwell

open World Sky Info _root_.Filter Filter
open scoped _root_.Matrix

variable {α : Type} [Fintype α] {q : (α → ℝ) →ₗ[ℝ] ℂ}
variable {S : World} {R N : ℕ} {v : S.Sky (Narrow α R)} {D : ℝ}

/-- Pour ready for joint tests at all widths. -/
structure Measured (q : (α → ℝ) →ₗ[ℝ] ℂ) (D : ℝ) (v : S.Sky (Narrow α R)) : Prop where
  mem : v ∈ S.readHull _
  one : 1 ≤ D
  size : queryConst q ≤ D
  test : ∀ {N}, R ≤ N → (pour v N).test (simpleProbe q) ≤ D

lemma test_pour (h : R ≤ N) (v : S.Sky (Narrow α R)) (p : Narrow α R → ℂ) :
    (pour v N).test (fun x => p (fine R x)) = v.test p := by
  obtain ⟨L,_,_,e,hp,k⟩ := pour_pack h v
  have e' x : fine R x = (e x).2.1 := by rw [k]
  simp only [hp,e',test_perm,Equiv.apply_symm_apply]
  rw [test_ten_snd _ _ (fun i => p (Prod.fst i)),test_ten_fst]

lemma measured (q : (α → ℝ) →ₗ[ℝ] ℂ) (A : ℝ) :
    ∃ (D : ℝ) (k₀ : ℕ), ∀ {S : World} {R} {v : S.Sky (Narrow α R)},
      v ∈ S.readHull _ → k₀ ≤ S.k → 32 * S.k ≤ R →
      v.test (simpleProbe q) ≤ A → Measured q D v := by
  obtain ⟨C,_,k,h⟩ := test_tiny
  refine ⟨max (max 1 (queryConst q)) (A+C), max k ⌈queryConst q⌉₊, ?_⟩
  intro S R v hv hk hR ht
  refine ⟨hv, le_max_of_le_left (le_max_left ..), le_max_of_le_left (le_max_right ..), ?_⟩
  intro N hN
  obtain ⟨hk,hq⟩ := max_le_iff.mp hk
  let p (x : Wide α N) := simpleProbe q (fine R x)
  rw [← add_sub_cancel p (simpleProbe q)]
  apply le_max_of_le_right
  exact ((pour v N).test_add_le ..).trans (add_le_add
    ((test_pour hN ..).le.trans ht)
    (h hk (pour_lower hv hN) (simple_tiny q hR (Nat.ceil_le.mp hq))))

variable {X Ω : Type} [Finite X] [Finite Ω] [Nonempty Ω]

lemma phase_reynolds [AddCommGroup X] (x : S.Sky X) (e : X → Ω → ℂ) {c : ℝ}
    (h : ∀ (P : Type) [Finite P] [AddCommGroup P] (d : P → X),
      (pool P x).phase (fun p => e (p.1 + d p.2)) ≤ c) :
    (x.reynolds 1).phase e ≤ c := by
  refine via_pool x fun P _ _ =>
    ⟨_, stable_phase (fun p : X × P => e p.1) c, ?_, ?_⟩
  · intro z hz
    calc
      _ = (pool P (x.reynolds 1)).phase (fun p => e p.1) := (phase_ten_fst ..).symm
      _ ≤ _ := (phase_le _ _ z).trans (add_le_add hz le_rfl)
  · intro d
    simpa [phase_perm] using h P d

/-! ## Three pieces -/

variable {I P : Type} [Fintype I] [Finite P] [Nonempty P]
variable {w : Ω → I → ℂ}

lemma Measured.phase (hv : Measured q D v) (h : R ≤ N) (hw : White w) :
    (pool P (tray I v N)).phase (testField w (fun p => plain q p.1)) ≤
      100 * D * scale I := by
  have hb (x : Wide α N) : ‖simpleProbe q x‖ ≤ D := (simple_bound q x).trans hv.size
  change (pool P _).phase (fun p => testField w (plain q) p.1) ≤ _
  rw [pool, phase_ten_fst, tray, phase_perm]
  exact dither (pour_hull hv.mem h) hv.one hb (hv.test h) w hw.energy (hw.dither_drift hb)

def carryPrice (B L : ℝ) := √2 * |B| + 2 * √L

lemma phase_carry (hv : v ∈ S.readHull _) (h : R ≤ N) (hw : White w)
    {c : Wide (I × α) N × P → I → ℂ}
    {B L : ℝ} (hb : ∀ p, l2 (c p) ≤ B * scale I)
    (hc : given c base ≤ L * Fintype.card I) :
    (pool P (tray I v N)).phase (testField w c) ≤ carryPrice B L * scale I := by
  apply tray_pool_induction hv h (stable_phase ..)
  intro A f
  apply (phase_read_given _ (Determines.refl _)).trans
  rw [carryPrice,add_mul,mul_assoc,mul_assoc,← Real.sqrt_sq_eq_abs,scale,
    ← Real.sqrt_mul' (B^2) (by positivity),← Real.sqrt_mul' L (by positivity)]
  gcongr
  · exact hw.drift hb
  · exact (testField_given ..).trans (((stats_base f).given_anti c).trans hc)

open Topology

lemma test_uniform (S : World) {ε : ℝ} (he : 0 < ε) :
    ∃ δ > 0, ∀ {X : Type} [Finite X] [Nonempty X] {x : S.Sky X},
      x.Lower 0 → ∀ {p : X → ℂ}, (∀ a, ‖p a‖ ≤ δ) → x.test p ≤ ε := by
  obtain ⟨D,hd,h⟩ := test_decay
  have ht : Tendsto (fun a => D * Real.exp (-a/D)) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp
      (tendsto_neg_atTop_atBot.atBot_div_const (zero_lt_one.trans hd))).const_mul D
  obtain ⟨a,ha,hk,hb⟩ := ((eventually_ge_atTop (1/4)).and ((eventually_ge_atTop
    (D / S.k)).and (ht.eventually (ge_mem_nhds he)))).exists
  exact ⟨_,Real.exp_pos _, fun hx _ hp =>
    (h hx a ha ((div_le_iff₀ S.k_pos).mp hk) _ hp).trans hb⟩

lemma phase_tiny (S : World) (I : Type) [Fintype I] [Nonempty I] (M : ℝ) :
    ∃ ε > 0, ε ≤ 1 ∧
      ∀ {X Ω : Type} [Finite X] [Nonempty X] [Finite Ω] [Nonempty Ω] {x : S.Sky X},
        x.Lower 0 → ∀ {w : Ω → I → ℂ}, Balanced w →
          ∀ {t : X → I → ℂ}, (∀ a, l2 (t a) ≤ M * ε) →
          x.phase (testField w t) ≤ scale I := by
  obtain ⟨δ,hd,h⟩ := test_uniform S (inv_pos.mpr (scale_pos I))
  have hM : 0 < max M 1 := zero_lt_one.trans_le (le_max_right ..)
  set ε := min 1 (δ / max M 1)
  have he : 0 < ε := by positivity
  have hs : M * ε ≤ δ :=
    (mul_le_mul_of_nonneg_right (le_max_left ..) he.le).trans
      ((le_div_iff₀' hM).mp (min_le_right ..))
  refine ⟨ε,he,min_le_left ..,?_⟩
  intro X Ω _ _ _ _ x hx w hw t ht
  apply (phase_finset_sum_le x Finset.univ (fun i a o => w o i * t a i)).trans
  calc
    _ ≤ ∑ _i : I, (scale I)⁻¹ := by
      obtain ⟨r,hr⟩ := hw.flip
      refine Finset.sum_le_sum fun i _ =>
        (phase_le_test_sym x (fun a => t a i) _ (fun o => hw.small o i)
          r (fun o => hr o i)).trans ?_
      exact h hx (fun a => (l2_apply_le ..).trans ((ht a).trans hs))
    _ = _ := by simp [← scale_sq,sq,(scale_pos I).ne']

/-! ## Acceptance -/

def price (q : (α → ℝ) →ₗ[ℝ] ℂ) (D B : ℝ) :=
  100 * D + carryPrice (carrySize q B) (carryBits α B) + 1

variable [DecidableEq α] [DecidableEq I]
variable {s : Matrix α α ℝ} {B C : ℝ}

def joint (q : (α → ℝ) →ₗ[ℝ] ℂ) (s : Matrix α α ℝ) (C : ℝ) (N : ℕ) :
    Set (S.Sky (Wide (I × α) N)) :=
  {x | ∀ {Ω : Type} [Finite Ω] [Nonempty Ω] {w : Ω → I → ℂ}, Balanced w →
    x.phase (testField w (field q s)) ≤ C * scale I}

lemma mix_joint : CAT.MixClosed (joint (S := S) (I := I) q s C N) :=
  ⟨fun _ ht _ _ hx hy _ _ _ _ hw =>
    (stable_phase ..).mix.mix_mem ht (hx hw) (hy hw)⟩

lemma Measured.accepts [Nonempty I] (hv : Measured q D v) (hs : Frame B s) :
    Accepts (I := I) q s v (joint q s (price q D B)) := by
  obtain ⟨ε,he,he1,tiny⟩ := phase_tiny S I (tinySize q B * scale I)
  refine ⟨ε,he,(eventually_ge_atTop R).mono ?_⟩
  intro N hN u hu g hg p hp Ω _ _ w hw
  rw [phase_perm,batch]
  apply phase_reynolds
  intro P _ _ d
  change (pool P (tray I v N)).phase (testField w (field q s ∘ send p d)) ≤ _
  obtain ⟨G,c,t,hG,e,hc,ht,hi⟩ := hp.field hs hu hg he1 d
  rw [testField_split w (a := field q s ∘ send p d) (b := fun z => plain q z.1) e,
    price,add_mul,add_mul,one_mul]
  exact (phase_add_le ..).trans (add_le_add
    ((phase_add_le ..).trans (add_le_add
      (hv.phase hN (hw.white.rotate hG))
      (phase_carry hv.mem hN hw.white hc hi)))
    (tiny (tray_pool_lower hv.mem hN) hw ht))

/-! ## Return to one copy -/

section
omit [DecidableEq I]

lemma balanced_iid {d : Ω → ℂ} (hd : ∀ o, ‖d o‖ ≤ 1) (e : Ω ≃ Ω)
    (he : ∀ o, d (e o) = -d o) :
    Balanced (fun a : I → Ω => d ∘ a) := by
  refine ⟨?_,fun a i => hd _,Equiv.piCongrRight (fun _ => e),fun a i => he _⟩
  intro z
  rw [l2_sq]
  refine (Phase.Dither.sym_pi (fun i o => d o * z i) e (by simp [he])).le.trans ?_
  refine Finset.sum_le_sum fun i _ => avg_le fun o =>
    pow_le_pow_left₀ (norm_nonneg _) ?_ _
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (hd o)

def signed (d : Ω → ℂ) (p : Ω × Fin 2) := d p.1 * MatU.sign p.2

lemma balanced_signed {d : Ω → ℂ} (hd : ∀ o, ‖d o‖ ≤ 1) :
    Balanced (fun a : I → Ω × Fin 2 => signed d ∘ a) := by
  refine balanced_iid (by simp [signed,hd]) ((Equiv.refl _).prodCongr (Equiv.swap 0 1)) ?_
  rintro ⟨o,i⟩
  fin_cases i <;> simp [signed, MatU.sign]

end

lemma phase_copies (q : (α → ℝ) →ₗ[ℝ] ℂ) (s : Matrix α α ℝ)
    (x : S.Sky (Wide α N)) (d : Ω → ℂ) :
    (copies I x).phase (testField (fun a => signed d ∘ a) (field q s)) =
      x.phase (modulate (probe q s) d) * scale I := by
  rw [copies,phase_perm,mul_comm,scale,← phase_multi]
  congr 1
  funext y a
  refine Finset.sum_congr rfl fun i _ => ?_
  show signed d (a i) * field q s (Labels.pack _ y) i = _
  rw [field_pack,signed,mul_right_comm]
  rfl

lemma return_one [Nonempty I] {x : S.Sky (Wide α N)} {z : S.Sky (Wide (I × α) N)}
    (hz : z ∈ joint q s C N) (h : dist (copies I x) z ≤ scale I) :
    x.test (probe q s) ≤ C + 2 := by
  apply test_le_of
  intro Γ _ _ d hd
  apply le_of_mul_le_mul_right _ (scale_pos I)
  rw [← phase_copies,add_mul]
  exact (phase_le _ _ z).trans (add_le_add (hz (balanced_signed hd))
    (mul_le_mul_of_nonneg_left h (by norm_num)))

open Orbit

def frameTest (q : (α → ℝ) →ₗ[ℝ] ℂ) (y : S.Pad .unit α) (N : ℕ) (s : Matrix α α ℝ) :=
  ((y.act s).view (window α N)).test (probe q s)

variable {x y : S.Pad .unit α}

lemma Measured.frameTest (hv : Measured q D v) (hx : IsCore v x)
    (hy : Built q x y) (hs : Frame B s) :
    ∀ᶠ N in atTop, frameTest q y N s ≤ price q D B + 2 := by
  obtain ⟨J,hJ⟩ := lift_frame hy hx hs zero_lt_one
  filter_upwards [hJ _ (hv.accepts hs) (fun _ => mix_joint)] with N hn
  obtain ⟨z,hz,h⟩ := hn
  exact return_one hz (by simpa using h)

/-! ## Uniformity on compact frames -/

lemma nearby (q : (α → ℝ) →ₗ[ℝ] ℂ) (y : S.Pad .unit α) (hs : s.det ≠ 0) :
    ∀ᶠ t in 𝓝 s, ∀ N, frameTest q y N t ≤ frameTest q y N s + 3 := by
  obtain ⟨δ,hd,h⟩ := test_uniform S zero_lt_one
  have ht := Pad.tendsto_act tendsto_id hs (tendsto_const_nhds (x := y))
  filter_upwards [probe_cont q hs hd,Metric.tendsto_nhds.mp ht 1 zero_lt_one] with t hp ht
  intro N
  set u := (y.act s).view (window _ N)
  have hd : dist ((y.act t).view (window _ N)) u ≤ 1 :=
    (Ambient.dist_view_le _ (y.act t).val (y.act s).val).trans
      (by rw [Pad.dist_val]; exact ht.le)
  apply (test_le _ _ u).trans
  have hl : u.Lower 0 := ((y.act s).indoor _).lower
  have hp' := (le_abs_self _).trans ((abs_test_sub_le u (probe q t) (probe q s)).trans
    (h hl (hp N)))
  show _ ≤ u.test (probe q s) + 3
  linarith only [hp',hd]

theorem compact_test (hv : Measured q D v) (hx : IsCore v x) (hy : Built q x y)
    {K : Set (Matrix α α ℝ)} (hc : IsCompact K) (h : ∀ s ∈ K, Frame B s) :
    ∀ᶠ N in atTop, ∀ s ∈ K, frameTest q y N s ≤ price q D B + 5 := by
  apply hc.induction_on (p := fun U => ∀ᶠ N in atTop,
    ∀ s ∈ U, frameTest q y N s ≤ price q D B + 5)
  · simp
  · exact fun _ _ e hu => hu.mono (fun _ hn _ hs => hn _ (e hs))
  · intro U V hu hv
    filter_upwards [hu,hv] with N a b
    exact fun s hs => hs.elim (a s) (b s)
  · intro s hs
    have hs := h s hs
    refine ⟨_,mem_nhdsWithin_of_mem_nhds (nearby q y hs.det), ?_⟩
    filter_upwards [hv.frameTest hx hy hs] with N hn
    intro t ht
    linarith only [hn,ht N]

/-! ## Sampler conclusion -/

theorem make_sampler [Nonempty α] (q : (α → ℝ) →ₗ[ℝ] ℂ) : Nonempty (Sampler q) := by
  let c := max (rate α) (overhead α (rate α))
  have hc : rate α ≤ c := le_max_left ..
  have ex {S : World} {R} (v : S.Sky (Bottom α R)) (hv : v ∈ S.readHull _) :
      ∃ a : Sample q c v, ∃ x, IsCore v x ∧ Built q x a.y := by
    obtain ⟨x,hx⟩ := core_exists hv
    have h := hx.ready hv q
    obtain ⟨y,hy⟩ := h.build
    obtain ⟨h₁,h₂,h₃⟩ := hy.transfer h
    have hd := Orbit.dist_le h₂ (Pad.local_of_rates h₁ h₂) h₃
    exact ⟨⟨y, h₁.mono hc le_rfl, h₂.mono hc le_rfl, h₃,
      hd.trans (add_le_add le_rfl (le_max_right ..)), hy.fixed.round, hy.fixed.rot⟩, x,hx,hy⟩
  have hc' : 0 < c := lt_of_lt_of_le (by norm_num) (rate_ge.trans hc)
  refine ⟨⟨c,hc',fun v hv => (ex v hv).choose, ?_⟩⟩
  intro A K hK hm
  obtain ⟨B,_,hf⟩ := frames_on hK hm
  obtain ⟨C,hC⟩ := dist_frame α B c
  obtain ⟨D,k,hD⟩ := measured q A
  refine ⟨max (price q D B + 5) C, k, ?_⟩
  intro S R v hv hk hR ht
  let a := (ex v hv).choose
  obtain ⟨x,hx,hy⟩ := (ex v hv).choose_spec
  filter_upwards [compact_test (hD hv hk hR ht) hx hy hK hf] with N hN
  intro s hs
  exact ⟨le_max_of_le_left (hN s hs),
    (hC (hf s hs) (Pad.local_of_rates a.cool a.warm) a.warm a.len_le N).trans
      (add_le_add le_rfl (le_max_right ..))⟩

end Maxwell
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
