module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GreenFinitary
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gauge.Hahn
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Exponential dichotomy by compactness of ancient histories

We prove (in the second half) splitting at a gap rate, including existence for two-sided
forcing and stability (also under perturbations merely strongly convergent,
provided they respect compactness). The key estimate on trajectories
through a terminal horizon (or on the full line) is by compactness-
contradiction based at a point of near-maximal growth. Existence uses this
estimate starting with finite horizons, with a direct Cauchy argument by
the same compactness on differences.

## Ancient solutions and the fast case

We prove finite dimensionality by entropy of histories, and detect complex eigenmodes
algebraically. We also give the elementary separate theory for fast operators and its
application to the compactness hypothesis via a smoothing split.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Green

set_option autoImplicit false

noncomputable section

section
open scoped FilterAll

open Real (exp)
open Ultra
open Filter

variable {E : Type} [AddCommGroup E] [Module ℝ E]
variable {p q : Gauge E} {A : Module.End ℝ E} {r s : ℝ}

/-! ## Entropy bound

An exponential upper bound on the number of sets of exponentially decaying
diameter needed to cover balls (two metrics allowed) implies finite dimension.
Pack an integer grid in a too-large subspace.
-/

open scoped Topology

theorem grid (hp : p.Valid) (ht : ∀ x, p.mem x) (hq : q.Valid) (sep : q.Separated)
    {c : ℝ} (hc : 0 < c) (hc' : c < 1) (ι : Type) [Fintype ι]
    (labels : ∀ R > 0, ∀ k, ∃ L : E → Fin k → ι,
      ∀ x y, p x R → p y R → L x = L y → q (x - y) (c ^ k * (2 * R))) :
    FiniteDimensional ℝ E := by
  apply Module.rank_lt_aleph0_iff.mp
  by_contra! h
  -- Choose l for a scale reduction strictly better than 1/2;
  -- m dimensions so that one such reduction cannot pay for
  -- all 2^m choices. Iterate n times to bury prefactors.
  obtain ⟨l, hl⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 1 / 2 by norm_num) hc'
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (Fintype.card ι ^ l) (show 1 < 2 by decide)
  obtain ⟨f, hi⟩ := Module.Free.exists_linearMap_injective_of_rank_lt
    ((Module.rank_lt_aleph0 ℝ (Fin m → ℝ)).trans_le h)
  obtain ⟨A, ha⟩ := hp.finite_upper f (fun _ => ht _)
  obtain ⟨B, hb⟩ := hq.finite_lower sep f hi
  have lim : Tendsto (fun n => B * ((c ^ l * 2) ^ n * (2 * (A + 1)))) atTop (𝓝 0) := by
    have t := tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
      ((lt_div_iff₀ zero_lt_two).mp hl)
    simpa using (t.mul_const (2 * (A + 1))).const_mul B
  obtain ⟨n, hn, small⟩ := ((eventually_gt_atTop 0).and
    (lim.eventually (gt_mem_nhds zero_lt_one))).exists
  have := ha.1
  obtain ⟨L, hL⟩ := labels ((A + 1) * 2 ^ n) (by positivity) (l * n)
  let rect (x : Fin m → Fin (2 ^ n)) (j) : ℝ := (x j).val
  have rect_bound x : p (f (rect x)) ((A + 1) * 2 ^ n) := by
    have h' : ‖rect x‖ ≤ 2 ^ n := (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => by
      dsimp only [rect]
      rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast (x j).isLt.le
    exact hp.mono (ha.2 h') (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
      (by positivity))
  have hinj : Function.Injective (fun x => L (f (rect x))) := by
    intro x y he
    have h' := hL _ _ (rect_bound x) (rect_bound y) he
    rw [← map_sub, pow_mul] at h'
    have h' : ‖rect x - rect y‖ < 1 :=
      (hb.bound h').trans_lt ((le_of_eq (by ring)).trans_lt small)
    funext j
    have h'' := abs_lt.mp ((norm_le_pi_norm _ j).trans_lt h')
    dsimp only [Pi.sub_apply, rect] at h''
    rw [neg_lt, neg_sub, sub_lt_iff_lt_add', sub_lt_iff_lt_add'] at h''
    norm_cast at h''
    omega
  have card := Fintype.card_le_of_injective _ hinj
  rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
    Fintype.card_fin, pow_right_comm, pow_mul] at card
  exact (pow_lt_pow_left₀ hm (Nat.zero_le _) hn.ne').not_ge card

/-- Total boundedness yields a finite coloring at one scale. -/
theorem color {α : Type} (K : α → Prop) (hne : ∃ x, K x) (hp : p.Valid)
    (F : α → E) (cp : ∀ x : Hy α, Ev (K x) → ∃ v : E, F x - v ≺₀g[p] 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (ι : Type) (_ : Fintype ι) (L : α → ι), ∀ x y, K x → K y → L x = L y → p (F x - F y) ε := by
  have : ∃ s : Finset α, ∀ x, K x → ∃ y ∈ s, p (F x - F y) (ε / 2) := by
    by_contra! hn
    obtain ⟨f, hf, sep⟩ := exists_seq_of_forall_finset_exists K
      (fun y x => ¬ p (F x - F y) (ε / 2)) (fun s _ => hn s)
    obtain ⟨v, h⟩ := cp (f UIdx.index) (.of_forall (hf _))
    have near := hp.evValid.little_one.mp h _ (half_pos (half_pos hε))
    obtain ⟨i, hi⟩ := near.exists
    obtain ⟨j, hj, hj'⟩ := (near.and (ev_index (@UIdx.index i + 1))).exists
    exact sep _ _ hj' (by simpa using hp.sub hj hi)
  obtain ⟨s, hs⟩ := this
  obtain ⟨x, hx⟩ := hne
  obtain ⟨y, hy, _⟩ := hs x hx
  have : Nonempty s := ⟨⟨y, hy⟩⟩
  choose! L hL using show ∀ x, K x → ∃ y : s, p (F x - F y) (ε / 2) from
    fun x hx => let ⟨_, hy, h⟩ := hs x hx; ⟨⟨_, hy⟩, h⟩
  refine ⟨s, inferInstance, L, fun a b ha hb he => ?_⟩
  simpa [he] using hp.sub (hL a ha) (hL b hb)

/-! ### Labels for histories

Let c = exp(r-s) < 1. For homogeneous histories in a ball for the
stronger rate s we build labels of length k in a fixed finite alphabet,
with the diameter for the weaker rate r decaying by a factor c^k.

Label inductively: take the length k-1 label of the history one
step earlier. Getting diameter decay on that shorter history suffices
to bound the tail here with an extra factor c thanks to the two different
rates. Use one more letter to get the endpoint too: split the class by
endpoint using compactness at the appropriate scale on differences.
-/

theorem color_history (hc : Clean p q A r) :
    ∃ (ι : Type) (_ : Fintype ι) (L : (ℤ → E) → ι),
      let K := fun x => past p r x 1 ∧ defect A x = 0
      ∀ x y, K x → K y → L x = L y → p (x 1 - y 1) (weight r 1) := by
  apply color (fun x => past p r x 1 ∧ defect A x = 0)
    ⟨0, (past_valid hc.vp _).zero_of_nonneg zero_le_one, map_zero _⟩ hc.vp
    (fun x => x 1) _ (w_pos ..)
  intro x hx
  have he : defect A x ≺₀g[past q r] 1 :=
    (past_valid hc.vq r).evValid.zero.congr (hx.mono fun h => h.2.symm)
  obtain ⟨v, _, hv⟩ := hc.cp x (.of_ball (hx.mono fun h => h.1)) he
  have hb := ((hc.vp.op hc.vp).bound_const hc.bound).apply_right hv
  simp only [one_mul, map_sub] at hb
  exact ⟨A v, hb.congr (hx.mono fun h =>
    congrArg (· - A v) (homogeneous_iff.mp h.2 0).symm)⟩

theorem labels (hc : Clean p q A r) (hrs : r < s) :
    let K := fun R x => past p s x R ∧ defect A x = 0
    ∃ (ι : Type) (_ : Fintype ι),
      ∀ R > 0, ∀ k, ∃ L : (ℤ → E) → Fin k → ι, ∀ x y,
        K R x → K R y → L x = L y → past p r (x - y) (exp (r - s) ^ k * (2 * R)) := by
  intro K
  obtain ⟨ι, hfin, C, hC⟩ := color_history hc
  refine ⟨ι, hfin, fun R hR k => ?_⟩
  induction k generalizing R with
  | zero =>
    simp only [pow_zero, one_mul, two_mul]
    exact ⟨fun _ => Fin.elim0, fun _ _ hx hy _ =>
      past_mono hc.vp hrs.le ((past_valid hc.vp s).sub hx.1 hy.1)⟩
  | succ k ih =>
    let R' := R * weight s (-1)
    have hR' : 0 < R' := mul_pos hR (w_pos ..)
    let δ := exp (r - s) ^ k * (2 * R')
    have hδ : 0 < δ := by unfold δ; positivity
    obtain ⟨L, hL⟩ := ih R' hR'
    -- Center and scale each class
    let center label := Classical.epsilon fun x => K R' x ∧ L x = label
    let normed x := δ⁻¹ • (x - center (L x))
    have normed_mem x (hx : K R' x) : past p r (normed x) 1 ∧ defect A (normed x) = 0 := by
      have h : K R' (center (L x)) ∧ L (center (L x)) = L x :=
        Classical.epsilon_spec (p := fun y => K R' y ∧ L y = L x) ⟨_, hx, rfl⟩
      refine ⟨?_, by unfold normed; rw [map_smul, map_sub, hx.2, h.1.2, sub_self, smul_zero]⟩
      rw [← inv_mul_cancel₀ hδ.ne']
      exact (abs_of_pos (inv_pos.mpr hδ)) ▸ (past_valid hc.vp r).smul δ⁻¹ (hL _ _ hx h.1 h.2.symm)
    let b := advance (E := E) (-1)
    have hb x (hx : K R x) : K R' (b x) :=
      ⟨window_advance hx.1 (-1) (fun _ hn => add_nonpos hn (show (-1 : ℤ) ≤ 0 by decide)),
       by rw [defect_advance, hx.2, map_zero]⟩
    refine ⟨fun x => Fin.cons (C (normed (b x))) (L (b x)), fun x y hx hy he => ?_⟩
    obtain ⟨he, he'⟩ := Fin.cons_inj.mp he
    have old := hL _ _ (hb _ hx) (hb _ hy) he'
    have new := hc.vp.smul δ (hC _ _ (normed_mem _ (hb _ hx)) (normed_mem _ (hb _ hy)) he)
    rw [show exp (r - s) ^ (k + 1) * (2 * R) = δ * weight r 1 from by
      rw [pow_succ]; simp [δ, R', weight, sub_eq_add_neg, Real.exp_add]; ring]
    refine ⟨mul_nonneg hδ.le (w_nn ..), fun n hn => ?_⟩
    obtain hn | rfl := lt_or_eq_of_le (show n ≤ 0 from hn)
    · rw [mul_right_comm, mul_assoc, ← w_add]
      simpa [b] using old.2 (n + 1) (show n + 1 ≤ 0 by omega)
    · rw [w_zero, mul_one]
      simp only [normed, Pi.smul_apply, Pi.sub_apply, he', ← smul_sub, sub_sub_sub_cancel_right,
        smul_inv_smul₀ hδ.ne', abs_of_pos hδ] at new
      exact new

section

/-! ## Trajectory spaces -/

def trails (hp : p.Valid) (A : Module.End ℝ E) (s : ℝ) (I : Set ℤ) :=
  (valid hp s I).dom ⊓ (defect A).ker

variable {hp : p.Valid} {I : Set ℤ} {x : ℤ → E}

theorem mem_trails :
    x ∈ trails hp A s I ↔ (window p s I).mem x ∧ defect A x = 0 := Iff.rfl

theorem trails_le {t} (le : t ≤ s) (hi : Set.Iic 0 ⊆ I) :
    trails hp A s I ≤ trails hp A t (Set.Iic 0) := by
  intro x hx
  obtain ⟨⟨_, hx⟩, he⟩ := mem_trails.mp hx
  exact mem_trails.mpr ⟨⟨_, past_mono hp le (restrict_window hx hi)⟩, he⟩

theorem past_sep (sep : p.Separated) (hx : defect A x = 0) (h : past p s x 0) : x = 0 := by
  funext n
  obtain hn | hn := le_total n 0
  · exact sep (by simpa using h.2 n hn)
  lift n to ℕ using hn
  rw [forward_zero hx, sep (past_end h), map_zero]; rfl

theorem fd_trails (hc : Clean p q A r) (hrs : r < s) (hi : Set.Iic 0 ⊆ I) :
    FiniteDimensional ℝ (trails hc.vp A s I) := by
  let e := (trails hc.vp A s I).subtype
  obtain ⟨ι, hfin, h⟩ := labels hc hrs
  refine grid ((valid hc.vp s I).pull (map_add e) (map_smul e))
    (fun x => x.property.1)
    ((past_valid hc.vp r).pull (map_add e) (map_smul e))
    (fun x hx => Subtype.ext (past_sep hc.sep x.property.2 hx))
    (Real.exp_pos _) (Real.exp_lt_one_iff.mpr (sub_neg.mpr hrs)) ι ?_
  intro R hR k
  obtain ⟨L, hL⟩ := h R hR k
  exact ⟨L ∘ e, fun x y hx hy he =>
    hL _ _ ⟨restrict_window hx hi, x.property.2⟩ ⟨restrict_window hy hi, y.property.2⟩ he⟩

/-! The backward shift is automatically onto, by finite dimensionality.
Consequently A on Past is onto, thus invertible. -/

theorem advance_mem (hx : x ∈ trails hp A s I) (n : ℤ) (hn : ∀ m ∈ I, m + n ∈ I) :
    advance n x ∈ trails hp A s I :=
  let ⟨⟨_, hx⟩, he⟩ := mem_trails.mp hx
  mem_trails.mpr ⟨⟨_, window_advance hx n hn⟩, by rw [defect_advance, he, map_zero]⟩

theorem advance_cancel (x : ℤ → E) : advance 1 (advance (-1) x) = x := by
  funext n; simp

theorem advance_one [FiniteDimensional ℝ (trails hp A s I)]
    (hi : ∀ m ∈ I, m + -1 ∈ I) (hx : x ∈ trails hp A s I) :
    advance 1 x ∈ trails hp A s I := by
  let B := (advance (-1)).restrict (p := trails hp A s I) (fun _ h => advance_mem h _ hi)
  have inj : Function.Injective B :=
    fun _ _ e => Subtype.ext ((Function.LeftInverse.injective advance_cancel)
      (congrArg Subtype.val e))
  obtain ⟨y, he⟩ := B.surjective_of_injective inj ⟨x, hx⟩
  rw [← show advance (-1) y.val = x from congrArg Subtype.val he, advance_cancel]
  exact y.property

theorem mem_Past (hp : p.Valid) {v : E} :
    v ∈ Past p A s ↔ ∃ x ∈ trails hp A s (Set.Iic 0), x 0 = v := by
  simp only [mem_past hp, mem_trails, and_assoc]

section

variable (hc : Clean p q A r) (hrs : r < s)
include hc hrs

theorem fd_past : FiniteDimensional ℝ (Past p A s) := by
  have := fd_trails hc hrs (Set.Subset.refl _)
  let e := (LinearMap.proj (0 : ℤ)).restrict
    (fun x hx => (mem_Past (s := s) (A := A) hc.vp).mpr ⟨x, hx, rfl⟩)
  apply FiniteDimensional.of_surjective e
  intro v
  obtain ⟨x, hx, he⟩ := (mem_Past hc.vp).mp v.property
  exact ⟨⟨x, hx⟩, Subtype.ext he⟩

theorem bij : Set.BijOn A ↑(Past p A s) ↑(Past p A s) := by
  have := fd_trails hc hrs (Set.Subset.refl _)
  have := fd_past hc hrs
  have hi (m : ℤ) (h : m ≤ 0) : m + -1 ≤ 0 := by omega
  have maps (v) (hv : v ∈ Past p A s) : A v ∈ Past p A s := by
    obtain ⟨x, hx, rfl⟩ := (mem_Past hc.vp).mp hv
    exact (mem_Past hc.vp).mpr ⟨_, advance_one hi hx, homogeneous_iff.mp hx.2 0⟩
  have onto : Set.SurjOn A ↑(Past p A s) ↑(Past p A s) := by
    intro v hv
    obtain ⟨x, hx, rfl⟩ := (mem_Past hc.vp).mp hv
    exact ⟨_, (mem_Past hc.vp).mpr ⟨_, advance_mem hx _ hi, rfl⟩,
      by simpa using (homogeneous_iff.mp hx.2 (-1)).symm⟩
  let b := A.restrict maps
  have inj := b.injective_iff_surjective.mpr (fun v =>
    let ⟨_, h, e⟩ := onto v.property; ⟨⟨_, h⟩, Subtype.ext e⟩)
  exact ⟨maps, fun _ hx _ hy he =>
    congrArg Subtype.val (inj (a₁ := ⟨_, hx⟩) (a₂ := ⟨_, hy⟩) (Subtype.ext he)), onto⟩

theorem unique (hx : x ∈ trails hc.vp A s (Set.Iic 0)) (hz : x 0 = 0) : x = 0 := by
  have e := homogeneous_iff.mp hx.2
  funext n; change x n = 0
  induction n using Int.induction_on with
  | zero => exact hz
  | succ n ih => rw [e, ih, map_zero]
  | pred n ih =>
    apply (bij hc hrs).injOn _ (Submodule.zero_mem _)
    · rw [← e, sub_add_cancel, ih, map_zero]
    · exact (mem_Past hc.vp).mpr ⟨_, advance_mem hx (-n - 1)
        (fun _ hm => add_nonpos hm (show -(n : ℤ) - 1 ≤ 0 by omega)), by simp⟩

theorem higher {v} (hv : v ∈ Past p A s) : q.mem v := by
  obtain ⟨x, hx, e, rfl⟩ := (mem_past hc.vp).mp (past_anti hc.vp hrs.le hv)
  obtain ⟨v, hv, h⟩ := hc.cp x ((past_valid hc.vp _).bound_const hx)
    (by simp only [e]; exact (past_valid hc.vq _).evValid.zero)
  have : x 0 = v :=
    sub_eq_zero.mp (hc.sep (hc.vp.closed fun ε hε =>
      (hc.vp.evValid.little_one.mp h ε hε).exists.choose_spec))
  exact this.symm ▸ hv

end

/-! ## Eigenmodes

Eigenvectors of the shift detect nontrivial trajectory spaces.
The weight constraints immediately locate the multiplier:
backward-shift bound in the past case; both shifts in the full case.
Conversely build trajectories directly from eigenvectors of A.
-/

set_option genSizeOf false in
structure Mode (E : Type) [AddCommGroup E] [Module ℝ E] where
  z : ℂ
  val : Cx (ℤ → E)
  eqn : Cx.map (advance 1) val = z • val
  ne : val ≠ 0

theorem exists_mode (hc : Clean p q A r) (hrs : r < s) (hi : Set.Iic 0 ⊆ I)
    (hi' : ∀ m ∈ I, m + -1 ∈ I)
    (hne : trails hc.vp A s I ≠ ⊥) :
    ∃ x : Mode E, ∀ w : ℂ, x.val w ∈ trails hc.vp A s I := by
  have := fd_trails hc hrs hi
  have := Submodule.nontrivial_iff_ne_bot.mpr hne
  let f := (advance 1).restrict (p := trails hc.vp A s I) (fun _ h => advance_one hi' h)
  obtain ⟨z, hz⟩ := Module.End.exists_eigenvalue (Cx.map f)
  obtain ⟨x, hx⟩ := hz.exists_hasEigenvector
  let y := Cx.map (trails hc.vp A s I).subtype x
  have e : Cx.map (advance 1) y = z • y := by
    change Cx.map (trails hc.vp A s I).subtype (Cx.map f x) = _
    rw [hx.apply_eq_smul]; rfl
  refine ⟨⟨z, y, e, ?_⟩, fun w => (x w).property⟩
  intro h
  exact hx.2 (Cx.ext fun w => Subtype.ext (DFunLike.congr_fun h w))

theorem Mode.location {y : Mode E} (sep : p.Separated) (hi : Set.Iic 0 ⊆ I)
    (hi' : ∀ m ∈ I, m + -1 ∈ I)
    (hy : ∀ w, y.val w ∈ trails hp A s I) :
    exp s ≤ ‖y.z‖ ∧ (I = Set.univ → ‖y.z‖ ≤ exp s) := by
  have v := valid hp s I
  let N := (window p s I).cx.norm y.val
  have b : (window p s I).cx y.val N :=
    v.cx.self (v.cx_mem.mpr ⟨(hy _).1, (hy _).1⟩)
  have n : 0 < N := by
    refine (v.cx.nonneg b).lt_of_ne ?_
    intro h
    rw [← h] at b
    apply y.ne; ext w : 1
    have := Gauge.cx_apply b w
    rw [zero_mul] at this
    exact past_sep sep (hy w).2 (restrict_window this hi)
  have step {u M} (bu : (window p s I).cx u M)
      (k) (hk : ∀ m ∈ I, m + k ∈ I) :
      (window p s I).cx (Cx.map (advance k) u) (M * weight s k) :=
    v.cx_unit_iff.mpr fun w hw => window_advance (v.cx_unit_iff.mp bu w hw) _ hk
  have lo : exp s ≤ ‖y.z‖ := by
    have h := step (v.cx_smul y.z b) (-1) hi'
    rw [← y.eqn, show Cx.map (advance (-1)) (Cx.map (advance 1) y.val) = y.val by ext; simp] at h
    have h' := v.cx.norm_le h
    rw [w_neg, weight, Int.cast_one, one_mul, le_mul_inv_iff₀ (Real.exp_pos _)] at h'
    exact (mul_le_mul_iff_left₀ n).mp (by rwa [mul_comm (exp s)])
  refine ⟨lo, fun he => ?_⟩
  have hz := (Real.exp_pos _).trans_le lo
  have h := v.cx_smul y.z⁻¹ (step b 1 (by rw [he]; exact fun _ _ => trivial))
  rw [y.eqn, inv_smul_smul₀ (norm_pos_iff.mp hz)] at h
  have h' := v.cx.norm_le h
  rw [norm_inv, le_inv_mul_iff₀ hz, weight, Int.cast_one, one_mul] at h'
  exact (mul_le_mul_iff_left₀ n).mp (by rwa [mul_comm (exp s)])

theorem Mode.fault (hc : Clean p q A r) (hrs : r < s) {y : Mode E}
    (hy : ∀ w, y.val w ∈ trails hc.vp A s (Set.Iic 0)) :
    ¬ Avoid p A y.z := by
  intro ha
  let x := Cx.map (LinearMap.proj (0 : ℤ)) y.val
  have e : y.z • x = Cx.map A x := by
    ext w; change (y.z • y.val) w 0 = _
    rw [← y.eqn]; exact homogeneous_iff.mp (hy w).2 0
  have mem w : p.mem (x w) := let ⟨_, b⟩ := (hy w).1; ⟨_, past_end b⟩
  have z := ha _ (hc.vp.cx_mem.mpr ⟨mem _, mem _⟩) e
  exact y.ne (Cx.ext fun w => unique hc hrs (hy w) (DFunLike.congr_fun z w))

variable {z : ℂ} {C : ℝ}

theorem z_ne (hz : exp s ≤ ‖z‖) : z ≠ 0 := norm_pos_iff.mp ((Real.exp_pos s).trans_le hz)

theorem w_pow (s : ℝ) (n : ℤ) : weight s n = exp s ^ n := by
  apply Complex.ofReal_injective
  simp [weight, Complex.exp_int_mul]

theorem z_pow (hz : exp s ≤ ‖z‖) {n : ℤ} (hn : n ≤ 0) : ‖z ^ n‖ ≤ weight s n := by
  rw [norm_zpow, w_pow]
  have := zpow_le_zpow_left₀ (neg_nonneg.mpr hn) (Real.exp_pos _).le hz
  rw [zpow_neg, zpow_neg, inv_le_inv₀ (by positivity)
    (zpow_pos (norm_pos_iff.mpr (z_ne hz)) _)] at this
  exact this

theorem twist (hp : p.Valid) {w : ℂ} {u : Cx E} (hu : p.cx u C)
    (h : ∀ n ∈ I, ‖z ^ n‖ ≤ weight s n) :
    window p s I (fun n => u (w * z ^ n)) (C * ‖w‖) :=
  ⟨mul_nonneg hu.1 (norm_nonneg _), fun n hn =>
    hp.mono (Gauge.cx_apply hu _) (by
      rw [norm_mul, ← mul_assoc]
      exact mul_le_mul_of_nonneg_left (h n hn) (mul_nonneg hu.1 (norm_nonneg _)))⟩

theorem twist_past (hp : p.Valid) {u : Cx E} (hu : p.cx u C)
    (hz : exp s ≤ ‖z‖) (w : ℂ) :
    past p s (fun n => u (w * z ^ n)) (C * ‖w‖) :=
  twist hp hu (fun _ hn => z_pow hz hn)

theorem twist_defect {u : Cx E} (hz : z ≠ 0) (w : ℂ) :
    defect A (fun n => u (w * z ^ n)) = (fun n => (z • u - Cx.map A u) (w * z ^ (n - 1))) := by
  funext n
  rw [defect_apply, Cx.sub_apply, Cx.smul_apply, mul_assoc, ← zpow_add_one₀ hz, sub_add_cancel]
  rfl

theorem twist_hom {u : Cx E} (e : z • u = Cx.map A u) (hz : z ≠ 0) (w : ℂ) :
    defect A (fun n => u (w * z ^ n)) = 0 := by rw [twist_defect hz, e, sub_self]; rfl

theorem eigen (hp : p.Valid) (hz : exp s ≤ ‖z‖) {u : Cx E} (hu : p.cx.mem u)
    (e : z • u = Cx.map A u) : u ∈ Cx.subspace (Past p A s) :=
  let ⟨_, hu⟩ := hu
  fun w => (mem_past hp).mpr ⟨_, ⟨_, twist_past hp hu hz w⟩, twist_hom e (z_ne hz) w, by simp⟩

theorem avoid (hp : p.Valid) (hg : Gap p A s) (hz : exp s = ‖z‖) : Avoid p A z := by
  rintro u ⟨_, hu⟩ e
  ext w
  have he := (gap_iff hp).mp hg _ ⟨_, twist hp hu (fun n _ => by rw [norm_zpow, w_pow, hz])⟩
    (twist_hom e (z_ne hz.le) w)
  simpa using congrFun he 0

theorem past_step (m : ℤ) (hm : m ∈ Set.Iic 0) : m + -1 ∈ Set.Iic 0 :=
  add_nonpos hm (show (-1 : ℤ) ≤ 0 by decide)

theorem trails_gap :
    Gap p A s ↔ trails hp A s Set.univ = ⊥ := by
  rw [gap_iff hp, eq_bot_iff]
  exact ⟨fun h _ hx => h _ hx.1 hx.2, fun h _ hx e => h ⟨hx, e⟩⟩

theorem bad_mode (hc : Clean p q A r) (hrs : r < s) (hg : ¬ Gap p A s) :
    ∃ y : Mode E, (∀ w, y.val w ∈ trails hc.vp A s (Set.Iic 0)) ∧ exp s = ‖y.z‖ := by
  obtain ⟨y, hy⟩ := exists_mode hc hrs (Set.subset_univ _) (fun _ _ => trivial)
    (mt trails_gap.mpr hg)
  obtain ⟨l, r⟩ := Mode.location hc.sep (Set.subset_univ _) (fun _ _ => trivial) hy
  exact ⟨y, fun w => trails_le le_rfl (Set.subset_univ _) (hy w), l.antisymm (r rfl)⟩

theorem buildAncient (hc : Clean p q A r) (hrs : r < s) : Ancient p q A s where
  fd := fd_past hc hrs
  bij := bij hc hrs
  higher _ := higher hc hrs
  unique _ hx e := unique hc hrs ⟨hx, e⟩
  eigen hz := eigen hc.vp hz
  zero_iff := by
    constructor
    · intro h z hz x hx e
      have := eigen hc.vp hz hx e
      rw [h] at this
      exact Cx.ext this
    · intro h
      have he : trails hc.vp A s (Set.Iic 0) = ⊥ := by
        by_contra hn
        obtain ⟨y, hy⟩ := exists_mode hc hrs Set.Subset.rfl past_step hn
        exact Mode.fault hc hrs hy (h _ (Mode.location hc.sep Set.Subset.rfl past_step hy).1)
      apply eq_bot_iff.mpr
      intro _ hv
      obtain ⟨x, hx, rfl⟩ := (mem_Past hc.vp).mp hv
      rw [he, Submodule.mem_bot] at hx
      rw [hx]; exact Submodule.zero_mem _
  gap_iff := by
    refine ⟨fun hg _ => avoid hc.vp hg, fun h => ?_⟩
    by_contra hg
    obtain ⟨y, hy, e⟩ := bad_mode hc hrs hg
    exact Mode.fault hc hrs hy (h _ e)

/-! ### Finding a plateau

The decreasing integer dimension is constant on some subinterval. A bad mode at
one of these rates could thus also have qualified at a strictly larger past rate
(impossible at its multiplier).
-/

theorem buildGaps {t : ℝ} (hc : Clean p q A r) (hrs : r ≤ s) (hst : s < t) :
    ∃ u v, s < u ∧ u < v ∧ v < t ∧ Gap p A u ∧ Gap p A v ∧ Past p A u = Past p A v := by
  let T x := trails hc.vp A x (Set.Iic 0)
  have wf := (measure (fun x => Module.finrank ℝ (T x))).wf
  obtain ⟨u, ⟨hsu, hut⟩, minimal⟩ : ∃ u ∈ Set.Ioo s t, ∀ x ∈ Set.Ioo s t,
      Module.finrank ℝ (T u) ≤ Module.finrank ℝ (T x) :=
    ⟨_, wf.min_mem _ (Set.nonempty_Ioo.mpr hst),
      fun _ hx => le_of_not_gt (wf.not_lt_min _ hx)⟩
  have hru := hrs.trans_lt hsu
  have plateau x (h : u ≤ x) (hx : x < t) : T u = T x :=
    have := fd_trails hc hru Set.Subset.rfl
    Eq.symm (Submodule.eq_of_le_of_finrank_le (trails_le h Set.Subset.rfl)
      (minimal _ ⟨hsu.trans_le h, hx⟩))
  have good x (h : u ≤ x) (hx : x < t) : Gap p A x := by
    by_contra hg
    obtain ⟨y, hy, e⟩ := bad_mode hc (hru.trans_le h) hg
    obtain ⟨z, hz, hzt⟩ := exists_between hx
    have he := (plateau _ h hx).symm.trans (plateau _ (h.trans hz.le) hzt)
    change ∀ w, _ ∈ T x at hy
    rw [he] at hy
    exact hz.not_ge
      (Real.exp_le_exp.mp ((Mode.location hc.sep Set.Subset.rfl past_step hy).1.trans e.ge))
  obtain ⟨v, huv, hvt⟩ := exists_between hut
  refine ⟨u, v, hsu, huv, hvt, good _ le_rfl hut, good _ huv.le hvt, ?_⟩
  ext
  rw [mem_Past hc.vp, mem_Past hc.vp]
  rw [show trails hc.vp A u (Set.Iic 0) = T v from plateau _ huv.le hvt]

end

variable {z : ℂ} {C : ℝ}

/-! ## Fast operators: causal summation -/

section Limits

variable {ι : Type} {l : Filter ι} {f g : ι → E} {a b : E}

theorem gadd (hp : p.Valid) (hf : p.Tendsto f l a) (hg : p.Tendsto g l b) :
    p.Tendsto (fun i => f i + g i) l (a + b) := by
  intro ε hε
  filter_upwards [hf _ (half_pos hε), hg _ (half_pos hε)] with i hi hj
  simpa only [add_halves, ← add_sub_add_comm] using hp.add hi hj

theorem gconst (hp : p.Valid) (a : E) : p.Tendsto (fun _ => a) l a :=
  fun _ hε => .of_forall fun _ => by rw [sub_self]; exact hp.zero_of_nonneg hε.le

theorem gmap (hq : q.Valid) (h : (p.op q).mem A) (hf : p.Tendsto f l a) :
    q.Tendsto (fun i => A (f i)) l (A a) := by
  obtain ⟨D, h⟩ := h
  intro ε hε
  have hd := add_pos_of_nonneg_of_pos h.1 zero_lt_one
  filter_upwards [hf _ (div_pos hε hd)] with i hi
  rw [← map_sub]
  exact hq.mono (h.2 hi)
    ((mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
      (div_pos hε hd).le).trans (mul_div_cancel₀ ε hd.ne').le)

theorem gsmul (hp : p.Valid) (hf : p.Tendsto f l a) (s : ℝ) :
    p.Tendsto (fun i => s • f i) l (s • a) :=
  gmap (A := LinearMap.lsmul ℝ E s) hp ⟨|s|, abs_nonneg _, fun _ _ h => hp.smul s h⟩ hf

end Limits

theorem gseries (hp : p.Valid) (hc : p.Complete)
    {f : ℕ → E} {g : ℕ → ℝ} (hf : ∀ n, p (f n) (g n)) (hg : HasSum g C) :
    ∃ v, p v C ∧ p.Tendsto (fun k => ∑ n ∈ Finset.range k, f n) atTop v := by
  let f' : ℕ → hp.Space := fun n => ⟨f n, _, hf n⟩
  have h : ∀ n, ‖f' n‖ ≤ g n := fun n => hp.norm_le (hf n)
  have := hp.completeSpace hc
  obtain ⟨v, hv⟩ := hg.summable.of_norm_bounded h
  refine ⟨v.val, hp.mono v.ball (HasSum.norm_le_of_bounded hv hg h), ?_⟩
  have e : ∀ k, (∑ n ∈ Finset.range k, f' n).val = ∑ n ∈ Finset.range k, f n :=
    fun k => map_sum (hp.dom.subtype) (fun n => show hp.dom from f' n) _
  simpa only [e] using hp.tendsto_iff.mp hv.tendsto_sum_nat

def approx (A : Module.End ℝ E) (k : ℕ) : (ℤ → E) →ₗ[ℝ] E where
  toFun f := ∑ n ∈ Finset.range k, (A ^ n) (f (-n : ℤ))
  map_add' _ _ := by simp [Finset.sum_add_distrib]
  map_smul' _ _ := by simp [Finset.smul_sum]

def graph (hp : p.Valid) (A : Module.End ℝ E) : Submodule ℝ ((ℤ → E) × E) where
  carrier := {x | p.Tendsto (fun k => approx A k x.1) atTop x.2}
  zero_mem' := by simp only [Set.mem_ofPred_eq, Prod.fst_zero, map_zero]; exact gconst hp 0
  add_mem' hx hy := by
    simp only [Set.mem_ofPred_eq, Prod.fst_add, map_add]
    exact gadd hp hx hy
  smul_mem' a x hx := by
    simp only [Set.mem_ofPred_eq, Prod.smul_fst, map_smul]
    exact gsmul hp hx a

theorem causal_eq (hp : p.Valid) (sep : p.Separated) {f : ℤ → E} {v}
    (h : p.Tendsto (fun k => approx A k f) atTop v) : causal p A f = v := by
  refine factorOn_apply (graph hp A) (LinearMap.fst ..) (LinearMap.snd ..)
    ?_ (show (f, v) ∈ graph hp A from h)
  rintro ⟨x, y⟩ h (hx : x = 0)
  subst x
  change p.Tendsto (fun k => approx A k 0) atTop y at h
  simp only [map_zero] at h
  exact sub_eq_zero.mp (sep (hp.tendsto_unique h (gconst hp 0)))

theorem more (A : Module.End ℝ E) (k) (f : ℤ → E) :
    approx A (k + 1) (advance 1 f) = f 1 + A (approx A k f) := by
  simp [approx, Finset.sum_range_succ', pow_succ', add_comm]

theorem telescopic (A : Module.End ℝ E) (x : ℤ → E) (k : ℕ) :
    approx A k (defect A x) = x 0 - (A ^ k) (x (-k)) := by
  induction k with
  | zero => simp [approx]
  | succ k ih =>
    rw [show approx A (k + 1) (defect A x) = approx A k (defect A x) +
      (A ^ k) (defect A x (-k)) by exact Finset.sum_range_succ _ _, ih]
    rw [defect_apply, map_sub, sub_add_sub_cancel, pow_succ]
    simp [sub_eq_add_neg, add_comm]

variable {M : ℝ}

theorem geometric (hrs : r < s) (M C : ℝ) :
    HasSum (fun n : ℕ => (M * weight r n) * (C * weight s (-n))) (bill r s M * C) := by
  have hs := hasSum_geometric_of_lt_one (Real.exp_pos _).le
    (Real.exp_lt_one_iff.mpr (sub_neg.mpr hrs))
  have e (n : ℕ) : (M * weight r n) * (C * weight s (-n)) = M * exp (r - s) ^ n * C := by
    rw [← zpow_natCast, ← w_pow]
    simp only [weight, mul_add, mul_neg, Int.cast_neg, neg_mul, sub_eq_add_neg, Real.exp_add]
    ring
  simp only [e, bill, div_eq_mul_inv]
  exact (hs.mul_left M).mul_right C

section

variable (h : Decay q p A r M) (hp : Banach p) (hrs : r < s)
include h hp hrs

theorem converge {f} (hf : past q s f C) :
    p.Tendsto (fun k => approx A k f) atTop (causal p A f) ∧
      p (causal p A f) (bill r s M * C) := by
  obtain ⟨v, hv, hv'⟩ := gseries hp.valid hp.complete
    (f := fun n => (A ^ n) (f (-n)))
    (fun n => (h n).2 (hf.2 _ (show -(n : ℤ) ≤ 0 by omega)))
    (geometric hrs M C)
  rw [causal_eq hp.valid hp.sep (A := A) (f := f) hv']
  exact ⟨hv', hv⟩

theorem down {l : Gauge E} (vl : l.Valid) (sl : l.Separated)
    (hb : (p.op l).mem id) {f} (hf : (past q s).mem f) :
    causal l A f = causal p A f :=
  let ⟨_, hf⟩ := hf
  causal_eq vl sl (gmap (A := LinearMap.id) vl hb (converge h hp hrs hf).1)

theorem left {x} (hx : (past q s).mem x) :
    causal p A (defect A x) = x 0 := by
  obtain ⟨C, hx⟩ := hx
  refine causal_eq hp.valid hp.sep (fun ε hε => ?_)
  filter_upwards [(geometric hrs M C).summable.tendsto_atTop_zero.eventually
    (gt_mem_nhds hε)] with n hn
  rw [telescopic, sub_sub_cancel_left]
  exact hp.valid.neg (hp.valid.mono ((h n).2 (hx.2 _ (show -(n : ℤ) ≤ 0 by omega))) hn.le)

theorem right (hb : (p.op p).mem A) {f} (hf : (past q s).mem f) :
    causal p A (advance 1 f) - A (causal p A f) = f 1 := by
  obtain ⟨_, hf⟩ := hf
  have ht := gadd hp.valid (gconst hp.valid (f 1)) (gmap hp.valid hb (converge h hp hrs hf).1)
  refine sub_eq_iff_eq_add.mpr (causal_eq hp.valid hp.sep (fun ε hε => ?_))
  rw [← map_add_atTop_eq_nat 1, eventually_map]
  simp only [more]
  exact ht ε hε

end

/-- Twisted source sequence, evaluated at a complex probe. -/
def twisted (z : ℂ) (u : Cx E) (w : ℂ) (n : ℤ) :=
  u (w * z ^ (n - 1))

theorem twisted_bound (hq : q.Valid) (hz : exp s ≤ ‖z‖) {u} (hu : q.cx u C) (w : ℂ) :
    past q s (twisted z u w) (C * ‖w‖ * exp (-s)) := by
  rw [show exp (-s) = weight s (-1) by simp [weight]]
  exact window_advance (twist_past hq hu hz w) (-1) past_step

theorem twisted_rec (hz : z ≠ 0) (u : Cx E) (w : ℂ) (n : ℤ) :
    twisted z u (w * z) n = twisted z u w (n + 1) := by
  rw [twisted, twisted, mul_right_comm, mul_assoc, ← zpow_add_one₀ hz]
  simp

theorem twisted_one (z : ℂ) (u : Cx E) (w : ℂ) :
    twisted z u w 1 = u w := by simp [twisted]

theorem resolvent_eval (z : ℂ) (u : Cx E) (w : ℂ) :
    resolvent p A z u w = causal p A (twisted z u w) := rfl

theorem fast (h : Decay q p A r M) (hp : Banach p) (hq : q.Valid) (hrs : r < s) :
    FastFacts q p A r M s := by
  have nn : 0 ≤ bill r s M := div_nonneg h.nonneg
    (sub_nonneg.mpr (Real.exp_lt_one_iff.mpr (sub_neg.mpr hrs)).le)
  exact {
    causal_bound := ⟨nn, fun _ _ hf => (converge h hp hrs hf).2⟩
    causal_left := left h hp hrs
    causal_down := down h hp hrs
    solve hb f C hf := by
      have bound n := window_advance (I := Set.Iic 0) hf n (fun _ _ => trivial)
      refine ⟨fun n => causal p A (advance n f), ?_, mul_nonneg nn hf.1, fun n _ => ?_⟩
      · funext n
        have he := right h hp hrs hb ⟨_, bound (n - 1)⟩
        rw [show advance 1 (advance (n - 1) f) = advance n f by
          funext; simp [add_assoc], advance_apply, add_sub_cancel] at he
        exact he
      · rw [mul_assoc]; exact (converge h hp hrs (bound n)).2
    resolvent_bound hz := ⟨mul_nonneg (Real.exp_pos _).le nn, fun u C hu => by
      apply hp.valid.cx_unit_iff.mpr
      intro w hw
      have b := (converge h hp hrs (twisted_bound hq hz hu w)).2
      refine hp.valid.mono b ?_
      have := hu.1
      calc
        _ = exp (-s) * bill r s M * C * ‖w‖ := by ring
        _ ≤ _ := mul_le_of_le_one_right (by positivity) hw⟩
    resolvent_left hz x hx := by
      obtain ⟨_, hx⟩ := hx
      ext w
      simpa only [twist_defect (z_ne hz), zpow_zero, mul_one] using!
        left h hp hrs ⟨_, twist_past hq hx hz w⟩
    resolvent_down vl sl he z hz x hx :=
      let ⟨_, hx⟩ := hx
      Cx.ext fun w => down h hp hrs vl sl he ⟨_, twisted_bound hq hz hx w⟩
    resolvent_right hb z hz x hx := by
      obtain ⟨_, hx⟩ := hx
      ext w
      rw [Cx.sub_apply, Cx.smul_apply, resolvent_eval,
        show twisted z x (w * z) = advance 1 (twisted z x w) from
          funext (twisted_rec (z_ne hz) x w)]
      exact (right h hp hrs hb ⟨_, twisted_bound hq hz hx w⟩).trans (twisted_one z x w)
  }

public theorem buildFast : Fast := ⟨fast⟩

/-! ## Compactness via smoothing

Consider step A = H + J, H fast, J smoothing. A low-level convolution
for H with RHS (J applied to previous data, plus defect) must give the actual
endpoint. By compatibility we may then use a high-level estimate for the
first summand and intermediate for the second.
-/

variable {l h t : Gauge E}

omit [AddCommGroup E] [Module ℝ E] in
theorem opChain {p q r : Gauge E} (h : (p.op q).mem id) (g : (q.op r).mem id) :
    (p.op r).mem id :=
  let ⟨_, h⟩ := h
  let ⟨_, g⟩ := g
  ⟨_, Gauge.op_comp g h⟩

theorem smooth_endpoint [Fast] (lad : Ladder l p q h t)
    {H : Module.End ℝ E} (ch : Chilled l p q h t A H r M) (hrs : r < s)
    {x ε} (hx : past p s x C) (he : past q s (defect A x) ε) :
    ∃ v, h v (bill r s M * (M * (C * weight s (-1)))) ∧ p (x 0 - v) (bill r s M * ε) := by
  let f n := (A - H) (x (n - 1))
  have ht := window_advance hx (-1) past_step
  have hf : past t s f (M * (C * weight s (-1))) :=
    ⟨mul_nonneg ch.smooth.1 ht.1, fun n hn =>
      by rw [mul_assoc]; exact ch.smooth.2 (ht.2 n hn)⟩
  have eq : defect H x = f + defect A x := by
    funext n
    rw [defect_apply, Pi.add_apply, defect_apply]
    simp [f]
  have low := ch.weak.fast lad.lower lad.base.valid hrs
  have mid := ch.mid.fast lad.base lad.input hrs
  have high := ch.strong.fast lad.higher lad.top hrs
  refine ⟨_, high.causal_bound.2 hf, ?_⟩
  have hl := opChain lad.high (opChain lad.down lad.low)
  rw [← low.causal_left ⟨_, hx⟩, eq, map_add,
    high.causal_down lad.lower.valid lad.lower.sep hl ⟨_, hf⟩,
    mid.causal_down lad.lower.valid lad.lower.sep lad.low ⟨_, he⟩,
    add_sub_cancel_left]
  exact mid.causal_bound.2 he

theorem chilled [Fast] {A H : Hy (Module.End ℝ E)} {M : Hy ℝ}
    (lad : Ladder l p q h t) (hrs : r < s) (ch : Ev (Chilled l p q h t A H r M))
    (hm : M ≲ 1) :
    CompactPast p q A s := by
  rintro x ⟨C, hx, hC⟩ ⟨ε, he, hε⟩
  obtain ⟨y, hy⟩ := ev_exists.mp
    (filter_all _i => smooth_endpoint lad ¡ch hrs ¡hx ¡he)
  have m := Budget.bound_base.mpr hm
  have b : bill r s M ≲[.base] 1 := by
    simp only [bill, div_eq_mul_inv]
    simpa only [one_mul] using m.mul (Budget.bound_base.mpr (.const _))
  have high : y ≲g[h] 1 := by
    refine ⟨_, hy.mono fun h => h.1, ?_⟩
    simpa only [one_mul] using b.mul (m.mul (hC.mul (Budget.bound_base.mpr (.const _))))
  have diff : x 0 - y ≺₀g[p] 1 :=
    ⟨_, hy.mono fun h => h.2, by simpa only [one_mul] using GRel.mul_right b hε⟩
  obtain ⟨D, _, hd⟩ := lad.higher.valid.evValid.bound_one.mp high
  obtain ⟨v, hv, ht⟩ := (lad.compact D).lim hd
  have near := lad.base.valid.tendsto_uf_iff.mp ht
  obtain ⟨_, high⟩ := lad.high
  exact ⟨v, ⟨_, high.2 hv⟩, by simpa using lad.base.valid.evValid.add diff near⟩

public theorem buildCold [Fast] : Cold := ⟨chilled⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Green.buildFast SmoothBranching.Green.buildCold

/-! # The splitting at a gap -/

section

open Real (exp)
open Ultra
open Filter
open scoped Topology

variable {E : Type} [AddCommGroup E] [Module ℝ E]
variable {p q : Gauge E} {A : Module.End ℝ E} {A' : Hy (Module.End ℝ E)}
variable {r s : ℝ} {s' : Hy ℝ} {C D : ℝ}

omit [AddCommGroup E] [Module ℝ E] in
theorem sends {f : E → E} (h : (p.op q).mem f) {v} (hv : p.mem v) : q.mem (f v) :=
  let ⟨_, h⟩ := h; let ⟨_, hv⟩ := hv; ⟨_, h.2 hv⟩

abbrev lim (p : Gauge E) (x : Hy E) (a : E) := p.Tendsto @x uf a

section

variable {a : E} {x y : Hy E}

theorem lim_map {F : Type} [AddCommGroup F] [Module ℝ F] {q : Gauge F}
    (hp : p.Valid) (hq : q.Valid) (L : E →ₗ[ℝ] F)
    (h : (p.op q).mem L) (hx : lim p x a) :
    lim q (L x) (L a) := by
  apply hq.tendsto_uf_iff.mpr
  simpa only [map_sub, one_mul] using
    ((hp.op hq).bound_const h).apply_right (hp.tendsto_uf_iff.mp hx)

theorem lim_A (hc : CleanLimit p q A r A') (ha : q.mem a) (hx : lim p x a) :
    lim p (A' x) (A a) := by
  have hp := hc.clean.vp
  have h : A' x - A' a ≺₀g[p] 1 := by
    simpa only [map_sub, one_mul] using hc.bound.apply_right (hp.tendsto_uf_iff.mp hx)
  apply hp.tendsto_uf_iff.mpr
  simpa using hp.evValid.add h (hc.near ha)

theorem lim_ball (hp : p.Valid) {c : Hy ℝ} {r}
    (hc : Near (𝓝 r) c) (hx : lim p x a) (hb : Ev (p x c)) : p a r :=
  hp.closed fun _ ht => hp.ball_of_tendsto hx
    ((hb.and (hc.tendsto.eventually_lt_const ht)).mono fun h => hp.mono h.1 h.2.le)

end

theorem lim_w (hs' : Near (𝓝 s) s') (n : ℤ) :
    Near (𝓝 (weight s n)) (weight s' n) :=
  (hs'.tendsto.const_mul (n : ℝ)).rexp

/-! ## Compactness for trajectories with small residual

If the defects tend to zero at every standard time, regularly bounded at the
gap rate in the past, then they are small at the weaker clean rate. Past control
on the trajectories thus gives a homogeneous limit, including forward by propagation.
-/

theorem tail {d : Hy (ℤ → E)} (hq : q.Valid) (hrs : r < s)
    (hd : Ev (past q s d D)) (hz : ∀ n, lim q (d n) 0) :
    d ≺₀g[past q r] 1 := by
  have hint : Tendsto (fun n : ℤ => (n : ℝ)) atBot atBot :=
    tendsto_atBot.mpr fun t => (eventually_le_atBot ⌊t⌋).mono fun _ h => Int.le_floor.mp h
  have ht : Tendsto (fun n => D * weight (s - r) n) atBot (𝓝 0) := by
    simpa only [weight, Function.comp_apply, mul_zero] using
      (Real.tendsto_exp_atBot.comp (hint.atBot_mul_const (sub_pos.mpr hrs))).const_mul D
  apply (past_valid hq r).evValid.little_one.mpr
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atBot.1 (ht.eventually_lt_const hε)
  have hi : Ev (∀ n ∈ Set.Icc N 0, q (d n) (ε * weight r n)) :=
    (eventually_all_finite (Set.finite_Icc ..)).mpr fun n _ => by
      simpa using hz n _ (mul_pos hε (w_pos r n))
  filter_upwards [hd, hi] with i hd hi
  refine ⟨hε.le, fun n hn => ?_⟩
  rcases le_total N n with h | h
  · exact hi _ ⟨h, hn⟩
  refine hq.mono (hd.2 n hn) ?_
  simpa [mul_assoc, w_mul] using mul_le_mul_of_nonneg_right (hN n h).le (w_nn r n)

theorem extract (hc : CleanLimit p q A r A') (hrs : r < s) (hs : Near (𝓝 s) s')
    {x : Hy (ℤ → E)} (hx : Ev (past p s' x C))
    (hd : Ev (past q s' (defect A' x) D)) (hz : ∀ n, lim q (defect A' x n) 0) :
    ∃ y, defect A y = 0 ∧ past p s y C ∧ ∀ n, lim p (x n) (y n) := by
  have hp := hc.clean.vp
  have hq := hc.clean.vq
  have early (n : ℤ) (hn : n ≤ 0) : ∃ v, q.mem v ∧ lim p (x n) v := by
    obtain ⟨t, hrt, hts⟩ := exists_between hrs
    have he : Ev (t ≤ s') := hs.tendsto.eventually (le_mem_nhds hts)
    have hb := (hx.and he).mono fun h =>
      window_advance (I := Set.Iic 0) (past_mono hp (hrt.le.trans h.2) h.1)
        n (fun _ hm => add_nonpos hm hn)
    have hd' : Ev (past q t (defect A' (advance n x)) (D * weight t n)) :=
      (hd.and he).mono fun h => by
        rw [defect_advance]
        exact window_advance (past_mono hq h.2 h.1) n (fun _ hm => add_nonpos hm hn)
    have little := tail hq hrt hd' (fun m => by simp only [defect_advance, advance_apply]; apply hz)
    obtain ⟨v, hv, h⟩ := hc.cp (advance n x)
      ⟨_, hb, Budget.bound_base.mpr (.const _)⟩ little
    simp only [advance_apply, zero_add] at h
    exact ⟨v, hv, hp.tendsto_uf_iff.mpr h⟩
  have step {n v} (hv : q.mem v) (h : lim p (x n) v) : lim p (x (n + 1)) (A v) := by
    have hd₀ : lim p (defect A' x (n + 1)) 0 := lim_map hq hp LinearMap.id hc.clean.down (hz _)
    simpa only [defect_succ, sub_add_cancel, zero_add] using gadd hp hd₀ (lim_A hc hv h)
  have all (n : ℤ) : ∃ v, q.mem v ∧ lim p (x n) v := by
    rcases le_total n 0 with hn | hn
    · exact early n hn
    lift n to ℕ using hn
    induction n with
    | zero => exact early 0 le_rfl
    | succ n ih =>
      obtain ⟨v, hv, h⟩ := ih
      rw [Nat.cast_succ]
      exact ⟨_, sends hc.clean.upper hv, step hv h⟩
  choose y hy hl using all
  refine ⟨y, homogeneous_iff.mpr fun n => ?_, ⟨ev_const.mp (hx.mono fun h => h.1), ?_⟩, hl⟩
  · exact sub_eq_zero.mp (hc.clean.sep (hp.tendsto_unique (hl _) (step (hy n) (hl n))))
  · exact fun n hn => lim_ball hp ((lim_w hs n).tendsto.const_mul C) (hl n)
      (hx.mono fun h => h.2 n hn)

/-! ## The finite-dimensional probe -/

abbrev Row (n : ℕ) := Fin n → ℝ

open Module (finrank)

theorem basis (U : Submodule ℝ E) [FiniteDimensional ℝ U] :
    ∃ i : Row (finrank ℝ U) →ₗ[ℝ] E, Function.Injective i ∧ i.range = U := by
  let e := (Module.finBasis ℝ U).equivFun.symm
  refine ⟨U.subtype ∘ₗ e.toLinearMap, Subtype.val_injective.comp e.injective, ?_⟩
  simp [LinearMap.range_comp]

variable {n : ℕ} {L : E →ₗ[ℝ] Row n}

theorem probe (hp : p.Valid) (sep : p.Separated)
    (U : Submodule ℝ E) [FiniteDimensional ℝ U] :
    ∃ L : E →ₗ[ℝ] Row (finrank ℝ U), (p.op .ofNorm).mem L ∧
      (∀ v ∈ U, L v = 0 → v = 0) ∧ ∀ x, ∃ v ∈ U, L v = x := by
  obtain ⟨i, hi, hr⟩ := basis U
  obtain ⟨b, hb⟩ := hp.finite_lower sep i hi
  choose f hf hf' using fun j => hp.lift_dual i (LinearMap.proj j) hb.pos.le
    (fun x _ h => le_of_abs_le ((norm_le_pi_norm x j).trans (hb.bound h)))
  let L := LinearMap.pi f
  have left (x) : L (i x) = x := funext fun j => LinearMap.congr_fun (hf j) x
  refine ⟨L, ⟨_, hb.pos.le, fun _ _ hv =>
    (pi_norm_le_iff_of_nonneg (mul_nonneg hb.pos.le (hp.nonneg hv))).mpr
      (fun j => (hf' j).2 hv)⟩, ?_, ?_⟩
  · intro v hv h
    obtain ⟨x, rfl⟩ := hr.ge hv
    rw [left] at h
    rw [h, map_zero]
  · exact fun x => ⟨_, hr.le ⟨x, rfl⟩, left x⟩

/-! ## Unified a priori estimate

On a past half-line or the whole line: growth controlled by full
residual plus probe at the terminal time (if any). At a point of
near-maximal weighted size it suffices to have a normalized test.
-/

def terminal (L : E →ₗ[ℝ] Row n) (s : ℝ) (I : Set ℤ) (x : ℤ → E) (C : ℝ) : Prop :=
  ∀ k ∈ I, k + 1 ∉ I → ‖L (x k)‖ ≤ C * weight s k

structure Estimate (p q : Gauge E) (A : Module.End ℝ E) (s : ℝ)
    (L : E →ₗ[ℝ] Row n) (M : ℝ) : Prop where
  nonneg : 0 ≤ M
  bound {I} (hi : IsLowerSet I) {x C} (hx : (window p s I).mem x)
    (hd : full q s (defect A x) C) (ht : terminal L s I x C) :
    window p s I x (M * C)

def Test (p q : Gauge E) (A : Module.End ℝ E) (s : ℝ)
    (L : E →ₗ[ℝ] Row n) (δ : ℝ) : Prop :=
  ∀ I x, Set.Iic 0 ⊆ I → window p s I x 1 →
    full q s (defect A x) δ → terminal L s I x δ →
    p (x 0) (1 / 2)

theorem improve (hp : p.Valid) (hq : q.Valid)
    {δ} (hδ : 0 < δ) (test : Test p q A s L δ) :
    Estimate p q A s L δ⁻¹ := by
  refine ⟨(inv_pos.mpr hδ).le, ?_⟩
  intro I hi x C hx hd ht
  have hw := valid hp s I
  let B := (window p s I).norm x
  refine hw.ball_iff.mpr ⟨hx, le_of_not_gt fun (bad : δ⁻¹ * C < B) => ?_⟩
  have hB := (mul_nonneg (inv_pos.mpr hδ).le hd.1).trans_lt bad
  refine (half_lt_self hB).not_ge (hw.norm_le ⟨(half_pos hB).le, fun m hm => ?_⟩)
  let d := B * weight s m
  have dpos := mul_pos hB (w_pos s m)
  have habs := abs_of_pos (inv_pos.mpr dpos)
  have le : d⁻¹ * (C * weight s m) ≤ δ := by
    rw [inv_mul_le_iff₀ dpos, mul_right_comm B, mul_comm B]
    exact mul_le_mul_of_nonneg_right ((inv_mul_lt_iff₀ hδ).mp bad).le (w_nn ..)
  let J := {k | k + m ∈ I}
  have sub : Set.Iic 0 ⊆ J := fun k hk => hi (add_le_of_nonpos_left hk) hm
  have win := (valid hp s J).smul d⁻¹ (window_advance (hw.self hx) m fun _ h => h)
  rw [habs, inv_mul_cancel₀ dpos.ne'] at win
  have defbd : full q s (defect A (d⁻¹ • advance m x)) δ := by
    rw [map_smul, defect_advance]
    exact (full_valid hq s).mono ((full_valid hq s).smul d⁻¹
      (window_advance hd m fun _ _ => trivial)) (habs.symm ▸ le)
  have term : terminal L s J (d⁻¹ • advance m x) δ := by
    intro k hk he
    rw [Pi.smul_apply, advance_apply, map_smul, norm_smul, Real.norm_eq_abs, habs]
    have e := ht (k + m) hk (by rw [add_right_comm]; exact he)
    rw [w_add, ← mul_assoc, mul_right_comm] at e
    refine (mul_le_mul_of_nonneg_left e (inv_pos.mpr dpos).le).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right le (w_nn ..)
  have h := hp.smul d (test _ _ sub win defbd term)
  rwa [Pi.smul_apply, advance_apply, zero_add, smul_inv_smul₀ dpos.ne',
    abs_of_pos dpos, mul_right_comm B, mul_one_div] at h

/-- Failure of the test with infinitesimal tolerance would extract a nonzero
homogeneous limit. At any finite forward time the trajectory could not be at a
terminal horizon since the probe would vanish there. So it is bounded even
forward at the gap rate, impossible. -/
theorem works (hc : CleanLimit p q A r A') (hrs : r < s)
    (hs : Near (𝓝 s) s') (hg : Gap p A s)
    (hl : (p.op .ofNorm).mem L) (hi : ∀ v ∈ Past p A s, L v = 0 → v = 0)
    (δ : Hy ℝ) (hδ : Near (𝓝 0) δ) : Ev (Test p q A' s' L δ) := by
  refine ev_forall.mpr fun I => ev_forall.mpr fun x => ev_imp.mpr fun hI =>
    ev_imp.mpr fun hx => ev_imp.mpr fun hd => ev_imp.mpr fun ht => ?_
  have hp := hc.clean.vp
  have hq := hc.clean.vq
  have td (m : ℤ) : Near (𝓝 0) (δ * weight s' m) := by
    simpa only [Near, zero_mul] using hδ.tendsto.mul (lim_w hs m).tendsto
  obtain ⟨y, e, b, f⟩ := extract hc hrs hs ((hx.and hI).mono fun h => restrict_window h.1 h.2)
    ((hd.and (hδ.ev (ge_mem_nhds zero_lt_one))).mono fun h =>
      restrict_window ((full_valid hq _).mono h.1 h.2) (Set.subset_univ _))
    (fun m _ h => (hd.and ((td m).ev (ge_mem_nhds h))).mono fun g => by
      rw [sub_zero]; exact hq.mono (full_at g.1 m) g.2)
  suffices h : y 0 = 0 by
    simpa only [Ev, h, sub_zero] using f 0 _ (half_pos (zero_lt_one' ℝ))
  by_contra hne
  have bij := (buildAncient hc.clean hrs).bij
  have step (k : ℕ) : y k ∈ Past p A s ∧ y k ≠ 0 ∧ Ev ((k : ℤ) ∈ I) := by
    induction k with
    | zero =>
      exact ⟨(mem_past hp).mpr ⟨_, ⟨_, b⟩, e, rfl⟩, hne, hI.mono fun h => h Set.self_mem_Iic⟩
    | succ k ih =>
      obtain ⟨h, g, w⟩ := ih
      rw [Nat.cast_succ, homogeneous_iff.mp e]
      refine ⟨bij.mapsTo h,
        fun z => g (bij.injOn h (Submodule.zero_mem _) (z.trans (map_zero _).symm)), ?_⟩
      by_contra nt
      refine g (hi _ h (norm_le_zero_iff.mp ?_))
      apply lim_ball Gauge.ofNorm_valid (td k) (lim_map hp Gauge.ofNorm_valid L hl (f k))
      exact (ht.and (w.and (ev_not.mpr nt))).mono fun v => v.1 k v.2.1 v.2.2
  refine hne (congrFun ((gap_iff hp).mp hg y ⟨_, b.1, fun m _ => ?_⟩ e) 0)
  rcases le_total m 0 with hm | hm
  · exact b.2 m hm
  lift m to ℕ using hm
  exact lim_ball hp ((lim_w hs m).tendsto.const_mul 1) (f m)
    ((hx.and (step m).2.2).mono fun g => g.1.2 _ g.2)

theorem estimate (hc : CleanLimit p q A r A') (hrs : r < s)
    (hs : Near (𝓝 s) s') (hg : Gap p A s)
    (hl : (p.op .ofNorm).mem L) (hi : ∀ v ∈ Past p A s, L v = 0 → v = 0) :
    ∃ M, Ev (Estimate p q A' s' L M) := by
  obtain ⟨S, hS, h⟩ := exists_set_of_near _ (works hc hrs hs hg hl hi)
  obtain ⟨δ, hδ, δS⟩ := ((show ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ from self_mem_nhdsWithin).and
    (mem_nhdsWithin_of_mem_nhds hS)).exists
  exact ⟨_, h.mono fun g => improve hc.clean.vp hc.clean.vq hδ (g _ δS)⟩

variable {M : ℝ}

/-! Corollaries before existence: gap, backward estimate, rank upper bound. -/

theorem terminal_end {k : ℤ} {x : ℤ → E}
    (h : ‖L (x k)‖ ≤ C * weight s k) : terminal L s (Set.Iic k) x C := by
  intro m hm h'
  rw [Set.mem_Iic] at hm h'
  rwa [show m = k by omega]

theorem Estimate.total (e : Estimate p q A s L M)
    {x} (hx : (full p s).mem x) (hd : full q s (defect A x) C) :
    full p s x (M * C) :=
  e.bound isLowerSet_univ hx hd (fun _ _ h => (h trivial).elim)

theorem Estimate.gap (e : Estimate p q A s L M) (hc : Clean p q A r) : Gap p A s := by
  refine (gap_iff hc.vp).mpr fun x hx hom => funext fun k => hc.sep ?_
  simpa only [mul_zero, zero_mul] using
    full_at (e.total (C := 0) hx (hom.symm ▸ (full_valid hc.vq s).zero)) k

theorem Estimate.back (e : Estimate p q A s L M) (hq : q.Valid)
    {x} (hx : (past p s).mem x) (hom : defect A x = 0)
    (hb : ‖L (x 0)‖ ≤ C) : past p s x (M * C) :=
  e.bound (isLowerSet_Iic _) hx
    (hom.symm ▸ (full_valid hq s).zero_of_nonneg ((norm_nonneg _).trans hb))
    (terminal_end (by simpa))

theorem Estimate.rank (e : Estimate p q A s L M) (hc : Clean p q A r) :
    finrank ℝ (Past p A s) ≤ n := by
  have hi : Function.Injective (L.domRestrict (Past p A s)) := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨v, hv⟩ (he : L v = 0)
    obtain ⟨x, hx, hom, rfl⟩ := (mem_past hc.vp).mp hv
    apply Subtype.ext
    apply hc.sep
    simpa using past_end (e.back hc.vq hx hom (norm_le_zero_iff.mpr he))
  simpa only [Row, Module.finrank_fin_fun] using LinearMap.finrank_le_finrank_of_injective hi

/-! ## Existence

Start forcing at time 1-k; correct by a homogeneous past trajectory
to zero the probe at k. Get uniform estimate through k. The trajectories
are Cauchy at each fixed time: comparing any two infinite indices,
compactness applied to the difference would give a two-sided bounded
homogeneous trajectory at a gap.
-/

abbrev through (p : Gauge E) (s : ℝ) (k : ℤ) := window p s (Set.Iic k)

theorem extend (hc : Clean p q A r) {x} (hd : full q s (defect A x) C)
    {m} (hx : (through p s m).mem x) (k : ℤ) : (through p s k).mem x := by
  induction k using Int.inductionOn' (b := m) with
  | zero => exact hx
  | pred k _ ih =>
    obtain ⟨_, h⟩ := ih
    exact ⟨_, restrict_window h (Set.Iic_subset_Iic.mpr (by omega))⟩
  | succ k _ ih =>
    obtain ⟨b, h⟩ := ih
    obtain ⟨a, h'⟩ : p.mem (x (k + 1)) := by
      rw [← sub_add_cancel (x (k + 1)) (A (x k)), ← defect_succ]
      exact hc.vp.add_mem (sends hc.down ⟨_, full_at hd _⟩)
        (sends hc.bound ⟨_, h.2 k Set.self_mem_Iic⟩)
    have lo := (valid hc.vp _ _).mono h (le_max_left b (a / weight s (k + 1)))
    refine ⟨_, lo.1, fun n hn => ?_⟩
    rcases lt_or_eq_of_le (Set.mem_Iic.mp hn) with hn | rfl
    · exact lo.2 n (show n ≤ k by omega)
    exact hc.vp.mono h' ((div_le_iff₀ (w_pos ..)).mp (le_max_right ..))

variable {f : ℤ → E}

theorem start (hc : Clean p q A r) (hf : full q s f C) (k : ℤ) :
    ∃ x, (through p s k).mem x ∧ full q s (defect A x) C ∧
      ∀ n > -k, defect A x n = f n := by
  let g : ℕ → E := Nat.rec 0 fun j v => f ((j : ℤ) + 1 - k) + A v
  let x (n : ℤ) := g (n + k).toNat
  have low {n} (hn : n ≤ -k) : x n = 0 := by
    unfold x
    rw [show (n + k).toNat = 0 by omega]; rfl
  have hi (n) (hn : n > -k) : defect A x n = f n := by
    let j := (n - 1 + k).toNat
    rw [defect_apply]
    unfold x
    rw [show (n + k).toNat = j + 1 by unfold j; omega]
    change f ((j : ℤ) + 1 - k) + A (g j) - A (g j) = f n
    rw [add_sub_cancel_right, show (j : ℤ) + 1 - k = n by unfold j; omega]
  have hd : full q s (defect A x) C := by
    refine ⟨hf.1, fun n _ => ?_⟩
    rcases le_or_gt n (-k) with hn | hn
    · rw [defect_apply, low hn, low (by omega), map_zero, sub_zero]
      exact hc.vq.zero_of_nonneg (mul_nonneg hf.1 (w_nn ..))
    · rw [hi n hn]; exact full_at hf n
  refine ⟨x, extend hc hd (m := -k) ⟨0, le_rfl, fun n hn => ?_⟩ k, hd, hi⟩
  rw [low hn, zero_mul]; exact hc.vp.zero

theorem horizon (hc : Clean p q A r) (e : Estimate p q A s L M)
    (onto : ∀ x, ∃ v ∈ Past p A s, L v = x)
    (hf : full q s f C) (k : ℤ) :
    ∃ x, through p s k x (M * C) ∧ full q s (defect A x) C ∧
      ∀ n > -k, defect A x n = f n := by
  obtain ⟨x, hx, hd, he⟩ := start hc hf k
  obtain ⟨v, hv, hl⟩ := onto (L (x k))
  obtain ⟨y, ⟨_, hy⟩, hom, rfl⟩ := (mem_past hc.vp).mp hv
  let z := x - advance (-k) y
  have hz : (through p s k).mem z :=
    (valid hc.vp s _).sub_mem hx
      ⟨_, window_advance hy _ fun n h =>
        (show n + -k ≤ 0 by rw [← sub_eq_add_neg]; exact sub_nonpos.mpr h)⟩
  have eq : defect A z = defect A x := by
    unfold z
    rw [map_sub, defect_advance, hom, map_zero, sub_zero]
  rw [← eq] at hd he
  refine ⟨z, e.bound (isLowerSet_Iic k) hz hd (terminal_end ?_), hd, he⟩
  simp only [z, Pi.sub_apply, advance_apply, add_neg_cancel, map_sub, hl, sub_self, norm_zero]
  exact mul_nonneg hf.1 (w_nn ..)

theorem cauchy (hc : Clean p q A r) (hrs : r < s) (hg : Gap p A s)
    (x : ℕ → ℤ → E) (hb : ∀ n, ∀ᶠ k in atTop, through p s n (x k) C)
    (hd : ∀ k, full q s (defect A (x k)) D)
    (he : ∀ n, ∀ᶠ k in atTop, defect A (x k) n = f n)
    (m : ℤ) (ε) (hε : 0 < ε) : ∃ N, ∀ i ≥ N, ∀ j ≥ N, p (x i m - x j m) ε := by
  suffices h : ∀ᶠ k : ℕ × ℕ in atTop, p (x k.1 m - x k.2 m) ε by
    obtain ⟨⟨a, b⟩, h⟩ := eventually_atTop.mp h
    exact ⟨max a b, fun i hi j hj =>
      h (i, j) ⟨(le_max_left ..).trans hi, (le_max_right ..).trans hj⟩⟩
  rw [← prod_atTop_atTop_eq, eventually_iff_near]
  intro k hk
  have hi : Near atTop k.1 := hk.tendsto.fst
  have hj : Near atTop k.2 := hk.tendsto.snd
  have hw (n) : Ev (through p s n (x k.1 - x k.2) (C + C)) :=
    ((hi.ev (hb n)).and (hj.ev (hb n))).mono fun h => (valid hc.vp ..).sub h.1 h.2
  have d : Ev (past q s (defect A (x k.1 - x k.2)) (D + D)) := .of_forall (by
    intro
    rw [map_sub]
    exact restrict_window ((full_valid hc.vq s).sub (hd _) (hd _)) (Set.subset_univ _))
  have z (n) : lim q (defect A (x k.1 - x k.2) n) 0 :=
    fun _ ht => ((hi.ev (he n)).and (hj.ev (he n))).mono fun h => by
      simp only [map_sub, Pi.sub_apply, h.1, h.2, sub_self]
      exact hc.vq.zero_of_nonneg ht.le
  obtain ⟨y, e, b, h⟩ := extract hc.limit hrs tendsto_const_nhds (hw 0) d z
  have h0 := (gap_iff hc.vp).mp hg y
    ⟨_, b.1, fun n _ => hc.vp.ball_of_tendsto (h n)
      ((hw n).mono fun g => g.2 n Set.self_mem_Iic)⟩ e
  simpa only [Ev, h0, Pi.zero_apply, Pi.sub_apply, sub_zero] using h m ε hε

theorem exists_solution (hc : Clean p q A r) (hrs : r < s) (hg : Gap p A s)
    (hf : (full q s).mem f) : ∃ y, (full p s).mem y ∧ defect A y = f := by
  obtain ⟨D, hf⟩ := hf
  have := (buildAncient hc hrs).fd
  obtain ⟨L, hl, hi, onto⟩ := probe hc.vp hc.sep (Past p A s)
  obtain ⟨M, h⟩ := estimate hc.limit hrs tendsto_const_nhds hg hl hi
  have e := ev_const.mp h
  choose x hx hd h' using fun k : ℕ => horizon hc e onto hf k
  have hb (n : ℤ) : ∀ᶠ k in atTop, through p s n (x k) (M * D) :=
    (eventually_ge_atTop n.toNat).mono fun k h =>
      restrict_window (hx k) (Set.Iic_subset_Iic.mpr (by omega))
  have he (n : ℤ) : ∀ᶠ k in atTop, defect A (x k) n = f n :=
    (eventually_gt_atTop (-n).toNat).mono fun k h => h' k n (by omega)
  have mem (n k) : p.mem (x k n) :=
    let ⟨_, g⟩ := extend hc (hd k) ⟨_, hx k⟩ n
    ⟨_, g.2 n Set.self_mem_Iic⟩
  choose y _ hy using fun n => hc.complete _ (mem n) (cauchy hc hrs hg x hb hd he n)
  refine ⟨y, ⟨_, mul_nonneg e.nonneg hf.1, fun n _ =>
    hc.vp.ball_of_tendsto (hy n) ((hb n).mono fun _ g => g.2 n Set.self_mem_Iic)⟩, ?_⟩
  funext n
  rw [defect_apply, sub_eq_iff_eq_add, ← sub_eq_zero]
  apply hc.sep (hc.vp.tendsto_unique (hy n) ?_)
  intro ε hε
  filter_upwards [he n, gmap hc.vp hc.bound (hy (n - 1)) ε hε] with k hk hb
  rw [defect_apply, sub_eq_iff_eq_add] at hk
  rwa [hk, add_sub_add_left_eq_sub]

/-! ## Splitting and tilt -/

theorem projects (hg : Gap p A s) : Projects p A s (proj p A s) := by
  let U := Past p A s
  let S := Stable p A s
  obtain ⟨l, h⟩ := exists_factor (S.mkQ ∘ₗ U.subtype) LinearMap.id
    (fun x hx => LinearMap.mem_ker.mpr (Subtype.ext (Submodule.disjoint_def.mp hg
      x x.property ((Submodule.Quotient.mk_eq_zero S).mp hx))))
  apply proj_of_exists
  refine ⟨U.subtype ∘ₗ l ∘ₗ S.mkQ, fun x => (l (S.mkQ x)).property,
    fun x hx => congrArg Subtype.val (h ⟨x, hx⟩), fun x hx => ?_⟩
  have e : S.mkQ x = 0 := (Submodule.Quotient.mk_eq_zero S).mpr hx
  simp only [LinearMap.comp_apply, e, map_zero]

theorem frame (hg : Gap p A s) (a : Ancient p q A s)
    (i : Row n →ₗ[ℝ] E) (hi : Function.Injective i) (hr : i.range = Past p A s) :
    ∃ f : Frame E n, Frames p A s f ∧ f.emb = i := by
  obtain ⟨l, h⟩ := exists_factor i LinearMap.id (by
    rw [LinearMap.ker_eq_bot.mpr hi]; exact bot_le)
  let g := l ∘ₗ proj p A s
  have mem (x) : i x ∈ Past p A s := hr.le ⟨_, rfl⟩
  have left (x) : g (i x) = x := by
    rw [LinearMap.comp_apply, (projects hg).fixes (mem x)]
    exact h x
  let T := g ∘ₗ A ∘ₗ i
  have action (x) : i (T x) = A (i x) := by
    obtain ⟨y, hy⟩ := hr.ge (a.bij.mapsTo (mem x))
    change i (g (A (i x))) = _
    rw [← hy, left]
  have inj : Function.Injective T := fun x y hxy =>
    hi (a.bij.injOn (mem x) (mem y) (by rw [← action, ← action, hxy]))
  let e := LinearEquiv.ofBijective T ⟨inj, LinearMap.injective_iff_surjective.mp inj⟩
  refine ⟨⟨i, g, e⟩, ⟨left, hr, action, fun x hx => ?_⟩, rfl⟩
  change g x = 0
  rw [LinearMap.comp_apply, (projects hg).kill hx, map_zero]

theorem after {x} (hend : ∀ k > 0, defect A x k = 0) (k : ℕ) :
    x k = (A ^ k) (x 0) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ, pow_succ', Module.End.mul_apply, ← ih, ← sub_eq_zero, ← defect_succ]
    exact hend _ (by omega)

variable {v : E}

theorem map_stable (hp : p.Valid) (hv : v ∈ Stable p A s) : A v ∈ Stable p A s := by
  obtain ⟨b, h⟩ := (mem_stable hp).mp hv
  refine (mem_stable hp).mpr ⟨b * weight s 1, fun k => ?_⟩
  rw [← Module.End.mul_apply, ← pow_succ, mul_right_comm, mul_assoc, ← w_add, ← Nat.cast_succ]
  exact h _

section

variable (hc : Clean p q A r) (hrs : r < s) (e : Estimate p q A s L M)
include hc hrs e

theorem response (hf : full q s f C) :
    defect A (green p A s f) = f ∧ full p s (green p A s f) (M * C) := by
  obtain ⟨y, hy, rfl⟩ := exists_solution hc hrs (e.gap hc) ⟨_, hf⟩
  rw [green_defect hc.vp (e.gap hc) hy]
  exact ⟨rfl, e.total hy hf⟩

theorem forward_estimate (hv : q v C) (k : ℕ) :
    p ((A ^ k) (v - proj p A s v)) (M * C * weight s k) := by
  obtain ⟨h, b⟩ := response hc hrs e (full_impulse hc.vq hv)
  rw [(projects (e.gap hc)).impulse_eq hc.vp ⟨_, b⟩ h (sends hc.down ⟨_, hv⟩),
    sub_sub_cancel, ← impulse_future h]
  exact full_at b k

theorem stable_diff (hv : q.mem v) : v - proj p A s v ∈ Stable p A s :=
  let ⟨_, hv⟩ := hv
  (mem_stable hc.vp).mpr ⟨_, forward_estimate hc hrs e hv⟩

theorem comm (hv : q.mem v) : proj p A s (A v) = A (proj p A s v) := by
  have h := projects (e.gap hc)
  have eq := h.kill (map_stable hc.vp (stable_diff hc hrs e hv))
  rwa [map_sub, map_sub, h.fixes ((buildAncient hc hrs).bij.mapsTo (h.mem v)),
    sub_eq_zero] at eq

/-- Cut the twisted source after zero; the full response ends (at zero)
in Stable. Twisted difference solves the impulse. -/
theorem tilt {z : ℂ} (hz : exp s ≤ ‖z‖) {u} (hu : q.cx u C) :
    ∃ v ∈ Cx.subspace (Stable p A s),
      z • v - Cx.map A v = u - Cx.map (proj p A s) u ∧
      p.cx v (M * exp (-s) * C) := by
  have ne := norm_pos_iff.mp ((Real.exp_pos s).trans_le hz)
  let f : ℂ →ₗ[ℝ] (ℤ → E) := LinearMap.pi fun k =>
    if k ≤ 0 then (z ^ (k - 1) • u).toLinear else 0
  have cut (w k) : f w k = if k ≤ 0 then twisted z u w k else 0 := by
    rw [LinearMap.pi_apply]; split <;> rfl
  have hf (w : ℂ) : full q s (f w) (C * ‖w‖ * exp (-s)) := by
    have h := twisted_bound hc.vq hz hu w
    refine ⟨h.1, fun k _ => ?_⟩
    rw [cut]; split
    · exact h.2 _ ‹_›
    · exact hc.vq.zero_of_nonneg (mul_nonneg h.1 (w_nn ..))
  let x := green p A s ∘ₗ f
  have dx (w) : defect A (x w) = f w := (response hc hrs e (hf w)).1
  have b (w) : full p s (x w) (M * (C * ‖w‖ * exp (-s))) := (response hc hrs e (hf w)).2
  have fut (w) := after (x := x w) (A := A)
    (fun k hk => by rw [dx, cut, ite_eq_right hk.not_ge])
  refine ⟨.ofLinear (LinearMap.proj 0 ∘ₗ x), fun w =>
    (mem_stable hc.vp).mpr ⟨_, fun k => (fut w k ▸ full_at (b w) k)⟩, ?_, ?_⟩
  · ext w
    change x (w * z) 0 - A (x w 0) = u w - proj p A s (u w)
    have d : defect A (x (w * z) - advance 1 (x w)) = impulse (u w) := by
      rw [map_sub, defect_advance, dx, dx]
      funext k
      rw [Pi.sub_apply, advance_apply, cut, cut, twisted_rec ne, impulse_eq]
      rcases lt_trichotomy k 0 with h | rfl | h
      · rw [ite_eq_left h.le, ite_eq_left (by omega), ite_eq_right h.ne, sub_self]
      · simp [twisted_one]
      · rw [ite_eq_right h.not_ge, ite_eq_right (by omega), ite_eq_right h.ne', sub_self]
    rw [(projects (e.gap hc)).impulse_eq hc.vp
      ⟨_, (full_valid hc.vp s).sub (b _) (window_advance (b _) _ (fun _ _ => trivial))⟩
      d (sends hc.down ⟨_, Gauge.cx_apply hu w⟩),
      sub_sub_cancel, Pi.sub_apply, advance_apply, zero_add]
    rw [show x w 1 = A (x w 0) by simpa using fut w 1]
  · rw [hc.vp.cx_unit_iff]
    intro w hw
    have le := mul_le_of_le_one_right (hc.vq.cx.nonneg hu) hw
    change p (x w 0) _
    apply hc.vp.mono (full_at (b w) 0)
    rw [w_zero, mul_one, mul_assoc M, mul_comm (exp _) C]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right le (Real.exp_pos _).le) e.nonneg

theorem finish {P K} (hd : q.op p id D) (hl : p.op .ofNorm L P)
    (h₁ : D + M ≤ K) (h₂ : M * P ≤ K) (h₃ : M * exp (-s) ≤ K) :
    Split p q A s K := by
  have le : M ≤ K := (le_add_of_nonneg_left hd.1).trans h₁
  have nn := e.nonneg.trans le
  have a := buildAncient hc hrs
  have := a.fd
  have g := e.gap hc
  exact {
    toAncient := a
    gap := g
    green_bound := ⟨nn, fun _ _ hf => (full_valid hc.vp s).mono (response hc hrs e hf).2
      (mul_le_mul_of_nonneg_right le hf.1)⟩
    green_solves := fun ⟨_, hf⟩ => (response hc hrs e hf).1
    projects := projects g
    stable := stable_diff hc hrs e
    comm := comm hc hrs e
    stable_bound := fun hv k => hc.vp.mono (forward_estimate hc hrs e hv k)
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right le (hc.vq.nonneg hv)) (w_nn ..))
    proj_bound := ⟨nn, fun v c hv => by
      have h : p (v - proj p A s v) (M * c) := by simpa using forward_estimate hc hrs e hv 0
      have h' := hc.vp.sub (hd.2 hv) h
      rw [id_eq, sub_sub_cancel, ← add_mul] at h'
      exact hc.vp.mono h' (mul_le_mul_of_nonneg_right h₁ (hc.vq.nonneg hv))⟩
    backward_bound := fun hx hom hend =>
      (past_valid hc.vp s).mono (e.back hc.vq hx hom (hl.2 hend)) (by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right h₂ (hc.vp.nonneg hend))
    tilt := fun hz _ _ hf =>
      let ⟨x, hx, d, b⟩ := tilt hc hrs e hz hf
      ⟨x, hx, d, hc.vp.cx.mono b (mul_le_mul_of_nonneg_right h₃ (hc.vq.cx.nonneg hf))⟩
    frame_of := frame g a
    frame := by
      obtain ⟨i, h, r⟩ := basis (Past p A s)
      obtain ⟨f, h, _⟩ := frame g a i h r
      exact ⟨_, f, h⟩
  }

end

/-! ## Stability

Uniform splitting and rank upper bound already follow. For projection
continuity take limits of past trajectories; the future estimate
characterizes the endpoint. Then project a basis.
-/

section

variable (hc : CleanLimit p q A r A') (hrs : r < s)
  (hs : Near (𝓝 s) s') (hg : Gap p A s)
include hc hrs hs hg

theorem uniform_split :
    ∃ M, Ev (Split p q A' s' M ∧ finrank ℝ (Past p A' s') ≤ finrank ℝ (Past p A s)) := by
  have := (buildAncient hc.clean hrs).fd
  obtain ⟨L, ⟨P, hl⟩, hi, _⟩ := probe hc.clean.vp hc.clean.sep (Past p A s)
  obtain ⟨M, e⟩ := estimate hc hrs hs hg ⟨_, hl⟩ hi
  obtain ⟨D, hd⟩ := hc.clean.down
  refine ⟨max (max (D + M) (M * P)) (M * exp (-r)), ?_⟩
  filter_upwards [hc.ev, hs.ev (lt_mem_nhds hrs), e] with i c le t
  exact ⟨finish c le t hd hl ((le_max_left ..).trans (le_max_left ..))
    ((le_max_right ..).trans (le_max_left ..))
    ((mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg le.le)) t.nonneg).trans
      (le_max_right ..)), t.rank c⟩

theorem proj_near (h : Ev (Split p q A' s' M)) (hv : q.mem v) :
    proj p A' s' v - proj p A s v ≺₀g[p] 1 := by
  have hp := hc.clean.vp
  have hq := hc.clean.vq
  obtain ⟨C, b⟩ := hv
  have ex : Ev (∃ x, defect A' x = 0 ∧ past p s' x (M * (M * C)) ∧ x 0 = proj p A' s' v) :=
    h.mono fun h => by
      obtain ⟨x, hx, e, eq⟩ := (mem_past hp).mp (h.projects.mem v)
      exact ⟨x, e, h.backward_bound hx e (eq.symm ▸ h.proj_bound.2 b), eq⟩
  obtain ⟨x, g⟩ := ev_exists.mp ex
  obtain ⟨y, e, by', f⟩ := extract hc hrs hs g.right.left
    (D := 0) (g.left.mono fun z => z.symm ▸ (past_valid hq _).zero)
    (fun k _ ht => g.left.mono fun z => by
      simp only [z, Pi.zero_apply, sub_zero]
      exact hq.zero_of_nonneg ht.le)
  have ym : y 0 ∈ Past p A s := (mem_past hp).mpr ⟨_, ⟨_, by'⟩, e, rfl⟩
  have tiny : proj p A' s' v - y 0 ≺₀g[p] 1 :=
    (hp.tendsto_uf_iff.mp (f 0)).congr (g.right.right.mono fun z => by rw [z])
  have limk (k : ℕ) : q.mem ((A ^ k) (v - y 0)) ∧
      lim p ((A' ^ k) (v - proj p A' s' v)) ((A ^ k) (v - y 0)) := by
    induction k with
    | zero =>
      simp only [pow_zero, Module.End.one_apply]
      refine ⟨hq.sub_mem ⟨_, b⟩ ((buildAncient hc.clean hrs).higher ym), hp.tendsto_uf_iff.mpr ?_⟩
      simpa using hp.evValid.neg tiny
    | succ k ih =>
      simp only [pow_succ', Module.End.mul_apply]
      exact ⟨sends hc.clean.upper ih.1, lim_A hc ih.1 ih.2⟩
  have st : v - y 0 ∈ Stable p A s := (mem_stable hp).mpr
    ⟨_, fun k => lim_ball hp ((lim_w hs k).tendsto.const_mul (M * C)) (limk k).2
      (h.mono fun h => h.stable_bound b k)⟩
  have eq := (projects hg).kill st
  rw [map_sub, (projects hg).fixes ym, sub_eq_zero] at eq
  rwa [eq]

theorem finish_limit : SplitLimit p q A s A' s' := by
  obtain ⟨M, h⟩ := uniform_split hc hrs hs hg
  refine ⟨⟨_, h.left⟩, ?_, proj_near hc hrs hs hg h.left⟩
  have a := buildAncient hc.clean hrs
  have := a.fd
  obtain ⟨i, hi, hr⟩ := basis (Past p A s)
  have tiny (x) : (proj p A' s' ∘ₗ i) x - i x ≺₀g[p] 1 := by
    have m := hr.le ⟨x, rfl⟩
    have t := proj_near hc hrs hs hg h.left (a.higher m)
    rwa [(projects hg).fixes m] at t
  obtain ⟨_, low⟩ := hc.clean.vp.finite_stability hc.clean.sep hi tiny
  filter_upwards [h, low] with j h low
  have := h.1.fd
  let L := (proj p A' s' ∘ₗ i).codRestrict _ (fun _ => h.1.projects.mem _)
  have inj : Function.Injective L :=
    fun _ _ eq => low.injective hc.clean.vp (congrArg Subtype.val eq)
  apply le_antisymm h.2
  simpa only [Row, Module.finrank_fin_fun] using LinearMap.finrank_le_finrank_of_injective inj

end

public theorem buildDichotomy : Dichotomy where
  ancient := buildAncient
  gaps := buildGaps
  split hc hrs hg :=
    let ⟨M, h⟩ := uniform_split hc.limit hrs tendsto_const_nhds hg
    ⟨M, ev_const.mp h.left⟩
  splitLimit hc hrs hg hs := by
    refine finish_limit hc hrs (Metric.tendsto_nhds.mpr fun ε he => ?_) hg
    filter_upwards [hs (half_pos he)] with i h
    simp only [abs_one, mul_one] at h
    rw [Real.dist_eq]
    exact h.trans_lt (half_lt_self he)

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Green.buildDichotomy

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Green
