module

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.DSS.Regularity
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveSpectralFixedPoint
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Gear.SolveThaw
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Mat.GeoTensorUpper
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Gear.SolveGearReg
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Solve.Pair
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.SolveAllowed
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Solve.Energy
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.FastGear

/-!
# A Galerkin zero theorem

On symmetric residuals (`Energy`), we can solve a possibly nonlinear
equation `F f = 0` by testing against `B f`. We have a one-derivative
loss: tests act on **smooth** inputs; `F` may lose a derivative.
See `galerkin`.

This is used with two simultaneous Sobolev constraints (`chest`)
for the upgrade at [V] C4; they can also be the same constraint.
For solving from coercivity, and lower a priori estimates, see
`Loud.solve`, `Loud.prior`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Solve

set_option autoImplicit false

@[expose] public section
noncomputable section

open Filter
open scoped Topology FastGear

variable {k : ℕ} {s t m C D : ℝ} {f g : Met} {B F R : Met → Met}

/-! ## Smooth tests -/

lemma has_zero : Has k s 0 := ⟨Met.Symm.zero, Gear.has_zero⟩

lemma Has.add (hf : Has k s f) (hg : Has k s g) : Has k s (f + g) :=
  ⟨hf.1.add hg.1, hf.2.add hg.2⟩

lemma Has.sub (hf : Has k s f) (hg : Has k s g) : Has k s (f - g) :=
  ⟨hf.1.sub hg.1, hf.2.sub hg.2⟩

lemma Has.smul (hf : Has k s f) (a : ℝ) : Has k s (a • f) :=
  ⟨hf.1.smul a, hf.2.smul a⟩

lemma Has.lower (hf : Has k s f) (h : t ≤ s) : Has k t f :=
  ⟨hf.1, hf.2.lower h⟩

lemma test_zero : Test k 0 := fun _ => has_zero

lemma Test.add (hf : Test k f) (hg : Test k g) : Test k (f + g) :=
  fun s => (hf s).add (hg s)

lemma Test.smul (hf : Test k f) (a : ℝ) : Test k (a • f) :=
  fun s => (hf s).smul a

/-- Approximation by smooth tests in any total norm. -/
lemma Has.approx (hf : Has k s f) {ε : ℝ} (he : 0 < ε) :
    ∃ g, Test k g ∧ Gear.Bd k s (g - f) ε := by
  -- After approximating, restore symmetry by copying from the upper triangle.
  have h : DSS.Has k s f := hf.2.2
  obtain ⟨g, hg, p, c, b⟩ := h.approx he
  have h0 : Mat.mirror (g 0) = 0 := by rw [hg, map_zero]
  refine ⟨fun x => Mat.mirror (g x),
    fun t => ⟨fun _ => Mat.mirror_symm _, h0, (DSS.has_of_smooth p c t).clm _⟩, ?_⟩
  refine Gear.field_bd.mpr ⟨by rw [Pi.sub_apply, h0, hf.2.1, sub_zero], ?_⟩
  rw [show (fun x => Mat.mirror (g x)) - f = fun x => Mat.mirror ((g - f) x) from
    funext fun x => by rw [Pi.sub_apply, Pi.sub_apply, map_sub, Mat.mirror_eq (hf.1 x)]]
  exact (b.clm Mat.mirror).mono (mul_le_of_le_one_left he.le (Mat.norm_mirror_le _))

/-! ## Galerkin theorem -/

/-- The test operator need only be linear on the smooth subspace;
output need not be symmetric. -/
structure Channel (k : ℕ) (B : Met → Met) : Prop where
  reg {f : Met} : Test k f → Gear.Has k 0 (B f)
  add {f g : Met} : Test k f → Test k g → B (f + g) = B f + B g
  smul {f : Met} : Test k f → ∀ a : ℝ, B (a • f) = a • B f

/-- Separation: these tests detect all possible outputs. -/
def Detect (k : ℕ) (m : ℝ) (B : Met → Met) : Prop :=
  ∀ w, Has k (m - 1) w → (∀ f, Test k f → pairLin k (B f) w = 0) → w = 0

/-- A ball with two simultaneous Sobolev constraints. -/
def chest (k : ℕ) (s m ρ d : ℝ) : Set Met :=
  {f | Has k m f ∧ Mn k s f ≤ ρ ∧ Mn k m f ≤ d}

variable {ρ d : ℝ}

lemma chest_compact (hk : 0 < k) (hs : 10 ≤ s) (hm : s ≤ m) :
    IsCompact (chest k s m ρ d) := by
  let ball (t r : ℝ) := {f : Met | Gear.Bd k t f r}
  have e : chest k s m ρ d =
      (ball m d ∩ ball s ρ) ∩ {f : Met | f.Symm} := by
    ext f
    exact ⟨fun ⟨h, a, b⟩ => ⟨⟨⟨h.2, b⟩, h.2.lower hm, a⟩, h.1⟩,
      fun ⟨⟨a, b⟩, h⟩ => ⟨⟨h, a.1⟩, b.2, a.2⟩⟩
  rw [e]
  have l : ((4 : ℕ) : ℝ) / 2 < s := lt_of_lt_of_le (by norm_num) hs
  exact ((Gear.isCompact_bd hk (l.trans_le hm) _).inter
    (Gear.isCompact_bd hk l _)).inter_right Met.Symm.closed

/-- Continuity condition on a high-regularity chest. -/
def WeakLip (k : ℕ) (m : ℝ) (F : Met → Met) (K : Set Met) : Prop :=
  ∃ t, t < m ∧ ∃ C : ℝ, ∀ f ∈ K, ∀ g ∈ K,
    Mn k 0 (F f - F g) ≤ C * Mn k t (f - g)

private lemma WeakLip.continuous (h : WeakLip k m F (chest k s m ρ d)) (hk : 0 < k) (hm : 10 ≤ m)
    (hF : ∀ f ∈ chest k s m ρ d, Has k (m - 1) (F f)) (z : Met) (hz : Gear.Has k 0 z) :
    ContinuousOn (fun f => pairLin k z (F f)) (chest k s m ρ d) := by
  obtain ⟨q, hq, C, hC⟩ := h
  obtain ⟨D, p, hD⟩ := pair_bound 0
  rw [neg_zero] at hD
  intro f hf
  let l := 𝓝[chest k s m ρ d] f
  have mem : ∀ᶠ g in l, g ∈ chest k s m ρ d := self_mem_nhdsWithin
  have t : Tendsto (fun g => Mn k q (g - f)) l (𝓝 0) :=
    DSS.tendsto_of_pointwise hk (lt_of_lt_of_le (by norm_num) hm) hq
      (mem.mono fun g hg => hg.1.2.2.bd.mono hg.2.2)
      (fun x _ => (continuous_apply x).continuousAt.mono_left nhdsWithin_le_nhds)
  have e := (t.const_mul C).const_mul (D * Mn k 0 z)
  rw [mul_zero, mul_zero] at e
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ e
  refine mem.mono fun g hg => ?_
  have a := ((hF _ hg).sub (hF _ hf)).2.lower (show 0 ≤ m - 1 by linarith only [hm])
  rw [← map_sub, pairLin_eq hz a, Real.norm_eq_abs]
  exact (hD hz a).trans (mul_le_mul_of_nonneg_left (hC _ hg _ hf)
    (mul_nonneg p.le (Gear.norm_nonneg ..)))

-- First the finite-dimensional heart, then a Galerkin solution
-- in any finite-dimensional space of tests.

open Metric in
/-- Finite-dimensional dual field with outward boundary sign. -/
private lemma dual_zero {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (q : E → E →ₗ[ℝ] ℝ)
    (hc : ∀ y, ContinuousOn (fun x => q x y) (closedBall 0 1))
    (ho : ∀ x, ‖x‖ = 1 → 0 ≤ q x x) :
    ∃ x ∈ closedBall 0 1, q x = 0 := by
  by_contra! h
  let b := Module.finBasis ℝ E
  let v x := ∑ i, -(q x (b i)) • b i
  have c : ContinuousOn v (closedBall 0 1) :=
    continuousOn_finsetSum _ fun i _ => (hc _).neg.smul continuousOn_const
  have neg x (hx : x ∈ closedBall 0 1) : q x (v x) < 0 := by
    obtain ⟨i, hi⟩ : ∃ i, q x (b i) ≠ 0 := by
      by_contra! hn
      exact h x hx (b.ext hn)
    simp only [v, map_sum, map_smul, smul_eq_mul, neg_mul, ← sq]
    exact Finset.sum_neg' (fun _ _ => neg_nonpos.mpr (sq_nonneg _))
      ⟨i, Finset.mem_univ _, neg_neg_of_pos (sq_pos_of_ne_zero hi)⟩
  have pos x hx : 0 < ‖v x‖ :=
    norm_pos_iff.mpr fun e => (neg x hx).ne (by rw [e, map_zero])

  -- Normalize this downhill field; its fixed point violates the sign condition.
  let r x := ‖v x‖⁻¹ • v x
  have u x (hx : x ∈ closedBall 0 1) : ‖r x‖ = 1 := by
    unfold r
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (pos x hx).ne']
  obtain ⟨x, hx, e⟩ := fixedPoint (f := r) ⟨_, mem_closedBall_self zero_le_one⟩
    (isCompact_closedBall ..) (convex_closedBall ..)
    (fun x hx => mem_closedBall_zero_iff.mpr (u x hx).le)
    ((c.norm.inv₀ (fun x hx => (pos x hx).ne')).smul c)
  have p : q x (r x) < 0 := by
    unfold r
    rw [map_smul, smul_eq_mul]
    exact mul_neg_of_pos_of_neg (inv_pos.mpr (pos x hx)) (neg x hx)
  rw [e] at p
  exact p.not_ge (ho x (by rw [← e, u x hx]))

open Metric in
/-- Finite Galerkin solution on the smooth subspace parametrized by `E`. -/
private lemma finite_galerkin
    (hk : 0 < k) (hp : 0 < ρ) (hd : 0 < d)
    (hb : Channel k B)
    (hc : ∀ a, Test k a → ContinuousOn (fun f => pairLin k (B a) (F f)) (chest k s m ρ d))
    (ho : ∀ f, Test k f → f ∈ chest k s m ρ d →
      (Mn k s f = ρ ∨ Mn k m f = d) → 0 ≤ pairLin k (B f) (F f))
    {E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (a : E →ₗ[ℝ] Met) (inj : Function.Injective a) (ta : ∀ x, Test k (a x)) :
    ∃ x, a x ∈ chest k s m ρ d ∧ ∀ y, pairLin k (B (a y)) (F (a x)) = 0 := by
  -- Put the chest norm on E.
  let semi (t r : ℝ) (hr : 0 < r) : Seminorm ℝ E := Seminorm.of (fun x => Mn k t (a x) / r)
    (fun x y => by
      rw [map_add, ← add_div]
      exact div_le_div_of_nonneg_right ((ta x t).2.norm_add (ta y t).2) hr.le)
    (fun c x => by
      unfold Mn
      rw [map_smul, (ta x t).2.norm_smul, mul_div_assoc, Real.norm_eq_abs])
  let p := semi s ρ hp ⊔ semi m d hd
  have pe x : p x = max (Mn k s (a x) / ρ) (Mn k m (a x) / d) := rfl
  have sep x (h : p x = 0) : x = 0 := by
    rw [pe] at h
    have l := (div_le_iff₀ hd).mp ((max_le_iff.mp h.le).2)
    rw [zero_mul] at l
    have e := ((ta x m).2.norm_eq_zero hk).mp (le_antisymm l (Gear.norm_nonneg ..))
    exact inj (by rw [e, map_zero])
  let : NormedAddCommGroup E :=
    AddGroupNorm.toNormedAddCommGroup ⟨p.toAddGroupSeminorm, sep⟩
  let : NormedSpace ℝ E := ⟨fun c x => (map_smul_eq_mul p c x).le⟩
  have maps (x) (h : ‖x‖ ≤ 1) : a x ∈ chest k s m ρ d := by
    obtain ⟨l, r⟩ := max_le_iff.mp ((pe x).symm.trans_le h)
    exact ⟨ta x m, (div_le_one hp).mp l, (div_le_one hd).mp r⟩

  let q (x : E) : E →ₗ[ℝ] ℝ := {
    toFun := fun y => pairLin k (B (a y)) (F (a x))
    map_add' := fun y z => by rw [map_add, hb.add (ta y) (ta z), map_add, LinearMap.add_apply]
    map_smul' := fun c y => by rw [map_smul, hb.smul (ta y), map_smul]; rfl }
  have c y : ContinuousOn (fun x => q x y) (closedBall 0 1) :=
    (hc _ (ta y)).comp a.continuous_of_finiteDimensional.continuousOn
      (fun x hx => maps x (mem_closedBall_zero_iff.mp hx))
  obtain ⟨x, hx, h⟩ := dual_zero q c (by
    intro x e
    apply ho _ (ta x) (maps x e.le)
    have z := (pe x).symm.trans e
    rcases max_choice (Mn k s (a x) / ρ) (Mn k m (a x) / d) with l | r
    · exact Or.inl ((div_eq_one_iff_eq hp.ne').mp (l.symm.trans z))
    · exact Or.inr ((div_eq_one_iff_eq hd.ne').mp (r.symm.trans z)))
  exact ⟨x, maps _ (mem_closedBall_zero_iff.mp hx), fun y => DFunLike.congr_fun h y⟩

/-- Outward sign on smooth tests at the boundary gives a zero.
We can impose any closed constraint `K` guaranteed for the finite solutions,
in particular membership in the chest. -/
theorem galerkin (hk : 0 < k) (hs : 10 ≤ s) (hm : s ≤ m) (hp : 0 < ρ) (hd : 0 < d)
    (hb : Channel k B) (hdet : Detect k m B)
    (hF : ∀ f ∈ chest k s m ρ d, Has k (m - 1) (F f))
    (hc : WeakLip k m F (chest k s m ρ d))
    (ho : ∀ f, Test k f → f ∈ chest k s m ρ d →
      (Mn k s f = ρ ∨ Mn k m f = d) → 0 ≤ pairLin k (B f) (F f))
    {K : Set Met} (hK : IsClosed K)
    (sharp : ∀ f, Test k f → f ∈ chest k s m ρ d → pairLin k (B f) (F f) = 0 → f ∈ K) :
    ∃ f ∈ K, F f = 0 := by
  -- Use compactness in pointwise topology and continuity of the readouts.
  let t (a : {x // Test k x}) :=
    chest k s m ρ d ∩ {f | pairLin k (B a.1) (F f) = 0}
  have c := chest_compact (ρ := ρ) (d := d) hk hs hm
  have ct a (ha : Test k a) := hc.continuous hk (hs.trans hm) hF _ (hb.reg ha)
  have closed a : IsClosed (t a) :=
    (ct _ a.2).preimage_isClosed_of_isClosed c.isClosed (isClosed_singleton (x := 0))
  obtain ⟨f, ⟨hf, g⟩, h⟩ := (c.inter_right hK).inter_iInter_nonempty t closed (by
    intro u
    let S := Submodule.span ℝ (Set.range fun i : u => i.1.1)
    have ta (x : S) : Test k x := by
      refine Submodule.span_induction (p := fun y _ => Test k y) ?_ test_zero
        (fun _ _ _ _ => Test.add) (fun _ _ _ h => h.smul _) x.property
      rintro _ ⟨i, rfl⟩
      exact i.1.2
    have : FiniteDimensional ℝ S := Module.Finite.span_of_finite ℝ (Set.finite_range _)
    obtain ⟨x, hx, h⟩ := finite_galerkin hk hp hd hb ct ho S.subtype S.subtype_injective ta
    exact ⟨x, ⟨hx, sharp _ (ta x) hx (h x)⟩, Set.mem_iInter₂.mpr fun a ha =>
      ⟨hx, h ⟨_, Submodule.subset_span ⟨⟨a, ha⟩, rfl⟩⟩⟩⟩)
  exact ⟨f, g, hdet _ (hF _ hf) (fun a ha => (Set.mem_iInter.mp h ⟨a, ha⟩).2)⟩

/-! ## Coercivity -/

/-- Internally use the bilinear extension of the pairing throughout.
This one predicate covers both `Strong` and `Sep`. -/
def Loud (k : ℕ) (s : ℝ) (B F : Met → Met) (c : ℝ) : Prop :=
  ∀ f, Test k f → c * Mn k s f ^ 2 ≤ pairLin k (B f) (F f)

lemma Loud.less (h : Loud k s B F C) (l : D ≤ C) : Loud k s B F D :=
  fun f t => (mul_le_mul_of_nonneg_right l (sq_nonneg _)).trans (h f t)

lemma loud_iff (hb : ∀ f, Test k f → Gear.Has k 0 (B f))
    (hf : ∀ f, Test k f → Gear.Has k t (F f)) :
    Loud k s B F C ↔ Strong k s B F C := by
  unfold Loud Strong
  refine forall_congr' fun f => forall_congr' fun h => ?_
  rw [pairLin_eq (hb f h) (hf f h)]

lemma Channel.sep_iff (hb : Channel k B) (hr : Reg k s R D) :
    Sep k s B R C ↔ Loud k (s - 1) (B ∘ R) id C :=
  (loud_iff (fun f h => hb.reg (hr f h).1) (fun _ h => (h 0).2)).symm

/-- Operator cost in the pairing. -/
structure PairBd (k : ℕ) (s t : ℝ) (B : Met → Met) (C : ℝ) : Prop where
  pos : 0 < C
  bound {f w : Met} {u : ℝ} :
    Test k f → Gear.Bd k t w u → pairLin k (B f) w ≤ C * Mn k s f * u

/-- Estimates required of our test channels of order `2m`.
We don't need to keep track of the constant for the offset estimate. -/
structure Clear (k : ℕ) (m : ℝ) (B : Met → Met) (C : ℝ) : Prop
    extends Channel k B, PairBd k m m B C where
  offset : ∃ D, PairBd k (m + 1) (m - 1) B D

lemma Clear.mono (h : Clear k m B C) (l : C ≤ D) : Clear k m B D :=
  ⟨h.toChannel, ⟨h.pos.trans_le l, fun hf hw => (h.bound hf hw).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right l (Gear.norm_nonneg ..))
      hw.nonneg)⟩, h.offset⟩

/-- A strict outward inequality when the norm beats the cost. -/
private lemma Loud.positive (h : Loud k s B F (1 / C))
    (hc : 0 < C) (b : PairBd k s s B D)
    {w : Met} {u : ℝ} (hf : Test k f) (hw : Gear.Bd k s w u) (l : C * D * u < Mn k s f) :
    0 < pairLin k (B f) (F f - w) := by
  rw [map_sub, sub_pos]
  apply (b.bound hf hw).trans_lt
  apply lt_of_lt_of_le _ (h f hf)
  rw [one_div, lt_inv_mul_iff₀ hc, sq]
  have p := (mul_nonneg (mul_pos hc b.pos).le hw.nonneg).trans_lt l
  calc
    _ = Mn k s f * (C * D * u) := by ac_rfl
    _ < _ := mul_lt_mul_of_pos_left l p

/-- The inequality persists at smooth approximations of an input
whose norm already beats the cost. -/
private lemma Loud.persistence (h : Loud k s B F (1 / C))
    (hc : 0 < C) (b : PairBd k s s B D)
    {q : ℝ → ℝ} (c : Continuous q) (l : C * D * q 0 < Mn k s f) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ g, Test k g → Gear.Bd k s (g - f) ε →
      ∀ w, Gear.Bd k s w (q ε) → 0 < pairLin k (B g) (F g - w) := by
  have ct := (c.const_mul (C * D)).add continuous_id'
  have lt : C * D * q 0 + 0 < Mn k s f := by rwa [add_zero]
  apply nhdsWithin_le_nhds
  refine (ct.continuousAt.eventually (gt_mem_nhds lt)).mono ?_
  intro ε (e : C * D * q ε + ε < _) g hg d w hw
  have a := (hg s).2.bd.sub d
  rw [sub_sub_cancel] at a
  exact h.positive hc b hg hw (lt_of_add_lt_add_right (e.trans_le a.le))

/-- A form of separation convenient to combine at different levels:
a nonzero `w` is detected with positive sign, testing with `R` applied to
any sufficiently good smooth approximation of `w`. -/
def Focus (k : ℕ) (m : ℝ) (B R : Met → Met) : Prop :=
  ∀ w, Has k (m - 1) w → w ≠ 0 →
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ g, Test k g → Gear.Bd k (m - 1) (g - w) ε →
      Test k (R g) ∧ 0 < pairLin k (B (R g)) w

lemma Focus.detect (h : Focus k m B R) : Detect k m B := by
  intro w hw h0
  by_contra ne
  obtain ⟨_, e, p⟩ := ((h w hw ne).and self_mem_nhdsWithin).exists
  obtain ⟨_, g, b⟩ := hw.approx p
  obtain ⟨t, gt⟩ := e _ g b
  exact gt.ne' (h0 _ t)

/-- From separation inequality to detection. Apply `Loud.persistence`
to this inequality: if `w` is nonzero and `g` is a good approximation to `w`,
then `B (R g)` pairs positively with small perturbations of `g`,
in particular with `g - (g - w)`. -/
lemma Clear.focus (b : Clear k m B D) (hk : 0 < k)
    (h : Loud k (m - 1) (B ∘ R) id (1 / C)) (hc : 0 < C) (r : Reg k m R C) :
    Focus k m B R := by
  obtain ⟨A, a⟩ := b.offset
  have b' : PairBd k (m - 1) (m - 1) (B ∘ R) (A * C) := by
    refine ⟨mul_pos a.pos hc, fun tg hw => (a.bound (r _ tg).1 hw).trans ?_⟩
    rw [mul_assoc A C]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (r _ tg).2 a.pos.le) hw.nonneg
  intro w hw ne
  have l : C * (A * C) * 0 < Mn k (m - 1) w := by
    rw [mul_zero]
    exact lt_of_le_of_ne (Gear.norm_nonneg ..)
      (Ne.symm (mt (hw.2.norm_eq_zero hk).mp ne))
  refine (h.persistence hc b' continuous_id' l).mono ?_
  intro ε gt g tg d
  refine ⟨(r _ tg).1, ?_⟩
  simpa only [Function.comp_apply, id_eq, sub_sub_cancel] using gt g tg d _ d

/-- Solvability with an estimate at top level. -/
theorem Loud.solve
    (h : Loud k m B F (1 / C)) (hk : 0 < k) (hm : 10 ≤ m) (hc : 0 < C)
    (hF : FLip k m F) (hb : Clear k m B D)
    (hs : Loud k (m - 1) (B ∘ R) id (1 / C)) (hr : Reg k m R C)
    {y : Met} (hy : Has k m y) :
    ∃ f, Has k m f ∧ F f = y ∧ Mn k m f ≤ C * D * Mn k m y := by
  obtain ⟨L, hL⟩ := hF.2
  have t : m - 1 < m := sub_lt_self _ one_pos
  let r := C * D * Mn k m y
  -- Testing against B forces the sharp bound r, possibly zero.
  -- For the actual Galerkin chest, use a larger radius.
  obtain ⟨ε, p, l⟩ : ∃ ε > (0 : ℝ), r < ε := by
    obtain ⟨_, h⟩ := exists_gt (max 0 r)
    exact ⟨_, max_lt_iff.mp h⟩
  have out f (tf : Test k f) (gt : r < Mn k m f) := h.positive hc hb.toPairBd tf hy.2.bd gt
  have c : IsCompact (chest k m m r r) := chest_compact hk hm le_rfl
  obtain ⟨f, hf, he⟩ := galerkin (F := fun g => F g - y) hk hm le_rfl p p hb.toChannel
    (hb.focus hk hs hc hr).detect
    (fun g hg => (hF.1 _ hg.1).sub (hy.lower t.le))
    ⟨_, t, L, fun f hf g hg => by
      rw [sub_sub_sub_cancel_right]
      exact (hL _ _ hf.1 hg.1).2⟩
    (fun f tf _ e => (out f tf (l.trans_eq (e.elim id id).symm)).le)
    c.isClosed (by
      intro f tf hf h0
      have b : Mn k m f ≤ r := le_of_not_gt fun gt => (out f tf gt).ne' h0
      exact ⟨hf.1, b, b⟩)
  exact ⟨f, hf.1, sub_eq_zero.mp he, hf.2.1⟩

/-- Lower-level a priori estimate. Approximate `f` by a smooth `g` and
apply persistence: if the estimate fails, `F g - w` pairs positively
with `B g`, even for `w = F g`. -/
theorem Loud.prior (h : Loud k s B F (1 / C)) (hs : s ≤ m - 1) (hc : 0 < C)
    (hF : FLip k m F) (hb : PairBd k s s B D) (hf : Has k m f) :
    Mn k s f ≤ C * D * Mn k s (F f) := by
  obtain ⟨L, hL⟩ := hF.2
  have t := hs.trans (sub_le_self _ zero_le_one)
  by_contra! l
  have c : Continuous fun ε => Mn k s (F f) + |L| * ε :=
    continuous_const.add (continuous_const.mul continuous_id')
  obtain ⟨ε, gt, p⟩ := ((h.persistence hc hb c (f := f) (by rwa [mul_zero, add_zero])).and
    self_mem_nhdsWithin).exists
  obtain ⟨g, tg, d⟩ := hf.approx p
  have ff := (hF.1 _ hf).2
  have b : Gear.Bd k (m - 1) (F g - F f) (|L| * ε) :=
    ⟨(hF.1 g (tg m)).2.sub ff, (hL g f (tg m) hf).1.trans
      (mul_le_mul (le_abs_self _) d.le (Gear.norm_nonneg ..) (abs_nonneg _))⟩
  have a := (ff.lower hs).bd.add (b.lower hs)
  rw [add_sub_cancel] at a
  exact (gt g tg (d.lower t) _ a).ne' (by rw [sub_self, map_zero])

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Solve
