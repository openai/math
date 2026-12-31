module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.Vertices
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.VertexAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.FreqBasic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierBox

/-!
# Vertex algebra in Rf

Algebraic part of the raw vertex estimates:

* The **split price** estimate for a cubic, given a factorization
  at the coefficient level with frequency mismatch decay. One
  subtlety here is that in the factorization the intermediate index
  can have infinite range, whereas the certificate in a split price
  consists of boxed operators. We'll reduce to a finite sum by a
  finite-dimensional cubature argument. See `CubeAt.split`.
* In `Mismatch`, the reduction to triangle interactions modulo negligible
  costs (using mismatch decay again).
* Boxes and support conditions (`BoxAt`, `CubeAt`).
* `Divides.reduce_vertex` for Rf5.3: order the scales by swapping,
  discard low output scale, and discard the case of large mismatch.
* In `Division`, transport and reassembly of a normal form.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf

set_option autoImplicit false

@[expose] public section

noncomputable section
open scoped FilterAll

section

open Micro Ultra Filter Topology
open scoped FastInstances

/-! ## Cubature for a series

For a convergent series in finitely many coordinates we can truncate
and keep the sum *exactly*, by slightly adjusting some weights.
-/

theorem finite_cubature {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] {f : ι → E} {x : E} (h : HasSum f x) :
    ∃ (s : Finset ι) (c : ι → ℂ), (∀ i, ‖c i‖ ≤ 2) ∧ ∑ i ∈ s, c i • f i = x := by
  classical
  obtain ⟨κ, a, inj, he, hl⟩ := exists_linearIndependent' ℂ f
  let S := Submodule.span ℂ (Set.range (f ∘ a))
  let b : Module.Basis κ ℂ S := .span hl
  have := hl.finite
  let := Fintype.ofFinite κ
  have hs (s) : (∑ i ∈ s, f i) ∈ S := by
    rw [show S = _ from he]
    exact Submodule.sum_mem _ (fun i _ => Submodule.subset_span ⟨i, rfl⟩)
  change Tendsto (fun s => ∑ i ∈ s, f i) atTop (𝓝 x) at h
  have hx : x ∈ S :=
    S.closed_of_finiteDimensional.mem_of_tendsto h (.of_forall hs)
  let tail (s : Finset ι) : S := ⟨_, S.sub_mem hx (hs s)⟩
  have ht : Tendsto tail atTop (𝓝 0) := tendsto_subtype_rng.mpr (by
    change Tendsto (fun s => x - ∑ i ∈ s, f i) atTop (𝓝 (0 : E))
    simpa only [sub_self] using h.const_sub x)
  have hsmall : ∀ᶠ s in atTop, ∀ k, ‖b.coord k (tail s)‖ < 1 := by
    rw [eventually_all]
    exact fun k => (((b.coord k).continuous_of_finiteDimensional.tendsto 0).comp ht).norm
      |>.eventually (gt_mem_nhds (by simp))
  obtain ⟨s, hc, hsub⟩ :=
    (hsmall.and (eventually_ge_atTop (Finset.univ.image a))).exists
  let c := Function.extend a (b.repr (tail s)) (fun _ => 0)
  refine ⟨s, fun i => c i + 1, fun i => (norm_add_le ..).trans ?_, ?_⟩
  · have hci : ‖c i‖ ≤ 1 := by
      by_cases hi : ∃ k, a k = i
      · obtain ⟨k, rfl⟩ := hi
        rw [show c (a k) = _ from inj.extend_apply ..]
        exact (hc k).le
      · rw [show c i = 0 from Function.extend_apply' _ _ _ hi, norm_zero]
        exact zero_le_one
    simpa only [norm_one, one_add_one_eq_two] using add_le_add_left hci 1
  · simp_rw [add_smul, one_smul]
    rw [Finset.sum_add_distrib, ← eq_sub_iff_add_eq,
      ← Finset.sum_subset hsub, Finset.sum_image inj.injOn]
    · have eq (k) : f (a k) = (b k : E) := (Module.Basis.coe_span_apply hl k).symm
      simp_rw [c, inj.extend_apply, eq, ← Submodule.coe_smul_of_tower]
      rw [← Submodule.coe_sum]
      exact congrArg Subtype.val (b.sum_repr (tail s))
    · intro i _ hi
      have hci : c i = 0 := Function.extend_apply' _ _ _ (by simpa using hi)
      rw [hci, zero_smul]

/-! ## Trilinear boxes -/

abbrev CubeOp (I : Type) := Arr I →ₗ[ℂ] Arr I →ₗ[ℂ] Arr I →ₗ[ℂ] Arr I

section Box

variable {I Y : Type}

structure CubeBox (A B C D : Set I) (f : CubeOp I) : Prop where
  inp (u v w) : f (projOp A u) (projOp B v) (projOp C w) = f u v w
  out (u v w) : Supported D (f u v w)

theorem mem_of_entry {A : Set I} {B : Set Y} {T : Op I Y} {i : I} {j : Y}
    (h : Box A B T) (hne : mat T j i ≠ 0) :
    i ∈ A ∧ j ∈ B :=
  ⟨not_not.mp (fun hi => hne (h.inp.mat_eq_zero _ hi)),
    not_not.mp (fun hj => hne (h.out.mat_eq_zero hj _))⟩

namespace CubeBox

variable {A B C D : Set I} {s : Finset Y} {f g : CubeOp I}

theorem sum (hf : CubeBox A B C D f) [Fintype A] [Fintype B] [Fintype C] (u v w i) :
    f u v w i = ∑ c : C, w c * ∑ b : B, v b * ∑ a : A,
      u a * f (unit a.val) (unit b.val) (unit c.val) i := by
  rw [← hf.inp, ← (supported_projOp A u).sum_unit, ← (supported_projOp B v).sum_unit,
    ← (supported_projOp C w).sum_unit]
  simp_rw [projOp_mem u (Subtype.property _), projOp_mem v (Subtype.property _),
    projOp_mem w (Subtype.property _)]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul]

theorem ext (hf : CubeBox A B C D f) (hg : CubeBox A B C D g)
    [Finite A] [Finite B] [Finite C]
    (he : ∀ a ∈ A, ∀ b ∈ B, ∀ c ∈ C, ∀ i ∈ D,
      f (unit a) (unit b) (unit c) i = g (unit a) (unit b) (unit c) i) :
    f = g := by
  let := Fintype.ofFinite A
  let := Fintype.ofFinite B
  let := Fintype.ofFinite C
  refine LinearMap.ext fun u => LinearMap.ext fun v => LinearMap.ext fun w => funext fun i => ?_
  by_cases hi : i ∈ D
  · rw [hf.sum, hg.sum]
    simp_rw [he _ (Subtype.property _) _ (Subtype.property _) _ (Subtype.property _) i hi]
  · rw [hf.out u v w i hi, hg.out u v w i hi]

private theorem fire_proj_right {e : Set Y} {β : Vertex Y I I}
    (hβ : Box (e ×ˢ C) D β) (v w) : fire β v (projOp C w) = fire β v w := by
  rw [fire_def, fire_def]
  exact hβ.inp.read fun _ hi => by rw [projOp_mem w hi.2]

private theorem factor_of_entries (hf : CubeBox A B C D f)
    [Finite A] [Finite B] [Finite C]
    {α : Vertex I I Y} {β : Vertex Y I I}
    (hα : Box (A ×ˢ B) ↑s α)
    (hβ : Box ((s : Set Y) ×ˢ C) D β)
    (he : ∀ a ∈ A, ∀ b ∈ B, ∀ c ∈ C, ∀ i ∈ D,
      ∑ y ∈ s, mat α y (a, b) * mat β i (y, c) = f (unit a) (unit b) (unit c) i) :
    ∀ u v w, fire β (fire α u v) w = f u v w := by
  let g : CubeOp I := LinearMap.compr₂ (fire α) (fire β)
  have eq (u v w) : g u v w = fire β (fire α u v) w := rfl
  have hg : CubeBox A B C D g := by
    refine ⟨fun u v w => ?_, fun u v w => ?_⟩
    · rw [eq, eq, fire_proj hα.inp, fire_proj_right hβ]
    · rw [eq, fire_def]
      exact hβ.out.write _
  suffices g = f from this ▸ fun u v w => (eq u v w).symm
  apply ext hg hf
  intro a ha b hb c hc i hi
  rw [eq, fire_unit, ← he a ha b hb c hc i hi]
  rw [← (hα.out.write (unit (a, b))).sum_unit]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, fire_unit,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact s.sum_attach (fun y => mat α y (a, b) * mat β i (y, c))

private theorem box_entries {X Z : Type} (s : Set X) (t : Set Z) (a : Z → X → ℂ) :
    ∃ T, Box s t T ∧ ∀ z ∈ t, ∀ x ∈ s, mat T z x = a z x := by
  classical
  let b z x := if z ∈ t ∧ x ∈ s then a z x else 0
  refine ⟨liftK b, ⟨inSupp_by_lift ?_, outSupp_by_lift ?_⟩, ?_⟩
  · exact fun z x hx => ite_eq_right fun h => hx h.2
  · exact fun z hz x => ite_eq_right fun h => hz h.1
  · intro z hz x hx
    rw [mat_liftK]
    exact ite_eq_left ⟨hz, hx⟩

/-- Given a coefficient-level factorization in a finite box,
there is an exact factorization using boxed vertices with dominated
coefficients, even when the original decomposition used an infinite sum. -/
theorem factor (hf : CubeBox A B C D f)
    (fA : A.Finite) (fB : B.Finite) (fC : C.Finite) (fD : D.Finite)
    (g : Y → I → I → ℂ) (k : I → Y → I → ℂ)
    (h : ∀ a ∈ A, ∀ b ∈ B, ∀ c ∈ C, ∀ i ∈ D,
      HasSum (fun y => g y a b * k i y c) (f (unit a) (unit b) (unit c) i)) :
    ∃ (s : Set Y) (α : Vertex I I Y) (β : Vertex Y I I),
      s.Finite ∧ Box (A ×ˢ B) s α ∧ Box (s ×ˢ C) D β ∧
      (∀ y ∈ s, ∀ a ∈ A, ∀ b ∈ B, ‖mat α y (a, b)‖ ≤ 2 * ‖g y a b‖) ∧
      (∀ i ∈ D, ∀ y ∈ s, ∀ c ∈ C, mat β i (y, c) = k i y c) ∧
      ∀ u v w, fire β (fire α u v) w = f u v w := by
  let := fA.fintype
  let := fB.fintype
  let := fC.fintype
  let := fD.fintype
  let G y (p : A × B × C × D) := g y p.1 p.2.1 * k p.2.2.2 y p.2.2.1
  have hsum : HasSum G (fun p =>
      f (unit p.1.val) (unit p.2.1.val) (unit p.2.2.1.val) p.2.2.2) := by
    apply tendsto_pi_nhds.mpr
    intro p
    simp only [Finset.sum_apply, G]
    exact h _ p.1.2 _ p.2.1.2 _ p.2.2.1.2 _ p.2.2.2.2
  obtain ⟨s, d, hd, eq⟩ := finite_cubature hsum
  obtain ⟨α, hα, ha⟩ := box_entries (A ×ˢ B) ↑s (fun y w => d y * g y w.1 w.2)
  obtain ⟨β, hβ, hb⟩ := box_entries ((s : Set Y) ×ˢ C) D (fun i w => k i w.1 w.2)
  refine ⟨_, α, β, s.finite_toSet, hα, hβ, ?_, ?_, hf.factor_of_entries hα hβ ?_⟩
  · intro y hy a aA b bB
    rw [ha y hy _ ⟨aA, bB⟩, norm_mul]
    exact mul_le_mul_of_nonneg_right (hd y) (norm_nonneg _)
  · exact fun i iD _ hy _ cC => hb i iD _ ⟨hy, cC⟩
  · intro a aA b bB c cC i iD
    have ee := congrFun eq (⟨a, aA⟩, ⟨b, bB⟩, ⟨c, cC⟩, ⟨i, iD⟩)
    rw [Finset.sum_apply] at ee
    refine Eq.trans (Finset.sum_congr rfl ?_) ee
    intro y hy
    rw [ha y hy _ ⟨aA, bB⟩, hb i iD _ ⟨hy, cC⟩, mul_assoc]
    rfl

end CubeBox
end Box

/-! ## Tiny mismatch

The sharp rapid mismatch bounds on entries also imply qualitative
rules for interactions between bands modulo negligible costs:
a significant output implies some significant entry, hence frequencies
with only a subpower mismatch.
-/

namespace Mismatch

open Freq (N)
variable {I J : Type} [Freq]

abbrev Significant (z : Hy ℂ) : Prop := 1 ≲[poly] ‖z‖

theorem Significant.nz {z : Hy ℂ} (h : Significant z) : Ev (z ≠ 0) :=
  (Budget.Bound.nz h (.of_forall one_ne_zero)).mono norm_ne_zero_iff.mp

omit [Freq] in
private theorem argmax {A : Op I J} {u : Arr I} {s : Set I} {j : J}
    (hs : s.Finite) (he : A (projOp s u) = A u) (hz : A u j ≠ 0) :
    ∃ i ∈ s, ‖A u j‖ ≤ s.ncard * (‖u i‖ * ‖A (unit i) j‖) := by
  let := hs.fintype
  have e : A u j = ∑ i : s, u i * A (unit i.val) j := by
    rw [← he, ← (supported_projOp s u).sum_unit]
    simp only [map_sum, map_smul, projOp_mem u (Subtype.property _),
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  cases isEmpty_or_nonempty s with
  | inl h => simp [hz] at e
  | inr h =>
    obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ
      (fun i : s => ‖u i * A (unit i.val) j‖) Finset.univ_nonempty
    refine ⟨i.val, i.property, ?_⟩
    rw [e]
    refine (norm_sum_le_of_le _ hi).trans ?_
    simp

private theorem hit {s : Hy (Set I)} (hs : Ev s.Finite)
    (hc : ↑s.ncard ≲[poly] 1)
    (A : Hy (Op I J)) {u : Hy (Arr I)} (hu : ModArr u)
    {j : Hy J} (he : Ev (A (projOp s u) = A u)) (hz : Significant (A u j)) :
    ∃ i : Hy I, Ev (i ∈ s) ∧ Ev (u i ≠ 0) ∧ Significant (A (unit i) j) := by
  have hz0 := hz.nz
  obtain ⟨i, hi⟩ := ev_exists.mp (filter_all k => argmax ¡hs ¡he ¡hz0)
  obtain ⟨hi, him⟩ := ev_and.mp hi
  refine ⟨@i, hi, ?_, ?_⟩
  · filter_upwards [hz0, him] with _ hz' hle
    intro e
    simp [e, hz'] at hle
  · unfold Significant at *
    fgrow [hz, him, hc, hu i]

variable [Fintype I]

private theorem small : ↑(cap (I := I) N).ncard ≲[poly] 1 := by
  have h : Ev (1 ≤ 3 * N^2) := by
    filter_upwards [Freq.huge.one_lt] with _ h
    exact one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ h.le)
  refine (Budget.Bound.of_le (.of_forall (Nat.cast_nonneg _))
    (filter_all _ => card_fball_le ¡h)).trans ?_
  fgrow [Freq.tame]

section Triangle

variable {x y z w d : Hy (V 3)} {p q r o : Hy ℝ}

/-- A positive scale with a sharp upper frequency bound. -/
structure Below (p : Hy ℝ) (x : Hy (V 3)) : Prop where
  pos : Ev (0 < p)
  bound : brk x ≲[sharp] p

structure Near (p : Hy ℝ) (x : Hy (V 3)) : Prop extends Below p x where
  lower : p ≲[sharp] brk x

omit [Freq] in
theorem Below.neg (h : Below p x) : Below p (-x) :=
  ⟨h.pos, by simp only [brk_neg]; exact h.bound⟩

omit [Freq] in
theorem Below.add (h : Below p x) (g : Below q y) : Below (max p q) (x + y) := by
  refine ⟨h.pos.mono fun hi => hi.trans_le (le_max_left ..), ?_⟩
  refine (Budget.Bound.of_le (.of_forall (brk_nonneg _))
    (.of_forall (brk_add_le ..))).trans ?_
  exact (h.bound.trans (.of_le (h.pos.mono le_of_lt) (.of_forall (le_max_left ..)))).add
    (g.bound.trans (.of_le (g.pos.mono le_of_lt) (.of_forall (le_max_right ..))))

variable [Later]

theorem Near.close (h : Near p x) (g : Below q y) (hd : brk d ≲ₛ 1)
    (he : Ev (x = y + d)) (hp : 1 ≺ₛ p) : p ≲[sharp] q := by
  have hl : Ev (brk x ≤ brk y + brk d) := by
    filter_upwards [he] with _ e
    rw [e]; exact brk_add_le ..
  have hh := Budget.Bound.of_le (b := sharp) (.of_forall (brk_nonneg _)) hl
  fgrow [hh, h.lower, g.bound, hp, hd, sharp_le]

theorem comparable (hx : Near p x) (hy : Near q y) (h : 1 ≺ₛ p ∨ 1 ≺ₛ q)
    (hd : brk (y - x) ≲ₛ 1) :
    p ≐[sharp] q := by
  have hd' : brk (-(y-x)) ≲ₛ 1 := by simp only [brk_neg]; exact hd
  have h1 := hx.close hy.toBelow hd' (.of_forall (by intro; abel))
  have h2 := hy.close hx.toBelow hd (.of_forall (by intro; abel))
  rcases h with h|h
  · exact ⟨h1 h, h2 (by fgrow [h1 h, h, sharp_le])⟩
  · exact ⟨h1 (by fgrow [h2 h, h, sharp_le]), h2 h⟩

theorem triangle (hx : Near p x) (hy : Near q y) (hz : Near o z)
    (hd : brk (z - x - y) ≲ₛ 1) :
    Triangle p q o := by
  have hd' : brk (-(z-x-y)) ≲ₛ 1 := by simp only [brk_neg]; exact hd
  exact {
    fst := hx.close (hy.neg.add hz.toBelow) hd' (.of_forall (by intro; abel))
    snd := hy.close (hx.neg.add hz.toBelow) hd' (.of_forall (by intro; abel))
    out := hz.close (hx.add hy.toBelow) hd (.of_forall (by intro; abel))
  }

theorem quad (hx : Near p x) (hy : Near q y) (hz : Near r z) (hw : Near o w)
    (hd : brk (w - x - y - z) ≲ₛ 1) :
    Quad p q r o := by
  have hd' : brk (-(w-x-y-z)) ≲ₛ 1 := by simp only [brk_neg]; exact hd
  exact {
    fst := hx.close ((hy.neg.add hz.neg).add hw.toBelow) hd' (.of_forall (by intro; abel))
    snd := hy.close ((hx.neg.add hz.neg).add hw.toBelow) hd' (.of_forall (by intro; abel))
    third := hz.close ((hx.neg.add hy.neg).add hw.toBelow) hd' (.of_forall (by intro; abel))
    out := hw.close ((hx.add hy.toBelow).add hz.toBelow) hd (.of_forall (by intro; abel))
  }

/-- A significant entry forces a low mismatch. -/
theorem low {C : Hy ℝ} {a : Hy ℂ} (h : Significant a) (hc : C ≲[poly] 1)
    (he : ∀ d : ℝ, ‖a‖ ≲[sharp] C / brk x ^ d) :
    brk x ≲ₛ 1 := by
  by_contra hb
  refine tiny_of_growth hb hc (fun k => ?_) h
  have hh := he k
  simp only [Real.rpow_natCast] at hh
  have hpos : Ev (0 < brk x ^ k) := .of_forall (pow_pos (brk_pos _) _)
  fgrow [hh, hpos, sharp_le]

end Triangle

variable {p q r o M M₁ M₂ M₃ M₄ : Hy ℝ}
    {A B C D : Hy (FOp 3 I I)} {u v w : Hy (FSeq 3 I)}
    {T : Hy (Arr (Port I × Port I))}

/- Membership in an annulus gives sharp comparability. -/

omit [Freq] [Fintype I] in
theorem near (ha : Band M p A) {k : Hy (Port I)} {u : Hy (FSeq 3 I)} (h : Ev (A u k ≠ 0)) :
    Near p (freq k.1) := by
  have hh : Ev (k ∈ ann M p) := by
    filter_upwards [ha.box, h] with _ hb h'
    exact not_not.mp fun hn => h' (hb.out.write _ _ hn)
  have hlow : Ev (p / M ≤ brk (freq k.1)) := hh.mono fun hi => hi.1
  have hup : Ev (brk (freq k.1) ≤ M * p) := hh.mono fun hi => hi.2
  exact {
    pos := ha.pos
    bound := (.trans (.of_le (.of_forall (brk_nonneg _)) hup)
      (.mul_left ha.width (.refl _)))
    lower := by fgrow [ha.pos, ha.width, ha.one_le_width, hlow]
  }

omit [Fintype I] in
private theorem modest (ha : Band M p A) (hu : ModArr u) : ModArr (A u) :=
  fun k => (ha.pass.coord poly u k).trans (hu k)

omit [Fintype I] in
private theorem unband {k : Hy (Port I)}
    (ha : Band M p A) (h : Significant (A u k)) :
    Near p (freq k.1) ∧ Significant (u k) :=
  ⟨near ha h.nz, h.trans (ha.pass.coord poly u k)⟩

omit [Fintype I] in
private theorem modest_cross (ha : Band M₁ p A) (hb : Band M₂ q B) (ht : ModArr T) :
    ModArr (crossOp A B T) := by
  intro k
  simp only [crossOp_eq, LinearMap.comp_apply, onFst_apply, onSnd_apply]
  exact (ha.pass.coord poly _ _).trans ((hb.pass.coord poly _ _).trans (ht k))

omit [Fintype I] [Freq] in
private theorem near_cross {k : Hy (Port I × Port I)}
    (ha : Band M₁ p A) (hb : Band M₂ q B) (h : Ev (crossOp A B T k ≠ 0)) :
    Near p (freq k.1.1) ∧ Near q (freq k.2.1) := by
  simp only [crossOp_eq, LinearMap.comp_apply, onFst_apply, onSnd_apply] at h
  have e := (ha.pass.coord sharp _ _).nz (h.mono norm_ne_zero_iff.mpr)
  exact ⟨near ha h, near hb (e.mono norm_ne_zero_iff.mp)⟩

omit [Fintype I] in
private theorem tame {k : Hy (Port I)} (hk : Ev (k ∈ cap N)) :
    Tame (brk (freq k.1)) := by
  have hl : Ev (1 ≤ brk (freq k.1)) := .of_forall (one_le_brk _)
  have hu : Ev (brk (freq k.1) ≤ 3 * N^2) := hk
  fgrow [hl, hu, Freq.tame]

omit [Fintype I] in
private theorem tame_qCost {k l : Hy (Port I)} (hk : Ev (k ∈ cap N)) (hl : Ev (l ∈ cap N)) :
    qCost (brk (freq k.1)) (brk (freq l.1)) ≲[poly] 1 := by
  unfold qCost
  fgrow [tame hk, tame hl, (tame hk).1.max (tame hl).1]

omit [Fintype I] in
private theorem tame_cCost {k l n : Hy (Port I)} (hk : Ev (k ∈ cap N)) (hl : Ev (l ∈ cap N))
    (hn : Ev (n ∈ cap N)) :
    cCost (brk (freq k.1)) (brk (freq l.1)) (brk (freq n.1)) ≲[poly] 1 := by
  unfold cCost
  fgrow [tame hk, tame hl, tame hn, ((tame hk).1.max (tame hl).1).max (tame hn).1]

omit [Fintype I] in
private theorem Jproj : Ev (∀ u : FSeq 3 I, lpLow (N^2) (projOp (cap N) u) = lpLow (N^2) u) :=
  Freq.huge.one_lt.mono fun hn u => (inSupp_lpLow (one_le_pow₀ hn.le)).proj u

variable [Later] {X : Indices} {s : Hy (Sys I X)} {t : Hy ℝ}

theorem lin_tiny (he : Power.Decay sharp (s.lin N t))
    (ha : Band M₁ p A) (hb : Band M₂ q B)
    (h : 1 ≺ₛ p ∨ 1 ≺ₛ q) (hne : ¬ (p ≐[sharp] q)) (hu : ModArr u) :
    B (s.lin N t (A u)) ≋ 0 := by
  refine Fuzz.zero_iff.mpr fun k hk => ?_
  have ⟨fk, hz⟩ := unband hb hk
  obtain ⟨l, _, hla, hx⟩ :=
    hit (.of_forall (finite_cap _)) small (s.lin N t) (modest ha hu)
      (by
        filter_upwards [Jproj (I := I)] with _ e
        rw [Sys.lin_apply, Sys.lin_apply, e])
      hz
  have fl := near ha hla
  have rad : Ev (¬Power.Radial k.1 l.1) :=
    Power.far_radial (b := sharp) (k := k) (i := l) fun c =>
      hne ⟨fl.lower.trans (c.2.trans fk.bound), fk.lower.trans (c.1.trans fl.bound)⟩
  refine hne (comparable fl fk h (low hx (C := 1) .rfl (fun d => ?_)))
  have f := he k l rad d 0
  have v : (sob d (k.1 - l.1))⁻¹ ≲[sharp] (sob d (k.1 - l.1))⁻¹ := .rfl
  have r := f.mul v
  simp only [mul_assoc, mul_inv_cancel₀ ((sob d).pos _).ne', mul_one] at r
  simpa only [vsob_apply, sob_apply, Real.rpow_zero, div_eq_mul_inv, freq_sub, mat] using r

theorem vertex_tiny (he : ∀ (k l m : Hy (Port I)) (d : ℝ),
    ‖s.q N t (unit l) (unit m) k‖ ≲[sharp]
      qCost (brk (freq l.1)) (brk (freq m.1)) /
        brk (freq k.1 - freq l.1 - freq m.1) ^ d)
    (ha : Band M₁ p A) (hb : Band M₂ q B) (hc : Band M₃ o C)
    (hne : ¬ Triangle p q o) (ht : ModArr T) :
    s.vertex N t A B C T ≋ 0 := by
  simp only [Sys.vertex, LinearMap.comp_apply]
  refine Fuzz.zero_iff.mpr fun k hk => ?_
  have ⟨fk, hz⟩ := unband hc hk
  obtain ⟨w, hw, hwab, hx⟩ :=
    hit (.of_forall ((finite_cap _).prod (finite_cap _)))
      (by
        simp only [Set.ncard_prod, Nat.cast_mul]
        exact small.mul_left small)
      (joint (s.q N t)) (modest_cross ha hb ht)
      (Freq.huge.one_lt.mono fun hn => (s.box_joint_q hn.le t).inp.proj _) hz
  obtain ⟨fw₁, fw₂⟩ := near_cross ha hb hwab
  apply hne
  refine triangle fw₁ fw₂ fk (low hx
    (tame_qCost (hw.mono fun hi => hi.1) (hw.mono fun hi => hi.2)) (fun d => ?_))
  change ‖mat (joint (s.q N t)) k w‖ ≲[sharp] _
  simp only [mat_joint]
  exact he k w.1 w.2 d

theorem c_tiny (he : ∀ (k l m n : Hy (Port I)) (d : ℝ),
    ‖s.c N t (unit l) (unit m) (unit n) k‖ ≲[sharp]
      cCost (brk (freq l.1)) (brk (freq m.1)) (brk (freq n.1)) /
        brk (freq k.1 - freq l.1 - freq m.1 - freq n.1) ^ d)
    (ha : Band M₁ p A) (hb : Band M₂ q B) (hc : Band M₃ r C) (hd : Band M₄ o D)
    (hne : ¬ Quad p q r o) (hu : ModArr u) (hv : ModArr v) (hw : ModArr w) :
    D (s.c N t (A u) (B v) (C w)) ≋ 0 := by
  refine Fuzz.zero_iff.mpr fun k hk => ?_
  have ⟨fk, hz⟩ := unband hd hk
  have hfin : Ev ((cap (I := I) N).Finite) := .of_forall (finite_cap _)
  obtain ⟨n, hn, hnc, hx⟩ :=
    hit hfin small (s.c N t (A u) (B v)) (modest hc hw)
      (by
        filter_upwards [Jproj (I := I)] with _ e
        rw [Sys.c_apply, Sys.c_apply, e]) hz
  obtain ⟨m, hm, hmb, hy⟩ :=
    hit hfin small ((s.c N t (A u)).flip (unit n)) (modest hb hv)
      (by
        filter_upwards [Jproj (I := I)] with _ e
        rw [LinearMap.flip_apply, LinearMap.flip_apply, Sys.c_apply, Sys.c_apply, e]) hx
  obtain ⟨l, hl, hla, hentry⟩ :=
    hit hfin small (((s.c N t).flip (unit m)).flip (unit n)) (modest ha hu)
      (by
        filter_upwards [Jproj (I := I)] with _ e
        simp only [LinearMap.flip_apply, Sys.c_apply, e]) hy
  exact hne (quad (near ha hla) (near hb hmb) (near hc hnc) fk
    (low hentry (tame_cCost hl hm hn) (he k l m n)))

end Mismatch

/-! ## Boxes at scale

No frequency assumptions needed on the **intermediate** edge of
a split. For the four external ports we just need a finite set with
an upper bound for the frequency at the given scale.
-/

section
variable {I J K : Type}

structure RangeAt (p : Hy ℝ) (S : Hy (Set (Port I))) : Prop where
  finite : Ev (S.Finite)
  bound {k : Hy (Port I)} (hk : Ev (k ∈ S)) : brk (freq k.1) ≲[sharp] p

def BoxAt (p q o : Hy ℝ) (T : Hy (FVertex I J K)) : Prop :=
  ∃ (S₁ : Hy (Set (Port I))) (S₂ : Hy (Set (Port J))) (S₃ : Hy (Set (Port K))),
    RangeAt p S₁ ∧ RangeAt q S₂ ∧ RangeAt o S₃ ∧
    Ev (Box (S₁ ×ˢ S₂) S₃ T)

def CubeAt (p q r o : Hy ℝ) (f : Hy (CubeOp (Port I))) : Prop :=
  ∃ S₁ S₂ S₃ S₄ : Hy (Set (Port I)), RangeAt p S₁ ∧ RangeAt q S₂ ∧ RangeAt r S₃ ∧ RangeAt o S₄ ∧
    Ev (CubeBox S₁ S₂ S₃ S₄ f)

variable {p q r o M M₁ M₂ M₃ : Hy ℝ}

theorem BoxAt.boxed {T : Hy (FVertex I J K)} (h : BoxAt p q o T) : Ev (Boxed T) := by
  obtain ⟨_, _, _, h1, h2, h3, hb⟩ := h
  filter_upwards [h1.finite, h2.finite, h3.finite, hb] with _ a b c t
  exact t.boxed (a.prod b) c

section Sys
variable [Fintype I] {X : Indices}
variable {A B C D : Hy (FOp 3 I I)}

theorem RangeAt.ann (h : M ≲[sharp] 1) :
    RangeAt (I := I) p (ann M p) :=
  ⟨.of_forall (finite_ann ..), fun hk =>
    .trans (.of_le (.of_forall (brk_nonneg _)) (hk.mono fun hi => hi.2)) (h.mul_left (.refl _))⟩

theorem RangeAt.ball (h : M ≲[sharp] 1) :
    RangeAt (I := I) p (fball (M * p)) :=
  ⟨.of_forall (finite_fball _), fun hk =>
    .trans (.of_le (.of_forall (brk_nonneg _)) hk) (h.mul_left (.refl _))⟩

theorem BoxAt.of_ann {T : Hy (FVertex I I I)} (h : M ≲[sharp] 1)
    (hbox : Ev (VertexAnn M p q o T)) : BoxAt p q o T :=
  ⟨_, _, _, .ann h, .ann h, .ann h, hbox⟩

private theorem box_of_fire {X Y Z : Type} {T : Vertex X Y Z} {s : Set (X × Y)} {r : Set Z}
    (hs : s.Finite) (hi : InSupp s T) (ho : ∀ u v, Supported r (fire T u v)) :
    Box s r T := by
  let := hs.fintype
  refine ⟨hi, .of_write fun x j hj => ?_⟩
  rw [hi.apply_eq_sum]
  apply Finset.sum_eq_zero
  rintro ⟨⟨a, b⟩, _⟩ _
  have h := ho (unit a) (unit b) j hj
  rw [fire_unit] at h
  exact mul_eq_zero_of_left h _

theorem Sys.boxAt_vertex [Freq] (s : Hy (Sys I X)) (t : Hy ℝ)
    (hA : Band M₁ p A) (hB : Band M₂ q B) (hC : OutCut o C) :
    BoxAt p q o (s.vertex Freq.N t A B C) := by
  obtain ⟨M, _, h, hc⟩ := hC.supp
  refine ⟨_, _, _, .ann hA.width, .ann hB.width, .ball h, ?_⟩
  filter_upwards [hA.box, hB.box, hc, Freq.huge.one_lt] with _ a b c hn
  refine box_of_fire ((finite_ann ..).prod (finite_ann ..))
    (s.inSupp_vertex _ _ a.inp b.inp) (fun u v => ?_)
  rw [s.fire_vertex hn.le, Sys.q_apply]
  exact c.write _

/-- Cubic Galerkin term with filters. -/
def Sys.cube (s : Sys I X) (N t : ℝ) (A B C D : FOp 3 I I) : CubeOp (Port I) :=
  ports A (ports B (ports C D)) (s.c N t)

omit [Fintype I] in
theorem Sys.cube_apply (s : Sys I X) (N t : ℝ) (A B C D : FOp 3 I I) (u v w) :
    s.cube N t A B C D u v w = D (s.c N t (A u) (B v) (C w)) := by
  rw [Sys.cube, ports_apply, ports_apply, ports_apply]

attribute [irreducible] Sys.cube

theorem Sys.cubeAt_cube [Freq] (s : Hy (Sys I X)) (t : Hy ℝ)
    (hA : Band M₁ p A) (hB : Band M₂ q B) (hC : Band M₃ r C) (hD : OutCut o D) :
    CubeAt p q r o (s.cube Freq.N t A B C D) := by
  obtain ⟨M, _, h, hd⟩ := hD.supp
  refine ⟨_, _, _, _, .ann hA.width, .ann hB.width, .ann hC.width, .ball h, ?_⟩
  filter_upwards [hA.box, hB.box, hC.box, hd] with _ a b c d
  refine ⟨fun u v w => ?_, fun u v w => ?_⟩
  · rw [cube_apply, cube_apply, a.inp.proj, b.inp.proj, c.inp.proj]
  · rw [cube_apply, Sys.c_apply]
    exact d.write _

end Sys

/-- One can always choose an upper scale sufficiently large. -/
theorem RangeAt.exists_ge {s : Hy (Set (Port I))} (hs : Ev s.Finite) (p : Hy ℝ) :
    ∃ q : Hy ℝ, Ev (p ≤ q) ∧ RangeAt q s := by
  have hh : Ev (∃ q, p ≤ q ∧ ∀ i ∈ s, brk (freq i.1) ≤ q) := by
    filter_upwards [hs] with _ h
    obtain ⟨r, hr⟩ := (h.image (fun i => brk (freq i.1))).bddAbove
    exact ⟨max p r, le_max_left .., fun i hi =>
      (hr (Set.mem_image_of_mem _ hi)).trans (le_max_right ..)⟩
  obtain ⟨q, hq⟩ := ev_exists.mp hh
  refine ⟨q, hq.mono fun h => h.1, hs, fun hk => .of_le (.of_forall (brk_nonneg _)) ?_⟩
  exact filter_all _ => (¡hq).2 _ ¡hk

variable [Finite I] [Finite J] [Finite K] [VertexAPI]

/-- Mask price by entry decay in a box at these scales. -/
theorem RangeAt.mask
    (hp : Ev (0 ≤ p)) (hq : Ev (0 ≤ q)) (hr : Ev (0 ≤ r))
    {S₁ : Hy (Set (Port I))} {S₂ : Hy (Set (Port J))} {S₃ : Hy (Set (Port K))}
    {T : Hy (FVertex I J K)} {a : Hy ℝ}
    (h1 : RangeAt p S₁) (h2 : RangeAt q S₂) (h3 : RangeAt r S₃)
    (hb : Ev (Box (S₁ ×ˢ S₂) S₃ T))
    (he : ∀ (i : Hy (Port I)) (j : Hy (Port J)) (k : Hy (Port K)),
      Ev (i ∈ S₁) → Ev (j ∈ S₂) → Ev (k ∈ S₃) →
      ‖mat T k (i, j)‖ ≲[sharp] a / brk (freq k.1 - freq i.1 - freq j.1) ^ 4) :
    MaskPrice sharp p q r T a := by
  refine mask_of_mat hp hq hr
    (filter_all _ => (¡hb).boxed ((¡(h1.finite)).prod ¡(h2.finite)) ¡(h3.finite)) ?_
  intro i j k hn
  have ⟨hij, hk⟩ := ev_and.mp (filter_all _ => mem_of_entry ¡hb ¡hn)
  have ⟨hi, hj⟩ := ev_and.mp hij
  refine ⟨h1.bound hi, h2.bound hj, h3.bound hk, ?_⟩
  simp only [freq_sub]
  exact he _ _ _ hi hj hk

omit [Finite I] [Finite J] [Finite K] [VertexAPI] in
private theorem price_eq
    {T : Hy (FVertex I J K)} {p' q' r' a : Hy ℝ} (h : MaskPrice sharp p q r T a)
    (e : Ev (min p q = min p' q' ∧ min q r = min q' r' ∧ min r p = min r' p')) :
    MaskPrice sharp p' q' r' T a := by
  refine ⟨h.boxed, h.fwd.trans (.of_ev_eq ?_), h.left.trans (.of_ev_eq ?_),
    h.right.trans (.of_ev_eq ?_)⟩
  · exact e.mono fun hi => by rw [hi.1]
  · exact e.mono fun hi => by rw [hi.2.1]
  · exact e.mono fun hi => by rw [hi.2.2]

/-- **Split price by cubature**. To certify a cubic price on a frequency box,
write each entry as an infinite sum of products, with elementary fourth-power
mismatch decay on either side of the split. The intermediate frequency can be
arbitrarily large, and one may include an auxiliary finite label.

The inputs 1 and 2 are grouped on the left; the remaining input and the output
are grouped on the right.
-/
theorem CubeAt.split
    (hp : Ev (0 ≤ p)) (hq : Ev (0 ≤ q)) (hr : Ev (0 ≤ r)) (ho : Ev (0 ≤ o))
    {f : Hy (CubeOp (Port I))} (hf : CubeAt p q r o f) {cost : Hy ℝ}
    (L : Hy (Port J → Port I → Port I → ℂ))
    (R : Hy (Port I → Port J → Port I → ℂ))
    (he : Ev (∀ a b c i, HasSum (fun y => L y a b * R i y c)
      (f (unit a) (unit b) (unit c) i)))
    (hl : ∀ (a b : Hy (Port I)) (y : Hy (Port J)),
      brk (freq a.1) ≲[sharp] p → brk (freq b.1) ≲[sharp] q →
      ‖L y a b‖ ≲[sharp] 1 / brk (freq y.1 - freq a.1 - freq b.1) ^ 4)
    (hr' : ∀ (i c : Hy (Port I)) (y : Hy (Port J)),
      brk (freq c.1) ≲[sharp] r →
      ‖R i y c‖ ≲[sharp] cost / brk (freq i.1 - freq y.1 - freq c.1) ^ 4) :
    SplitPrice p q r o (fun u v w => f u v w) cost := by
  obtain ⟨A, B, C, D, hA, hB, hC, hD, hb⟩ := hf
  obtain ⟨s, hs⟩ := ev_exists.mp (filter_all _ =>
    (¡hb).factor ¡(hA.finite) ¡(hB.finite) ¡(hC.finite) ¡(hD.finite) L R
      fun a _ b _ c _ i _ => (¡he) a b c i)
  obtain ⟨α, hs⟩ := ev_exists.mp hs
  obtain ⟨β, hs⟩ := ev_exists.mp hs
  simp only [ev_and] at hs
  obtain ⟨hs, hα, hβ, hL, hR, eq⟩ := hs
  let M : Hy ℝ := max (max p q) (max r o)
  obtain ⟨n, hn, hs⟩ := RangeAt.exists_ge hs M
  have hn' : Ev (0 ≤ n) := filter_all _ =>
    (le_max_of_le_left (le_max_of_le_left ¡hp)).trans ¡hn
  have hleft : MaskPrice sharp p q n α 1 := by
    apply RangeAt.mask hp hq hn' hA hB hs hα
    intro a b y ha hb' hy
    exact .trans (.of_le (.of_forall (norm_nonneg _)) (filter_all _ => (¡hL) y ¡hy a ¡ha b ¡hb'))
      (.mul_left (.const _) (hl _ _ _ (hA.bound ha) (hB.bound hb')))
  have hright : MaskPrice sharp n r o β cost := by
    apply RangeAt.mask hn' hr ho hs hC hD hβ
    intro y c i hy hc hi
    exact .trans (.of_ev_eq (filter_all _ => congrArg _ ((¡hR) i ¡hi y ¡hy c ¡hc)))
      (hr' _ _ _ (hC.bound hc))
  refine ⟨Port J, α, β, price_eq hleft ?_, price_eq hright ?_, eq⟩
  · filter_upwards [hn] with _ hn
    have a : p ≤ M := le_max_of_le_left (le_max_left ..)
    have b : q ≤ M := le_max_of_le_left (le_max_right ..)
    exact ⟨rfl, (min_eq_left (b.trans hn)).trans (min_eq_left b).symm,
      (min_eq_right (a.trans hn)).trans (min_eq_right a).symm⟩
  · filter_upwards [hn] with _ hn
    have a : r ≤ M := le_max_of_le_right (le_max_left ..)
    have b : o ≤ M := le_max_of_le_right (le_max_right ..)
    exact ⟨(min_eq_right (a.trans hn)).trans (min_eq_right a).symm, rfl,
      (min_eq_left (b.trans hn)).trans (min_eq_left b).symm⟩

end

/-! ## Reduction to core scales in the division

To prove the division assertion of Rf5.3 we can:

* order the two inputs,
* suppose output frequency high for the sharp calculus,
* suppose it is at most the larger input frequency up to sharp constants.

Indeed if this last condition fails, the vertex is negligible by the
mismatch estimates above. This is useful when estimating the costs of
atoms of the vertex (including an order-one output slot).
-/

variable {I : Type} {X : Indices}

section Swap

private def DivisionData.swap (d : DivisionData I X) : DivisionData I X where
  n t := swapV (d.n t)
  n' t := swapV (d.n' t)
  E t := swapV (d.E t)
  B := d.B
  B' := d.B'
  R j t := swapV (d.R j t)
  brake := d.brake

variable {s : Sys I X} {N p q o : ℝ} {v : ℝ → FVertex I I I}
    {d : DivisionData I X}

private theorem cont_swap
    (h : EntryContinuousOn Set.univ v) :
    EntryContinuousOn Set.univ (fun t => swapV (v t)) := by
  intro j i
  simp only [mat_swapV]
  exact h j _

private theorem LocalIdentity.swap (h : LocalIdentity s N p q o v d) :
    LocalIdentity s N q p o (fun t => swapV (v t)) d.swap where
  eqn t := by
    dsimp only [DivisionData.swap]
    rw [h.eqn]
    simp only [LinearMap.comp_add, map_add, map_sub, map_sum,
      swapV_pre_fst, swapV_pre_snd]
    simp only [swapV_post]
    ac_rfl
  deriv_n := by
    dsimp only [DivisionData.swap]
    intro j i t ht
    simp only [mat_swapV]
    exact h.deriv_n j _ t ht
  deriv_B := h.deriv_B
  cont_n' := cont_swap h.cont_n'
  cont_B' := h.cont_B'
  cont_E := cont_swap h.cont_E
  cont_R j := cont_swap (h.cont_R j)
  box_n t := box_swapV (h.box_n t)
  box_n' t := box_swapV (h.box_n' t)
  box_E t := box_swapV (h.box_E t)
  box_R j t := box_swapV (h.box_R j t)
  box_B := h.box_B
  box_B' := h.box_B'

theorem divCost_comm (p q o : ℝ) : divCost p q o = divCost q p o := by
  rw [divCost, divCost, qCost_comm, min_comm p]

end Swap

open Freq (N)
variable [Freq] {p q o : Hy ℝ} {s : Hy (Sys I X)}
    {A B C : Hy (FOp 3 I I)}

private theorem Division.swap {d : Hy (DivisionData I X)} {v : Hy (ℝ → FVertex I I I)}
    (h : Division s p q o v d) :
    Division s q p o (fun t => swapV (v t)) d.swap where
  id := h.id.mono LocalIdentity.swap
  fee_n t := by simpa only [divCost_comm, DivisionData.swap] using (h.fee_n t).swap
  fee_E t := by simpa only [divCost_comm, DivisionData.swap] using (h.fee_E t).swap
  fee_R j t := by simpa only [qCost_comm, DivisionData.swap] using (h.fee_R j t).swap
  bd_B := h.bd_B
  bd_defect := h.bd_defect
  damping := h.damping

namespace DivRegion

variable (h : DivRegion p q o)
include h

theorem swap : DivRegion q p o :=
  ⟨h.one_le_q, h.one_le_p, h.one_le_o, h.high_q, h.high_p, h.up_q, h.up_p, h.up_o⟩

theorem left : High p :=
  ⟨h.one_le_p.mono (zero_lt_one.trans_le), h.high_p, h.up_p.trans Freq.high.upper⟩

theorem right : High q := h.swap.left

theorem out : Scale o :=
  ⟨h.one_le_o.mono (zero_lt_one.trans_le),
    .of_le (.of_forall zero_le_one) h.one_le_o, h.up_o.trans Freq.high.upper⟩

theorem base : Tame (qCost p q) := by
  unfold qCost
  refine .div (.pow ?_ _) (.mul h.left.scale.tame h.right.scale.tame)
  have hm : Ev (max p q = p ∨ max p q = q) := .of_forall (max_choice ..)
  fgrow [hm, h.left.scale.tame, h.right.scale.tame]

theorem cost : Tame (divCost p q o) := by
  refine .div h.base ?_
  fgrow [h.left.scale.tame, h.right.scale.tame, h.out.tame, min_facts p q,
    min_facts (min p q) o]

end DivRegion

/-- Reduced scale hypotheses. -/
structure DivCore (p q o : Hy ℝ) : Prop extends DivRegion p q o where
  order : Ev (q ≤ p)
  large : 1 ≺[sharp] o
  cap : o ≲[sharp] p

abbrev Divides (s : Hy (Sys I X)) (p q o : Hy ℝ) (v : Hy (ℝ → FVertex I I I)) : Prop :=
  ∃ d : Hy (DivisionData I X), Division s p q o v d

theorem Divides.swap {v : Hy (ℝ → FVertex I I I)} (h : Divides s p q o v) :
    Divides s q p o (fun t => swapV (v t)) :=
  let ⟨_, hd⟩ := h; ⟨_, hd.swap⟩

theorem Divides.congr {v v' : Hy (ℝ → FVertex I I I)} (h : Divides s p q o v)
    (e : Ev (v = v')) : Divides s p q o v' :=
  let ⟨d, hd⟩ := h
  ⟨d, { hd with
    id := by
      filter_upwards [hd.id, e] with _ h he
      rwa [← he] }⟩

theorem Divides.trivial {v : Hy (ℝ → FVertex I I I)}
    (ec : Ev (EntryContinuousOn Set.univ v))
    (hb : Ev (∀ t, VertexAnn 2048 p q o (v t)))
    (hf : ∀ t : Hy ℝ, Fee sharp p q o (v t) (divCost p q o)) :
    Divides s p q o v := by
  let d : Hy (DivisionData I X) := ⟨0, 0, v, 0, 0, 0, fun _ => ⟨fun _ => 1 * (o/256), 1⟩⟩
  refine ⟨d, ?_, fun _ => .zero, hf, fun _ _ => .zero, fun _ _ => RBd.zero, ?_, ?_⟩
  · filter_upwards [ec, hb] with _ h b
    exact {
      eqn t := by simp [d]
      deriv_n := fun _ _ _ _ => hasDerivWithinAt_const ..
      deriv_B _ := fun _ _ _ _ => hasDerivWithinAt_const ..
      cont_n' := fun _ _ => continuousOn_const
      cont_B' _ := fun _ _ => continuousOn_const
      cont_E := h
      cont_R _ := fun _ _ => continuousOn_const
      box_n _ := box_zero
      box_n' _ := box_zero
      box_E := b
      box_R _ _ := box_zero
      box_B _ _ := box_zero
      box_B' _ _ := box_zero
    }
  · intro j t
    simp only [DivisionData.defect, d, Pi.zero_apply, LinearMap.zero_comp, LinearMap.comp_zero,
      sub_zero, add_zero]
    exact RBd.zero
  · exact fun _ => ⟨⟨.of_forall zero_lt_one, ⟨.rfl, .rfl⟩⟩, .of_forall fun _ _ => le_rfl⟩

variable [Fintype I]

theorem Sys.vertex_cont (hs : Ev (GalData s)) (hc : Pass C) :
    Ev (EntryContinuousOn Set.univ (fun t => s.vertex N t A B C)) := by
  filter_upwards [hs, hc.diag, Freq.huge.one_lt] with _ h ⟨d, he⟩ hn
  intro k
  rintro ⟨i, j⟩
  have eq t : mat (s.vertex N t A B C) k (i, j) =
      d k * s.q N t (A (unit i)) (B (unit j)) k := by
    rw [mat, ← fire_unit, s.fire_vertex hn.le, he]; rfl
  simp only [eq]
  exact (continuous_const.mul ((continuous_apply k).comp
    ((h.genBase hn.le).q.comp (continuous_id.prodMk
      (continuous_const (y := (A (unit i), B (unit j)))))))).continuousOn

variable [VertexAPI] [Later]

private theorem cheap_fee {T : Hy (FVertex I I I)} (hf : BoxAt p q o T)
    (h : DivRegion p q o)
    (h0 : ∀ x : Hy (Arr (Port I × Port I)), ModArr x → T x ≋ 0) :
    Fee sharp p q o T (divCost p q o) := by
  refine fee_of_tiny h.left.scale h.right.scale h.out h.cost hf.boxed ?_ ?_
  · obtain ⟨_, _, _, a, b, c, hb⟩ := hf
    intro i j k hn
    have ⟨hij, hk⟩ := ev_and.mp (filter_all _ => mem_of_entry ¡hb ¡hn)
    have ⟨hi, hj⟩ := ev_and.mp hij
    have hs := sharp_le.trans subpow_le_poly
    exact ⟨((a.bound hi).mono hs).trans h.left.scale.tame.1,
      ((b.bound hj).mono hs).trans h.right.scale.tame.1,
      ((c.bound hk).mono hs).trans h.out.tame.1⟩
  · intro i j k
    apply (h0 (unit (i, j)) ?_).norm
    intro u
    classical
    exact .of_le (.of_forall (norm_nonneg _)) (.of_forall (by
      intro; beta_reduce; rw [unit_apply]; split <;> simp))

theorem Divides.reduce_vertex (hs : Raw s) (hg : Ev (GalData s))
    (core : ∀ (p q o : Hy ℝ) (A B C : Hy (FOp 3 I I)), DivCore p q o →
      Band 16 p A → Band 16 q B → Band 16 o C →
      Divides s p q o (fun t => s.vertex N t A B C))
    (h : DivRegion p q o) (ha : Band 16 p A) (hb : Band 16 q B) (hc : Band 16 o C) :
    Divides s p q o (fun t => s.vertex N t A B C) := by
  wlog hq : Ev (q ≤ p) generalizing p q A B
  · have h' : Ev (p ≤ q) := (ev_not.mpr hq).mono fun e => le_of_not_ge e
    refine (this h.swap hb ha h').swap.congr ?_
    filter_upwards [ha.box, hb.box, hc.box, Freq.huge.one_lt] with _ a b c hn
    funext t
    refine vertex_ext
      (boxed_swapV ((s.box_vertex _ _ b.inp a.inp c.out).boxed
        ((finite_ann ..).prod (finite_ann ..)) (finite_ann ..)))
      ((s.box_vertex _ _ a.inp b.inp c.out).boxed ((finite_ann ..).prod (finite_ann ..))
        (finite_ann ..)) (fun u v => ?_)
    rw [fire_swapV, s.fire_vertex hn.le, s.fire_vertex hn.le, s.q_comm]
  by_cases hcore : DivCore p q o
  · exact core p q o A B C hcore ha hb hc
  refine Divides.trivial (Sys.vertex_cont hg hc.pass) ?_ (fun t => ?_)
  · have widen {p : Hy ℝ} {A : Hy (FOp 3 I I)} (ha : Band 16 p A) : Band 2048 p A :=
      ha.mono (.of_forall (by norm_num)) (.const _)
    exact filter_all _ => fun _ => s.box_vertex _ _ (¡((widen ha).box)).inp
      (¡((widen hb).box)).inp (¡((widen hc).box)).out
  · by_cases hlo : o ≲[sharp] 1
    · refine (hs.fee t ha hb hc.output).trans sharp_le ?_
      unfold divCost
      fgrow [hlo, h.left.pos, h.right.pos, h.out.pos, min_facts p q,
        min_facts (min p q) o]
    have not_triangle (ht : Triangle p q o) : False := by
      refine hcore ⟨h, hq, hlo, ?_⟩
      by_cases hsmall : o ≲ₛ 1
      · fgrow [hsmall, h.high_p, sharp_le]
      exact (ht.out hsmall).trans (.of_ev_eq (hq.mono max_eq_left))
    apply cheap_fee (Sys.boxAt_vertex s t ha hb hc.output) h
    intro x
    exact hs.vertex_tiny t ha hb hc not_triangle

end

/-!
# Transporting the angular division

Algebraic part of Rf5.3. We transport a commutator decomposition for
a scalar-generator triple to a commutator decomposition using the
system generators, via approximate intertwiners at the three ports.
This applies to terms with a wave as output; the resulting commutators
can be summed.

* `Division.WavePiece`: a vertex that is a commutator plus error,
  with both potential and error achieving the desired gain.
* `Division.WavePiece.transfer`: transport a commutator decomposition.
* `Division.reassemble`: split each port by the clusters. Use the
  transported division for the terms with wave output, and for the
  damped outputs use a route through a diagonal damping channel.
-/

open Micro Ultra Filter Topology
open scoped FastInstances

namespace Division

/-! ## Differentiation with finite intermediate supports -/

section Calculus

variable {I J K : Type} {n : WithTop ℕ∞} {T S : ℝ → Op I J}
    {U : ℝ → Op J K} {a : Set I} {b : Set J}

def Ck (n : WithTop ℕ∞) (T : ℝ → Op I J) : Prop :=
  ∀ j i, ContDiff ℝ n (fun t => mat (T t) j i)

namespace Ck

theorem zero : Ck n (0 : ℝ → Op I J) := fun _ _ => contDiff_const

theorem add (h : Ck n T) (g : Ck n S) : Ck n (T + S) :=
  fun _ _ => (h ..).add (g ..)

theorem sub (h : Ck n T) (g : Ck n S) : Ck n (T - S) :=
  fun _ _ => (h ..).sub (g ..)

theorem sum [Fintype K] {u : K → ℝ → Op I J} (h : ∀ k, Ck n (u k)) :
    Ck n (fun t => ∑ k, u k t) := by
  intro j i
  simp only [mat_sum]
  exact .sum fun _ _ => h ..

theorem comp (h : Ck n U) (g : Ck n T) (hb : b.Finite)
    (m : (∀ t, InSupp b (U t)) ∨ ∀ t, OutSupp b (T t)) :
    Ck n (fun t => U t ∘ₗ T t) := by
  let := hb.fintype
  intro k i
  simp only [fun t => mat_comp_sum (m.imp (· t) (· t)) k i]
  exact .sum fun _ _ => (h ..).mul (g ..)

theorem cont (h : Ck n T) : Ck 0 T :=
  fun _ _ => contDiff_zero.mpr (h ..).continuous

theorem of_entry (h : EntryContinuousOn Set.univ T) : Ck 0 T :=
  fun _ _ => contDiff_zero.mpr (continuousOn_univ.mp (h _ _))

theorem entry (h : Ck n T) : EntryContinuousOn Set.univ T :=
  fun _ _ => (h ..).continuous.continuousOn

theorem deriv (h : Ck 1 T) (t j i) :
    HasDerivAt (fun x => mat (T x) j i) (mat (dop T t) j i) t :=
  hasDerivAt_tdiff ((contDiff_one_iff_deriv.mp (h ..)).1 _)

theorem entry_dop (h : Ck 1 T) : EntryDerivOn Set.univ T (dop T) :=
  fun _ _ _ _ => (h.deriv ..).hasDerivWithinAt

theorem cont_dop (h : Ck 1 T) : Ck 0 (dop T) := by
  intro j i
  rw [contDiff_zero, ← show _ = (fun t => mat (dop T t) j i) from
    funext fun t => (h.deriv t j i).deriv]
  exact (contDiff_one_iff_deriv.mp (h ..)).2

theorem dop_comp (h : Ck 1 U) (g : Ck 1 T) (hb : b.Finite)
    (m : (∀ t, InSupp b (U t)) ∨ ∀ t, OutSupp b (T t))
    (ha : a.Finite) (iT : ∀ t, InSupp a (T t)) (t) :
    dop (fun t => U t ∘ₗ T t) t = dop U t ∘ₗ T t + U t ∘ₗ dop T t := by
  refine (inSupp_dop (fun _ => (iT _).comp _) _).ext
    (((iT t).comp _).add ((inSupp_dop iT _).comp _)) ha ?_
  let := hb.fintype
  intro k i _
  refine ((h.comp g hb m).deriv ..).unique ?_
  rw [mat_add, mat_comp_sum (m.imp (fun h => inSupp_dop h _) (· _)),
    mat_comp_sum (m.imp (· _) (fun h => outSupp_dop h _)), ← Finset.sum_add_distrib]
  simp only [fun t => mat_comp_sum (m.imp (· t) (· t)) k i]
  exact .fun_sum fun _ _ => (h.deriv ..).mul (g.deriv ..)

end Ck

/-- The commutator with time derivative minus generator, or equivalently
the defect in intertwining the flows of the indicated generators. -/
def defect (f : ℝ → Op I I) (g : ℝ → Op J J) (T : ℝ → Op I J) (t : ℝ) : Op I J :=
  dop T t - g t ∘ₗ T t + T t ∘ₗ f t

variable (f : ℝ → Op I I) (g : ℝ → Op J J) (h : ℝ → Op K K)

theorem Ck.defect_comp (hu : Ck 1 U) (ht : Ck 1 T) (hb : b.Finite)
    (m : (∀ t, InSupp b (U t)) ∨ ∀ t, OutSupp b (T t))
    (ha : a.Finite) (iT : ∀ t, InSupp a (T t)) (t) :
    defect f h (fun t => U t ∘ₗ T t) t = defect g h U t ∘ₗ T t + U t ∘ₗ defect f g T t := by
  simp only [defect, hu.dop_comp ht hb m ha iT, LinearMap.add_comp, LinearMap.sub_comp,
    LinearMap.comp_add, LinearMap.comp_sub, LinearMap.comp_assoc]
  abel

theorem defect_add (T S : ℝ → Op I J) (t) :
    defect f g (T + S) t = defect f g T t + defect f g S t := by
  simp only [defect, map_add, Pi.add_apply, LinearMap.comp_add, LinearMap.add_comp]
  abel

theorem defect_zero (t) : defect f g 0 t = 0 := by simp [defect]

end Calculus

/-! ## Generator on a pair of indices -/

section Tensor

variable {I J K L : Type} {a : Set I} {b : Set J} {c : Set K} {d : Set L}

theorem in_cross {A : Op I K} {B : Op J L} (ha : InSupp a A) (hb : InSupp b B) :
    InSupp (a ×ˢ b) (crossOp A B) := by
  rw [crossOp_eq]
  refine .of_read fun x y h => funext fun p => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, onFst_apply, onFst_apply]
  exact congrFun (ha.read fun i hi => congrFun (hb.read fun j hj => h (x := (i, j)) ⟨hi, hj⟩) _) _

theorem box_cross {A : Op I K} {B : Op J L} (ha : Box a c A) (hb : Box b d B) :
    Box (a ×ˢ b) (c ×ˢ d) (crossOp A B) := by
  refine ⟨in_cross ha.inp hb.inp, .of_write fun x ⟨k, l⟩ h => ?_⟩
  rw [crossOp_eq, LinearMap.comp_apply, onFst_apply]
  by_cases hl : l ∈ d
  · exact ha.out.write _ _ fun hk => h ⟨hk, hl⟩
  · rw [show (fun i => onSnd I B x (i, l)) = 0 from funext fun _ => hb.out.write _ _ hl, map_zero]
    rfl

private theorem exchange {A : Op I K} (ha : a.Finite) (hA : InSupp a A)
    (B : Op J L) (x : I → J → ℂ) (k l) :
    A (fun i => B (x i) l) k = B (fun j => A (fun i => x i j) k) l := by
  let := ha.fintype
  rw [hA.apply_eq_sum, show (fun j => A (fun i => x i j) k) = ∑ i : a, mat A k i • x i by
    funext j; rw [Finset.sum_apply, hA.apply_eq_sum]; rfl]
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

def pairGen (f : ℝ → Op I I) (g : ℝ → Op J J) (t : ℝ) : Op (I × J) (I × J) :=
  onFst _ (f t) + onSnd _ (g t)

variable {n : WithTop ℕ∞}

theorem Ck.pair {f : ℝ → Op I I} {g : ℝ → Op J J}
    (hf : Ck n f) (hg : Ck n g) : Ck n (pairGen f g) := by
  intro p q
  simp only [pairGen, mat_add, mat_onFst, mat_onSnd]
  exact ((hf ..).mul contDiff_const).add (contDiff_const.mul (hg ..))

variable (f : ℝ → Op I I) (g : ℝ → Op J J) (f' : ℝ → Op K K) (g' : ℝ → Op L L)
    {A : ℝ → Op I K} {B : ℝ → Op J L}

theorem Ck.cross (hA : Ck n A) (hB : Ck n B) :
    Ck n (fun t => crossOp (A t) (B t)) := by
  intro p q
  simp only [mat_crossOp]
  exact (hA ..).mul (hB ..)

theorem Ck.dop_cross (hA : Ck 1 A) (hB : Ck 1 B)
    (ha : a.Finite) (hb : b.Finite)
    (iA : ∀ t, InSupp a (A t)) (iB : ∀ t, InSupp b (B t)) (t) :
    dop (fun t => crossOp (A t) (B t)) t =
      crossOp (dop A t) (B t) + crossOp (A t) (dop B t) := by
  refine (inSupp_dop (fun _ => in_cross (iA _) (iB _)) _).ext
    ((in_cross (inSupp_dop iA _) (iB _)).add (in_cross (iA _) (inSupp_dop iB _))) (ha.prod hb) ?_
  intro p q _
  refine ((hA.cross hB).deriv ..).unique ?_
  simp only [mat_add, mat_crossOp]
  exact (hA.deriv ..).mul (hB.deriv ..)

theorem Ck.defect_cross (hA : Ck 1 A) (hB : Ck 1 B)
    (ha : a.Finite) (hb : b.Finite)
    (iA : ∀ t, InSupp a (A t)) (iB : ∀ t, InSupp b (B t)) (t) :
    defect (pairGen f g) (pairGen f' g') (fun t => crossOp (A t) (B t)) t =
      crossOp (defect f f' A t) (B t) + crossOp (A t) (defect g g' B t) := by
  have e₁ : onSnd _ (g' t) ∘ₗ onFst _ (A t) = onFst _ (A t) ∘ₗ onSnd _ (g' t) :=
    LinearMap.ext fun x => funext fun _ =>
      (exchange ha (iA t) (g' t) (fun i j => x (i, j)) _ _).symm
  have e₂ : onSnd _ (B t) ∘ₗ onFst _ (f t) = onFst _ (f t) ∘ₗ onSnd _ (B t) :=
    LinearMap.ext fun x => funext fun _ =>
      exchange hb (iB t) (f t) (fun i j => x (j, i)) _ _
  simp only [defect, pairGen, hA.dop_cross hB ha hb iA iB]
  simp only [crossOp_eq]
  simp only [map_add, map_sub,
    onFst_comp, onSnd_comp, LinearMap.add_comp, LinearMap.sub_comp, LinearMap.comp_add,
    LinearMap.comp_sub, LinearMap.comp_assoc, e₂]
  rw [← LinearMap.comp_assoc _ _ (onSnd _ (g' t)), e₁, LinearMap.comp_assoc]
  abel

end Tensor

structure BoxPath {I J : Type} (n : WithTop ℕ∞) (a : Set I) (b : Set J)
    (T : ℝ → Op I J) : Prop where
  ck : Ck n T
  box (t) : Box a b (T t)

namespace BoxPath

variable {I J K : Type} {a a' : Set I} {b b' : Set J} {c : Set K} {n : WithTop ℕ∞}
    {T S : ℝ → Op I J} {U : ℝ → Op J K}

theorem zero : BoxPath n a b 0 := ⟨.zero, fun _ => box_zero⟩

theorem add (h : BoxPath n a b T) (g : BoxPath n a b S) : BoxPath n a b (T + S) :=
  ⟨h.ck.add g.ck, fun _ => (h.box _).add (g.box _)⟩

theorem sub (h : BoxPath n a b T) (g : BoxPath n a b S) : BoxPath n a b (T - S) :=
  ⟨h.ck.sub g.ck, fun _ => (h.box _).sub (g.box _)⟩

theorem mono (h : BoxPath n a b T) (ha : a ⊆ a') (hb : b ⊆ b') : BoxPath n a' b' T :=
  ⟨h.ck, fun _ => (h.box _).mono ha hb⟩

theorem sum [Fintype K] {u : K → ℝ → Op I J} (h : ∀ k, BoxPath n a b (u k)) :
    BoxPath n a b (fun t => ∑ k, u k t) :=
  ⟨.sum (fun _ => (h _).ck), fun _ => box_sum fun _ _ => (h _).box _⟩

theorem inp (h : BoxPath n a b T) (t) : InSupp a (T t) := (h.box _).inp
theorem out (h : BoxPath n a b T) (t) : OutSupp b (T t) := (h.box _).out

theorem comp (h : BoxPath n b c U) (g : BoxPath n a b' T) (hb : b.Finite) :
    BoxPath n a c (fun t => U t ∘ₗ T t) :=
  ⟨h.ck.comp g.ck hb (.inl h.inp), fun _ => (h.box _).comp (g.box _)⟩

theorem cont (h : BoxPath n a b T) : BoxPath 0 a b T := ⟨h.ck.cont, h.box⟩

theorem diff (h : BoxPath 1 a b T) : BoxPath 0 a b (dop T) :=
  ⟨h.ck.cont_dop, box_dop h.box⟩

end BoxPath

/-! ## Sandwich calculation -/

variable {I : Type} {X : Indices}

/-- Insert three operators at the ports of a vertex. -/
def sandwich (A B C : FOp 3 I I) (v : FVertex I I I) : FVertex I I I :=
  C ∘ₗ v ∘ₗ crossOp A B

theorem sandwich_sub (A B C : FOp 3 I I) (v w : FVertex I I I) :
    sandwich A B C (v - w) = sandwich A B C v - sandwich A B C w :=
  by simp only [sandwich, LinearMap.sub_comp, LinearMap.comp_sub]

theorem fire_sandwich (A B C : FOp 3 I I) (v : FVertex I I I) (x y : FSeq 3 I) :
    fire (sandwich A B C v) x y = C (fire v (A x) (B y)) := by
  rw [sandwich, fire_post, fire_pre_cross]

abbrev AnnPath (n : WithTop ℕ∞) (M p : ℝ) (T : ℝ → FOp 3 I I) :=
  BoxPath n (ann M p) (ann M p) T

abbrev VertexPath (n : WithTop ℕ∞) (M p q o : ℝ) (T : ℝ → FVertex I I I) :=
  BoxPath n (ann M p ×ˢ ann M q) (ann M o) T

section

variable {n : WithTop ℕ∞} {M p q o : ℝ} {A B C : ℝ → FOp 3 I I} {v : ℝ → FVertex I I I}

theorem box_sandwich {A B C : FOp 3 I I}
    (hA : InSupp (ann M p) A) (hB : InSupp (ann M q) B) (hC : OutSupp (ann M o) C)
    (v : FVertex I I I) : VertexAnn M p q o (sandwich A B C v) :=
  ⟨((in_cross hA hB).comp _).comp _, hC.comp _⟩

theorem VertexPath.widen (h : VertexPath n M p q o v)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (ho : 0 ≤ o) {M' : ℝ} (hm : 0 < M) (hm' : M ≤ M') :
    VertexPath n M' p q o v :=
  h.mono (Set.prod_mono (ann_mono hm hm' hp) (ann_mono hm hm' hq)) (ann_mono hm hm' ho)

variable [Fintype I]

theorem VertexPath.comm (h : VertexPath 1 M p q o v)
    (ha : AnnPath 0 M p A) (hb : AnnPath 0 M q B) (hc : AnnPath 0 M o C) :
    VertexPath 0 M p q o (defect (pairGen A B) C v) := by
  refine (h.diff.sub (hc.comp h.cont (finite_ann ..))).add
    (show VertexPath 0 M p q o (fun t => v t ∘ₗ pairGen A B t) from ?_)
  refine ⟨h.ck.cont.comp (ha.ck.pair hb.ck) ((finite_ann ..).prod (finite_ann ..))
    (.inl h.inp), fun t => ?_⟩
  rw [pairGen, LinearMap.comp_add]
  exact (box_pre_fst (h.box _) (ha.inp _)).add (box_pre_snd (h.box _) (hb.inp _))

theorem path_sandwich (ha : AnnPath n M p A) (hb : AnnPath n M q B) (hc : AnnPath n M o C)
    (h : Ck n v) :
    VertexPath n M p q o (fun t => sandwich (A t) (B t) (C t) (v t)) :=
  ⟨hc.ck.comp (h.comp (ha.ck.cross hb.ck) ((finite_ann ..).prod (finite_ann ..))
    (.inr fun _ => (box_cross (ha.box _) (hb.box _)).out)) (finite_ann ..) (.inl hc.inp),
    fun _ => box_sandwich (ha.inp _) (hb.inp _) (hc.out _) _⟩

/-- The product rule, expressed in terms of defects (any generators). -/
theorem defect_sandwich (ha : AnnPath 1 M p A) (hb : AnnPath 1 M q B) (hc : AnnPath 1 M o C)
    (h : Ck 1 v) (f g i f' g' i' : ℝ → FOp 3 I I) (t) :
    defect (pairGen f g) i (fun t => sandwich (A t) (B t) (C t) (v t)) t =
      sandwich (A t) (B t) (C t) (defect (pairGen f' g') i' v t) +
      sandwich (A t) (B t) (defect i' i C t) (v t) +
      sandwich (defect f f' A t) (B t) (C t) (v t) +
      sandwich (A t) (defect g g' B t) (C t) (v t) := by
  unfold sandwich
  have hs := (finite_ann (I := I) M p).prod (finite_ann (I := I) M q)
  have ab : BoxPath 1 (ann M p ×ˢ ann M q) (ann M p ×ˢ ann M q)
      (fun t => crossOp (A t) (B t)) :=
    ⟨ha.ck.cross hb.ck, fun _ => box_cross (ha.box _) (hb.box _)⟩
  rw [hc.ck.defect_comp _ i' _ (h.comp ab.ck hs (.inr ab.out))
      (finite_ann ..) (.inl hc.inp) hs (fun _ => (ab.inp _).comp _),
    h.defect_comp _ (pairGen f' g') _ ab.ck hs (.inr ab.out) hs ab.inp,
    ha.ck.defect_cross _ _ _ _ hb.ck (finite_ann ..) (finite_ann ..) ha.inp hb.inp]
  simp only [LinearMap.comp_add]
  abel

end

/-! ## Dividing the wave terms -/

/-- System commutator. -/
def comm (s : Sys I X) (N p q o : ℝ) : (ℝ → FVertex I I I) → ℝ → FVertex I I I :=
  defect (pairGen (s.localGen N p) (s.localGen N q)) (s.localGen N o)

section

open Freq (N)
variable [Freq]

/-- A contribution expressible as a commutator plus error. -/
def WavePiece (s : Hy (Sys I X)) (p q o : Hy ℝ) (v : Hy (ℝ → FVertex I I I)) : Prop :=
  ∃ u : Hy (ℝ → FVertex I I I), Ev (VertexPath 1 256 p q o u) ∧
    (∀ t : Hy ℝ, Fee sharp p q o (u t) (divCost p q o)) ∧
    (∀ t : Hy ℝ, Fee sharp p q o (v t - comm s N p q o u t) (divCost p q o))

namespace WavePiece

variable {s : Hy (Sys I X)} {p q o : Hy ℝ} {v w : Hy (ℝ → FVertex I I I)}

theorem zero : WavePiece s p q o 0 :=
  ⟨0, .of_forall .zero, fun _ => .zero,
    fun _ => by simp only [Pi.zero_apply, comm, defect_zero, sub_zero]; exact .zero⟩

theorem add (h : WavePiece s p q o v) (g : WavePiece s p q o w) :
    WavePiece s p q o (fun t => v t + w t) := by
  obtain ⟨a, aP, aF, aE⟩ := h
  obtain ⟨b, bP, bF, bE⟩ := g
  refine ⟨a + b, filter_all _ => (¡aP).add ¡bP, fun t => (aF t).add (bF t), fun t => ?_⟩
  refine ((aE t).add (bE t)).congr (.of_forall ?_)
  intro
  simp only [comm, defect_add, sub_add_sub_comm]

theorem sum {K : Type} (S : Finset K) {w : Hy (K → ℝ → FVertex I I I)}
    (h : ∀ k, WavePiece s p q o (w k)) :
    WavePiece s p q o (fun t => ∑ k ∈ S, w k t) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact .zero
  | @insert k S e ih => simp only [Finset.sum_insert e]; exact (h k).add ih

theorem approx (h : WavePiece s p q o v)
    (e : ∀ t : Hy ℝ, Fee sharp p q o (w t - v t) (divCost p q o)) :
    WavePiece s p q o w :=
  let ⟨a, aP, aF, aE⟩ := h
  ⟨a, aP, aF, fun t => ((e t).add (aE t)).congr (.of_forall (sub_add_sub_cancel ..))⟩

end WavePiece

structure OutputFee (A : Hy (FOp 3 I I)) : Prop where
  box : Ev (Boxed A)
  bd : OBd sharp 1 1 A 1

structure InputFee (A : Hy (FOp 3 I I)) : Prop extends OutputFee A where
  peak : PeakBd subpow A 1

/-- Approximate intertwiner from the local system generator to `f`. -/
structure Input (s : Hy (Sys I X)) (p : Hy ℝ) (f A : Hy (ℝ → FOp 3 I I)) : Prop where
  path : Ev (AnnPath 1 256 p A)
  fee (t : Hy ℝ) : InputFee (A t)
  fee_defect (t : Hy ℝ) : InputFee (defect (s.localGen N p) f A t)

/-- Approximate intertwiner in the reverse direction. No peak price needed. -/
structure Output (s : Hy (Sys I X)) (p : Hy ℝ) (f A : Hy (ℝ → FOp 3 I I)) : Prop where
  path : Ev (AnnPath 1 256 p A)
  fee (t : Hy ℝ) : OutputFee (A t)
  fee_defect (t : Hy ℝ) : OutputFee (defect f (s.localGen N p) A t)

variable {s : Hy (Sys I X)} {p q o : Hy ℝ} [VertexAPI] [Later]

theorem fee_sandwich {A B C : Hy (FOp 3 I I)} {v : Hy (FVertex I I I)} {D : Hy ℝ}
    (ha : InputFee A) (hb : InputFee B) (hc : OutputFee C)
    (h : Fee sharp p q o v D) :
    Fee sharp p q o (sandwich A B C v) D := by
  unfold sandwich
  simpa only [one_mul, mul_one] using
    (h.pre_cross sharp_le ha.box ha.bd ha.peak hb.box hb.bd hb.peak).post sharp_le hc.box hc.bd

variable [Fintype I] {f g i A B C : Hy (ℝ → FOp 3 I I)}

theorem WavePiece.transfer (ha : Input s p f A) (hb : Input s q g B) (hc : Output s o i C)
    {v n : Hy (ℝ → FVertex I I I)} (hn : Ev (Ck 1 n))
    (fee : ∀ t : Hy ℝ, Fee sharp p q o (n t) (divCost p q o))
    (err : ∀ t : Hy ℝ, Fee sharp p q o (v t - defect (pairGen f g) i n t) (divCost p q o)) :
    WavePiece s p q o (fun t => sandwich (A t) (B t) (C t) (v t)) := by
  refine ⟨fun t => sandwich (A t) (B t) (C t) (n t),
    filter_all _ => path_sandwich ¡(ha.path) ¡(hb.path) ¡(hc.path) ¡hn,
    fun t => fee_sandwich (ha.fee t) (hb.fee t) (hc.fee t) (fee t), fun t => ?_⟩
  refine ((((fee_sandwich (ha.fee t) (hb.fee t) (hc.fee t) (err t)).sub
      (fee_sandwich (ha.fee t) (hb.fee t) (hc.fee_defect t) (fee t))).sub
      (fee_sandwich (ha.fee_defect t) (hb.fee t) (hc.fee t) (fee t))).sub
      (fee_sandwich (ha.fee t) (hb.fee_defect t) (hc.fee t) (fee t))).congr ?_
  filter_upwards [ha.path, hb.path, hc.path, hn] with _ a b c h
  rw [sandwich_sub, comm, defect_sandwich a b c h _ _ _ f g i]
  simp only [sub_sub]

end

/-! ## Reassembly -/

/-- Sum of a family of operators is an identity near scale p. -/
def Resolves {K : Type} [Fintype K] (p : ℝ) (A : K → FOp 3 I I) : Prop :=
  ∃ d, (∑ k, A k) = diagOp d ∧ ∀ i ∈ ann 16 p, d i = 1

theorem split_identity {p q o : ℝ} {A B C : X.Cluster → FOp 3 I I}
    (ha : Resolves p A) (hb : Resolves q B) (hc : Resolves o C)
    {v : FVertex I I I} (hv : VertexAnn 16 p q o v) :
    v - ∑ d, C (.inr d) ∘ₗ v =
      ∑ k, ∑ i, ∑ j, sandwich (A i) (B j) (C (.inl k)) v := by
  have ein : v ∘ₗ crossOp (∑ i, A i) (∑ j, B j) = v := by
    obtain ⟨a, ea, a1⟩ := ha
    obtain ⟨b, eb, b1⟩ := hb
    rw [ea, eb, crossOp_eq]
    refine LinearMap.ext fun x => hv.inp.read ?_
    rintro ⟨i, j⟩ ⟨hi, hj⟩
    change a i * (b j * _) = _
    rw [a1 i hi, b1 j hj, one_mul, one_mul]
  have ein' (k : X.Cluster) :
      (∑ i, ∑ j, sandwich (A i) (B j) (C k) v) = C k ∘ₗ v := by
    conv => rhs; rw [← ein]
    refine LinearMap.ext fun x => ?_
    rw [map_sum crossOp, LinearMap.sum_apply _ (fun i => crossOp (A i))]
    simp only [sandwich, LinearMap.comp_apply, LinearMap.sum_apply, map_sum]
  simp only [ein', sub_eq_iff_eq_add]
  rw [← Fintype.sum_sum_type (fun k => C k ∘ₗ v)]
  obtain ⟨c, ec, c1⟩ := hc
  refine LinearMap.ext fun x => ?_
  rw [LinearMap.sum_apply]
  simp only [LinearMap.comp_apply, ← LinearMap.sum_apply, ec]
  funext k
  rw [diagOp_apply]
  by_cases h : k ∈ ann 16 o
  · rw [c1 k h, one_mul]
  · rw [hv.out.write x k h, mul_zero]

section

variable {s : Sys I X} {N p q o : ℝ}

theorem path_gen (h : GenBase N s) (hp : 1 ≤ p) :
    AnnPath 0 2048 p (s.localGen N p) := by
  refine ⟨fun k i => contDiff_zero.mpr ?_, s.box_localGen N hp⟩
  simp only [Sys.localGen, mat, LinearMap.comp_apply, buf_apply]
  exact continuous_const.mul ((continuous_apply k).comp (h.lin.comp
    (continuous_id.prodMk continuous_const)))

private def assembly (s : Sys I X) (N p q o : ℝ) (v u : ℝ → FVertex I I I)
    (B : X.Damp → ℝ → FOp 3 I I) (R : X.Damp → ℝ → FVertex I I I)
    (brake : X.Damp → Brake I) : DivisionData I X where
  n := u
  n' := dop u
  E t := (v t - ∑ j, B j t ∘ₗ R j t) - comm s N p q o u t
  B := B
  B' j := dop (B j)
  R := R
  brake := brake

private theorem assemble [Fintype I] (hg : GenBase N s) (hp : 1 ≤ p) (hq : 1 ≤ q) (ho : 1 ≤ o)
    {v u : ℝ → FVertex I I I} {B : X.Damp → ℝ → FOp 3 I I}
    {R : X.Damp → ℝ → FVertex I I I} {brake : X.Damp → Brake I}
    (h : VertexPath 0 16 p q o v) (hu : VertexPath 1 256 p q o u)
    (hb : ∀ j, AnnPath 1 256 o (B j))
    (hr : ∀ j, VertexPath 0 256 p q o (R j)) :
    LocalIdentity s N p q o v (assembly s N p q o v u B R brake) := by
  have h1 := path_gen hg hp
  have h2 := path_gen hg hq
  have h3 := path_gen hg ho
  replace hp := zero_le_one.trans hp
  replace hq := zero_le_one.trans hq
  replace ho := zero_le_one.trans ho
  have hv : VertexPath 0 256 p q o v := h.widen hp hq ho (by norm_num) (by norm_num)
  have hw : VertexPath 0 256 p q o (fun t => v t - ∑ j, B j t ∘ₗ R j t) :=
    hv.sub (.sum (u := fun j t => B j t ∘ₗ R j t) fun j =>
      (hb j).cont.comp (hr j) (finite_ann ..))
  have huw : VertexPath 1 2048 p q o u := hu.widen hp hq ho (by norm_num) (by norm_num)
  have he : VertexPath 0 2048 p q o (assembly s N p q o v u B R brake).E :=
    (hw.widen hp hq ho (by norm_num) (by norm_num)).sub (huw.comm h1 h2 h3)
  exact {
    eqn t := by
      change v t = comm s N p q o u t + (_ - comm s N p q o u t) + ∑ j, B j t ∘ₗ R j t
      rw [add_sub_cancel, sub_add_cancel]
    deriv_n := hu.ck.entry_dop
    deriv_B j := (hb j).ck.entry_dop
    cont_n' := hu.diff.ck.entry
    cont_B' j := (hb j).diff.ck.entry
    cont_E := he.ck.entry
    cont_R j := (hr j).ck.entry
    box_n := hu.box
    box_n' := hu.diff.box
    box_E := he.box
    box_R j := (hr j).box
    box_B j := (hb j).box
    box_B' j := (hb j).diff.box
  }

end

open Freq (N)
variable [Freq] {s : Hy (Sys I X)} {p q o : Hy ℝ} {v w : Hy (ℝ → FVertex I I I)}

theorem WavePiece.congr (h : WavePiece s p q o v)
    (e : Ev (v = w)) : WavePiece s p q o w :=
  h.approx fun _ => Fee.zero.congr (e.mono fun he => by rw [he, sub_self])

/-- To handle one damped mode, route the vertex after its output
splitter through a damped diagonal evolution. -/
def Routes (s : Hy (Sys I X)) (p q o : Hy ℝ) (v : Hy (ℝ → FVertex I I I))
    (C : Hy (ℝ → FOp 3 I I)) : Prop :=
  ∃ (brake : Hy (Brake I)) (B : Hy (ℝ → FOp 3 I I)) (R : Hy (ℝ → FVertex I I I)),
    Brake.Applies brake o ∧ Output s o (fun _ => brake.gen) B ∧
      Ev (VertexPath 0 256 p q o R) ∧
      (∀ t : Hy ℝ, Fee sharp p q o (R t) (qCost p q)) ∧
      Ev (∀ t, C t ∘ₗ v t = B t ∘ₗ R t)

/-- Reassemble the division. To split a port, sum a resolving family
of operators at that port. We ask for:
* a separate commutator decomposition after splitting all ports and
  restricting to the wave outputs;
* a route through a diagonal damping channel for each damped output. -/
theorem reassemble [Fintype I] (hg : Ev (GalData s)) (h : DivRegion p q o)
    (hv : Ev (VertexPath 0 16 p q o v))
    (fee : ∀ t : Hy ℝ, Fee sharp p q o (v t) (qCost p q))
    {A B C : Hy (X.Cluster → ℝ → FOp 3 I I)}
    (ha : Ev (∀ t, Resolves p (fun i => A i t)))
    (hb : Ev (∀ t, Resolves q (fun j => B j t)))
    (hc : Ev (∀ t, Resolves o (fun k => C k t)))
    (wave : ∀ (i j : X.Cluster) (k : Bool),
      WavePiece s p q o (fun t => sandwich (A i t) (B j t) (C (.inl k) t) (v t)))
    (damp : Ev (VertexPath 0 256 p q o v) →
      (∀ t : Hy ℝ, Fee sharp p q o (v t) (qCost p q)) →
      ∀ d : X.Damp, Routes s p q o v (C (.inr d))) :
    Divides s p q o v := by
  have pieces : WavePiece s p q o (fun t =>
      ∑ k, ∑ i, ∑ j, sandwich (A i t) (B j t) (C (.inl k) t) (v t)) :=
    .sum _ fun k => .sum _ fun i => .sum _ fun j => wave i j k
  have hw : WavePiece s p q o (fun t => v t - ∑ d, C (.inr d) t ∘ₗ v t) :=
    pieces.congr (filter_all _ => funext fun t =>
      (split_identity ((¡ha) t) ((¡hb) t) ((¡hc) t) ((¡hv).box t)).symm)
  have wide : Ev (VertexPath 0 256 p q o v) :=
    filter_all _ => (¡hv).widen
      (zero_le_one.trans ¡(h.one_le_p)) (zero_le_one.trans ¡(h.one_le_q))
      (zero_le_one.trans ¡(h.one_le_o)) (by norm_num) (by norm_num)
  choose a b r ha' hb' hr hf e using damp wide fee
  have ev : Ev (∀ d t, C (.inr d) t ∘ₗ v t = b d t ∘ₗ r d t) := eventually_all.mpr e
  have hw' : WavePiece s p q o (fun t => v t - ∑ d, b d t ∘ₗ r d t) :=
    hw.congr (ev.mono fun eq => funext fun t => by simp only [eq])
  obtain ⟨u, up, uf, ue⟩ := hw'
  refine ⟨assembly s N p q o v u (fun d => b d) (fun d => r d) (fun d => a d),
    ?_, uf, ue, hf, fun d t => ((hb' d).fee t).bd, fun d t => ((hb' d).fee_defect t).bd, ha'⟩
  have hp : Ev (∀ d, AnnPath 1 256 o (b d)) :=
    eventually_all.mpr fun d => (hb' d).path
  have hp' : Ev (∀ d, VertexPath 0 256 p q o (r d)) := eventually_all.mpr hr
  exact filter_all _ =>
    assemble ((¡hg).genBase (¡(Freq.huge.one_lt)).le)
      ¡(h.one_le_p) ¡(h.one_le_q) ¡(h.one_le_o) ¡hv ¡up ¡hp ¡hp'

end Division

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf
