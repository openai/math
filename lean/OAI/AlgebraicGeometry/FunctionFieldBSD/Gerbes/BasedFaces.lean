module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.Gerbes.Based
public import OAI.AlgebraicGeometry.FunctionFieldBSD.Gerbes.Germ
public import OAI.AlgebraicGeometry.FunctionFieldBSD.Gerbes.Line

/-!
# Bases and faces

Over a finite map, R0-bases stay bases under `v0` too. Check at
each geometric point. The `v1` basis is spanned there by `v0` images:
in fact, by a finite list of generator *sections* on an affine neighborhood,
using the direct product description of R0 and the strict-stalk description
of the sections algebra.

Conclude the analogous results for `e01`, `e02`.
-/

@[expose] public section
noncomputable section

open CategoryTheory _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence Function

variable {ι : Type*} [Fintype ι]

namespace RingHom.Based

variable {A B C D : Type*} [CommRing A] [CommRing B] [CommRing C] [CommRing D]
  {f : A →+* B} {g : C →+* D}

lemma map_spanning {b : ι → B} (hf : f.Based b) {d : ι → D} (hg : g.Based d)
    (i : A →+* C) (j : B →+* D) (e : ∀ x, j (f x) = g (i x))
    (span : ∀ l, ∃ (n : ℕ) (c : Fin n → C) (s : Fin n → B), ∑ k, g (c k) * j (s k) = d l) :
    g.Based (j ∘ b) := by
  let := g.toAlgebra
  obtain ⟨p, rfl⟩ := (based_iff ..).mp hg
  have := Module.Finite.of_basis p
  change Bijective fun a : ι → C => ∑ l, a l • (j ∘ b) l
  rw [← funext (Fintype.linearCombination_apply _ _)]
  refine OrzechProperty.bijective_of_surjective_of_injective p.equivFun.symm.toLinearMap _
    p.equivFun.symm.injective ?_
  rw [← LinearMap.range_eq_top, Fintype.range_linearCombination, eq_top_iff,
    ← p.span_eq, Submodule.span_le]
  rintro _ ⟨l, rfl⟩
  obtain ⟨n, c, s, r⟩ := span l
  rw [← r]
  apply Submodule.sum_mem
  intro k _
  refine Submodule.smul_mem _ (c k) ?_
  obtain ⟨a, w⟩ := hf.2 (s k)
  rw [← w, map_sum]
  exact Submodule.sum_mem _ fun l _ => by
    rw [map_mul, e]
    exact Submodule.smul_mem _ (i _) (Submodule.subset_span ⟨l, rfl⟩)

end RingHom.Based

open _root_.AlgebraicGeometry.Scheme OverPoint
open Site (G)

variable {X Y : Scheme.{0}}

namespace AlgebraicGeometry.Scheme.Hom

variable [EtIntegralBC.{0}] (f : X ⟶ Y) [IsFinite f]

lemma span_r0_local (w : X.R0) {U : Y.Opens} (hU : IsAffineOpen U) :
    ∃ (n : ℕ) (a : Fin n → Y.R0) (s : Fin n → X.Raw),
      (∀ i, X.RegOn ↑(f ⁻¹ᵁ U) (s i)) ∧
      ∀ x : X.GeomPt, x.center ∈ f ⁻¹ᵁ U →
        x.r0 (∑ i, f.r0 (a i) * X.rawR0 (s i)) = x.r0 w := by
  let V := f ⁻¹ᵁ U
  let := (f.app U).hom.toAlgebra
  have : Module.Finite Γ(Y,U) Γ(X,V) := IsFinite.finite_app f U hU
  obtain ⟨n, p, hp⟩ := Module.Finite.exists_fin (R := Γ(Y,U)) (M := Γ(X,V))
  let s i := X.rawOf V (p i)
  have h (y : Y.GeomPt) (hy : y.center ∈ U) :
      ∃ a : Fin n → y.O, ∑ i, y.diagFiber f (a i) * y.fiberR0 f (X.rawR0 (s i)) = y.fiberR0 f w := by
    have r (i) : y.fiberR0 f (X.rawR0 (s i)) = y.fiberGerm f U hy (p i) := by
      funext t
      change t.up.r0 (X.rawR0 (X.rawOf V _)) = _
      rw [eval_rawR0, X.rawOf_apply _ (t.up_mem hy)]; rfl
    simp only [r]
    let := (y.diagFiber f).toAlgebra
    have bc : IsBC (y.germU U hy) (y.fiberGerm f U hy) :=
      (IsBC.ringHom (y.fiberGerm f U hy)).restrict_pushout (α := (f.app U).hom)
        (y.pushout_fiber f hU hy).flip
    exact (Submodule.mem_span_range_iff_exists_fun y.O).mp
      ((bc.span p hp).symm ▸ Submodule.mem_top)
  choose! a ha using h
  let b (i) : Y.R0 := .mk fun y => a y i
  refine ⟨n, b, s, fun i => X.regOn_rawOf V (p i), fun x hx => ?_⟩
  let y := x.push f
  have e : y.fiberR0 f (∑ i, f.r0 (b i) * X.rawR0 (s i)) = y.fiberR0 f w := by
    simp only [map_sum, map_mul, fiberR0_r0, b, r0_mk]
    exact ha y hx
  exact congrFun e (x.taut f)

lemma span_v1 (y : Y.GeomPt) (w : X.R0) :
    ∃ (n : ℕ) (c : Fin n → G (EtO Y) y) (d : Fin n → X.R0),
      ∑ i, y.diagFiber1 f (c i) * y.fiberR1 f (X.v0 (d i)) =
        y.fiberR1 f (X.v1 w) := by
  obtain ⟨U, hU, hy, -⟩ := exists_isAffineOpen_mem_and_subset (x := y.center) (U := ⊤) trivial
  obtain ⟨n, a, s, hs, e⟩ := f.span_r0_local w hU
  refine ⟨n, fun i => y.r1 (Y.v1 (a i)), fun i => X.rawR0 (s i), ?_⟩
  have h (i) : y.fiberR1 f (X.v0 (X.rawR0 (s i))) = y.fiberR1 f (X.v1 (X.rawR0 (s i))) :=
    funext fun t => (eval_v_eq_of_regAt (s i) t.up (hs i _ (t.up_mem hy))).symm
  simp only [h]
  have e' : y.fiberR1 f (X.v1 (∑ i, f.r0 (a i) * X.rawR0 (s i))) =
      ∑ i, y.diagFiber1 f (y.r1 (Y.v1 (a i))) * y.fiberR1 f (X.v1 (X.rawR0 (s i))) := by
    simp only [map_sum, map_mul, ← f.r1_v1, fiberR1_r1]
  refine e'.symm.trans ?_
  exact funext fun t => (eval_v1_eq_iff t.up).mpr (eventually_geomNear.mpr
    ⟨_, t.up_mem hy, e⟩)

end AlgebraicGeometry.Scheme.Hom

namespace RingHom.Based

variable [EtIntegralBC.{1}] {f : X ⟶ Y} [IsFinite f]

lemma v0 [EtIntegralBC.{0}] {b : ι → X.R0} (h : f.r0.Based b) :
    f.r1.Based (X.v0 ∘ b) := by
  refine (f.r1_based_iff _).mpr fun y =>
    h.map_spanning ((f.r1_based_iff _).mp h.v1 y)
      (y.r1.comp Y.v0) ((y.fiberR1 f).comp X.v0) (fun a => ?_)
      (fun i => f.span_v1 y (b i))
  rw [RingHom.comp_apply, ← f.r1_v0, fiberR1_r1]; rfl

variable {κ : Type*} [Fintype κ] {b : ι → X.R1} {c : κ → X.R0}

lemma e01 [EtIntegralBC.{0}] (h : f.r1.Based b) (h₀ : f.r0.Based c) :
    f.r2.Based (X.e01 ∘ b) :=
  h.transfer Y.e01 (fun a => (f.r2_e01 a).symm) h₀.v1
    (h₀.v0.e12.congr (funext fun _ => X.e12_v0 _))

lemma e02 (h : f.r1.Based b) (h₀ : f.r0.Based c) :
    f.r2.Based (X.e02 ∘ b) :=
  h.transfer Y.e02 (fun a => (f.r2_e02 a).symm) h₀.v1
    (h₀.v1.e12.congr (funext fun _ => (X.e02_v1 _).symm))

end RingHom.Based
