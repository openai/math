import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
A local system of equations with independent parameter variations gives a codimension bound for an
incidence locus. Projection and countable union give bounds on the exceptional parameters.
-/

namespace OAI.Geometry.Skein.Projection

noncomputable section

open scoped ContDiff _root_.Topology Classical
open Set Filter

variable {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
 {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
 {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
 {J : Type} [NormedAddCommGroup J] [NormedSpace ℝ J] [FiniteDimensional ℝ J]

abbrev SmoothNear (f : U → E) (a : U) := ∀ᶠ x in 𝓝 a, ContDiffAt ℝ ∞ f x

variable {p : J} {v : U} {f : J×U → E}

def fiberDeriv (f : J×U → E) (z : J×U) : U →L[ℝ] E :=
 fderiv ℝ (fun y => f (z.1, y)) z.2

section
omit [FiniteDimensional ℝ U] [FiniteDimensional ℝ E] [FiniteDimensional ℝ J]
lemma hasFiberDeriv (h : DifferentiableAt ℝ f (p, v)) :
   HasFDerivAt (fun y => f (p, y)) (fiberDeriv f (p, v)) v :=
 (h.comp v ((differentiableAt_const p).prodMk differentiableAt_id)).hasFDerivAt

lemma fiberDeriv_eq (h : DifferentiableAt ℝ f (p, v)) :
   fiberDeriv f (p, v) = fderiv ℝ f (p, v) ∘L .inr ℝ J U :=
 (h.hasFDerivAt.comp v ((hasFDerivAt_const _ _).prodMk (hasFDerivAt_id v))).fderiv

lemma continuous_fiberDeriv {n : ℕ∞ω} (h : ContDiffAt ℝ (n+1) f (p, v)) :
   ContDiffAt ℝ n (fiberDeriv f) (p, v) := by
 have h' : ContDiffAt ℝ (n+1)
   (Function.uncurry (fun (z : J×U) y => f (z.1, y))) ((p, v), (p, v).2) :=
  ContDiffAt.comp ((p, v), v) (f := fun z => (z.1.1, z.2)) h ((contDiffAt_fst.fst).prodMk contDiffAt_snd)
 exact ContDiffAt.fderiv h' contDiffAt_snd le_rfl

end

lemma invertible_fiberDeriv {f : U →L[ℝ] U} (s : ∀v, f v = 0 → v = 0) : f.IsInvertible := by
 have i : Function.Injective f.toLinearMap := fun x y e =>
   sub_eq_zero.mp (s _ ((map_sub f x y).trans (sub_eq_zero.mpr e)))
 exact ⟨(LinearEquiv.ofBijective f.toLinearMap ⟨i, LinearMap.injective_iff_surjective.mp
         i⟩).toContinuousLinearEquiv, rfl⟩

abbrev IsCOneAt (g : J→E) (j : J) := ContDiffAt ℝ 1 g j

lemma implicit_zero {f : J×U→U} (c : IsCOneAt f (p, v))
 (h : f (p, v) = 0) (d : ∀w, fiberDeriv f (p, v) w = 0→w = 0) :
   ∃ g : J→U, g p = v ∧ IsCOneAt g p ∧ (∀ᶠ j in 𝓝 p, f (j, g j) = 0) ∧
    ∀ᶠ y in 𝓝 (p, v), f y = 0→g y.1 = y.2 := by
 let : CompleteSpace J := FiniteDimensional.complete ℝ J
 let : CompleteSpace U := FiniteDimensional.complete ℝ U
 have b : (fderiv ℝ f (p, v) ∘L .inr ℝ J U).IsInvertible := by
   rw [←fiberDeriv_eq (c.differentiableAt one_ne_zero)];exact invertible_fiberDeriv d
 refine ⟨_, c.implicitFunction_apply_self one_ne_zero b, c.contDiffAt_implicitFunction one_ne_zero
     b, ?_, ?_⟩
 · exact h ▸ c.eventually_apply_implicitFunction one_ne_zero b
 exact (c.eventually_apply_eq_iff_implicitFunction one_ne_zero b).mono
    fun _ m e => m.mp (e.trans h.symm)

variable {H : J×U → U} {q : E} {b : E → U}

lemma implicit_equation
    (h : IsCOneAt H (p, v)) (d : ∀w, fiberDeriv H (p, v) w = 0→ w = 0) (c : IsCOneAt b q)
      (l : H (p, v) = b q) :
   ∃ g : J×E→U, g (p, q) = v ∧ IsCOneAt g (p, q) ∧ (∀ᶠ j in 𝓝 (p, q), H (j.1, g j) = b j.2) ∧
    ∀ᶠ y in 𝓝 ((p, q), v), H (y.1.1, y.2) = b y.1.2→g y.1 = y.2 := by
 let f : (J×E)×U → U := fun y => H (y.1.1, y.2)-b y.1.2
 have w : IsCOneAt f ((p, q), v) := (ContDiffAt.comp (f := fun y => (y.1.1, y.2)) ((p, q), v) h
    ((contDiffAt_fst.fst).prodMk contDiffAt_snd)).sub (ContDiffAt.comp ((p, q), v) (f := fun y => y.1.2)
        c contDiffAt_fst.snd)
 have j : fiberDeriv f ((p, q), v) = fiberDeriv H (p, v) := by
    exact fderiv_sub_const (𝕜 := ℝ) (x := v) (f := fun z => H (p, z)) (b q)
 obtain ⟨g, n, t, u, x⟩ := implicit_zero w (sub_eq_zero.mpr l) (j.symm ▸ d)
 exact ⟨_, n, t, u.mono fun _ e => sub_eq_zero.mp e, x.mono fun _ e q => e (sub_eq_zero.mpr q)⟩

end

end OAI.Geometry.Skein.Projection

namespace OAI.Geometry.Skein.Projection

noncomputable section

namespace GenericProjection
open scoped ContDiff _root_.Topology Classical
open Set Filter Module
open scoped NNReal ENNReal

variable {Θ : Type} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] [FiniteDimensional ℝ Θ]

/-- Exceptional in a strict-codimension sense. -/
def LowerDimensional (B : Set Θ) := B=∅ ∨
  (0 < finrank ℝ Θ ∧ dimH B ≤ ((finrank ℝ Θ - 1 : ℕ) : ℝ≥0∞))

omit [FiniteDimensional ℝ Θ] in
theorem LowerDimensional.dense {B : Set Θ} (h : LowerDimensional B) : Dense Bᶜ := by
 rcases h with h|⟨h,d⟩
 · rw [h];simp
 exact dense_compl_of_dimH_lt_finrank (lt_of_le_of_lt d (by gcongr; omega))

omit [FiniteDimensional ℝ Θ] in
lemma LowerDimensional.mono {B : Set Θ} (h : LowerDimensional B) {A : Set Θ} (i : A ⊆ B) :
    LowerDimensional A := by
 rcases h with e|⟨e,d⟩
 · exact .inl (eq_empty_of_subset_empty (e ▸ i))
 exact .inr ⟨e, (dimH_mono i).trans d⟩

omit [FiniteDimensional ℝ Θ] in
lemma LowerDimensional.all {ι : Type} [Countable ι] {A : ι→Set Θ} (s : ∀i, LowerDimensional (A i)) :
    LowerDimensional (⋃i, A i) := by
 by_cases g : ∀i, A i=∅; exact .inl (by simp [g])
 obtain ⟨i, ii⟩ := not_forall.mp g
 refine .inr ⟨((s i).resolve_left ii).1, ?_⟩
 rw [dimH_iUnion]
 refine iSup_le fun j => (s j).elim (fun e => ?_) And.right
 rw [e];simp

variable {J : Type} [NormedAddCommGroup J] [NormedSpace ℝ J] [FiniteDimensional ℝ J]
variable {M : Type} [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]

lemma LowerDimensional.here {B : Set (J×Θ)} {z : J×Θ} (g : J×Θ→M)
 (h : IsCOneAt g z) (v : ∀ᶠ w in 𝓝 z, w ∈ B→g w = g z)
 (r : Function.Surjective (fderiv ℝ g z))
 (s : finrank ℝ J < finrank ℝ M) :
 ∃ V∈𝓝 z, LowerDimensional (Prod.snd '' (V∩B)) := by
 let u := (fderiv ℝ g z).toLinearMap
 let E:=↥(LinearMap.ker u)
 have d : finrank ℝ M+finrank ℝ E = finrank ℝ (J×Θ) := by
   have e := u.finrank_range_add_finrank_ker
   rw [LinearMap.range_eq_top.mpr (show Function.Surjective u from r)] at e
   simpa using e
 obtain ⟨y, j⟩ := LinearMap.exists_extend (LinearMap.id : E→ₗ[ℝ]E)
 let p : J×Θ→L[ℝ] E := y.toContinuousLinearMap
 let q := u.prod y
 have k : Function.Injective q := by
   intro a b e
   let m : E :=
     ⟨a-b, by rw [LinearMap.mem_ker, map_sub, show u a = u b from congrArg Prod.fst e, sub_self]⟩
   have w : m = 0 := by
     rw [←LinearMap.id_apply (R := ℝ) m, ←j]
     change y (a-b) = _
     rw [map_sub, show y a = y b from congrArg Prod.snd e, sub_self]
   exact sub_eq_zero.mp (congrArg Subtype.val w)
 let c := (LinearEquiv.ofBijective q ⟨k, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
   (by rw [finrank_prod (M:=M),d])).mp k⟩).toContinuousLinearEquiv
 let : CompleteSpace (J×Θ) := FiniteDimensional.complete ℝ _
 have o := h.prodMk p.contDiff.contDiffAt
 have a : HasFDerivAt (fun t => (g t, p t)) c.toContinuousLinearMap z :=
    (h.differentiableAt one_ne_zero).hasFDerivAt.prodMk p.hasFDerivAt
 let j := o.toOpenPartialHomeomorph _ a one_ne_zero
 let f : E→Θ := fun x => (j.symm (g z, x)).2
 have l : IsCOneAt f (p z) := ((o.to_localInverse a one_ne_zero).comp (p z)
        (f := fun t => (g z, t)) (contDiffAt_const.prodMk contDiffAt_id)).snd
 obtain ⟨L, U, u, w⟩ := l.exists_lipschitzOnWith
 refine ⟨_, inter_mem v (inter_mem (j.open_source.mem_nhds
     (o.mem_toOpenPartialHomeomorph_source a one_ne_zero))
     (show p ⁻¹' U∈𝓝 z from p.continuous.continuousAt u)), ?_⟩
 rw [finrank_prod] at d
 apply LowerDimensional.mono (A := _) (B := f '' U) (Or.inr ⟨by omega, ?_⟩)
 · rintro _ ⟨x, ⟨⟨y, b, s⟩, t⟩, rfl⟩
   refine ⟨_, show p x ∈ U from s, congrArg Prod.snd ?_⟩
   rw [←show g x = g z from y t];exact j.left_inv b
 apply w.dimH_image_le.trans
 apply (dimH_mono (subset_univ U)).trans
 rw [Real.dimH_univ_eq_finrank]; gcongr; omega

lemma LowerDimensional.of_local {B : Set (J×Θ)}
 (h : ∀z ∈ B, ∃U∈𝓝 z, LowerDimensional (Prod.snd '' (U∩B))) :
 LowerDimensional (Prod.snd '' B) := by
 choose U v w using (fun x : B => h x.1 x.2)
 have : SecondCountableTopology (J × Θ) :=
   by infer_instance
 obtain ⟨S, c, m⟩ := countable_cover_nhds (fun x : B =>
   show Subtype.val ⁻¹' (U x)∈𝓝 x from continuous_subtype_val.continuousAt (v x))
 have := c.to_subtype
 apply (LowerDimensional.all fun x : S => w x.1).mono
 rintro _ ⟨z, g, rfl⟩
 obtain ⟨x, s, u⟩ :=
   mem_iUnion₂.mp (show (⟨z, g⟩ : B) ∈ _ from Eq.mpr (congrArg ((⟨z, g⟩ : B)∈·) m) trivial)
 exact mem_iUnion.mpr ⟨⟨x, s⟩, _, ⟨u, g⟩, rfl⟩

end GenericProjection

end

end OAI.Geometry.Skein.Projection

namespace OAI.Geometry.Skein.Projection

noncomputable section

namespace GenericProjection
open scoped ContDiff _root_.Topology Classical
open Set Filter Module

abbrev Incidence (X J Θ : Type) := J → Θ → Finset X → Prop

variable {X Y Z : Type}
namespace Incidence
variable {J K E Θ : Type}

def both (r s : Incidence X J Θ) : Incidence X J Θ := fun j θ w =>
 ∃u v, r j θ u ∧ s j θ v ∧ Disjoint u v ∧ w = u∪v

def alt (r s : Incidence X J Θ) : Incidence X J Θ := fun j θ w => r j θ w ∨ s j θ w

def along (r : Incidence X J Θ) (p : K→J) : Incidence X K Θ := fun k => r (p k)

def proj (r : Incidence X (J×E) Θ) : Incidence X J Θ := fun j θ w => ∃e, r (j, e) θ w

def exceptionalSet (r: Incidence X J Θ) (n:=8) := {θ | ∃j w, r j θ w ∧ w.card≤n}

end Incidence

variable {Θ : Type} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] [FiniteDimensional ℝ Θ]
variable {J : Type} [NormedAddCommGroup J] [NormedSpace ℝ J] [FiniteDimensional ℝ J]
variable {M : Type} [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
variable {K : Type} [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

variable {ν : X→Submodule ℝ Θ}

structure IndependentVariations (ν : X→Submodule ℝ Θ) (m : Θ→L[ℝ] M) (x : Finset X) : Prop where
  vanishes (v : Θ) (e : ∀a ∈ x, v ∈ ν a) : m v = 0
  surjective_fixing (y : Finset X) (t : Disjoint x y) (mild : x.card+y.card ≤ 8) (b : M) :
    ∃v : Θ, (∀a ∈ y, v ∈ ν a) ∧ m v = b

omit [FiniteDimensional ℝ Θ] [FiniteDimensional ℝ M] [FiniteDimensional ℝ K] in
lemma IndependentVariations.and {m : Θ→L[ℝ] M} {x y : Finset X} {n : Θ→L[ℝ] K}
 (s : IndependentVariations ν m x) (t : IndependentVariations ν n y) (d : Disjoint x y) :
 IndependentVariations ν (m.prod n) (x∪y) where
 vanishes v h := Prod.ext (s.vanishes v fun a e => h a (Finset.mem_union_left _ e))
    (t.vanishes v fun a e => h a (Finset.mem_union_right _ e))
 surjective_fixing z l c u := by
    rw [Finset.card_union_of_disjoint d] at c
    obtain ⟨e,i,j⟩:= s.surjective_fixing (y∪z) (by rw [Finset.disjoint_union_right]; exact
        ⟨d, (Finset.disjoint_union_left.mp l).1⟩)
       (by have := Finset.card_union_le y z; omega) u.1
    obtain ⟨f,k,m⟩:= t.surjective_fixing (x∪z) (by rw [Finset.disjoint_union_right]; exact
        ⟨d.symm, (Finset.disjoint_union_left.mp l).2⟩)
        (by have := Finset.card_union_le x z; omega) u.2
    refine ⟨e+f, fun a b => (ν a).add_mem
      (i a (Finset.mem_union_right y b)) (k a (Finset.mem_union_right x b)), ?_⟩
    rw [ContinuousLinearMap.prod_apply, map_add, map_add, j, m,
       s.vanishes f (fun a v => k a (Finset.mem_union_left _ v)), t.vanishes e (fun a v => i a (Finset.mem_union_left _ v))]
    simp

variable {r s : Incidence X J Θ} {d d' : ℕ}
/-- Single local incidence lemma. -/
def LocalCodimension (ν : X→Submodule ℝ Θ) (d : ℕ) (r : Incidence X J Θ) :=
  ∀j θ x, r j θ x →
    ∃ (M : Type) (_ : NormedAddCommGroup M) (_ : NormedSpace ℝ M) (_ : FiniteDimensional ℝ M),
    ∃f : J×Θ→M, d ≤ finrank ℝ M ∧ IsCOneAt f (j, θ) ∧
     (∀ᶠ z in 𝓝 (j, θ), ∀y, r z.1 z.2 y → f z = 0) ∧ IndependentVariations ν (fiberDeriv f (j, θ)) x

omit [FiniteDimensional ℝ Θ] [FiniteDimensional ℝ J] [FiniteDimensional ℝ K] in
lemma LocalCodimension.both (h : LocalCodimension ν d r) (k : LocalCodimension ν d' s) :
    LocalCodimension ν (d+d') (r.both s) := by
 rintro j θ x ⟨y, z, f, g, l, rfl⟩
 obtain ⟨M, _, _, _, f, e, y', u, t⟩ := h _ _ _ f
 obtain ⟨N, _, _, _, g, n, o, p, q⟩ := k _ _ _ g
 refine ⟨M×N,inferInstance,inferInstance,inferInstance,_,by rw [finrank_prod]; exact Nat.add_le_add e n,
    y'.prodMk o, (u.and p).mono ?_, ?_⟩
 · rintro v ⟨a, c⟩ w ⟨u, x, b, d, _⟩
   exact Prod.ext (a _ b) (c _ d)
 · have b := (hasFiberDeriv (y'.differentiableAt one_ne_zero)).prodMk
               (hasFiberDeriv (o.differentiableAt one_ne_zero))
   unfold fiberDeriv;rw [b.fderiv]
   exact t.and q l

omit [FiniteDimensional ℝ Θ] [FiniteDimensional ℝ J] [FiniteDimensional ℝ K] in
lemma LocalCodimension.along_le (p : K→J) (hp : ContDiff ℝ 1 p) (h : LocalCodimension ν d r)
  (g : d' ≤ d) :
    LocalCodimension ν d' (r.along p) := by
 intro k θ x e
 obtain ⟨M, _, _, _, f, u, n, v, w⟩ := h _ _ _ e
 have a : IsCOneAt (fun t : K×Θ => (p t.1, t.2)) (k, θ) :=
   (hp.comp contDiff_fst).contDiffAt.prodMk contDiffAt_snd
 exact ⟨M, _, _, inferInstance, _, g.trans u, n.comp (k, θ) a, a.continuousAt.eventually v, w⟩

lemma LocalCodimension.lowerDimensional (h : LocalCodimension ν d r) (g : finrank ℝ J < d) :
    LowerDimensional (r.exceptionalSet) := by
 let T:Set (J×Θ):={z|∃x, r z.1 z.2 x ∧ x.card≤8}
 refine LowerDimensional.mono (LowerDimensional.of_local (B := T) ?_) ?_
 · rintro ⟨j, θ⟩ ⟨x, s, b⟩
   obtain ⟨M, _, _, _, f, u, n, v, w⟩ := h _ _ _ s
   apply LowerDimensional.here f n _ _ (g.trans_le u)
   · refine v.mono ?_
     rintro _ h ⟨y, a, _⟩
     exact (h _ a).trans (v.self_of_nhds _ s).symm
   · rw [fiberDeriv_eq (n.differentiableAt one_ne_zero)] at w
     intro m
     obtain ⟨y, _, r⟩ := w.surjective_fixing ∅ disjoint_bot_right (by simpa) m
     exact ⟨_, r⟩
 · rintro _ ⟨j, x, m, n⟩
   exact ⟨(j, _), ⟨x, m, n⟩, rfl⟩

inductive CodimensionBound (ν : X→Submodule ℝ Θ) (d : ℕ) : Incidence X J Θ→Prop
 | project {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
     {r : Incidence X (J×E) Θ} (b : LocalCodimension ν (d+finrank ℝ E) r) : CodimensionBound ν d r.proj
 | countableCover {ι:Type} [Countable ι] {P:ι→Incidence X J Θ} (l:∀i,CodimensionBound ν d (P i))
     {r : Incidence X J Θ} (i : ∀j θ x, r j θ x→∃i, P i j θ x) : CodimensionBound ν d r

namespace CodimensionBound

lemma lowerDimensional (h : CodimensionBound ν d r) (g : finrank ℝ J < d) :
    LowerDimensional r.exceptionalSet := by
 induction h with
 | project v =>
   apply (v.lowerDimensional (by rw [finrank_prod];omega)).mono
   rintro _ ⟨j, x, ⟨e, u⟩, w⟩;exact ⟨(j, e), _, u, w⟩
 | countableCover v sub ih =>
    apply (LowerDimensional.all ih).mono
    rintro _ ⟨j, x, f, w⟩;obtain ⟨i, s⟩ := sub _ _ _ f
    exact mem_iUnion.mpr ⟨i, j, x, s, w⟩

omit [FiniteDimensional ℝ Θ] [FiniteDimensional ℝ J]
lemma mono (h : CodimensionBound ν d r) (i : ∀j θ x, s j θ x→ r j θ x) : CodimensionBound ν d s :=
 countableCover (ι := Unit) (P := fun _ => r) (fun _ => h) (fun _ _ _ f => ⟨(), i _ _ _ f⟩)

lemma alt (h : CodimensionBound ν d r) (k : CodimensionBound ν d s) :
    CodimensionBound ν d (r.alt s) :=
 countableCover (ι := Bool) (P := fun t => if t then r else s)
   (fun t => by cases t; exact k; exact h)
   (fun _ _ _ e => e.elim (fun a => ⟨true, a⟩) (fun b => ⟨false, b⟩))

omit [FiniteDimensional ℝ K] in
lemma along (p : K→J) (hp : ContDiff ℝ 1 p) (h : CodimensionBound ν d r) :
    CodimensionBound ν d (r.along p) := by
 induction h with
 | project v=> exact project (v.along_le (fun z=>(p z.1,z.2))
    ((hp.comp contDiff_fst).prodMk contDiff_snd) le_rfl)
 | countableCover _ s ih => exact countableCover ih (fun _ _ _ m=> s _ _ _ m)

lemma down (h : CodimensionBound ν d r) (e : d' ≤ d) : CodimensionBound ν d' r := by
 induction h with
 | project v=>exact project (v.along_le id contDiff_id (by gcongr))
 | countableCover _ s ih=>exact countableCover ih s

lemma proj {r : Incidence X (J×K) Θ} (h : CodimensionBound ν d r) (s : d'+finrank ℝ K ≤ d) :
 CodimensionBound ν d' r.proj := by
 induction h with
 | @project U _ _ _ f h =>
   apply (project (E:=K×U) <| h.along_le (K:=J×(K×U)) (fun z=> ((z.1,z.2.1),z.2.2)) (by fun_prop)
       (by rw [finrank_prod];omega)).mono
   rintro j θ x ⟨k, e, u⟩; exact ⟨(k, e), u⟩
 | countableCover _ i ih =>
    apply countableCover ih; rintro j θ x ⟨k, u⟩; obtain ⟨a, b⟩ := i _ _ _ u; exact ⟨a, k, b⟩

lemma both (h : CodimensionBound ν d r) (k : CodimensionBound ν d' s) :
 CodimensionBound ν (d+d') (r.both s) := by
 induction h with
 | @project U _ _ _ f h=>
   induction k with
   | @project S _ _ _ t k=>
     have a := h.along_le (fun z : J×(U×S) => (z.1, z.2.1)) (by fun_prop) le_rfl
     have b := k.along_le (fun z : J×(U×S) => (z.1, z.2.2)) (by fun_prop) le_rfl
     apply (project ((a.both b).along_le id contDiff_id
       (show d+d'+finrank ℝ (U×S) ≤ _ by rw [finrank_prod];omega))).mono
     rintro j θ w ⟨x, y, ⟨u, r⟩, ⟨v, s⟩, z, p⟩
     exact ⟨(u, v), _, _, r, s, z, p⟩
   | countableCover _ i ih =>
     apply countableCover ih
     rintro j θ w ⟨x, y, u, v, z, p⟩; obtain ⟨a, b⟩ := i _ _ _ v; exact ⟨a, x, y, u, b, z, p⟩
 | countableCover _ i ih =>
   apply countableCover ih
   rintro j θ w ⟨x, y, u, v, z, p⟩; obtain ⟨a, b⟩ := i _ _ _ u; exact ⟨a, x, y, b, v, z, p⟩

end CodimensionBound

omit [FiniteDimensional ℝ Θ] [FiniteDimensional ℝ J] in
lemma LocalCodimension.codimensionBound (h : LocalCodimension ν d r) : CodimensionBound ν d r := by
 let E := Fin 0 → ℝ
 apply (CodimensionBound.project (h.along_le (Prod.fst : J×E→J) contDiff_fst
    (show d+finrank ℝ E≤d by simp [E]))).mono
 exact fun j θ x z => ⟨0, z⟩

end GenericProjection

end

end OAI.Geometry.Skein.Projection
