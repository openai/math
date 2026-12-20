module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceDeformation.Hull
public import OAI.AlgebraicGeometry.FunctionFieldBSD.IntersectionTheory.Marked

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory Limits OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD

namespace Deformation

variable {k : Type} [Field k] {B C : Base k}

namespace Base

open Scheme.Hom

lemma rdim (B : Base k) : ∀ x, B.β.rdim x = 1 :=
  (smoothOfRelativeDimension_iff_rdim.mp B.relative_dim).2

lemma smooth_open (B : Base k) (V : B.S.Opens) :
    SmoothOfRelativeDimension 1 (V.ι ≫ B.β) := by
  rw [smoothOfRelativeDimension_iff_rdim]
  exact ⟨inferInstance,fun x => by rw [rdim_comp,B.rdim,rdim_of_etale,zero_add]⟩

namespace Place

variable (p : B.Place)

lemma apply (x : Sp k) : p.o x = p.point := congrArg p.o (Subsingleton.elim ..)

lemma lift_open {U : B.S.Opens} (h : p.point ∈ U) : ∃ b, b ≫ U.ι = p.o := by
  refine ⟨_,IsOpenImmersion.lift_fac _ _ ?_⟩
  rw [U.range_ι]
  rintro _ ⟨z,rfl⟩
  rwa [p.apply]

lemma parameter {U : B.S.Opens} (h : p.point ∈ U) :
    ∃ (V : B.S.Opens) (b : Sp k ⟶ V) (τ : V.toScheme.Raw), V ≤ U ∧ IsAffineOpen V ∧
      b ≫ V.ι = p.o ∧ (1 : V.toScheme.Line).Reg τ ∧
      (∀ z, IsRegular (τ z)) ∧ b.IsHypersurface τ := by
  obtain ⟨L,s,reg,rs,hyp⟩ := cut_section B.rdim p.eq
  obtain ⟨V,a,v,l,iso⟩ := B.frame (Set.finite_singleton _) (Set.singleton_subset_iff.mpr h) L
  obtain ⟨b,w⟩ := p.lift_open (v rfl)
  obtain ⟨u,hu⟩ := Sprout.frame iso
  refine ⟨V,b,V.ι.rawMap s * (u⁻¹).val, l,a,w, ?_, ?_, ?_⟩
  · simpa using (reg.pull V.ι).mul hu.inv
  · exact fun z => (V.ι.regular_rawMap_of_flat rs z).mul ((u⁻¹).isUnit.apply z).isRegular
  · exact (hyp.factor w).of_mul_unit u.isUnit.apply (by rw [mul_assoc, Units.inv_mul, mul_one])

end Place
end Base

variable {d : ℕ} {P : Panel k d} {M : Family B.S d}

/-- Path with expression as base change, and étale base map to an auxiliary curve. -/
structure Route (M : Family B.S d) (P : Panel k d)
    (u : C.S ⟶ B.S) (p : C.Place) where
  R : P.Path
  a : R.B ⟶ C.S
  et : Etale a
  β : a ≫ C.β = R.β
  point : R.b ≫ a = p.o
  i : R.X ⟶ M.X
  pb : IsPullback i R.π M.s (a ≫ u)
  paint : M.Painted R.F i

lemma Family.Dock.route (dock : Dock B M P)
    (u : C.S ⟶ B.S) (p : C.Place) (w : p.o ≫ u = dock.o.o)
    {U : B.S.Opens} (hu : dock.o.point ∈ U) :
    ∃ R : Route M P u p, ∀ x, (R.a ≫ u) x ∈ U := by
  have e : u p.point = dock.o.point :=
    congrArg (fun f : Sp k ⟶ B.S => f (IsLocalRing.closedPoint k)) w
  obtain ⟨V,b,τ,hV,affine,q,reg,rτ,hyp⟩ := p.parameter
    (U := u ⁻¹ᵁ (U ⊓ M.ink.good)) (show u p.point ∈ U ∧ _ by rw [e]; exact ⟨hu,dock.good⟩)
  obtain ⟨X,i,s,F,pb,pr,split,paint⟩ := M.painted_bc (V.ι ≫ u)
    ((M.ink.pull_eq_one _).mpr fun z => (hV z.prop).2)
  have e' : b ≫ V.ι ≫ u = dock.o.o := by rw [← Category.assoc,q,w]
  obtain ⟨j,j₁,j₂⟩ := pb.exists_lift dock.i (P.π ≫ b) (by rw [Category.assoc,e',dock.pb.w])
  let R : P.Path := {
    B := V
    β := V.ι ≫ C.β
    affine := affine
    smooth := C.smooth_open V
    τ := τ
    reg_τ := reg
    regular_τ := rτ
    b := b
    b_β := by rw [← Category.assoc,q,p.eq]
    hyp_b := hyp
    X := X
    π := s
    F := F
    split := split
    proper := pr
    i := j
    special := .of_right (by rw [j₁,e']; exact dock.pb) j₂ pb
    pull_i := (paint.pull j).unique (by rw [j₁]; exact dock.painted) }
  exact ⟨⟨R,V.ι,(inferInstance : Etale V.ι),rfl,q,i,pb,paint⟩,
    fun (z : V) => (hV z.prop).1⟩

end Deformation
end OAI.AlgebraicGeometry.FunctionFieldBSD
