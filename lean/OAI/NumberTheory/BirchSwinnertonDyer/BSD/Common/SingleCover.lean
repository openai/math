module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Recipe
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AffineFunc

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

open AlgebraicGeometry CategoryTheory
set_option autoImplicit false

/-! ## Single affine fpqc covers

For quasi-compact separated X, there is a single affine point `p`
through which all points factor after faithfully flat extension.
A second affine point `q` witnesses all pairs of factorizations.
Thus sections of any line are computed by a single equalizer
condition. We package this data in `X.SingleCover`, also giving
its behavior under base change. -/

variable {R : Type} [CommRing R]
namespace Sch

variable {X : Sch R}

namespace Arg

def Covers (p : X.Arg) : Prop :=
  ∀ a : X.Arg, ∃ (r : X.Arg) (i : a ⟶ r), i.FF ∧ Nonempty (p ⟶ r)

@[instance_reducible] def Covers.ctx {p : X.Arg} (hp : p.Covers) : Ctx X where
  obj a := p ⟶ a
  map i j := j ≫ i
  map_id _ := rfl
  map_map _ _ _ := rfl
  cover := hp

lemma Covers.ff {p q : X.Arg} (hp : p.Covers) {i : p ⟶ q} (hi : i.FF) : q.Covers := by
  intro a
  obtain ⟨r,b,hb,⟨c⟩⟩ := hp a
  obtain ⟨s,d,e,he,_⟩ := ff_square hi c
  exact ⟨s,b ≫ e,ff_comp hb he,⟨d⟩⟩

lemma covers_of_epi {p : X.Arg} (h : FpqcEpi (X.ofPt p.x)) : p.Covers := by
  intro a
  obtain ⟨_,_,i,hi,b,e⟩ := h a.x
  exact ⟨_,a.to (.of i),hi,⟨⟨⟨b.val,b.property⟩,e⟩⟩⟩

lemma exists_covers (X : Sch R) [QuasiCompact X.scheme.hom] : ∃ p : X.Arg, p.Covers := by
  have := QuasiCompact.compactSpace_of_compactSpace X.scheme.hom
  obtain ⟨A,p,h,k⟩ := LocalLift.refine_affine (@Smooth)
    (𝟙 X.scheme.left) inferInstance (.inl inferInstance)
  rw [Category.comp_id] at h k
  obtain ⟨a,x,e⟩ := X.exists_probe p
  rw [← e] at h k
  have := (prop_probe_iff (@Smooth) x).mp h
  have := (prop_probe_iff (@Surjective) x).mp k
  exact ⟨.of x,covers_of_epi (fpqcEpi_smooth _)⟩

end Arg

lemma PtPullback.aff_of_sep [IsSeparated X.scheme.hom]
    {Y Z W : Sch R} [Y.Aff] [Z.Aff]
    {p : W ⟶ Y} {q : W ⟶ Z} {u : Y ⟶ X} {v : Z ⟶ X}
    (h : PtPullback p q u v) : W.Aff := by
  have := Aff.scheme (X := Y)
  have := Aff.scheme (X := Z)
  have : IsAffineHom q.scheme.left :=
    MorphismProperty.of_isPullback (P := @IsAffineHom) h.scheme
      (IsAffineHom.of_comp _ X.scheme.hom)
  exact ⟨isAffine_of_isAffineHom q.scheme.left⟩

structure SingleCover (X : Sch R) where
  p : X.Arg
  q : X.Arg
  i : p ⟶ q
  j : p ⟶ q
  covers : p.Covers
  overlap {r : X.Arg} (a b : p ⟶ r) : ∃ k : q ⟶ r, i ≫ k = a ∧ j ≫ k = b

namespace SingleCover

theorem exists_ctx [QuasiCompact X.scheme.hom] [IsSeparated X.scheme.hom] (C : Ctx X) :
    ∃ H : SingleCover X, Nonempty (C H.p) := by
  obtain ⟨p₀,h₀⟩ := Arg.exists_covers X
  obtain ⟨p,k,hk,hp⟩ := C.cover p₀
  let f := X.ofPt p.x
  let V := fiberProd f f
  have : V.Aff := (fiberSquare f f).aff_of_sep
  let z := V.gpt
  let q := Arg.of (f.app _ z.val.1)
  let i : p ⟶ q := Arg.hom _ z.val.1.property rfl
  let j : p ⟶ q := Arg.hom _ z.val.2.property z.property.symm
  refine ⟨⟨p,q,i,j,h₀.ff hk,?_⟩,hp⟩
  intro r a b
  let w : V.pt r.ι :=
    ⟨(⟨a.φ,a.base.w⟩, ⟨b.φ,b.base.w⟩), a.comm.trans b.comm.symm⟩
  have e₁ : (V.eval w).comp i.φ = a.φ :=
    congrArg (fun t => t.val.1.val) (map_eval_gpt w)
  have e₂ : (V.eval w).comp j.φ = b.φ :=
    congrArg (fun t => t.val.2.val) (map_eval_gpt w)
  exact ⟨Arg.factor i a _ e₁, Arg.hom_ext e₁, Arg.hom_ext e₂⟩

theorem nonempty (X : Sch R) [QuasiCompact X.scheme.hom] [IsSeparated X.scheme.hom] :
    Nonempty (SingleCover X) :=
  (exists_ctx (.unit X)).nonempty

variable (H : SingleCover X)
variable {L : LineBundle X}

lemma section_ext {s t : L.Section} (e : s.atArg H.p = t.atArg H.p) : s = t :=
  H.covers.ctx.section_ext fun _ i => by rw [← s.transport i, ← t.transport i, e]

lemma section_desc {v : L.modAt H.p} (e : L.transport H.i v = L.transport H.j v) :
    ∃ s : L.Section, s.atArg H.p = v := by
  obtain ⟨s,h⟩ := H.covers.ctx.section_desc (fun _ a => L.transport a v)
    (fun i a => L.transport_transport a i v)
    (fun _ a b => by
      obtain ⟨k,rfl,rfl⟩ := H.overlap a b
      rw [← L.transport_transport, ← L.transport_transport, e])
  exact ⟨s,(h _ (𝟙 H.p)).trans (L.transport_id v)⟩

lemma isFrame {s : L.Section} (h : (L.modAt H.p).IsFrame (s.atArg H.p)) : s.IsFrame :=
  H.covers.ctx.isFrame s fun _ i => by
    rw [← s.transport i]
    exact (L.transport i).isFrame h

lemma trivial {v : (L.modAt H.p).Frame}
    (e : (L.transport H.i).frame v = (L.transport H.j).frame v) :
    L.cl = 0 := by
  obtain ⟨s,r⟩ := H.section_desc (v := v.val) (congrArg LineMod.Frame.val e)
  exact (H.isFrame (s:=s) (by rw [r]; exact v.spans)).trivialize.cl

lemma func_desc {x : H.p} (e : H.i.φ x = H.j.φ x) : ∃ f : X.Func, H.p.eval f = x := by
  obtain ⟨f,h⟩ := H.covers.ctx.func_desc (fun _ a => Arg.Hom.φ a x)
    (fun _ _ => rfl) (fun _ a b => by
      obtain ⟨k,rfl,rfl⟩ := H.overlap a b
      exact congrArg k.φ e)
  exact ⟨f,h _ (𝟙 H.p)⟩

end SingleCover
end Sch

/-! ### Base change of the cover -/

open TensorProduct

/-- Intended as local instance on abstract test rings only. -/
abbrev Test.algebra (S : Test R) : Algebra R S := S.ι.toAlgebra

attribute [local instance] Test.algebra

variable {S T : Test R}

namespace Test

def Hom.alg (i : S ⟶ T) : S →ₐ[R] T :=
  { i.φ with commutes' := DFunLike.congr_fun i.w }

/-- Tensor of tests. -/
abbrev tensor (S U : Test R) : Test S := of (algebraMap S (S ⊗[R] U))

def includeRight (S U : Test R) : U ⟶ S.under (S.tensor U) :=
  ⟨Algebra.TensorProduct.includeRight.toRingHom,
    RingHom.ext fun x => (Algebra.TensorProduct.includeRight (A := S) (B := U)).commutes x⟩

theorem exists_tensorLift {U : Test R} {V : Test S} (i : U ⟶ S.under V) :
    ∃ j : S.tensor U ⟶ V, S.includeRight U ≫ S.underMap j = i := by
  let f := Algebra.TensorProduct.lift (S.to V).alg i.alg (fun _ _ => Commute.all ..)
  have h (x : S) (y : U) : f (x ⊗ₜ[R] y) = V.ι x * i.φ y := by
    unfold f
    rw [Algebra.TensorProduct.lift_tmul]
    rfl
  have e : f.toRingHom.comp (S.tensor U).ι = V.ι := RingHom.ext fun x => (h x 1).trans (by simp)
  exact ⟨⟨f.toRingHom,e⟩,hom_ext (RingHom.ext fun y => (h 1 y).trans (by simp))⟩

end Test

namespace Sch

variable {X : Sch R}
namespace Arg

variable {p q : X.Arg}

abbrev bc (p : X.Arg) (S : Test R) : (X.bc S.ι).Arg :=
  ⟨S.tensor p.S, X.mapT (S.includeRight p.S) p.x⟩

def includeRight (p : X.Arg) (S : Test R) : p ⟶ (p.bc S).unbc S.ι :=
  ⟨S.includeRight p.S,rfl⟩

variable {a : (X.bc S.ι).Arg}

theorem exists_bc_lift (i : p ⟶ a.unbc S.ι) :
    ∃ j : p.bc S ⟶ a, p.includeRight S ≫ j.unbc = i := by
  obtain ⟨j,e⟩ := Test.exists_tensorLift (S := S) (V := a.S) i.base
  refine ⟨⟨j,?_⟩, hom_ext (congrArg Test.Hom.φ e)⟩
  change X.mapT (S.underMap j) (X.mapT _ _) = _
  rw [X.mapT_mapT,e]
  exact i.comm

lemma bc_ext {i j : p.bc S ⟶ a}
    (e : p.includeRight S ≫ i.unbc = p.includeRight S ≫ j.unbc) :
    i = j := hom_ext (Algebra.TensorProduct.ringHom_ext (i.base.w.trans j.base.w.symm)
      (congrArg Hom.φ e))

def Hom.bc (i : p ⟶ q) (S : Test R) : p.bc S ⟶ q.bc S :=
  (exists_bc_lift (i ≫ q.includeRight S)).choose

lemma includeRight_bc (i : p ⟶ q) :
    p.includeRight S ≫ (i.bc S).unbc = i ≫ q.includeRight S :=
  (exists_bc_lift _).choose_spec

lemma bc_tmul (i : p ⟶ q) (x : S) (y : p) :
    (i.bc S).φ (x ⊗ₜ[R] y) = x ⊗ₜ[R] (i.φ y) := by
  have e : ∀ (p : X.Arg) (y : p),
      x ⊗ₜ[R] y = (p.bc S).ι x * (p.includeRight S).φ y := by
    intro t y
    change _ = (x ⊗ₜ[R] 1) * (1 ⊗ₜ[R] y)
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  rw [e,e,map_mul]
  exact congrArg₂ (· * ·) (DFunLike.congr_fun (i.bc S).base.w x)
    (congrArg (fun j => Hom.φ j y) (includeRight_bc i))

lemma Covers.bc (hp : p.Covers) (S : Test R) : (p.bc S).Covers := by
  intro a
  obtain ⟨T,h,⟨i⟩⟩ := hp.ctx.cover_under (a.unbc S.ι)
  obtain ⟨j,_⟩ := exists_bc_lift (a := a.under T) i
  exact ⟨_,a.to T,h,⟨j⟩⟩

lemma bc_factor {i : p ⟶ q} {k : q.bc S ⟶ a} {v : p.bc S ⟶ a}
    (h : i ≫ q.includeRight S ≫ k.unbc = p.includeRight S ≫ v.unbc) :
    i.bc S ≫ k = v := bc_ext <| (congrArg (· ≫ k.unbc) (includeRight_bc i)).trans h

end Arg

@[instance_reducible] def SingleCover.bc (H : SingleCover X) (S : Test R) :
    SingleCover (X.bc S.ι) where
  p := H.p.bc S
  q := H.q.bc S
  i := H.i.bc S
  j := H.j.bc S
  covers := H.covers.bc S
  overlap a b := by
    obtain ⟨k,e,d⟩ := H.overlap (H.p.includeRight S ≫ a.unbc)
      (H.p.includeRight S ≫ b.unbc)
    obtain ⟨l,rfl⟩ := Arg.exists_bc_lift k
    exact ⟨l,Arg.bc_factor e, Arg.bc_factor d⟩

end Sch
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
