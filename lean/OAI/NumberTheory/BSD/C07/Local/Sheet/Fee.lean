module

public import OAI.NumberTheory.BSD.C07.Local.Sheet.Cover
public import OAI.NumberTheory.BSD.C07.Local.Sheet.Faces
import OAI.NumberTheory.BSD.C12.Test.Sum
import OAI.NumberTheory.BSD.C12.Test.SumBase

/-!
# Paying for a projector

Paid charges (ambient minus through) are PSD, additive on sums of
orthogonal gates. Also packing inequality.
-/

-- Local workaround to avoid costly instance searches over Kalg.
attribute [-instance] IntermediateField.instModuleSubtypeMem
  IntermediateField.instSMulSubtypeMem Subsemiring.instModuleSubtypeMem

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C07.Local

open RankCircuits.EC (Geo)

namespace Sheet

open ShaFiniteness Stage Obj

variable {E : Geo} {C : Stage} {g g' : Grid E} {X Y : Sheet C}
variable {ι : Type} {A : ι → Sheet C}

section
variable {k : C.Scalars Kalg}
variable {F G : LexMod (widthChart E g.J) C} {D : ι → LexMod (widthChart E g.J) C}

private theorem model_prod (h : Model g X k F) (h' : Model g Y k G) :
    Model g (X.prod Y) k (F.prod G) where
  linear := h.linear.prod h'.linear
  good := h.good.prod h'.good
  iso := ⟨h.iso.some.prod h'.iso.some⟩

private theorem model_pi [Finite ι] (h : ∀ i, Model g (A i) k (D i)) :
    Model g (pi A) k (LexMod.pi D) where
  linear := .pi fun i => (h i).linear
  good := .pi .zero fun i => (h i).good
  iso := ⟨IsoOn.pi fun i => (h i).iso.some⟩

end

variable [ChorusAPI] [MarkAPI]
variable {U : X.Part} {p q r : X.End}

section
variable {k : C.Scalars Kalg}

theorem Valid.prod (h : X.Valid g k) (h' : Y.Valid g k) :
    (X.prod Y).Valid g k :=
  (model_prod h.model h'.model).valid

theorem Valid.pi [Finite ι] (h : ∀ i, (A i).Valid g k) :
    (pi A).Valid g k :=
  (model_pi fun i => (h i).model).valid

theorem GoodCut.through (hu : X.GoodCut g k U) (hv : X.Valid g k) (hp : X.Gate g U p) :
    X.GoodCut g k (X.through U p) :=
  ⟨hu.stable.through hp, valid_cut_through hu.stable hp (hu.child.prod hv)⟩

end

variable [C.Tensor] [C.TensorFlat] [C.TensorVol] [Probes.API] [Probes.ShortAPI]
variable {d : Gauge E C} {L M : QPair} [Fintype ι]

theorem Valid.charge_prod (h : X.Valid g d.r) (h' : Y.Valid g d.r) :
    (X.prod Y).charge d g = X.charge d g + Y.charge d g := by
  have m := model_prod h.model h'.model
  rw [m.charge, d.good.H_prod m.regular]
  rfl

theorem Valid.charge_pi (h : ∀ i, (A i).Valid g d.r) :
    (Sheet.pi A).charge d g = ∑ i, (A i).charge d g := by
  have m := model_pi fun i => (h i).model
  rw [m.charge, d.good.H_pi m.regular, Finset.sum_apply]
  rfl

theorem HC.prod (h : X.HC d g L) (h' : Y.HC d g M) :
    (X.prod Y).HC d g (L + M) :=
  ⟨h.valid.prod h'.valid, by rw [h.valid.charge_prod h'.valid]; exact h.matchOn.add h'.matchOn⟩

theorem HC.pi {K : ι → QPair} (h : ∀ i, (A i).HC d g (K i)) :
    (pi A).HC d g (∑ i, K i) := by
  have v i := (h i).valid
  exact ⟨.pi v, by rw [Valid.charge_pi v]; exact .sum (fun i => (h i).matchOn) _⟩

def pay (X : Sheet C) (d : Gauge E C) (g : Grid E) (U : X.Part) (p : X.End) : QPair :=
  X.charge d g - (X.cut (X.through U p)).charge d g

omit [Probes.API] in
theorem pay_pos (hv : X.Valid g d.r) (hu : X.GoodCut g d.r U) (hp : X.Gate g U p) :
    (X.pay d g U p).Pos :=
  let t := hu.through hv hp
  t.child.diff_pos hv t.stable.incl t.stable.mono_incl

theorem pay_add (hv : X.Valid g d.r) (hu : X.GoodCut g d.r U)
    (hp : X.Gate g U p) (hq : X.Gate g U q) (hr : X.Gate g U r)
    (add : ∀ {a}, g.Live a → r a = p a + q a)
    (pq : ∀ {a}, g.Live a → p a ∘ₒ q a = 0)
    (qp : ∀ {a}, g.Live a → q a ∘ₒ p a = 0) :
    X.pay d g U r = X.pay d g U p + X.pay d g U q := by
  have e := (through_add hu.stable hp hq hr add pq qp).some
  have vp := (hu.through hv hp).child
  have vq := (hu.through hv hq).child
  have vr := (hu.through hv hr).child
  have t := (vr.prod hv).iso_charge e
  rw [vr.charge_prod hv, vp.charge_prod vq] at t
  unfold pay
  rw [sub_add_sub_comm, ← t, add_sub_add_right_eq_sub]

omit [ChorusAPI] [MarkAPI] [C.TensorFlat] [C.TensorVol] [Probes.API] [Probes.ShortAPI] in
theorem pay_match (h : X.HC d g L) (k : (X.cut (X.through U p)).HC d g M) :
    Match g.J (X.pay d g U p) (L - M) :=
  h.matchOn.sub k.matchOn

private theorem pack_pos
    (V : ι → X.Part) (hv : X.Valid g d.r) (hu : ∀ τ, X.GoodCut g d.r (V τ))
    (detect : ∀ {a}, g.Live a → ∀ x : X.obj a, (∀ τ, x ∈ V τ a) → x = 0)
    (hp : ∀ τ, X.Gate g (V τ) p)
    (hy : Y.Valid g d.r) (f : MapOn g Y X) (mono : f.Mono)
    (fixed : ∀ {a} (ha : g.Live a) (y : Y.obj a), p a (f.hom ha y) = f.hom ha y) :
    ((∑ τ, X.pay d g (V τ) p) - Y.charge d g).Pos := by
  obtain ⟨t,ht⟩ := pack V (fun τ => (hu τ).stable) detect hp f mono fixed
  have v₁ τ := ((hu τ).through hv (hp τ)).child
  have v₂ (_ : ι) := hv
  have h := (hy.prod (.pi v₁)).diff_pos (.pi v₂) t ht
  rw [Valid.charge_pi v₂, hy.charge_prod (.pi v₁), Valid.charge_pi v₁] at h
  unfold pay
  rwa [Finset.sum_sub_distrib, sub_sub, add_comm _ (Y.charge d g)]

variable [AG.stage.GradeAPI] [AG.EncodeAPI] [Probes.SubstAPI]

theorem pay_face (hv : X.Valid g d.r) (hu : X.GoodCut g d.r U) (hp : X.Gate g U p)
    (f : g'.Face g) :
    Match g'.J (X.pay d g U p) (X.pay d g' U p) :=
  (pay_match (hv.face f) ((hu.through hv hp).child.face f)).symm

theorem pack_face (sub : g'.Face g)
    (V : ι → X.Part) (hv : X.Valid g d.r) (hu : ∀ τ, X.GoodCut g d.r (V τ))
    (detect : ∀ {a}, g'.Live a → ∀ x : X.obj a, (∀ τ, x ∈ V τ a) → x = 0)
    (hp : ∀ τ, X.Gate g (V τ) p)
    (hy : Y.HC d g' L) (f : MapOn g' Y X) (mono : f.Mono)
    (fixed : ∀ {a} (ha : g'.Live a) (y : Y.obj a), p a (f.hom ha y) = f.hom ha y)
    {x : QRow} (hx : x.support ⊆ g'.J) :
    L.diag x ≤ (∑ τ, X.pay d g (V τ) p).diag x := by
  have m := Match.sum (fun τ => pay_face hv (hu τ) (hp τ) sub) Finset.univ
  rw [m.diag hx, ← hy.matchOn.diag hx]
  apply sub_nonneg.mp
  have := pack_pos V (hv.mono sub.sub) (fun τ => (hu τ).mono sub.sub) detect
    (fun τ => (hp τ).mono sub.sub) hy.valid f mono fixed x
  simpa only [QPair.diag, QPair.sub_apply, Quaternion.re_sub] using this

end Sheet
end OAI.NumberTheory.BSD.C07.Local
