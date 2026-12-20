module

public import OAI.NumberTheory.BSD.C07.Local.Cube.Panel
import OAI.NumberTheory.BSD.Cat.TensorBasic

/-!
# Packing two panels and identifying rotation
-/

-- Local workaround to avoid costly instance searches over Kalg.
attribute [-instance] IntermediateField.instModuleSubtypeMem
  IntermediateField.instSMulSubtypeMem Subsemiring.instModuleSubtypeMem

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C07.Local

open RankCircuits.EC (Geo)

open ShaFiniteness Stage Obj Sheet Set
open scoped Quaternion

variable {E : Geo} {C : Stage} [C.Tensor] [C.Full] {Y : Pole C}

/-- Shared background on a cube. -/
structure Loft (y x z : Axis) (L R : Lamp Y) (Z : Sheet C)
    (d : Gauge E C) (g : Grid E) (H : QPair) : Prop where
  scope : g.J = {y,x,z}
  yx : y ≠ x
  yz : y ≠ z
  left : Shines y L g
  right : Shines y R g
  comm {a} (ha : g.Live a) : (L (a y)).Comm (R (a y))
  roof : g.On {x,z} (fun t => Z.HC d t H)

/-- Data for each offset. -/
structure Crate (y x z : Axis) (L R : Lamp Y) (Z : Sheet C)
    (d : Gauge E C) (g : Grid E) (U : (hall y Y Z).Part) : Prop where
  lo : Panels y Z x d U L g
  hi : Panels y Z z d U R g

section Operators

variable (y : Axis) (Z : Sheet C) (L R : Lamp Y)

def rect (s t : Set Phase) : (hall y Y Z).End :=
  fun a => ((L (a y)).proj s ∘ₒ (R (a y)).proj t) ⊗ₕ (Z.obj a).id

theorem rect_univ_right (s) :
    rect y Z L R s univ = prism y Z L s := by
  funext a
  rw [rect, Label.proj_univ]; rfl

theorem rect_univ_left (t) :
    rect y Z L R univ t = prism y Z R t := by
  funext a
  rw [rect, Label.proj_univ]; rfl

theorem rect_comp (s t a) :
    rect y Z L R s t a = prism y Z L s a ∘ₒ prism y Z R t a := by
  rw [rect, prism, prism, Hom.tens_comp_tens, Hom.id_comp]

omit [C.Tensor] in
private theorem pair_proj {V : C.Obj} {l r : Label V.Cut Phase} (h : l.Comm r)
    {s t} (hs : MeasurableSet s) (ht : MeasurableSet t) :
    (l.pair r).proj (s ×ˢ t) = l.proj s ∘ₒ r.proj t := by
  rw [Label.proj, h.cell_prod hs ht, (h s t).proj_meet]
  rfl

def bill (d : Gauge E C) (g : Grid E) (U : (hall y Y Z).Part) (s t : Set Phase) :=
  (hall y Y Z).pay d g U (rect y Z L R s t)

end Operators

variable {y x z : Axis} {Z : Sheet C} {L R : Lamp Y}
variable {d : Gauge E C} {g : Grid E} {H : QPair} {U : (hall y Y Z).Part}

namespace Loft

variable (h : Loft y x z L R Z d g H)
include h

private theorem off {g' : Grid E} (e : g'.J = {x,z}) : y ∉ g'.J := by
  simp [e, h.yx, h.yz]

theorem rect_proj {s t} (hs : MeasurableSet s) (ht : MeasurableSet t)
    {a} (ha : g.Live a) :
    rect y Z L R s t a =
      ((L (a y)).pair (R (a y))).proj (s ×ˢ t) ⊗ₕ (Z.obj a).id := by
  rw [pair_proj (h.comm ha) hs ht, rect]

theorem gate (u : Crate y x z L R Z d g U)
    {s t} (hs : MeasurableSet s) (ht : MeasurableSet t) :
    (hall y Y Z).Gate g U (rect y Z L R s t) := by
  have g₁ := u.lo.gate h.left hs
  have g₂ := u.hi.gate h.right ht
  constructor
  · intro i a b k m
    rw [rect_comp, rect_comp]
    exact (g₂.sq m).vert (g₁.sq m)
  · intro a ha v
    let p := rect y Z L R s t a
    have : p ∘ₒ p = p := by
      rw [show p = _ from h.rect_proj hs ht ha, Hom.tens_comp_tens, Hom.comp_id]
      exact congrArg (· ⊗ₕ (Z.obj a).id) (Cell.proj_sq _)
    exact DFunLike.congr_fun this v
  · intro a ha v hv
    rw [rect_comp]
    exact g₁.mem ha (g₂.mem ha hv)

private theorem orth {s t s' t'}
    (hs : MeasurableSet s) (ht : MeasurableSet t)
    (hs' : MeasurableSet s') (ht' : MeasurableSet t')
    (disj : Disjoint (s ×ˢ t) (s' ×ˢ t'))
    {a} (ha : g.Live a) :
    rect y Z L R s t a ∘ₒ rect y Z L R s' t' a = 0 := by
  rw [h.rect_proj hs ht ha, h.rect_proj hs' ht' ha, Hom.tens_comp_tens]
  let l := (L (a y)).pair (R (a y))
  have : l.proj (s ×ˢ t) ∘ₒ l.proj (s' ×ˢ t') = 0 :=
    (l.proj_inter (hs'.prod ht')).symm.trans (by rw [disj.inter_eq, Label.proj_empty])
  rw [this, Hom.zero_tens]

variable [C.TensorFlat] [ChorusAPI] [MarkAPI]

theorem valid (u : Crate y x z L R Z d g U) :
    (hall y Y Z).Valid g d.r := by
  refine Valid.triple h.scope
    (u.lo.imp (fun _ => Panel.valid)) (u.hi.imp (fun _ => Panel.valid)) ?_
  exact ⟨h.roof.subset, fun sl e =>
    valid_hall _ _ _ (h.off e) (h.roof.proof sl e).valid⟩

theorem cut (u : Crate y x z L R Z d g U) :
    (hall y Y Z).GoodCut g d.r U :=
  GoodCut.triple h.scope (h.valid u)
    (u.lo.imp (fun _ => Panel.cut)) (u.hi.imp (fun _ => Panel.cut))

variable [C.TensorVol] [Probes.API] [Probes.ShortAPI]

private theorem add (u : Crate y x z L R Z d g U)
    {s t s₁ t₁ s₂ t₂}
    (hs₁ : MeasurableSet s₁) (ht₁ : MeasurableSet t₁)
    (hs₂ : MeasurableSet s₂) (ht₂ : MeasurableSet t₂)
    (hs : MeasurableSet s) (ht : MeasurableSet t)
    (eq : s ×ˢ t = s₁ ×ˢ t₁ ∪ s₂ ×ˢ t₂)
    (disj : Disjoint (s₁ ×ˢ t₁) (s₂ ×ˢ t₂)) :
    bill y Z L R d g U s t =
      bill y Z L R d g U s₁ t₁ + bill y Z L R d g U s₂ t₂ := by
  refine pay_add (h.valid u) (h.cut u)
    (h.gate u hs₁ ht₁) (h.gate u hs₂ ht₂) (h.gate u hs ht) ?_
    (h.orth hs₁ ht₁ hs₂ ht₂ disj) (h.orth hs₂ ht₂ hs₁ ht₁ disj.symm)
  intro a ha
  rw [h.rect_proj hs ht ha, h.rect_proj hs₁ ht₁ ha, h.rect_proj hs₂ ht₂ ha, eq,
    Label.proj_union _ disj (hs₂.prod ht₂), Hom.add_tens]

variable [AG.stage.GradeAPI] [AG.EncodeAPI] [Probes.SubstAPI]

theorem prices (u : Crate y x z L R Z d g U) :
    Prices y x z (bill y Z L R d g U) where
  pos hs ht := pay_pos (h.valid u) (h.cut u) (h.gate u hs ht)
  add_left ht := ⟨fun hs hs' disj =>
    h.add u hs ht hs' ht (hs.union hs') ht (union_prod ..) (disj.set_prod_left _ _)⟩
  add_right hs := ⟨fun ht ht' disj =>
    h.add u hs ht hs ht' hs (ht.union ht') (prod_union ..) (disj.set_prod_right _ _)⟩
  marginX := by
    simp only [bill, rect_univ_right]
    exact u.lo.margin h.left (h.valid u) (h.cut u)
  marginZ := by
    unfold bill
    simp only [rect_univ_left]
    exact u.hi.margin h.right (h.valid u) (h.cut u)

variable {ι : Type} [Fintype ι] [Nonempty ι]

theorem rotate (pos : H.Pos) {c : ℍ} {p : ℝ} (mixed : Mixed x z p c H)
    {V : ι → (hall y Y Z).Part}
    (u : ∀ i, Crate y x z L R Z d g (V i))
    (detect : ∀ {a}, g.Live a → a y = g.o y →
      ∀ v : (hall y Y Z).obj a, (∀ i, v ∈ V i a) → v = 0) :
    Matches (L (g.o y)) (R (g.o y)) c p := by
  have prices := Prices.sum (fun i => h.prices (u i)) Finset.univ
  have comm := h.comm g.live_o
  refine prices.matches comm ?_ pos mixed
  intro s t hs ht l r
  let pair := (L (g.o y)).pair (R (g.o y))
  let D := pair.ev (s ×ˢ t)
  have hp :
      (L (g.o y)).proj s ∘ₒ (R (g.o y)).proj t = pair.proj (s ×ˢ t) :=
    (pair_proj comm hs ht).symm
  have fix : ((L (g.o y)).proj s ∘ₒ (R (g.o y)).proj t) ∘ₒ D.incl = D.incl := by
    rw [hp]
    exact (Cell.isProj _).comp_incl
  obtain ⟨g',sub,e⟩ := Grid.exists_face h.roof.subset
  have eq := congrFun sub.eq.symm y
  have hv := h.valid (u (Classical.arbitrary ι))
  have supp : (row x z l r).support ⊆ g'.J := e.symm ▸ supp_two ..
  have pack := pack_face sub V hv (fun i => h.cut (u i))
    (fun ha => detect (ha.mono sub.sub) ((ha.off (h.off e)).trans eq.symm))
    (fun i => h.gate (u i) hs ht)
    ((h.roof.proof sub.slice e).tens D.sub)
    (deposit y Y Z (h.off e) eq D.incl)
    (deposit_mono _ _ _ _ _ D.incl_injective)
    (fun ha v => DFunLike.congr_fun
      (deposit_fix y Y Z (h.off e) eq (p := fun q => (L q).proj s ∘ₒ (R q).proj t) fix ha) v)
    supp
  refine le_trans ?_ pack
  have vol : D.sub.vol = pair.mass.real (s ×ˢ t) := D.vol_sub.trans (pair.len_ev _)
  rw [vol, QPair.diag, QPair.diag, QPair.smul_apply, Quaternion.re_smul]
  exact le_rfl

end Loft
end OAI.NumberTheory.BSD.C07.Local
