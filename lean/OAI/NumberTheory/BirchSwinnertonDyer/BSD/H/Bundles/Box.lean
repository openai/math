module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bundles.Strong
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bundles.Iso

/-!
# Frame for any rational box

The tensor criterion restricts to arbitrary product intervals.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bundles

open BSD.SharedCat Filter Topology Set
open scoped NNReal

variable {X : Type*} [Lattice X] [BoundedOrder X] [MetricSpace X] [LengthLattice X]
  {Y : Type*} [Lattice Y] [BoundedOrder Y] [MetricSpace Y] [LengthLattice Y]
  {Z : Type*} [Lattice Z] [BoundedOrder Z] [MetricSpace Z] [LengthLattice Z]

namespace Degree

section Flatten
variable {a b : X} {c d : Icc a b}

def flatten : Icc c d ≃o Icc c.val d.val where
  toFun x := ⟨x.val, x.property⟩
  invFun x := ⟨⟨x, c.property.1.trans x.property.1, x.property.2.trans d.property.2⟩, x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

variable (D : Degree X) [Fact (a ≤ b)] [Fact (c.val ≤ d.val)]
    (ha : D.Rat a) (hb : D.Rat b) (hc : D.Rat c) (hd : D.Rat d)

theorem iso_flatten :
    ((D.interval ha hb).interval ((interval_rat ..).mpr hc) ((interval_rat ..).mpr hd)).Iso
      (D.interval hc hd) flatten where
  size_eq x := by
    rw [size_Icc,size_Icc x,size_Icc,size_Icc c]
    change size x.val.val - _ = _
    ring
  deg_eq x := by
    rw [interval_apply, interval_apply, interval_apply, D.interval_val ha hb hc, add_assoc,
      ← WithBot.coe_add]
    have : -D.val a + -(D.val c - D.val a) = -D.val c := by ring
    rw [this]; rfl

end Flatten

section Transpose
variable {a b c d e : X} (hec : e ≤ c) (hcb : c ⊓ b = a) (heb : e ⊔ b = d) [Fact (c ≤ d)]
include hec hcb heb

omit hcb [Fact (c ≤ d)] in
theorem pasted {x : X} (hx : x ∈ Icc c d) : e ⊔ (x ⊓ b) = x := by
  rw [inf_comm, ← sup_inf_assoc_of_le _ (hec.trans hx.1), heb, inf_eq_right.mpr hx.2]

def transpose : Icc c d ≃o Icc a b where
  toFun x := ⟨x.val ⊓ b, hcb ▸ inf_le_inf x.property.1 le_rfl, inf_le_right⟩
  invFun y := ⟨e ⊔ y.val,
    ((pasted hec heb (left_mem_Icc.mpr Fact.out)).ge.trans
      (sup_le_sup le_rfl (hcb.le.trans y.property.1))),
    (sup_le_sup le_rfl y.property.2).trans heb.le⟩
  left_inv x := Subtype.ext (pasted hec heb x.property)
  right_inv y := Subtype.ext <| by
    change (e ⊔ y.val) ⊓ b = _
    rw [sup_comm, sup_inf_assoc_of_le _ y.property.2]
    exact sup_eq_left.mpr (((inf_le_inf hec le_rfl).trans hcb.le).trans y.property.1)
  map_rel_iff' {x y} := ⟨fun h ↦ show x.val ≤ y.val from
    (pasted hec heb x.property).ge.trans ((sup_le_sup le_rfl (show x.val ⊓ b ≤ _ from h)).trans
      (pasted hec heb y.property).le),
    fun h ↦ inf_le_inf (show x.val ≤ _ from h) le_rfl⟩

omit hcb [Fact (c ≤ d)] [BoundedOrder X] [MetricSpace X] [LengthLattice X] in
private theorem pasted2 {x : X} (hx : x ∈ Icc c d) : x ⊔ b = d :=
  le_antisymm (sup_le hx.2 (le_sup_right.trans heb.le))
    (heb.ge.trans (sup_le_sup (hec.trans hx.1) le_rfl))

variable {D : Degree X} (hb : D.Rat b) (he : D.Rat e)
    (h : D.val e + D.val b = D.val (e ⊓ b) + D.val d)
include hb he h
omit hcb [Fact (c ≤ d)] in
private theorem pasted_deg {x : X} (hx : x ∈ Icc c d) :
    D (x ⊓ b) = D x + ↑(D.val b - D.val d) := by
  by_cases hr : D.Rat x
  · rw [← (hr.inf hb).coe, ← hr.coe, ← WithBot.coe_add, WithBot.coe_eq_coe]
    have k := val_super hr hb
    rw [pasted2 hec heb hx] at k
    have l := val_super he (hr.inf hb)
    rw [pasted hec heb hx, ← inf_assoc, inf_eq_left.mpr (hec.trans hx.1)] at l
    linarith only [h,k,l]
  · rw [not_not.mp hr, WithBot.bot_add]
    by_contra hm
    exact hr ((pasted hec heb hx) ▸ he.sup hm)


theorem iso_transpose [Fact (a ≤ b)] (hc : D.Rat c) (hd : D.Rat d) (ha : D.Rat a) :
    (D.interval hc hd).Iso (D.interval ha hb) (transpose hec hcb heb) where
  size_eq x := by
    rw [size_Icc,size_Icc x]
    change size (x.val ⊓ b) - _ = _
    have f := size_inf_add_size_sup x.val b
    have g := size_inf_add_size_sup c b
    rw [pasted2 hec heb x.property] at f
    rw [hcb,pasted2 hec heb (left_mem_Icc.mpr Fact.out)] at g
    linarith only [f,g]
  deg_eq x := by
    rw [interval_apply,interval_apply]
    change D (x.val ⊓ b) + _ = _
    rw [pasted_deg hec heb hb he h x.property,add_assoc, ← WithBot.coe_add]
    have k := pasted_deg hec heb hb he h (left_mem_Icc.mpr Fact.out)
    rw [hcb, ← ha.coe, ← hc.coe, ← WithBot.coe_add, WithBot.coe_eq_coe] at k
    rw [show D.val b - D.val d + -D.val a = -D.val c by rw [k]; ring]

end Transpose

end Degree

namespace Frame
open Degree

variable {D : Degree X} {E : Degree Y} {P : Degree Z}
  {l : X → Z} {r : Y → Z}
  [CompleteSpace X] [CompleteSpace Y]
  (F : Frame D E P l r)
include F

theorem val_top : P.val ⊤ = D.val ⊤ * size (⊤ : Y) + size (⊤ : X) * E.val ⊤ := by
  rw [← F.l_top,F.val_l D.rat_top]

variable {a b : X} {c d : Y} {u v : Z} [Fact (a ≤ b)] [Fact (c ≤ d)] [Fact (u ≤ v)]
  (ha : D.Rat a) (hb : D.Rat b) (hc : E.Rat c) (hd : E.Rat d)
  (hu : P.Rat u) (hv : P.Rat v)

/-- Every rational box inherits the frame criterion. -/
theorem box {l' : Icc a b → Icc u v} {r' : Icc c d → Icc u v}
    (e₁ : u = l a ⊓ r d ⊔ l b ⊓ r c) (e₂ : v = l b ⊓ r d)
    (el : ∀ x, (l' x).val = u ⊔ l x ⊓ r d)
    (er : ∀ y, (r' y).val = u ⊔ l b ⊓ r y) :
    Frame (D.interval ha hb) (E.interval hc hd) (P.interval hu hv) l' r' := by
  have ab : l a ≤ l b := F.l_mono Fact.out
  have : Fact (l a ≤ l b) := ⟨ab⟩
  let C := F.right a b c
  let K := F.right a b d
  have G := (F.restrict ha hb).swap
  have : Fact (C ≤ K) := ⟨G.l_mono Fact.out⟩
  have H := (G.restrict hc hd).swap
  have hC : P.Rat C := (F.l_rat ha).sup ((F.l_rat hb).inf (F.r_rat hc))
  have hK : P.Rat K := (F.l_rat ha).sup ((F.l_rat hb).inf (F.r_rat hd))
  have I := P.iso_flatten (F.l_rat ha) (F.l_rat hb) hC hK
  have aC : l a ≤ C := le_sup_left
  have av : l a ⊓ v = l a ⊓ r d := by rw [e₂, ← inf_assoc,inf_eq_left.mpr ab]
  have Cv : C.val ⊓ v = u := by
    change (l a ⊔ l b ⊓ r c) ⊓ v = _
    have : l b ⊓ r c ≤ v := by rw [e₂]; exact inf_le_inf le_rfl (F.r_mono Fact.out)
    rw [e₁,sup_comm,sup_inf_assoc_of_le _ this,av,sup_comm]
  have Kv : l a ⊔ v = K := by rw [e₂]; rfl
  have deg : P.val (l a) + P.val v = P.val (l a ⊓ v) + P.val K := by
    rw [av, ← Kv,e₂,F.val_rect ha hd,F.val_rect hb hd]
    linarith only [F.right_eq ha hb hd]
  have J := I.trans (iso_transpose aC Cv Kv hv (F.l_rat ha) deg hC hK hu)
  have au : l a ⊔ u = C := by rw [e₁, ← sup_assoc,sup_eq_left.mpr (inf_le_left (a:=l a))]; rfl
  refine H.iso (Iso.refl _) (Iso.refl _) J ?_ ?_
  · intro x
    rw [← OrderIso.eq_symm_apply]
    apply Subtype.ext
    apply Subtype.ext
    change C.val ⊔ (K.val ⊓ l x) = l a ⊔ (l' x).val
    have vx : v ⊓ l x = l x ⊓ r d := by
      rw [inf_comm,e₂, ← inf_assoc,inf_eq_left.mpr (F.l_mono x.property.2)]
    rw [el, ← Kv,sup_inf_assoc_of_le _ (F.l_mono x.property.1),vx, ← sup_assoc,
      sup_eq_left.mpr aC, ← sup_assoc _ u,au]
  · intro y
    rw [← OrderIso.eq_symm_apply]
    apply Subtype.ext
    apply Subtype.ext
    change l a ⊔ l b ⊓ r y = l a ⊔ (r' y).val
    rw [er, ← sup_assoc _ u,au]
    change _ = (l a ⊔ l b ⊓ r c) ⊔ _
    rw [sup_assoc,sup_eq_right.mpr (inf_le_inf le_rfl (F.r_mono y.property.1))]


theorem box_iso
    {X' : Type*} [Lattice X'] [BoundedOrder X'] [MetricSpace X'] [LengthLattice X']
    {Y' : Type*} [Lattice Y'] [BoundedOrder Y'] [MetricSpace Y'] [LengthLattice Y']
    {Z' : Type*} [Lattice Z'] [BoundedOrder Z'] [MetricSpace Z'] [LengthLattice Z']
    [CompleteSpace Y']
    {D' : Degree X'} {E' : Degree Y'} {P' : Degree Z'}
    {l' : X' → Z'} {r' : Y' → Z'}
    {f : X' ≃o Icc a b} {g : Y' ≃o Icc c d} {h : Z' ≃o Icc u v}
    (e₁ : u = l a ⊓ r d ⊔ l b ⊓ r c) (e₂ : v = l b ⊓ r d)
    (ef : D'.Iso (D.interval ha hb) f)
    (eg : E'.Iso (E.interval hc hd) g)
    (eh : P'.Iso (P.interval hu hv) h)
    (el : ∀ x, (h (l' x)).val = u ⊔ l (f x) ⊓ r d)
    (er : ∀ y, (h (r' y)).val = u ⊔ l b ⊓ r (g y)) :
    Frame D' E' P' l' r' := by
  refine (F.box (l' := h ∘ l' ∘ f.symm) (r' := h ∘ r' ∘ g.symm)
    ha hb hc hd hu hv e₁ e₂ ?_ ?_).iso ef.symm eg.symm eh.symm
    (fun _ ↦ h.symm_apply_apply _) (fun _ ↦ h.symm_apply_apply _)
  · intro x; simp [el]
  · intro y; simp [er]

end Frame
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bundles
