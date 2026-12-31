module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Generated
public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Ink
public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Atelier.Polish
import OAI.NumberTheory.Langlands.ProtoAdd.Env

/-! Ateliers generated from schedules. -/

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Down.Scroll

open scoped Ac
open Spindle

variable {G : Ac.{0}} [Abel G] {J : Type} {X : G} {a : J → (c : Col) → Sb (c.eval X) → ℝ}
    {tr : J} {Y Z W : G}

/-- Concrete interval model. -/
structure Card (X Y : G) where
  c : Col
  q : Sq (c.eval X) Y

def col (X : G) (c : Col) : Card X (c.eval X) := ⟨c, Sq.refl _⟩

def plus (x : Card X Y) (y : Card X Z) : Card X (bip Y Z) :=
  ⟨x.c.plus y.c, x.q.prod y.q⟩

def d (a : J → (c : Col) → Sb (c.eval X) → ℝ) (j : J) (x : Card X Y) (U : Sb Y) :=
  a j x.c (x.q.pull U) - a j x.c x.q.lo

variable (h : Scroll a tr) (j : J) (x : Card X Y) (y : Card X Z) (z : Card X W)

@[instance_reducible] def p : ProtoAdd G := (h.schedule j).proto

@[instance_reducible] def seg : (h.p j).Seg Y :=
  ⟨_, Batch.here x.c, x.q, EReal.coe_ne_bot _, EReal.coe_ne_bot _⟩

theorem coe (U) :
    (d a j x U : EReal) = (h.p j).env.d (h.seg j x) U := EReal.coe_sub ..

theorem plus_seg :
    h.seg j (plus x y) = (h.p j).env.plus (h.seg j x) (h.seg j y) := rfl

include h

theorem graph (f : Mor Y Z) : d a j (plus x y) f.graph ≤ d a j x ⊤ := by
  apply EReal.coe_le_coe_iff.mp
  rw [h.coe, h.coe, h.plus_seg]
  exact (h.p j).env.d_graph_le ..

def atelier : Atelier G J where
  M := Card X
  nil := col X .zero
  plus := plus
  d j _ x := d a j x
  tr := tr
  d_bot j _ x := by
    apply EReal.coe_eq_coe_iff.mp
    rw [h.coe, ProtoAdd.d_bot]
    rfl
  d_super j _ x U V := by
    apply EReal.coe_le_coe_iff.mp
    simp only [EReal.coe_add, h.coe]
    exact (h.p j).env.d_super ..
  d_plus j _ _ x y U V := by
    apply EReal.coe_eq_coe_iff.mp
    simp only [EReal.coe_add, h.coe, h.plus_seg]
    exact (h.p j).env.d_plus ..
  d_swap j _ _ x y U := by
    apply EReal.coe_eq_coe_iff.mp
    simp only [h.coe, h.plus_seg]
    exact (h.p j).env.d_swap ..
  d_assoc j _ _ _ x y z U := by
    apply EReal.coe_eq_coe_iff.mp
    simp only [h.coe, h.plus_seg]
    exact (h.p j).env.d_assoc ..
  d_diag j _ x := by
    apply EReal.coe_le_coe_iff.mp
    rw [h.coe, h.coe, h.plus_seg]
    exact (h.p j).env.d_diag ..
  detect x y f e j := by
    apply sub_nonpos.mp
    exact h.detect (fun k => sub_nonneg.mpr (h.graph k x y f)) (sub_nonpos.mpr e) j
  sat {Y Z} x q := by
    let y : Card X Z := ⟨x.c, x.q.seq q⟩
    refine ⟨y, fun j => ?_⟩
    have nn (U) : (h.seg j x).d U ≠ ⊥ := by
      change (h.p j).env.d _ _ ≠ _
      rw [← h.coe]
      exact EReal.coe_ne_bot _
    have s : (h.p j).env.Sat (h.seg j x) (h.seg j y) q :=
      (h.seg j x).sat_branch q (nn _) (nn _)
    constructor <;> apply EReal.coe_eq_coe_iff.mp <;>
      simp only [EReal.coe_add, h.coe, h.plus_seg]
    exact s.left
    exact s.right

def root : h.atelier.M X := col X .one

theorem base (c : Col) :
    h.seg j (h.atelier.col c h.root) = (h.p j).whole (.here c) := by
  induction c with
  | zero => rfl
  | one => rfl
  | plus c d hc hd =>
    change h.seg j (plus (h.atelier.col c h.root) (h.atelier.col d h.root)) = _
    erw [h.plus_seg, hc, hd, ProtoAdd.plus_whole]
    rfl

theorem recites : h.atelier.Recites h.root a := by
  intro j c U
  apply EReal.coe_eq_coe_iff.mp
  change (d a j _ _ : EReal) = _
  erw [h.coe, h.base, ProtoAdd.d_whole]
  rfl

theorem of_env {q : Sq Y Z} (s : (h.p j).env.Sat (h.seg j x) (h.seg j y) q) :
    (h.atelier.proto j).Sat x y q := by
  constructor
  · exact EReal.coe_ne_bot _
  · change (d a j (plus x y) _ : EReal) = (d a j _ _ : EReal)
    rw [h.coe, h.coe, h.plus_seg]; exact s.left
  · change (d a j (plus x y) _ : EReal) = (d a j _ _ : EReal) + (d a j _ _ : EReal)
    rw [h.coe, h.coe, h.coe, h.plus_seg]; exact s.right

theorem generated : h.atelier.Generated h.root := by
  intro Z z
  change Card X Z at z
  refine ⟨z.c, z.q, h.of_env tr _ _ ?_⟩
  rw [h.base]
  exact (h.p tr).sat_segment (h.seg tr z)

public theorem existence :
    ∃ (S : Atelier G J) (x : S.M X), S.tr = tr ∧ S.Recites x a ∧ S.Generated x :=
  ⟨_, _, rfl, h.recites, h.generated⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Down.Scroll
