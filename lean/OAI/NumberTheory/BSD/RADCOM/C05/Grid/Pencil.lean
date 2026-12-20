module

public import OAI.NumberTheory.BSD.RADCOM.C05.Grid.Cat.ResTest
import OAI.NumberTheory.BSD.RADCOM.C05.Grid.Cat.TestOps
import OAI.NumberTheory.BSD.RADCOM.C04.Wall.Domain

/-!
# Grid pencil: midpoint convexity of restriction test lengths
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C05.Grid
open Sheet



variable {T : Tower} {C : Sheet} {W : Grid T C} {D : GridDom}
variable {A : HMat ℕ} {p : Wall ℤ}

/-- A single valid site for restriction calculus: restrictions compose. -/
public structure Site (W : Grid T C) (D : GridDom) (A : HMat ℕ) : Prop where
  valid : D.Valid A
  typed : W.Typed D
  res_trans {F G H} : D.Node F → D.Node G → D.Node H → G.Refines F → H.Refines G →
    W.res G H A ⊚ W.res F G A = W.res F H A

public theorem Laws.site [C.Linear KB] (w : W.Laws D) (a : D.Valid A) : W.Site D A :=
  ⟨a, w.typed, fun h i j p q => w.res_trans h i j p q a⟩

/-- A left exact pencil on the whole restriction diagram.

We ask only that the middle term behave numerically like a double;
the construction uses a literal double. -/
public structure Pencil [C.Length]
    (D : GridDom) (W : Grid T C) (A B L : HMat ℕ) where
  mid : Grid T C
  site : mid.Site D B
  rk (F : Face) : (mid.X F B).rk = (W.X F B).rk + (W.X F B).rk
  len {τ : ResTest} : τ.Valid D.Node → τ.len mid B = τ.len W B + τ.len W B
  f : Face → C.Arr
  g : Face → C.Arr
  left : ResHom D.Node W A mid B f
  right : ResHom D.Node mid B W L g
  mono {F} : D.Node F → (f F).Mono
  exact {F} : D.Node F → Exact (f F) (g F)

/-! ## Doubling and pairing morphisms -/

private def two : C.StackShape Bool where
  raw x := .pair (x false) (x true)
  part_raw _ := funext fun | false => rfl | true => rfl

private def twice (V : Grid T C) : Grid T C :=
  stack two (fun _ => V)

private theorem twice_X (V : Grid T C) (F A) :
    (twice V).X F A = V.X F A ⊞ V.X F A := rfl


private theorem two_make (x : Bool → C.Ob) :
    two.make x = Stack.pair (x false) (x true) :=
  two.make_eq_raw x

private theorem twice_res (V : Grid T C) (F G A) :
    (twice V).res F G A = V.res F G A ⊞ V.res F G A := by
  rw [twice, stack_res, StackShape.block, two_make, two_make, Stack.pair_diag]
  rintro (_ | _) <;> exact ⟨rfl, rfl⟩

open Sheet.Arr

variable {B : HMat ℕ} {f g : Face → C.Arr}

private theorem pair_resHom
    (hw : W.Typed D) (hb : D.Valid B)
    (hf : ResHom D.Node W A W B f)
    (hg : ResHom D.Node W A W B g) :
    ResHom D.Node W A (twice W) B (fun F => (f F).pair (g F)) where
  on hF := (hf.on hF).pair (hg.on hF)
  comm hF hG r := by
    have := hf.on hF; have := hf.on hG; have := hg.on hF; have := hg.on hG
    have := hw.res hF hG r hb
    rwₒ [twice_res, plus_pair, pair_comp, hf.comm hF hG r, hg.comm hF hG r]


private theorem copair_resHom
    (hw : W.Typed D) (ha : D.Valid A)
    (hf : ResHom D.Node W A W B f)
    (hg : ResHom D.Node W A W B g) :
    ResHom D.Node (twice W) A W B (fun F => (-f F).copair (g F)) where
  on hF := (hf.on hF).neg.copair (hg.on hF)
  comm hF hG r := by
    have := hf.on hF; have := hf.on hG; have := hg.on hF; have := hg.on hG
    have := hw.res hF hG r ha
    rwₒ [twice_res, copair_plus, comp_copair, neg_comp, comp_neg,
      hf.comm hF hG r, hg.comm hF hG r]


private theorem Site.twice' (h : W.Site D A) : (twice W).Site D A where
  valid := h.valid
  typed := Typed.stack two (fun _ => h.typed)
  res_trans i j k p q := by
    have := h.typed.res i j p h.valid
    have := h.typed.res j k q h.valid
    rwₒ [twice_res, twice_res, twice_res, plus_comp_plus, h.res_trans i j k p q]

/-! ## The pencil -/

variable [C.Linear KB] [C.Length]

public theorem Regular.pencil (w : W.Regular D) (d : D.Closed) (ha : D.Valid A)
    (hp : D.Step p) :
    Nonempty (Pencil D W A (A + p.wt) (A + p.wt + p.wt)) := by
  let q := p.retag (p.j + 1)
  have hq : D.Step q := hp.retag _
  have alt : p.Alt q := ⟨rfl, by simp [q]⟩
  have hb := d.wall.step ha hp
  refine ⟨{
    mid := twice W
    site := (w.toLaws.site hb).twice'
    rk := fun F => by rw [twice_X, Ob.rk_plus]
    len := fun h => ?_
    f := fun F => (W.d F p A).pair (W.d F q A)
    g := fun F => (-(W.d F q (A + p.wt))).copair (W.d F p (A + p.wt))
    left := pair_resHom w.toLaws.typed hb (w.d_resHom hp ha) (w.d_resHom hq ha)
    right := copair_resHom w.toLaws.typed hb (w.d_resHom hq hb) (w.d_resHom hp hb)
    mono := fun i => (w.lex i ha hp hq alt).mono
    exact := fun i => (w.lex i ha hp hq alt).exact
  }⟩
  rw [twice, h.len_stack hb two (fun _ => w.toLaws.typed), Fintype.sum_bool]


public theorem Regular.midpoint (w : W.Regular D) (d : D.Closed)
    {τ : ResTest} (h : τ.Valid D.Node) (ha : D.Valid A) (hp : D.Step p) :
    τ.len W (A + p.wt) + τ.len W (A + p.wt) ≤
      τ.len W A + τ.len W (A + p.wt + p.wt) := by
  obtain ⟨P⟩ := w.pencil d ha hp
  rw [← P.len h]
  exact h.len_le_add P.left P.right (fun _ i => P.mono i) (fun _ i => P.exact i)


end OAI.NumberTheory.BSD.RADCOM.C05.Grid
