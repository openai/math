module

public import OAI.NumberTheory.Langlands.AR.Passive
public import OAI.NumberTheory.Langlands.AR.Hom.HomBasic
public import OAI.NumberTheory.Langlands.Panel.PanelRuleBasic
import OAI.NumberTheory.Langlands.Win.WinStrict
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Passive panels, words as cells, rectangles
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.AR.Passive

open scoped Ac

variable {I Ω : Type} {n : I → ℝ} {R S : AR n}

theorem Swaps.eval {A B C : Ac} {F : AF A B} {G : AF B C}
    {p : Panel.Action Ω F} {q : Panel.Action Ω G} {s : AT (F.seq G) (F.seq G)}
    (h : Swaps p q s) (w : Panel.Word Ω) (X) :
    G.map ((p.eval w).app X) ≫ₐ s.app X = s.app X ≫ₐ (q.eval w).app (F X) :=
  Panel.Action.square p q G (.id _) (s.app X) (fun g => h g X) w

variable (P : Passive Ω R S) {X : R.C} {v : I} {a b : ℝ}

/-- Word as a cell. -/
@[instance_reducible]
def cell (w : Panel.Word Ω) : P.toHom.Cell P.toHom where
  row := P.rowOp.eval w
  gen := P.genOp.eval w
  loc v := (P.locOp v).eval w
  gen_sq X := Panel.Action.square P.genOp P.rowOp (.id _) S.gen (P.genIso X).hom
    (fun g => (P.op g).genIso_sq X) w
  loc_sq v X a b := Panel.Action.square (P.locOp v) P.rowOp (.id _)
    ((S.win v).seq (Win.eval _ a b)) (P.winIso v X a b).hom
    (fun g => (P.op g).winIso_sq v X a b) w

/-- Rectangle in the window category. -/
def winRect (w : Panel.Word Ω) (V : Sb (R.win v X a b)) :
    Sb (S.win v (P.row X) a b) :=
  (((S.win v).map ((P.rowOp.eval w).app X)).seg a b).push (P.winSub v V)

namespace Valid

variable {P} {L : Panel.Law Ω} (h : P.Valid L)

@[instance_reducible]
def genPanel : Panel Ω R.G S.G :=
  Panel.Action.panel P.genOp h.gen h.gen_alg h.gen_prices

@[instance_reducible]
def locPanel (v : I) : Panel Ω (R.L v) (S.L v) :=
  Panel.Action.panel (P.locOp v) (h.loc v) (h.loc_alg v) (h.loc_prices v)

variable {w : Panel.Word Ω} {r : ℝ} (hp : L.Prices w r)
include h hp

theorem sb_rect (U : Sb (R.gen X)) :
    (len _).sb (P.rect w U) = (len _).sb U * r :=
  ((P.cell w).gen.sb_push_rebase _ h.gen.exact ((P.cell w).genIso_sq X) U).trans
    (h.gen_prices hp _)

theorem sb_winRect (V : Sb (R.win v X a b)) :
    (len _).sb (P.winRect w V) = (len _).sb V * r :=
  (((P.cell w).loc v).sb_push_rebase _ (h.loc v).exact
    ((P.cell w).winIso_sq v X a b) V).trans (h.loc_prices v hp _)

theorem winRect_sp (U : Sb (R.gen X)) (v : I) (a b) :
    P.winRect w (R.sp v U a b) = S.sp v (P.rect w U) a b := by
  apply (len_faithful _).sb_eq
  · rw [winRect, h.sp]
    exact S.sp_natural _ _ le_rfl _ _
  · rw [h.sb_winRect hp,
      (S.sp_strict _ _).len_all (S.win_law _ _).toExact, h.sb_rect hp,
      (R.sp_strict _ _).len_all (R.win_law _ _).toExact, mul_assoc]

theorem rect_eq (U : Sb (R.gen X)) :
    P.rect w U = P.genSub U ⊓ (S.gen.map ((P.rowOp.eval w).app X)).range := by
  have hi : (S.gen.map ((P.rowOp.eval w).app X)).Idem := by
    rw [Mor.Idem, ← S.gen.map_seq, (h.row_alg.idem hp X).eq]
  exact hi.push_eq ((P.cell w).sends_genSub U)

theorem winRect_eq (V : Sb (R.win v X a b)) :
    P.winRect w V =
      P.winSub v V ⊓ (((S.win v).map ((P.rowOp.eval w).app X)).seg a b).range := by
  let F := (S.win v).seq (Win.eval _ a b)
  have hi : (F.map ((P.rowOp.eval w).app X)).Idem := by
    rw [Mor.Idem, ← F.map_seq, (h.row_alg.idem hp X).eq]
  exact hi.push_eq ((P.cell w).sends_winSub V)

end Valid

end OAI.NumberTheory.Langlands.AR.Passive
