module
public import OAI.NumberTheory.Langlands.Fock.Ladder.Footprint

/-! Weft action on evaluation labels. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Fock.Ladder.Mix

open DG _root_.CategoryTheory

set_option backward.isDefEq.lazyProjDelta false

variable {A : DGCat.{0}} {K : Shape}
    {E : Ac.{0}} {T : Type} {tick : T → T → Type} {j : E ⥤ A.Obj}
    {l : Ladder tick K A} {m} {P : Weft j m}
    {M : Bia A (K ⤇ A) (K ⤇ A)}

variable (h : l.Mix P.prod M)

include h

lemma card_exists (x : E) {y} {U : Diag K A} {t}
    (a : j.obj y ⟶ U.ob (l.v t)) :
    ∃ g : j.obj (m x y) ⟶ (M.obj (j.obj x) U).ob (l.v t),
      cord g = P.join x y (plain j x) (cord a) := by
  rw [h.obj]
  refine ⟨(P.chart x y).links.iso.hom ≫ P.prod.map (𝟙 _) a, ?_⟩
  rw [← Cord.seq_cord, (P.chart x y).links.iso_cord]
  rfl

def card (x : E) {y} {U : Diag K A} {t}
    (a : j.obj y ⟶ U.ob (l.v t)) :
    j.obj (m x y) ⟶ (M.obj (j.obj x) U).ob (l.v t) :=
  (card_exists h x a).choose

variable {x x' y y' : E} {U V : Diag K A} {t : T}

lemma card_eq (a : j.obj y ⟶ U.ob (l.v t)) :
    cord (h.card x a) = P.join x y (plain j x) (cord a) :=
  (card_exists h x a).choose_spec

lemma card_iso {a : j.obj y ⟶ U.ob (l.v t)} (ha : IsIso a) : IsIso (h.card x a) := by
  rw [Cord.isIso_iff, card_eq, h.obj]
  exact P.mul (chart_plain ..) ((Cord.isIso_iff a).mp ha)

lemma card_nat {a : j.obj y ⟶ U.ob (l.v t)} {b : j.obj y' ⟶ V.ob (l.v t)}
    (f : Mor x x') (g : Mor y y') (u : U ⟶ V)
    (eq : j.map g.cat ≫ b = a ≫ atV u (l.v t)) :
    j.map (m.map f g).cat ≫ h.card x' b =
      h.card x a ≫ atV (M.map (j.map f.cat) u) (l.v t) := by
  apply Cord.eq
  rw [← Cord.seq_cord, ← Cord.seq_cord, card_eq, card_eq]
  change seedArrow j (m.map f g) ≫ₛ _ =
    _ ≫ₛ (M.twin (seedArrow j f) (cord u)).tip (l.v t)
  have s : seedArrow j g ≫ₛ cord b = cord a ≫ₛ (cord u).tip (l.v t) :=
    (Cord.seq_cord ..).trans ((Cord.congr eq).trans (Cord.seq_cord ..).symm)
  rw [h.tip, Weft.join, Weft.join, ← Cord.seq_assoc, ← (P.plots f g).sq,
    Cord.seq_assoc, ← Bia.twin_seq _ _ _ _ _ rfl rfl, s,
    ← (plots_plain j f).sq, P.prod.twin_seq _ _ _ _ rfl rfl, Cord.seq_assoc]

lemma card_cmp {a : j.obj y ⟶ U.ob (l.v t)} {b : j.obj y' ⟶ V.ob (l.v t)}
    {f : Mor (m x y) y'} {u : M.obj (j.obj x) U ⟶ V}
    (p : Plots j (P.join x y (plain j x) (cord a)) (cord b) f ((cord u).tip (l.v t))) :
    j.map f.cat ≫ b = h.card x a ≫ atV u (l.v t) := by
  apply Cord.eq
  rw [← Cord.seq_cord, ← Cord.seq_cord, card_eq]
  exact p.sq.symm

end OAI.NumberTheory.Langlands.Fock.Ladder.Mix
