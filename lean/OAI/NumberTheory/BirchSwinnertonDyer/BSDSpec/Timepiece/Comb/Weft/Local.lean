module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Actual
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Along

/-!
# Locality of term evaluation
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb

open _root_.CategoryTheory CategoryTheory Limits BSD.SharedCat BSD.P3.Radial
open scoped Classical

variable {C : Type*} [Category* C] [Abelian C] [Length C] [Length.Complete C]
variable {X : C} {G : Grid (End X)} {I J : Type} [Fintype I] [Fintype J]

namespace Weft

variable (W : Weft G) (F : G.Frame I)

lemma eval_onAxes (e : J ↪ I) (t : Term J) :
    (W.net F).eval (Term.onAxes e t) = onAxes e ((W.net (F.along e)).eval t) := by
  induction t with
  | negOne => simp
  | add _ _ h k => simp only [map_add, h, k]
  | mul _ _ h k => simp only [map_mul, h, k]
  | cut => rw [Term.onAxes_cut, Net.eval_cut, Net.eval_cut]; exact (F.onAxes_cut ..).symm
  | wr => rw [Term.onAxes_wr, Net.eval_wr, Net.eval_wr, W.net_wr_map]

lemma supported_wr (e r a) : F.Supported ((W.net F).wr e r a) :=
  ((W.slot (F.along e.emb) r).supported _ _).onAxes

lemma entries_eval (t : Term I) :
    ((W.net F).eval t).Entries
      (Subring.centralizer (Subring.centralizer (G.reg F.axes : Set (End X)))) := by
  induction t with
  | negOne =>
    rw [map_neg, map_one]
    exact LM.entries_one.neg
  | add _ _ h k => rw [map_add]; exact h.add k
  | mul _ _ h k => rw [map_mul]; exact h.mul k
  | cut =>
    rw [Net.eval_cut, W.net_geo, F.geo.cut_eq]
    exact LM.entries_diagonal (fun _ _ hz => F.commutes_proj_of_reg _
      (fun y hy => (hz y hy).symm) _ _)
  | wr =>
    rw [Net.eval_wr]
    exact fun _ _ _ hz => (hz _ (W.supported_wr F _ _ _ _ _)).symm

lemma eval_entry {z : End X} (hz : ∀ y ∈ G.reg F.axes, Commute z y)
    (t : Term I) (m n) : Commute z (((W.net F).eval t).entry m n) :=
  W.entries_eval F t m n z (fun y hy => (hz y hy).symm)

end Weft

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb
