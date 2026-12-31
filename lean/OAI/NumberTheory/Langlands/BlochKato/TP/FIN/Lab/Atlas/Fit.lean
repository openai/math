module

public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab.Label
public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab.Panel.Sheet
public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab.Install

/-!
# Fit the scope on the atlas
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab


open Local BKF
variable {p : ℕ} [Fact p.Prime] {V : Type} [AddCommGroup V]
open Filter
variable {m : Mesh (Torch p) V} (d : Panel p)
variable {ι : Type} [Fintype ι] [DecidableEq ι] (K : Kit p ι)

namespace Atlas

variable (A : Atlas m)

-- Assumptions fix the sample on every tile.
def Lit := ∀ i, (A.atSpot i).Lit d

lemma fit (h : A.Lit d) : (d.display K).Fit m A.action A.x A.y where
  X := A.match_x fun i j e => congrArg₂ (Jq p) ((h i).x.l j e) ((h i).x.u j e)
  Y := A.match_y fun i j e => congrArg₂ (Jq p) ((h i).y.l j e) ((h i).y.u j e)
  H := A.match_x fun i j e => congrArg₂ (Jq p) ((h i).x.u j e) ((h i).x.b j e)
  Z := A.match_x fun _ _ _ => rfl
  DH := mv_eq _ _ _ _ fun a b => A.match_x fun i j e =>
    congrArg₂ (fun u v => Dq K u v a b) ((h i).x.u j e) ((h i).x.b j e)
  DY := mv_eq _ _ _ _ fun a b => A.match_y fun i j e =>
    congrArg₂ (fun u v => Dq K u v a b) ((h i).y.l j e) ((h i).y.u j e)
  U := mv_eq _ _ _ _ fun a b => A.match_x fun i j e =>
    congrArg₂ (fun u v => Upq K u v a b) ((h i).x.u j e) ((h i).x.b j e)
  DR := by
    have d₁ : mv m.x (d.display K).low.D = mv A.action ((d.display K).low.D.map A.x) :=
      mv_eq _ _ _ _ fun a b => A.match_x fun i j e =>
        congrArg₂ (fun u v => Dq K u v a b) ((h i).x.l j e) ((h i).x.u j e)
    have d₂ : mv m.x (d.display K).high.dn = mv A.action ((d.display K).high.dn.map A.x) :=
      mv_eq _ _ _ _ fun a b => A.match_x fun i j e =>
        congrArg₂ (fun u v => Dnq K u v a b) ((h i).x.u j e) ((h i).x.b j e)
    exact AddMonoidHom.ext fun _ => by rw [Scope.DR,Matrix.map_mul,mv_mul,mv_mul,d₁,d₂]

variable {K}

lemma sheet_x (h : A.Lit d) (W : K.Wing) (n) :
    mv m.x (d.sheet W n) = mv A.action ((d.sheet W n).map A.x) :=
  mv_eq _ _ _ _ fun a b => A.match_x fun i j e =>
    congrArg (fun u => tab W u n a b) ((h i).x.u j e)

lemma sheet_y (h : A.Lit d) (W : K.Wing) (n) :
    mv m.y (d.sheet W n) = mv A.action ((d.sheet W n).map A.y) :=
  mv_eq _ _ _ _ fun a b => A.match_y fun i j e =>
    congrArg (fun u => tab W u n a b) ((h i).y.u j e)

end Atlas

end OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab
