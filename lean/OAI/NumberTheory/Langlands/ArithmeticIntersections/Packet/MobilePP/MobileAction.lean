module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.RawSpace
public import OAI.NumberTheory.Langlands.RawPP.PPOps
import OAI.NumberTheory.Langlands.RawPP.Hom.ArrayHom
import OAI.NumberTheory.Langlands.RawPP.Hom.PPHomOps

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.MobilePP

variable {R : Type} [CommRing R] [LinearOrder R] (S : MobilePP R)
  (g : Sym) {a b c : Mat}

@[simp] theorem smul_top :
    g • (⊤ : S.pred a) = (⊤ : S.pred a) :=
  (S.rename g).app_top

@[simp] theorem smul_bot :
    g • (⊥ : S.pred a) = (⊥ : S.pred a) :=
  (S.rename g).app_bot

@[simp] theorem smul_sup (p : S.pred a) (q : S.pred a) :
    g • (p ⊔ q) = ((g • p) ⊔ (g • q)) :=
  (S.rename g).app_sup p q

@[simp] theorem smul_inf (p : S.pred a) (q : S.pred a) :
    g • (p ⊓ q) = ((g • p) ⊓ (g • q)) :=
  (S.rename g).app_inf p q

@[simp] theorem smul_map (u : Mor a b) (p : S.pred a) :
    g • (S.map u p) = S.map u (g • p) :=
  (S.rename g).app_map u p

@[simp] theorem smul_pre (u : Mor a b) (q : S.pred b) :
    g • (S.pre u q) = S.pre u (g • q) :=
  (S.rename g).app_pre u q

@[simp] theorem smul_prod (p : S.pred a) (q : S.pred b) :
    g • (S.prod p q) = S.prod (g • p) (g • q) :=
  (S.rename g).app_prod p q

@[simp] theorem smul_graph (u : Mor a b) :
    g • (S.graph u) = S.graph u :=
  (S.rename g).app_graph u

@[simp] theorem smul_seq (r : S.pred (bip a b)) (t : S.pred (bip b c)) :
    g • (S.seq r t) = S.seq (g • r) (g • t) :=
  (S.rename g).app_seq r t

@[simp] theorem smul_rev (r : S.pred (bip a b)) :
    g • (S.rev r) = S.rev (g • r) :=
  (S.rename g).app_rev r

@[simp] theorem smul_image (r : S.pred (bip a b)) (p : S.pred a) :
    g • (S.image r p) = S.image (g • r) (g • p) :=
  (S.rename g).app_image r p

@[simp] theorem smul_dom (r : S.pred (bip a b)) :
    g • (S.dom r) = S.dom (g • r) :=
  (S.rename g).app_dom r

@[simp] theorem smul_ran (r : S.pred (bip a b)) :
    g • (S.ran r) = S.ran (g • r) :=
  (S.rename g).app_ran r

@[simp] theorem smul_ker (r : S.pred (bip a b)) :
    g • (S.ker r) = S.ker (g • r) :=
  (S.rename g).app_ker r

@[simp] theorem smul_mulVal (r : S.pred (bip a b)) :
    g • (S.mulVal r) = S.mulVal (g • r) :=
  (S.rename g).app_mulVal r

@[simp] theorem smul_cols (b : Mat) (p : S.pred a) :
    g • (S.cols b p) = S.cols b (g • p) :=
  (S.rename g).app_cols b p

@[simp] theorem smul_rows (a : Mat) (q : S.pred b) :
    g • (S.rows a q) = S.rows a (g • q) :=
  (S.rename g).app_rows a q

@[simp] theorem smul_rect (p : S.pred a) (q : S.pred b) :
    g • (S.rect p q) = S.rect (g • p) (g • q) :=
  (S.rename g).app_rect p q

@[simp] theorem smul_corect (p : S.pred a) (q : S.pred b) :
    g • (S.corect p q) = S.corect (g • p) (g • q) :=
  (S.rename g).app_corect p q


end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.MobilePP
