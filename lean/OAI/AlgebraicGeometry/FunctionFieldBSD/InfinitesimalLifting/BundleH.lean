module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.InfinitesimalLifting.BundleSh
public import OAI.NumberTheory.Transcendence.Geo.QC.Cohom

/-! # Cohomology with bundle coefficients -/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory Function OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Lift

namespace Bundle

variable {X Y : Scheme.{0}} [IsLocallyNoetherian X] [IsLocallyNoetherian Y]
variable {A B C : Bundle X} [Framed A] [Framed B] [Framed C]

abbrev H (A : Bundle X) [Framed A] := A.sheaf.H

def Hom.H (f : A.Hom B) (i : ℤ) : A.H i →+ B.H i := f.sheaf.H i

def pullH (A : Bundle X) [Framed A] (f : Y ⟶ X) (i : ℤ) :
    A.H i →+ (A.pull f).H i := (A.pullSheaf f).H i

lemma Hom.comp_H (g : B.Hom C) (f : A.Hom B) {i : ℤ} (x : A.H i) :
    (g.comp f).H i x = g.H i (f.H i x) :=
  DFunLike.congr_fun (g.sheaf.comp_H f.sheaf i) x

lemma Hom.id_H {i : ℤ} (x : A.H i) : A.id.H i x = x :=
  DFunLike.congr_fun (ModSh.Hom.id_H i) x

lemma Hom.add_H (f g : A.Hom B) {i : ℤ} (x : A.H i) :
    (f+g).H i x = f.H i x + g.H i x :=
  DFunLike.congr_fun (f.sheaf.add_H g.sheaf i) x

lemma Hom.zero_H (i : ℤ) : (0 : A.Hom B).H i = 0 :=
  ModSh.Hom.zero_H i

lemma Hom.IsIso.bij_H {f : A.Hom B} (e : f.IsIso) (i : ℤ) : Bijective (f.H i) :=
  f.sheaf.bijective_H (fun _ => e _) i

lemma Hom.pull_comm (u : A.Hom B) (f : Y ⟶ X) :
    (A.pullSheaf f).postcomp (u.pull f).sheaf = (B.pullSheaf f).precomp u.sheaf :=
  ModSh.Map.ext (by
    funext x
    exact LinearMap.ext (fun _ => u.natural _ (Scheme.pt_ptOs f x).symm _))

lemma Hom.H_pull (u : A.Hom B) (f : Y ⟶ X) {i : ℤ} (x : A.H i) :
    (u.pull f).H i (A.pullH f i x) = B.pullH f i (u.H i x) := by
  have e := congrArg (fun m => m.H i) (u.pull_comm f)
  rw [ModSh.Map.postcomp_H, ModSh.Map.precomp_H] at e
  exact DFunLike.congr_fun e x

/-- Short exact at all points, hence remains exact on pullback. -/
def SES (f : A.Hom B) (g : B.Hom C) : Prop :=
  ∀ ⦃R : Type⦄ [CommRing R] [IsLocalRing R] (x : X.pt R),
    Injective (f.app x) ∧ Exact (f.app x) (g.app x) ∧ Function.Surjective (g.app x)

namespace SES

variable {f : A.Hom B} {g : B.Hom C}

lemma sheaf (h : SES f g) : ModSh.ShortExact f.sheaf g.sheaf :=
  ⟨fun _ => (h _).1, fun _ => (h _).2.1, fun _ => (h _).2.2⟩

omit [Framed A] [Framed B] [Framed C] [IsLocallyNoetherian X] [IsLocallyNoetherian Y] in
lemma pull (h : SES f g) (a : Y ⟶ X) : SES (f.pull a) (g.pull a) :=
  by intro _ _ _ y; exact h (a.pt y)

variable {i j : ℤ}

def conn (h : SES f g) (e : i + 1 = j) : C.H i →+ A.H j := h.sheaf.conn e

lemma conn_pull (h : SES f g) (a : Y ⟶ X) (e : i + 1 = j) (x : C.H i) :
    (h.pull a).conn e (C.pullH a i x) = A.pullH a j (h.conn e x) :=
  h.sheaf.conn_arrow (h.pull a).sheaf _ _ _ (f.pull_comm a) (g.pull_comm a) e x


lemma conn_nat {D E G : Bundle X} [Framed D] [Framed E] [Framed G]
    {m : D.Hom E} {n : E.Hom G} (h : SES f g) (k : SES m n)
    (r : A.Hom D) (s : B.Hom E) (t : C.Hom G)
    (l : m.comp r = s.comp f) (p : n.comp s = t.comp g)
    (e : i + 1 = j) (x : C.H i) :
    k.conn e (t.H i x) = r.H j (h.conn e x) :=
  h.sheaf.conn_natural k.sheaf r.sheaf s.sheaf t.sheaf
     (congrArg Hom.sheaf l) (congrArg Hom.sheaf p) e x

lemma les (h : SES f g) : Cx.LES f.H g.H (fun _ _ e => h.conn e) := h.sheaf.les

end SES

def one (X : Scheme.{0}) [IsLocallyNoetherian X] : (unit X).sheaf.Sections :=
  Sheets.mkGlobal _ (fun x => (1 : X.Os x))
    (Sheets.global_of_regAt (fun _ => (unit X).regAt_iff.mpr (Filter.Eventually.of_forall
      (fun _ _ g => map_one (X.generizationOs g)))))

def oneClass (X : Scheme.{0}) [IsLocallyNoetherian X] : (unit X).H 0 :=
  (unit X).sheaf.hZero (one X)

lemma pullH_one (f : Y ⟶ X) : (unit X).pullH f 0 (oneClass X) = oneClass Y := by
  unfold oneClass pullH
  rw [ModSh.Map.H_hZero]
  change (unit Y).sheaf.hZero _ = _
  congr 1
  apply Sheets.Hom.ext
  funext y _
  exact map_one (f.mapOs y)

end Bundle

end OAI.AlgebraicGeometry.FunctionFieldBSD.Lift
