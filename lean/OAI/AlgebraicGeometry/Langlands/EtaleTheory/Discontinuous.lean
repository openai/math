module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Cech
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.CoeffStalk

/-! # Presheaves of discontinuous sections -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

open CategoryTheory Function

variable {S : Site} {X Y Z : Spc}

namespace Psh

/-- Presentation as discontinuous sections on charts. -/
structure Display (F : Psh X) (S : Site) where
  pt : S.Pt X → Ab
  coord {Y : Spc} {u : Y ⟶ X} (hu : S.Chart u) : F.val u →+ ∀ q : S.Pt Y, pt (q.map u)
  bij {Y : Spc} {u : Y ⟶ X} (hu : S.Chart u) : Bijective (coord hu)
  natural {Y Z : Spc} {u : Y ⟶ X} (f : Z ⟶ Y) (hu : S.Chart u)
    (hv : S.Chart (f ≫ u)) (s) (q) : coord hv (F.r u f s) q = coord hu s (q.map f)

def Discontinuous (F : Psh X) (S : Site) : Prop := Nonempty (F.Display S)

namespace Display

variable {F G : Psh X} (D : F.Display S)

/-- Transfer across a chartwise iso (contravariant). -/
def of (h : G.Hom F) (hb : ∀ ⦃Y⦄ (u : Y ⟶ X), S.Chart u → Bijective (h.app u)) :
    G.Display S where
  pt := D.pt
  coord hu := (D.coord hu).comp (h.app _)
  bij hu := (D.bij hu).comp (hb _ hu)
  natural f hu hv s q := by
    rw [AddMonoidHom.comp_apply, ← h.natural, D.natural]
    rfl

variable {P : Family X}

/-- Lift of a point to one member of a family. -/
structure Lift (P : Family X) (p : S.Pt X) where
  i : P.I
  y : S.space p.probe ⟶ P.U i
  w : y ≫ P.u i = p.x

variable {m n : ℕ}

def lifts (w : P.Word n) (q : S.Pt (P.meet w)) (j : Fin n) : Lift P (q.map (P.base w)) :=
  ⟨w j, q.x ≫ P.π w j, congrArg (q.x ≫ ·) (P.over w j)⟩

def meet {p : S.Pt X} (y : Fin n → Lift P p) : S.Pt (P.meet fun j => (y j).i) :=
  ⟨p.probe, P.lift _ p.x (fun j => (y j).y) (fun j => (y j).w)⟩

variable (h : P.Cover S)

/-- Re-index Čech cochains as functions of points and tuples of lifts. -/
def read (h : P.Cover S) (n : ℕ) : (F.cech P).X n →+ ∀ p, (Fin n → Lift P p) → D.pt p :=
  AddMonoidHom.mk'
    (fun s _ y => D.coord (h.base _) (s _) (meet y))
    (fun s t => funext fun _ => funext fun y =>
      congrFun (map_add (D.coord (h.base _)) (s _) (t _)) (meet y))

lemma bij_read (n : ℕ) : Bijective (D.read h n) := by
  constructor
  · intro s t e
    exact funext fun w => (D.bij (h.base w)).1 <| funext fun q =>
      congrFun (congrFun e _) (lifts w q)
  · intro g
    choose s hs using fun w => (D.bij (h.base w)).2 (fun q => g _ (lifts w q))
    exact ⟨s, funext fun _ => funext fun y => congrFun (hs _) (meet y)⟩

lemma read_map (α : Δ m n) (s p y) :
    D.read h n ((F.cech P).map α s) p y = D.read h m s p (fun j => y (α j)) :=
  D.natural (P.face _ α) (h.base _) (h.base _) (s _) (meet y)

def prepend (h : P.Cover S) (z : ∀ p : S.Pt X, Lift P p) (n : ℕ) :
    (F.cech P).X (n+1) →+ (F.cech P).X n :=
  (AddEquiv.ofBijective _ (D.bij_read h n)).symm.toAddMonoidHom.comp <|
    AddMonoidHom.mk' (fun s p y => D.read h _ s p (Fin.cons (z p) y))
      (fun s t => by rw [map_add]; rfl)

lemma read_prepend (z : ∀ p : S.Pt X, Lift P p) (n s p y) :
    D.read h n (D.prepend h z n s) p y = D.read h _ s p (Fin.cons (z p) y) :=
  congrFun (congrFun ((AddEquiv.ofBijective _ (D.bij_read h n)).apply_symm_apply
    (fun p y => D.read h _ s p (Fin.cons (z p) y))) p) y

def extra (h : P.Cover S) (z : ∀ p : S.Pt X, Lift P p) : (F.cech P).Extra where
  h := D.prepend h z
  left n s := (D.bij_read h n).1 <| funext fun p => funext fun y => by
    rw [read_prepend, read_map]
    simp
  natural α s := (D.bij_read h _).1 <| funext fun p => funext fun y => by
    rw [read_prepend, read_map, read_map _ _ α, read_prepend]
    apply congrArg (D.read h _ s p)
    funext j
    cases j using Fin.cases <;> simp

end Display

variable {F : Psh X}

lemma Discontinuous.qi (d : F.Discontinuous S) {P : Family X} (h : P.Cover S) :
    (F.cech P).aug.QI := by
  choose i y hy using fun p : S.Pt X => h.lift _ p.x
  exact (d.some.extra h fun p => ⟨i p, y p, hy p⟩).qi

lemma Discontinuous.of_pi {I : Type} {G : I → Psh X} (d : ∀ i, (G i).Discontinuous S)
    (f : ∀ i, F.Hom (G i))
    (hb : ∀ ⦃Y⦄ (u : Y ⟶ X), S.Chart u → Bijective (fun s i => (f i).app u s)) :
    F.Discontinuous S := by
  let D (i) := (d i).some
  refine ⟨{ pt := fun p => .of (∀ i, (D i).pt p)
            coord := fun hu => AddMonoidHom.mk'
              (fun s q i => (D i).coord hu ((f i).app _ s) q)
              (fun s t => funext fun q => funext fun i => by rw [map_add, map_add]; rfl)
            bij := ?_
            natural := ?_ }⟩
  · intro Y u hu
    refine ⟨fun _ _ e => (hb _ hu).1 <| funext fun i =>
      ((D i).bij hu).1 <| funext fun q => congrFun (congrFun e q) i, fun g => ?_⟩
    choose y hy using fun i => ((D i).bij hu).2 (fun q => g q i)
    obtain ⟨s,rfl⟩ := (hb u hu).2 y
    exact ⟨s, funext fun q => funext fun i => congrFun (hy i) q⟩
  · intro Y Z u v hu hv s q
    funext i
    change (D i).coord hv ((f i).app _ _) q = _
    rw [← (f i).natural, (D i).natural _ hu]
    rfl

end Psh

lemma Coeff.desc_of_discontinuous (A : Coeff X)
    (d : ∀ i, (A.term i).Discontinuous S)
    {P : Family X} (h : P.Cover S) : A.Desc P :=
  desc_of_row _ _ (fun j => (d j).qi h)

end OAI.AlgebraicGeometry.Langlands.EtaleTheory
