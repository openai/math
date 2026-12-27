module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Scan
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.MatrixMaps
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Budget.BudgetLight

/-!
# Reindexable panels

We cut the wires at a list of cuts in the model twist type of the plot.
We keep a copy of the sensor cuts so that they can be definitionally
equal on reindexing.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short

open P2 SharedCat Log

variable {α β I : Type} {b : Budget α} {c : Budget β}

/-- Sonde.tw at ordinary twists. -/
def rail (b : Budget α) (i : α) (p : Nat.Primes) : TMap (OTb b I) (STw p I) :=
  TMap.ofHom ((STw.ofTT p).comp ((Dial.ord b I).eval i))

structure Panel (b : Budget α) (I : Type) where
  cuts : List (Cut (OTb b I))
  atix : ∀ (_ : α) (p : Nat.Primes), List (Cut (STw p I))
  aligns : ∀ i p, atix i p = cuts.map (rail b i p).cut

namespace Panel

def ofList (ps : List (Cut (OTb b I))) : Panel b I :=
  ⟨ps,fun i p => ps.map (rail b i p).cut,fun _ _ => rfl⟩

@[elab_as_elim, cases_eliminator]
def elim {motive : Panel b I → Sort*} (P : Panel b I)
    (mk : ∀ ps, motive (ofList ps)) : motive P := by
  obtain ⟨ps,u,h⟩ := P
  have : u = (ofList ps).atix := funext fun i => funext (h i)
  subst u
  exact mk _

@[ext]
theorem ext {P Q : Panel b I} (h : P.cuts = Q.cuts) : P = Q := by
  cases P with | mk ps =>
  cases Q with | mk qs =>
  exact congrArg ofList h

def nil : Panel b I := ofList []

def cons (p : Cut (OTb b I)) (P : Panel b I) : Panel b I :=
  ⟨p :: P.cuts, fun i q => (rail b i q).cut p :: P.atix i q, fun i q => by
    rw [P.aligns]; rfl⟩

def append (P Q : Panel b I) : Panel b I :=
  ⟨P.cuts ++ Q.cuts, fun i p => P.atix i p ++ Q.atix i p, fun i p => by
    rw [P.aligns,Q.aligns,List.map_append]⟩

def pull (P : Panel b I) (r : β → α) (hr : (b.comp r).LinLe c) : Panel c I :=
  ⟨P.cuts.map (Twist.reindexMap r hr.lin).cut, fun i => P.atix (r i), fun i p => by
    rw [P.aligns,List.map_map]; rfl⟩


@[simp]
theorem cuts_ofList (ps : List (Cut (OTb b I))) : (ofList ps).cuts = ps := rfl
@[simp]
theorem cuts_nil : (nil : Panel b I).cuts = [] := rfl
@[simp]
theorem cuts_cons (P : Panel b I) (p) : (P.cons p).cuts = p :: P.cuts := rfl
@[simp]
theorem cuts_append (P Q : Panel b I) :
    (P.append Q).cuts = P.cuts ++ Q.cuts := rfl
@[simp]
theorem cuts_pull (P : Panel b I) (r : β → α) (hr : (b.comp r).LinLe c) :
    (P.pull r hr).cuts = P.cuts.map (Twist.reindexMap r hr.lin).cut := rfl

end Panel

variable {R : Realization} {B : α → AxBlock ℝ I}

abbrev plate (s : Sonde R b B) := s.tw (.ord b I)

def Panel.on (P : Panel b I) (s : Sonde R b B) := P.atix s.i s.p

theorem Panel.on_eq (P : Panel b I) (s : Sonde R b B) :
    P.on s = P.cuts.map (plate s).cut := P.aligns s.i s.p

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short
