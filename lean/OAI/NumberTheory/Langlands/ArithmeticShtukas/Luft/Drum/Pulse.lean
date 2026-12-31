module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Luft.Drum
import OAI.NumberTheory.Langlands.LatticeModifications.TesterMat
import OAI.NumberTheory.Langlands.LatticeModifications.TesterCar

/-!
# Pairing the entries of the kite legs

We need a pairing stable under sums and composition.
It must match pure arrows coming from assembly, and the paid
arrows issued for plain increments.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Luft.Drum

open LatticeModifications Supply PIT Insert Kite Kite.Draw
open scoped Ac

variable {D A : Bench} {I : Type} (d : Drum D A I)

@[instance_reducible]
def bit (x : Atom D.N Grade) (i : I) : Atom A.N Grade :=
  ⟨x.g,d.part x.aux i⟩

@[instance_reducible]
def pkt (x : Pkt D.N Grade) (i : I) : Pkt A.N Grade :=
  ⟨x.idx,fun k => d.bit (x.term k) i⟩

variable (R : Graded D.N Grade) (S : I → Graded A.N Grade)

abbrev Cuts (T : Grade → D.N) :=
  (i : I) → Trim (fun g => d.part (T g) i) (S i)

/-- A relation between entries of matrices. -/
structure Pair where
  rel : ∀ {g : Grade} {X Y : D.N}, Car R D.A g X Y →
    (∀ i, Car (S i) A.A g (d.part X i) (d.part Y i)) → Prop

variable {d R S}
    (e : d.Pair R S) {T : Grade → D.N} (t : Trim T R) (c : d.Cuts S T)

def Pair.mat {p q} (f : Mat R D.A p q) (g : ∀ i, Mat (S i) A.A (d.pkt p i) (d.pkt q i)) :=
  ∀ j k, e.rel (f.at j k) (fun i => (g i).at j k)

structure Pulse (K : Kit) : Prop where
  zero {g X Y} : e.rel (0 : Car R D.A g X Y) (fun _ => 0)
  add {g X Y} {x y : Car R D.A g X Y} {u v} : e.rel x u → e.rel y v →
    e.rel (x+y) (fun i => u i + v i)
  thenTo {g h k X Y Z} {x : Car R D.A g X Y} {y : Car R D.A h Y Z} {u v} (eq : g+h=k) :
    e.rel x u → e.rel y v → e.rel (x.thenTo y eq) (fun i => (u i).thenTo (v i) eq)
  pure {X Y} (f : ∀ i, A.Arr (d.part X i) (d.part Y i)) :
    e.rel (Car.pure _ _ (d.arrow f)) (fun i => Car.pure _ _ (f i))
  id (X) : e.rel (Car.pure _ _ (aid (D.F X))) (fun _ => Car.pure _ _ (aid _))
  paid {W : Tokens} : W.Plain → W ⊆ K.tokens →
    ∀ X (f : ∀ i, Coin A (d.part (T (deg W)) i)),
      e.rel (pay X (d.slot f ≫ₐ D.F.map (t.send _)))
        (fun i => pay _ (f i ≫ₐ A.F.map ((c i).send _)))

variable {e t c} {K : Kit} (h : Pulse e t c K)
namespace Pulse

private theorem regrade {g k X Y} {x : Car R D.A g X Y} {u}
    (eq : g = k) (a : e.rel x u) :
    e.rel (x.regrade eq) (fun i => (u i).regrade eq) := by
  subst k; exact a

include h

private theorem sum {g X Y} {J : Type} (s : Finset J)
    (x : J → Car R D.A g X Y) (u : J → _) (a : ∀ j, e.rel (x j) (u j)) :
    e.rel (∑ j ∈ s, x j) (fun i => ∑ j ∈ s, u j i) := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact h.zero
  | @insert j s ne ih => simp only [Finset.sum_insert ne]; exact h.add (a j) ih

theorem seq {p q r} {f : Mat R D.A p q} {g : Mat R D.A q r} {u v}
    (a : e.mat f u) (b : e.mat g v) :
    e.mat (f.seq g) (fun i => (u i).seq (v i)) :=
  fun j k => h.sum _ (fun l => (f.at j l).seq (g.at l k))
    (fun l i => ((u i).at j l).seq ((v i).at l k))
    (fun l => h.thenTo _ (a j l) (b l k))

variable {b : Bank} {m : Marker} {k : Fin b.n → ℕ} {X : D.N} {Z : Fin b.n → D.N}
    (u : d.Vials T b m k X Z)

theorem rim (p : Chart b m K) :
    e.mat (pour (d.mix u) t).rim (fun i => (pour (u i) (c i)).rim) := by
  intro j l
  exact regrade _ (h.paid (plain_tip b m) p.tip_sub X (fun i => (u i).point ⟨(),0⟩))

theorem row (p : Chart b m K) :
    e.mat (pour (d.mix u) t).row (fun i => (pour (u i) (c i)).row) := by
  intro j l
  by_cases z : Blank b m
  · simp only [Pattern.row,Mat.at,Pattern.rowEntry,dite_eq_left z]
    exact regrade _ (h.id X)
  · simp only [Pattern.row,Mat.at,Pattern.rowEntry,dite_eq_right z]
    exact regrade _ (h.paid (tab_plain b m _) (p.tab_sub _) X (fun i => (u i).dabs (slip k j)))

theorem post :
    e.mat (pour (d.mix u) t).post (fun i => (pour (u i) (c i)).post) := by
  intro j l
  unfold Pattern.post
  by_cases z : (slip k l).1 = j
  · subst j
    simp only [Mat.cols_same]
    exact regrade _ (h.pure (X := Z _) (Y := X) fun i => (u i).payout (slip k l))
  · simp only [Mat.cols_ne, Ne, z, not_false_eq_true]
    exact h.zero

theorem bar (p : Chart b m K) :
    e.mat (pour (d.mix u) t).bar (fun i => (pour (u i) (c i)).bar) :=
  h.seq (h.post u) (h.row u p)

theorem bundle {n : Marker} {s} {Y}
    (u : d.Bundle T b m n s X Y)
    (p : Chart b m K) (q : Chart b n K) :
    let x := (u.layer t).model
    let y i := u.model i (c i)
    e.mat x.la (fun i => (y i).la) ∧
    e.mat x.lm (fun i => (y i).lm) ∧
    e.mat x.rb (fun i => (y i).rb) ∧
    e.mat x.rm (fun i => (y i).rm) :=
  ⟨h.rim u.left p,h.bar u.left p,h.rim u.right q,h.bar u.right q⟩

end Pulse
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Luft.Drum
