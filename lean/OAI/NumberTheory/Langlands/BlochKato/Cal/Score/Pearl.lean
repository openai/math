module

public import OAI.NumberTheory.Langlands.BlochKato.Cal.Solo
public import OAI.NumberTheory.Langlands.BlochKato.Cal.Cloth.Glaze

/-!
# Glazing by noise arrows
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Cal
open EN Probability.Langlands.Cov _root_.Filter Grant
open scoped Topology _root_.Matrix.Norms.Frobenius _root_.OAI.NumberTheory.Langlands.Matrix.Norms.Frobenius

variable {g : Ground} {D : Hub} {r : ℝ} {Ω : Type} {p : Run Ω}
    {R J : Type} {N : R → ℕ} [∀ a, NeZero (N a)]
    {s : Score g D (Tag.shape (J := J) N)}
    {m n : Type} [Fintype m] [Fintype n]

namespace Score
open Cloth
variable (s)

abbrev step (a : Marker R J) := s.inner (.showM a)

def pearl : Glaze R J D.W :=
  fun k a b => Bead D k (s.step a) (s.step b)

omit [∀ a, NeZero (N a)] [Fintype m] in
lemma pitch_fringe (S : Stack (Marker.shape N) m) :
    s.pitch S.fringe = s.step ∘ S.tag := by
  funext i
  obtain ⟨⟨⟨a,h⟩,x⟩,rfl⟩ := S.coord.surjective i
  change s.pitch S.fringe (a.emb x) = s.step (S.tag (a.emb x))
  rw [show S.tag (a.emb x) = _ from S.tag_slot ⟨_,h⟩ x]
  exact S.fringe.levels_has _ _ (S.fringe_has h) _

omit [Fintype n] in
lemma dots_chord (S : Stack (Marker.shape N) m) (T : Stack (Marker.shape N) n)
    {B A} (h : Dots s.pearl p S T B A) :
    Chord D p (s.pitch (S.sum T).fringe ∘ Sum.inl) (s.pitch (S.sum T).fringe ∘ Sum.inr)
      A (fun i => (B i).mulVec) := by
  rw [pitch_fringe, Stack.tag_sum]
  exact bead_chord (B := B) h

variable {s}

lemma Tuned.glazed (H : s.Tuned r) : s.cloth.Glazed s.pearl where
  zero := .of_forall fun _ _ _ => H.tune.zero
  neg := .of_forall fun _ _ _ _ _ h => Bead.neg h
  soft {Ω p m n} _ _ _ _ S T B _ h _ d _ _ q u e := by
    have g := H.tune.chordNear (d := s.pitch (S.sum T).fringe) (q.timbre p) (u.timbre p)
      (s.dots_chord S T h) (.of_limit d) small_vanishing (pays_vanishing e)
    have f (i) : Strip.shear (B i) = Noise.lowerGate (B i).mulVec :=
      Lab.Gate.ext fun _ => by rw [Strip.shear_apply, Noise.lowerGate_apply]
    simp only [f]
    exact g.limit (.of_forall fun _ => dist_nonneg)

private lemma singleTag {κ : Type} {E : κ → Type} (a : κ) (x : E a) :
    (Stack.single E a).tag x = a :=
  Stack.tag_slot _ ⟨⟨a,.refl _⟩,rfl⟩ x

/-- Ideal approval and note payment for placing a matrix pair
(word gate Y, complex matrix A) between tags. -/
def Pluck (s : Score g D (Tag.shape (J := J) N))
    (d : Fogs g p) (b : Grant p) (a t : Tag R J)
    (Y : ∀ i, Matrix (t.shape N) (a.shape N) (D.W (p.k i)))
    (A : Ω → Matrix (t.shape N) (a.shape N) ℂ) :=
  ∃ B, Beaded D p (s.inner a) (s.inner t) B A ∧
    b.Pays fun i => (d i).ink (s.note a _) (s.note t _) (Y i) (B i)

variable {d w : Fogs g p} {b : Grant p}

lemma Pluck.touch {a t : Marker R J} {Y A}
    (h : s.Pluck d b (.showM a) (.showM t) Y A) :
    s.cloth.Touched s.pearl d b (.single _ a) (.single _ t) Y A := by
  obtain ⟨B,c,v⟩ := h
  refine ⟨B, ?_, ?_⟩
  · simp only [Inks,pot_single]
    exact v
  · simp only [Dots,singleTag]
    exact c.mono fun _ x i j => x j i

omit [∀ a, NeZero (N a)]

lemma Pluck.weaken {a t : Tag R J} {Y A}
    (h : s.Pluck d b a t Y A) {b' : Grant p} (h' : b ≤ b') :
    s.Pluck d b' a t Y A := let ⟨_,c,v⟩ := h; ⟨_,c,h' v⟩

lemma pairSolo (g : Scene d w) {a t : Tag R J}
    {A : ℕ → Matrix (t.shape N) (a.shape N) ℂ} {Y}
    (h : s.Pluck d (tiny p) a t Y (fun i => A (p.k i))) :
    s.PairSolo a t A := let ⟨_,c,v⟩ := h; ⟨_,_,_,_,_,_,g,c,v⟩

lemma Pluck.congr {a t : Tag R J} {Y A Y' A'}
    (h : s.Pluck d b a t Y A)
    (e : ∀ᶠ i in p.f, Y i = Y' i) (f : A =ᶠ[p.f] A') :
    s.Pluck d b a t Y' A' := by
  obtain ⟨B,c,v⟩ := h
  refine ⟨B,?_,v.congr ?_⟩
  · filter_upwards [f,c] with i e h
    rw [← e]
    exact h
  · filter_upwards [e] with i e
    rw [e]

end Score

end OAI.NumberTheory.Langlands.BlochKato.Cal
