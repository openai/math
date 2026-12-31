module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Enamel
import OAI.NumberTheory.Langlands.LatticeModifications.Whisk
import OAI.NumberTheory.Langlands.LatticeModifications.TesterMat

/-! # Matching respects grid algebra -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart
open LatticeModifications PIT
open scoped Ac

variable {I : Type} {B : Bench} {B' : I → Bench}
variable {R : Graded B.N Grade} {R' : ∀ i, Graded (B' i).N Grade}

namespace Enamel

variable {E : Enamel R R'}

section ent

variable {g h : Grade} {X Y : B.N} {X' Y' : ∀ i, (B' i).N}
variable {x : E.Cross X X'} {y : E.Cross Y Y'}

lemma Mate.regrade {f : Car R B.A g X Y}
    {f' : ∀ i, Car (R' i) (B' i).A g (X' i) (Y' i)}
    (hf : E.Mate x y f f') (e : g = h) :
    E.Mate x y (f.regrade e) (fun i => (f' i).regrade e) := by
  subst h; exact hf

lemma Mate.sum {T : Type*} (s : Finset T) {f : T → Car R B.A g X Y}
    {f' : ∀ i, T → Car (R' i) (B' i).A g (X' i) (Y' i)}
    (hf : ∀ t, E.Mate x y (f t) (fun i => f' i t)) :
    E.Mate x y (∑ t ∈ s, f t) (fun i => ∑ t ∈ s, f' i t) := by
  classical
  induction s using Finset.induction with
  | empty => simpa only [Finset.sum_empty] using E.zero x y g
  | @insert t _ ht ih =>
    simp only [Finset.sum_insert ht]
    exact E.add (hf t) ih

variable {a b c : E.Atom}
variable {f : Ent R B.A a.left b.left}
variable {f' : ∀ i, Ent (R' i) (B' i).A (a.right i) (b.right i)}

namespace EntMate

lemma car (hf : E.EntMate a b f f') : E.Mate a.cross b.cross f f' := hf

lemma id (a : E.Atom) : E.EntMate a a (Ent.id _ _ _) (fun _ => Ent.id _ _ _) :=
  (E.id a.cross).regrade (sub_self a.g).symm

lemma zero (a b : E.Atom) : E.EntMate a b 0 (fun _ => 0) := E.zero _ _ _

lemma seq {m : Ent R B.A b.left c.left}
    {m' : ∀ i, Ent (R' i) (B' i).A (b.right i) (c.right i)}
    (hf : E.EntMate a b f f') (hm : E.EntMate b c m m') :
    E.EntMate a c (f.seq m) (fun i => (f' i).seq (m' i)) :=
  E.thenTo _ hf.car hm.car

lemma wl (hf : E.EntMate a b f f') (c : E.Atom) :
    E.EntMate (c.mul a) (c.mul b) (f.wl c.left) (fun i => (f' i).wl (c.right i)) :=
  (E.whiskL c.cross hf.car).regrade _

lemma wr (hf : E.EntMate a b f f') (c : E.Atom) :
    E.EntMate (a.mul c) (b.mul c) (f.wr c.left) (fun i => (f' i).wr (c.right i)) :=
  (E.whiskR c.cross hf.car).regrade _

lemma congr (hf : E.EntMate a b f f')
    {g : Ent R B.A a.left b.left}
    {g' : ∀ i, Ent (R' i) (B' i).A (a.right i) (b.right i)}
    (h : g = f) (h' : ∀ i, g' i = f' i) : E.EntMate a b g g' := by
  rw [h, funext h']; exact hf

end EntMate

end ent

namespace MatMate

variable {a b c : E.Pkt}
variable {f m : Mat R B.A a.left b.left}
variable {f' m' : ∀ i, Mat (R' i) (B' i).A (a.right i) (b.right i)}

lemma id (a : E.Pkt) : E.MatMate a a (Mat.id _ _ _) (fun _ => Mat.id _ _ _) := by
  intro j k
  by_cases h : j = k
  · subst k
    simp only [Mat.id_same]; exact .id _
  · simp (disch := exact h) only [Mat.id_ne]; exact .zero _ _

lemma zero (a b : E.Pkt) : E.MatMate a b 0 (fun _ => 0) :=
  fun _ _ => .zero _ _

lemma add (hf : E.MatMate a b f f') (hm : E.MatMate a b m m') :
    E.MatMate a b (f + m) (fun i => f' i + m' i) :=
  fun j k => E.add (hf j k).car (hm j k).car

lemma smul (hf : E.MatMate a b f f') (q : ℚ) :
    E.MatMate a b (q • f) (fun i => q • f' i) :=
  fun j k => E.smul q (hf j k).car

lemma seq {g : Mat R B.A b.left c.left}
    {g' : ∀ i, Mat (R' i) (B' i).A (b.right i) (c.right i)}
    (hf : E.MatMate a b f f') (hg : E.MatMate b c g g') :
    E.MatMate a c (f.seq g) (fun i => (f' i).seq (g' i)) := by
  intro j k
  simp only [Mat.seq_at, EntMate]
  exact Mate.sum _ (fun t => ((hf j t).seq (hg t k)).car)

lemma wl (hf : E.MatMate a b f f') (c : E.Pkt) :
    E.MatMate (c.mul a) (c.mul b) (f.wl c.left) (fun i => (f' i).wl (c.right i)) := by
  rintro ⟨t,j⟩ ⟨u,k⟩
  by_cases h : t = u
  · subst u
    exact ((hf j k).wl (c.term t)).congr (Mat.wl_same ..) (fun _ => Mat.wl_same ..)
  · exact (EntMate.zero _ _).congr (Mat.wl_ne _ c.left _ _ h)
      (fun i => Mat.wl_ne _ (c.right i) _ _ h)

lemma wr (hf : E.MatMate a b f f') (c : E.Pkt) :
    E.MatMate (a.mul c) (b.mul c) (f.wr c.left) (fun i => (f' i).wr (c.right i)) := by
  rintro ⟨j,t⟩ ⟨k,u⟩
  by_cases h : t = u
  · subst u
    exact ((hf j k).wr (c.term t)).congr (Mat.wr_same ..) (fun _ => Mat.wr_same ..)
  · exact (EntMate.zero _ _).congr (Mat.wr_ne _ c.left _ _ h)
      (fun i => Mat.wr_ne _ (c.right i) _ _ h)

end MatMate

variable {p q r : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Pkt B.N Grade} {p' q' r' : ∀ i, _root_.OAI.NumberTheory.Langlands.LatticeModifications.Pkt (B' i).N Grade}
variable {f m : Mat R B.A p q} {f' m' : ∀ i, Mat (R' i) (B' i).A (p' i) (q' i)}

lemma Wrapped.unit (E : Enamel R R') :
    E.Wrapped (.unit _ _) (fun _ => .unit _ _) :=
  .mk (.unit E)

lemma Wrapped.mul (hp : E.Wrapped p p') (hq : E.Wrapped q q') :
    E.Wrapped (p.mul q) (fun i => (p' i).mul (q' i)) := by
  obtain ⟨a⟩ := hp
  obtain ⟨b⟩ := hq
  exact .mk (a.mul b)

namespace Matched

lemma id (hp : E.Wrapped p p') :
    E.Matched (Mat.id _ _ p) (fun i => Mat.id _ _ (p' i)) := by
  obtain ⟨a⟩ := hp
  exact .mk (.id a)

lemma zero (hp : E.Wrapped p p') (hq : E.Wrapped q q') :
    E.Matched (p' := p') (q' := q') (0 : Mat R B.A p q) (fun _ => 0) := by
  obtain ⟨a⟩ := hp
  obtain ⟨b⟩ := hq
  exact .mk (.zero a b)

lemma add (hf : E.Matched f f') (hm : E.Matched m m') :
    E.Matched (f + m) (fun i => f' i + m' i) := by
  obtain ⟨hf⟩ := hf
  exact .mk (hf.add ((matched_iff ..).mp hm))

lemma smul (hf : E.Matched f f') (t : ℚ) : E.Matched (t • f) (fun i => t • f' i) := by
  obtain ⟨hf⟩ := hf
  exact .mk (hf.smul t)

lemma seq {g : Mat R B.A q r} {g' : ∀ i, Mat (R' i) (B' i).A (q' i) (r' i)}
    (hf : E.Matched f f') (hg : E.Matched g g') :
    E.Matched (f.seq g) (fun i => (f' i).seq (g' i)) := by
  obtain ⟨hf⟩ := hf
  obtain ⟨c⟩ := hg.dst
  exact .mk (hf.seq ((matched_iff _ c).mp hg))

lemma wl (hf : E.Matched f f') (hr : E.Wrapped r r') :
    E.Matched (f.wl r) (fun i => (f' i).wl (r' i)) := by
  obtain ⟨hf⟩ := hf
  obtain ⟨c⟩ := hr
  exact .mk (hf.wl c)

lemma wr (hf : E.Matched f f') (hr : E.Wrapped r r') :
    E.Matched (f.wr r) (fun i => (f' i).wr (r' i)) := by
  obtain ⟨hf⟩ := hf
  obtain ⟨c⟩ := hr
  exact .mk (hf.wr c)

end Matched

end Enamel

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart
