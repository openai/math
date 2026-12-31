module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.TriProof.Crew
import Mathlib.Tactic.Ring

/-!
# One piece of the triangle guard

The two seams are directed from leaves j,k into center i; the prospective
guard g may be any positive twist. Suppose we cut at the center by a
small mark p. Compare the fully marked route with that where seams are
replaced by marks q,r at the leaves. Assume auxiliary guards:
* each seam guards the center and corresponding leaf mark;
* g guards both leaf marks.
When the leaf widths are high, this gives surjectivity and kills the
image of increase by g after comparison. Bound its length by the
kernel length via Invoice.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

namespace TriProof

open scoped ENNReal
variable {P S : Type} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
  [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [Turn S]

variable {E : Point} {F : Fabric E.R (Twist P S)} {t : Bed P S ℝ} {a : Roads S}
  {κ : Finset ℕ → ℝ} {l : Route P S} {I : Finset ℕ} {d e g : Twist P S}
  {i j k : ℕ} {x y : S}

/-- Auxiliary guards for one piece. -/
structure Piece (F : Fabric E.R (Twist P S)) (t : Bed P S ℝ) (i j k : ℕ)
    (x y : S) (g : Twist P S) (ε : ℝ) (p q r : P) : Prop where
  p0 : 0 ≤ p
  q0 : 0 ≤ q
  r0 : 0 ≤ r
  q_mass : t.pole q = max (t.mass x - ε) 0
  r_mass : t.pole r = max (t.mass y - ε) 0
  gx : F.Guard {mark i p, mark j q} (seam j i x)
  gy : F.Guard {mark i p, mark k r} (seam k i y)
  gg : F.Guard {mark j q, mark k r} g

/-- Add the two arms to a route. -/
def arms (i j k : ℕ) (x y : S) (l : Route P S) : Route P S :=
  .cons (.edge j i x) (.cons (.edge k i y) l)

structure Fork (P : Type) [AddCommGroup P] [Lattice P] (a : Roads S)
    (i j k : ℕ) (x y : S) : Prop where
  x_ok : (Job.edge (P := P) j i x).Legal a
  y_ok : (Job.edge (P := P) k i y).Legal a
  ne : j ≠ k

omit [Lattice P] [IsOrderedAddMonoid P] [IsOrderedAddMonoid S] in
lemma arms_tag {m : ℕ} {p : P} :
    insert (mark m p) (arms i j k x y l).cuts =
      (arms i j k x y (l.cons (.tag m p))).cuts := by
  simp [arms,Set.insert_comm]

omit [IsOrderedAddMonoid P] [IsOrderedAddMonoid S] [Turn S] in
lemma Fork.legal (H : Fork P a i j k x y) (hl : Paid a l I) (hj : j ∉ I) (hk : k ∉ I) :
    (arms i j k x y l).Legal a :=
  ⟨H.x_ok, by simp [hl.used,hj,H.ne,H.x_ok.1], H.y_ok, by simpa [hl.used], hl.legal⟩

omit [IsOrderedAddMonoid P] [IsOrderedAddMonoid S] [Turn S] in
lemma Fork.paid (H : Fork P a i j k x y) (hl : Paid a l I)
    (hi : i ∈ I) (hj : j ∉ I) (hk : k ∉ I) :
    Paid a (arms i j k x y l) (insert j (insert k I)) :=
  (hl.edge hi hk H.y_ok).edge (by simp [hi]) (by simp [H.ne,hj]) H.x_ok

lemma Crew.piece (C : Crew F t a κ) (H : Fork P a i j k x y)
    (hl : Paid a l I) (hi : i ∉ I) (hj : j ∉ I) (hk : k ∉ I)
    (h : d ≤ e) (he : e.axes ⊆ insert j (insert k (insert i I)))
    (wx : t.mass x ≤ t.w e j) (wy : t.mass y ≤ t.w e k)
    (le : d + g ≤ e) {ε : ℝ} (hε : 0 ≤ ε)
    {p q r} (piece : Piece F t i j k x y g ε p q r) :
    signal F (insert (mark i p) (arms i j k x y l).cuts) h ≤
      κ (insert j (insert k (insert i I))) * l.fee t *
        (t.mass x * t.mass y - max (t.mass x - ε) 0 * max (t.mass y - ε) 0) * t.pole p := by
  have cost {z} (hz : 0 ≤ z) : max (t.mass z - ε) 0 ≤ t.mass z :=
    max_le (sub_le_self _ hε) (by simpa using C.loom.ok.mass_mono hz)
  rw [arms_tag]
  let m := l.cons (.tag i p)
  have hm : Paid a m (insert i I) := hl.tag hi piece.p0
  have mi : i ∈ insert i I := Finset.mem_insert_self ..
  have mj : j ∉ insert i I := by simp [H.x_ok.1,hj]
  have mk : k ∉ insert i I := by simp [H.y_ok.1,hk]
  have mj' : j ∉ insert k (insert i I) := by simpa [H.ne] using mj
  have mk' : k ∉ insert j (insert i I) := by simpa [H.ne.symm] using mk
  have orig := H.paid hm mi mj mk
  let n := (m.cons (.tag k r)).cons (.tag j q)
  have replacement : Paid a n (insert j (insert k (insert i I))) :=
    (hm.tag mk piece.r0).tag mj' piece.q0
  have onto : Onto F e (arms i j k x y m).cuts n.cuts := by
    have h₁ := C.replace (hm.edge mi mk H.y_ok) mj' he piece.q0
      (piece.q_mass.le.trans ((cost H.x_ok.2.1).trans wx))
      (guard_grow piece.gx (by simp [Set.insert_subset_iff,m]))
    apply h₁.trans
    have h₂ := C.replace (hm.tag mj piece.q0) mk' (e := e)
      (by rwa [Finset.insert_comm]) piece.r0
      (piece.r_mass.le.trans ((cost H.y_ok.2.1).trans wy))
      (guard_grow piece.gy (by simp [Set.insert_subset_iff,m]))
    simpa [n,Set.insert_comm] using h₂
  have guard : F.Guard n.cuts g := guard_grow piece.gg (by simp [Set.insert_subset_iff,n])
  exact (signal_le guard h le onto (C.fin orig.legal _)).trans (le_of_eq (by
    rw [C.length orig he, C.length replacement he]
    simp only [arms,n,m,Route.fee,Job.fee,piece.q_mass,piece.r_mass]
    ring))

end TriProof

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
