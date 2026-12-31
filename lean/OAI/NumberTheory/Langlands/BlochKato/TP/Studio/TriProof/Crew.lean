module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.TriProof.Signal
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.InvoiceOps
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Loom.CutFar

/-!
# Crew for triangle guards

Package frame properties. Computing on fully paid slots. Replacing one
leaf at high width by a mark via guarded comparison.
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

structure Crew (F : Fabric E.R (Twist P S)) (t : Bed P S ℝ)
    (a : Roads S) (κ : Finset ℕ → ℝ) : Prop where
  rug : t.rug = 0
  b (i : ℕ) : 0 ≤ t.b i
  loom : F.Loom t a
  bounds : F.Bounds t a
  boost : F.Boost t a
  invoice : F.Invoice t a κ
  fin {l : Route P S} (hl : l.Legal a) (d : Twist P S) : (F.slot l.cuts d).betti 0 ≠ ∞
  ston {l : Route P S} (hl : l.Legal a) (d : Twist P S) : E.Stone ((F.slot l.cuts d).H 0)

structure Paid (a : Roads S) (l : Route P S) (I : Finset ℕ) : Prop where
  legal : l.Legal a
  pay : l.pay = I
  used : l.used = I

section
omit [IsOrderedAddMonoid P] [IsOrderedAddMonoid S] [Turn S]

lemma Paid.eq (hl : Paid a l I) : l.pay = l.used := hl.pay.trans hl.used.symm

lemma Paid.tag (hl : Paid a l I) (hi : i ∉ I) {p : P} (hp : 0 ≤ p) :
    Paid a (l.cons (.tag i p)) (insert i I) := by
  constructor <;> simp [hp,hi,hl.legal,hl.used,hl.pay]

lemma Paid.edge (hl : Paid a l I) (hi : i ∈ I) (hj : j ∉ I)
    (hc : (Job.edge (P := P) j i x).Legal a) :
    Paid a (l.cons (.edge j i x)) (insert j I) :=
  ⟨⟨hc, by simpa [hl.used], hl.legal⟩, by simp [hl.pay],
    by simp [hl.used, Finset.insert_union, Finset.insert_eq_of_mem hi]⟩

end

lemma Crew.length (C : Crew F t a κ) (hl : Paid a l I) (hd : d.axes ⊆ I) :
    ((F.slot l.cuts d).betti 0).toReal = κ I * l.fee t := by
  rw [← hl.pay] at hd ⊢
  have h := C.boost.pure_full C.rug hl.legal hl.eq C.b C.loom.ok hd
  rw [← C.invoice.full C.loom.ok hl.legal hl.eq hd, DC.euler_of_single _ h]
  simp

lemma Crew.replace (C : Crew F t a κ) (hl : Paid a l I) (hj : j ∉ I)
    (he : e.axes ⊆ insert j I) {q : P} (hq : 0 ≤ q)
    (high : t.pole q ≤ t.w e j)
    {c : Twist P S} (guard : F.Guard (insert (mark j q) l.cuts) c) :
    Onto F e (insert c l.cuts) (insert (mark j q) l.cuts) := by
  refine onto_step guard (C.loom.route_mark hl.legal (by rwa [hl.pay]) hq) ?_
  rw [← hl.pay] at he
  have free := C.loom.ok.pays_one_off he
  refine C.boost.pure_warm C.rug hl.legal hl.eq (d := e - mark j q)
    (by simpa) ?_ _ (by decide)
  intro m hm
  rw [t.w_sub, t.shift_mark]
  by_cases h : j = m
  · subst m; simpa
  · have hm' : m ∉ e.axes := fun ha =>
      h ((Finset.mem_insert.mp (he ha)).resolve_right hm).symm
    simpa [t.w_of_outside_axes hm', h] using C.b m

end TriProof

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
