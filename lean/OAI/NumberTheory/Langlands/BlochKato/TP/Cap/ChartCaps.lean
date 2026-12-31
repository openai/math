module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Cap.Bridge

/-!
# Polynomial identities of caps
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Cap

open ED ED.Torsion

variable {W Z : Type} [AddCommMonoid W] [AddCommMonoid Z]
  {X Y R : Type} [CommRing R] [Algebra K0 R]

/-- Matrix equivalence for projectors. -/
def Same (Q Q' : Mat R) := Q * Q' = Q' ∧ Q' * Q = Q

omit [Algebra K0 R] in
lemma Same.trans {Q Q' Q'' : Mat R} (h : Same Q Q') (h' : Same Q' Q'') :
    Same Q Q'' :=
  ⟨by rw [← h'.1, ← mul_assoc, h.1], by rw [← h.2, ← mul_assoc, h'.2]⟩

namespace Bridge

open Matrix

def Scans (G : Bridge W X R) (q : X → Mat K0) (Q : Mat R) : Prop :=
  ∀ i j, G 0 (fun x => q x i j) (Q i j)

variable {G : Bridge W X R} {q q' : X → Mat K0} {Q Q' : Mat R}

lemma Scans.eq (h : G.Scans q Q) (h' : G.Scans q' Q') (e : ∀ x, q x = q' x) :
    Q = Q' := Matrix.ext fun _ _ => G.eq (h ..) (h' ..) (fun x => by rw [e])

lemma Scans.mul (h : G.Scans q Q) (h' : G.Scans q' Q') :
    G.Scans (fun x => q x * q' x) (Q * Q') := by
  intro i j
  exact G.sum (s := Finset.univ) (f := fun k x => q x i k * q' x k j)
    (fun k _ => by simpa using! G.mul (h i k) (h' k j))

lemma Scans.trace (h : G.Scans q Q) :
    G 0 (fun x => trace (q x)) (trace Q) := G.sum (fun i _ => h i i)

lemma Scans.add (h : G.Scans q Q) (h' : G.Scans q' Q') :
    G.Scans (fun x => q x + q' x) (Q + Q') := fun i j => G.add (h i j) (h' i j)

lemma Scans.neg (h : G.Scans q Q) :
    G.Scans (fun x => -q x) (-Q) := fun i j => G.neg (h i j)

lemma Scans.op {ι : Type} {q : X → ι → Mat K0} {Q : ι → Mat R}
    (h : ∀ i, G.Scans (fun x => q x i) (Q i)) (p : Mat (Poly ι)) :
    G.Scans (fun x => op p (q x)) (op p Q) :=
  fun i j => G.polynomial (v := fun x (i : ι × Vars) => q x i.1 i.2.1 i.2.2)
    (a := fun i => Q i.1 i.2.1 i.2.2)
    (fun i => h i.1 i.2.1 i.2.2) (p i j)

lemma scans_free (G : Bridge W X R) (A : Mat R) :
    (G.pair (free (fun i : Vars => A i.1 i.2))).Scans
      (fun p => of (fun i j => p.2 (i,j))) A :=
  fun i j => G.snd _ (free_var _ (i,j))

variable [Quartic]

/-- Cap with extended scalar references. -/
def Reads (G : Bridge W X R) (x : X → P) (Q : Mat R) : Prop :=
  ∃ q, G.Scans q Q ∧ ∀ t, IsRef (x t) (q t)

lemma reads_ref (G : Bridge W X R) {x Q} (h : IsRef x Q) :
    G.Reads (fun _ => x) (Q.map (algebraMap K0 R)) :=
  ⟨fun _ => Q, fun _ _ => G.const _, fun _ => h⟩

variable {x y : X → P}

namespace Reads

lemma fst (h : G.Reads x Q) (H : Bridge Z Y R) :
    (G.pair H).Reads (x ∘ Prod.fst) Q := by
  obtain ⟨q,hq,hr⟩ := h
  exact ⟨q ∘ Prod.fst, fun i j => G.fst H (hq i j),fun _ => hr _⟩

lemma snd (h : G.Reads x Q) (H : Bridge Z Y R) :
    (H.pair G).Reads (x ∘ Prod.snd) Q := by
  obtain ⟨q,hq,hr⟩ := h
  exact ⟨q ∘ Prod.snd, fun i j => H.snd G (hq i j),fun _ => hr _⟩

lemma valid (h : G.Reads x Q) : Valid Q := by
  obtain ⟨q,hq,hr⟩ := h
  intro p hp
  exact G.eq (G.polynomial (v := fun x (i : Vars) => q x i.1 i.2)
    (a := fun i => Q i.1 i.2)
    (fun i => hq i.1 i.2) p) (G.zero _) (fun t => hp _ _ (hr t))

lemma same (h : G.Reads x Q) (h' : G.Reads y Q') (e : ∀ t, red (x t) = red (y t)) :
    Same Q Q' := by
  obtain ⟨q,hq,hr⟩ := h
  obtain ⟨q',hq',hr'⟩ := h'
  exact ⟨(hq.mul hq').eq hq' (fun t =>
    ((hr t).of_red (e t)).projects.mul_eq (hr' t).projects),
    (hq'.mul hq).eq hq (fun t =>
      (hr' t).projects.mul_eq ((hr t).of_red (e t)).projects)⟩

lemma trace (h : G.Reads x Q) : Matrix.trace Q = 1 := by
  obtain ⟨q,hq,hr⟩ := h
  exact G.eq hq.trace G.one (fun t => (hr t).projects.trace_eq)

lemma sandwich_scans (h : G.Reads x Q) {A} (hA : G.Scans q A) :
    Q * A * Q = Matrix.trace (Q * A) • Q := by
  obtain ⟨r,hr,hx⟩ := h
  refine ((hr.mul hA).mul hr).eq (q' := fun t => Matrix.trace (r t * q t) • r t)
    (fun i j => ?_) (fun t => (hx t).projects.sandwich _)
  simpa using! G.mul (hr.mul hA).trace (hr i j)

lemma sandwich (h : G.Reads x Q) (A) :
    Q * A * Q = Matrix.trace (Q * A) • Q :=
  (h.fst _).sandwich_scans (G.scans_free A)

lemma also (h : G.Reads x Q) (s : Same Q Q') (hq : G.Scans q Q') :
    G.Reads x Q' := by
  obtain ⟨r,hr,hx⟩ := h
  refine ⟨fun t => r t + r t * q t + -(r t * q t * r t), ?_, ?_⟩
  · have H := (hr.add (hr.mul hq)).add ((hr.mul hq).mul hr).neg
    rwa [s.1,s.2,add_right_comm Q Q',add_neg_cancel,zero_add] at H
  · intro t
    apply (hx t).projects.iff.mpr
    simp only [mul_add, mul_neg, add_mul, neg_mul]
    have e := (hx t).projects.mul_eq (hx t).projects
    constructor
    · rw [← mul_assoc, ← mul_assoc, ← mul_assoc,e]
    · rw [mul_assoc (r t * q t),e]
      abel

end Reads
end Bridge

variable [Quartic]

lemma Valid.reads {Q : Mat R} (h : Valid Q) :
    ∃ (X : Type) (G : Bridge Unit X R) (x : X → P), G.Reads x Q := by
  let X := {p : P × Mat K0 // IsRef p.1 p.2}
  exact ⟨X, Bridge.presented (fun (t : X) (i : Vars) => t.val.2 i.1 i.2) (fun i : Vars => Q i.1 i.2)
    (fun p hp => h p (fun x q hx => hp ⟨(x,q),hx⟩)),
    (fun t => t.val.1), (fun t => t.val.2),
    fun i j => Bridge.presented_var _ _ _ (i,j), fun t => t.property⟩

lemma Valid.same {Q : Mat R} (h : Valid Q) : Same Q Q := by
  obtain ⟨_,_,_,r⟩ := h.reads
  exact r.same r (fun _ => rfl)

lemma Valid.extend {Q Q' : Mat R} (h : Valid Q) (s : Same Q Q') :
    ∃ (X : Type) (G : Bridge (Unit × Unit) X R) (x : X → P), G.Reads x Q ∧ G.Reads x Q' := by
  obtain ⟨_,G,_,r⟩ := h.reads
  exact ⟨_,_,_,r.fst _,(r.fst _).also s (G.scans_free Q')⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Cap
