module
public import OAI.NumberTheory.BSD.RADCOM.C06.Paired.Chamber.Expand
public import OAI.NumberTheory.BSD.RADCOM.C07.A.Loom.Shape

/-! Pairing, event validity and legality at expanded widths. -/

public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Paired
open SF Cones HMat

variable {Λ : Type*} {p q : Finset Pos} {i : ℕ}

@[simp] lemma mate_b (x : Pos) : mate x.b = x.a := by
  rw [mate, Function.leftInverse_invFun Pos.b_injective]

lemma mate_injOn (p) : Set.InjOn mate (yAxes p) := by
  intro i hi j hj h
  obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hi
  obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp hj
  simpa using h

lemma mate_mem (h : i ∈ yAxes p) : mate i ∈ zAxes p := by
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp h
  simpa

@[simp] lemma pairing_s (p) : (pairing (Λ := Λ) p).s = yAxes p := rfl

@[simp] lemma pairing_j (p) : (pairing (Λ := Λ) p).j = mate := rfl

@[simp] lemma pairing_tag (p) : (pairing (Λ := Λ) p).tag = fun _ g => g := rfl

lemma pairing_valid (p) : (pairing (Λ := Λ) p).Valid (yAxes p) (zAxes p) :=
  ⟨Finset.Subset.refl _, fun _ => mate_mem, mate_injOn p⟩

lemma pairing_signed [AddCommGroup Λ] (p) : (pairing (Λ := Λ) p).Signed :=
  fun _ _ => SignedTag.id

namespace Session

variable {T : Tower} {h : Color} {W : Coh} [W.Coords]
  {P : GoodSet} [W.RRegular P] {v : VMark T h W P} {K : ℝ}
  (S : Session v p K)

include S

lemma room : VMark.Room h (yAxes p) (zAxes p) where
  disjoint := axes_disjoint _ _
  color hi := by
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hi
    rw [Pos.color_a, S.color hx]

lemma y_eq : v.y = yAxes p := S.strong.y_eq

lemma goodE : ∀ q ∈ P, T.E.Good q := S.good .E

end Session

namespace Chamber

variable (k : Chamber)

@[simp] lemma test_s (i) : (k.test i).s = {i} := rfl

lemma test_price (i) : (k.test i).price = k.price := rfl

lemma valid_test (hi : i ∈ yAxes p) : (k.test i).Valid k.B (yAxes p) :=
  ⟨Finset.singleton_subset_iff.mpr hi, k.valid⟩

lemma event_mem_vars (v : Cones.Atom) :
    v ∈ (k.event q).vars ↔ ∃ i ∈ yAxes q, v = .cone (k.test i) := by
  rw [event]
  simp_rw [← Finset.mem_toList]
  induction (yAxes q).toList with
  | nil => simp
  | cons i l ih => simp [Event.cone,ih]

lemma event_interpret (q) (P : Cones.Atom → Prop) :
    (k.event q).interpret P ↔ ∀ i ∈ yAxes q, P (.cone (k.test i)) := by
  rw [event]
  simp_rw [← Finset.mem_toList]
  induction (yAxes q).toList with
  | nil => simp
  | cons i l ih => simp [Event.cone,ih]

lemma valid_event (sub : q ⊆ p) : (k.event q).Valid k.B (yAxes p) := by
  intro v hv
  obtain ⟨i,hi,rfl⟩ := (k.event_mem_vars _).mp hv
  exact k.valid_test (yAxes_mono sub hi)

lemma event_implies (sub : q ⊆ p) : (k.event p).Implies (k.event q) := by
  intro P
  rw [event_interpret, event_interpret]
  exact fun h i hi => h i (yAxes_mono sub hi)

lemma event_allows (q) (r : Grant Λ) :
    (k.event q).Allows r ↔ ∀ i ∈ yAxes q, (k.test i).Allows r :=
  k.event_interpret q _

lemma test_allows (r : Grant Λ) (i) :
    (k.test i).Allows r ↔ ∀ x ∈ r.b.cell.closed,
      Real.exp x.1 * r.y i + r.z i ≤ k.e - k.B.nuHi * x.2 := by
  simp [Cones.Test.Allows, Grant.cost, test]

lemma event_holds (q x n) :
    (k.event q).Holds x n ↔ ∀ i ∈ yAxes q, n i ≤ k.price.surplus x := by
  rw [Event.Holds, event_interpret]
  simp [Atom.Holds, Cones.Test.Holds, test_price]

namespace Good

variable {k} (g : k.Good) {A C D : HMat ℕ} (sub : q ⊆ p)
include g

lemma test_legal (hi : i ∈ yAxes p) (h : Fit p D) :
    (k.test i).Legal k.B (pairing (Λ := Λ) p) (k.expand p D) := by
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hi
  intro j hj t ht
  obtain rfl := Finset.mem_singleton.mp hj
  obtain ⟨A,C,f,rfl⟩ := h.split
  rw [pairing_j, mate_b, f.expand, diagonal_add, diagonal_add,
    diagonal_rat_smul, diagonal_rat_smul, diagonal_rat_smul, diagonal_rat_smul,
    f.z.on.diagonal_eq_zero b_notMem_zAxes, f.y.on.diagonal_eq_zero a_notMem_yAxes,
    mul_zero, mul_zero, zero_add, add_zero]
  exact g.legal (f.balance hx) ht

include sub

lemma event_legal (h : Fit p D) :
    (k.event q).Legal k.B (pairing (Λ := Λ) p) (k.expand p D) := by
  intro v hv
  obtain ⟨i,hi,rfl⟩ := (k.event_mem_vars _).mp hv
  exact g.test_legal (yAxes_mono sub hi) h

lemma tail (h : D ∈ arena p) :
    k.expand p D ∈ (k.event q).tail (yAxes p ∪ zAxes p) k.B (pairing (Λ := Λ) p) := by
  obtain ⟨D₀,f,le⟩ := h.2
  exact ⟨marks_eq p ▸ k.expand_width h.1, _,
    ⟨g.expand_dp f, g.event_legal sub f⟩, k.expand_mono p le⟩

end Good
end Chamber
end OAI.NumberTheory.BSD.RADCOM.Paired
