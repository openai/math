module

public import OAI.NumberTheory.Langlands.BlochKato.Price.Ink

/-!
# Shifting a labelled deal inside a rectangle to explicit coefficient equations
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Lynx.Whiskers

open Price
open scoped Classical

variable {X : Type} {s : Set X}

structure Square (x y : s) where
  S : Finset ℕ
  ne : x ≠ y
  cases (i : s) : i = x ∨ i = y

namespace Square

variable {x y : s} (B : Square x y)

abbrev Pair := ↥B.S × ↥B.S

def stamp (i : B.Pair) : Mark X :=
  Finsupp.single x.val i.1.val + Finsupp.single y.val i.2.val

lemma at_x (i : B.Pair) : B.stamp i x = i.1 := by
  simp [stamp, Subtype.coe_inj, B.ne.symm]

lemma at_y (i : B.Pair) : B.stamp i y = i.2 := by
  simp [stamp, Subtype.coe_inj, B.ne]

lemma outside (i : B.Pair) {z : X} (hx : x.val ≠ z) (hy : y.val ≠ z) :
    B.stamp i z = 0 := by simp [stamp, hx, hy]

lemma inj {i j : B.Pair} (h : ∀ z : s, B.stamp i z = B.stamp j z) : i = j :=
  Prod.ext (Subtype.ext (by simpa [at_x] using h x)) (Subtype.ext (by simpa [at_y] using h y))

variable {K : Type} [CommRing K]

def Fits (P : Pencil K X) : Prop :=
  ∀ m ∈ P.support, m ∈ Set.range B.stamp

lemma exists_fits (ne : x ≠ y) (cases : ∀ i : s, i = x ∨ i = y)
    {P Q : Pencil K X} (hp : P.On s) (hq : Q.On s) :
    ∃ B : Square x y, B.S.Nonempty ∧ B.Fits P ∧ B.Fits Q := by
  let ms := P.support ∪ Q.support
  let S := ms.image (· x.val) ∪ ms.image (· y.val)
  let B : Square x y := ⟨insert 0 S, ne, cases⟩
  have h (m) (hm : m ∈ ms) (hs : m.On s) : m ∈ Set.range B.stamp := by
    let i : B.Pair :=
      (⟨m x, Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hm))⟩,
       ⟨m y, Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hm))⟩)
    refine ⟨i, Finsupp.ext fun z => ?_⟩
    by_cases hz : z ∈ s
    · suffices ∀ z : s, B.stamp i z = m z from this ⟨z, hz⟩
      intro u
      rcases cases u with rfl | rfl
      · exact B.at_x _
      · exact B.at_y _
    rw [Mark.on_iff.mp hs _ hz, B.outside i (z := z) (fun e => hz (e ▸ x.property))
      (fun e => hz (e ▸ y.property))]
  exact ⟨B, ⟨0, Finset.mem_insert_self ..⟩, fun m hm =>
      h m (Finset.mem_union_left _ hm) (hp _ hm),
    fun m hm => h m (Finset.mem_union_right _ hm) (hq _ hm)⟩

lemma sum_rect {M : Type} [AddCommMonoid M] {P : Pencil K X} (h : B.Fits P)
    (f : Mark X → Coeff K → M) (h0 : ∀ m, f m 0 = 0) :
    ∑ m ∈ P.support, f m (P m) = ∑ i, f (B.stamp i) (P (B.stamp i)) := by
  have sub : P.support ⊆ Finset.univ.image B.stamp :=
    fun m hm => by simpa using h m hm
  rw [Finset.sum_subset sub (fun m _ hm => by rw [Finsupp.notMem_support_iff.mp hm, h0]),
    Finset.sum_image (fun i _ j _ e => B.inj fun _ => by rw [e])]

variable {O : Type} [CommRing O] [Algebra O K] (C : Pre O K s)
variable {P Q : Pencil K X}

private lemma expand (hp : B.Fits P) {d} (h : P.vars ⊆ d) (f : C.V) (l : Coeff K →ₗ[K] K) :
    ∑ i, l (P (B.stamp i)) • C.label (B.stamp i) f =
      ∑ j ∈ d, l (Finsupp.single j 1) • C.column P f j := by
  simp only [C.column_eq, Finset.smul_sum]
  rw [← B.sum_rect hp (fun m w => l w • C.label m f) (by simp), Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [← mul_smul, ← Finset.sum_smul]
  suffices l (P m) = ∑ j ∈ d, l (Finsupp.single j 1) * P m j by rw [this]
  have e : P m = ∑ j ∈ d, P m j • Finsupp.single j (1 : K) := by
    simpa using ((P m).sum_of_support_subset ((P.subset_vars m).trans h)
      (fun j w => w • Finsupp.single j (1 : K)) (by simp))
  conv_lhs => rw [e]
  simp only [map_sum, map_smul, smul_eq_mul, mul_comm]

section
variable [Fintype s]

private lemma uniform (hp : B.Fits P) (hq : B.Fits Q)
    {g f} (deal : C.Deal Q g P f) :
    ∃ a, ∀ l : Coeff K →ₗ[K] K,
      C.op Finset.univ a (∑ i, l (Q (B.stamp i)) • C.label (B.stamp i) g) =
      ∑ i, l (P (B.stamp i)) • C.label (B.stamp i) f := by
  let d := Q.vars ∪ P.vars
  obtain ⟨a, ha⟩ := (Pre.Gives.pre deal (Subtype.val : d → ℕ)).full_op
  refine ⟨a, fun l => ?_⟩
  rw [B.expand C hq (d := d) Finset.subset_union_left,
    B.expand C hp (d := d) Finset.subset_union_right, map_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [map_smul]
  exact congrArg (_ • ·) (ha ⟨j, hj⟩)

private lemma encode (g) :
    ∃ e : ∀ z, ℕ → (C.S z).R, ∀ m : Mark X,
      C.op Finset.univ (fun z => e z (m z)) (C.t C.u g) = C.label m g := by
  obtain ⟨a, ha⟩ := C.op_seat C.valid.support (fun _ : Unit => g)
  refine ⟨fun z i => (C.S z).t ((C.frame z).c i) (a z), fun m => ?_⟩
  rw [C.op_nat C.valid.nat, ha _ (), Pre.label, C.mark_univ]
  rfl

private lemma decode (f) :
    ∃ e : ∀ z, ℕ → (C.S z).R, ∀ i j : B.Pair,
      C.op Finset.univ (fun z => e z (B.stamp i z)) (C.label (B.stamp j) f) =
      if i = j then C.t C.u f else 0 := by
  obtain ⟨a, ha⟩ := C.op_seat C.valid.support (fun _ : Unit => f)
  refine ⟨fun z i => (C.S z).t ((C.frame z).r i) (a z), fun i j => ?_⟩
  rw [Pre.label, C.op_nat C.valid.nat, ha _ (), C.mark_univ, C.op_op]
  simp only [Pre.col, Frame.rc]
  split
  · subst j
    simp only [↓reduceIte, C.op_fix (fun z _ => C.valid.eu z)]
  · obtain ⟨z, h⟩ := not_forall.mp (mt B.inj ‹_›)
    rw [C.op_zero_of_apply (Finset.mem_univ z) (by simp [h])]
    simp

include B in
private lemma split_op (c : C.Maps) (w) :
    C.op Finset.univ c w = C.act x (c x) (C.act y (c y) w) := by
  have e : Finset.univ = ({x, y} : Finset s) := by
    ext z; simp [B.cases z]
  rw [e, C.op_insert (by simpa using B.ne), C.op_singleton, Module.End.mul_apply]

end

/-- Read a deal as a family of two-site transformations.
Each site's operator depends only on the input and output labels there. -/
theorem shift (hp : B.Fits P) (hq : B.Fits Q)
    {g f} (deal : C.Deal Q g P f) :
    ∃ (b : B.Pair → (C.S x).R) (a : B.Pair → (C.S y).R),
      ∀ (l : Coeff K →ₗ[K] K) (i : B.Pair),
        l (P (B.stamp i)) • C.t C.u f =
        ∑ j : B.Pair, l (Q (B.stamp j)) •
          C.act x (b (i.1, j.1)) (C.act y (a (i.2, j.2)) (C.t C.u g)) := by
  let : Fintype s := ⟨{x, y}, fun z => by simpa using B.cases z⟩
  obtain ⟨c, hc⟩ := B.uniform C hp hq deal
  obtain ⟨e, he⟩ := encode C g
  obtain ⟨d, hd⟩ := B.decode C f
  let gate z (j : B.Pair) := d z j.1 * c z * e z j.2
  refine ⟨gate x, gate y, fun l i => ?_⟩
  have h := congrArg (C.op Finset.univ (fun z => d z (B.stamp i z))) (hc l)
  symm
  simp only [map_sum, map_smul, hd, smul_ite, smul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at h
  refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) h
  rw [← he, C.op_op, C.op_op, B.split_op, B.at_x, B.at_x, B.at_y, B.at_y]

end Square

end OAI.NumberTheory.Langlands.BlochKato.TP.Lynx.Whiskers
