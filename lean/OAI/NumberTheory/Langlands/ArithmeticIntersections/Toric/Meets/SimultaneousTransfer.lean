module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Meets.SimultaneousAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Meets.Envelope
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Meets.Dual
import OAI.NumberTheory.Langlands.DegreeAlgebra

/-!
# Finite meet transfer: induction

Uses a finite-flatness input `PairingFlat`: the second-side tests
also have joint grids, sums are also tests.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Meets

/-! An inductive predicate for meets of n + 1 generators. -/

section
variable {A : Type} [Lattice A]

inductive Tower (P : A → Prop) : ℕ → A → Prop
  | test {a} : P a → Tower P 0 a
  | more {a b n} : Tower P n a → P b → Tower P (n + 1) (a ⊓ b)

namespace Tower
variable {P : A → Prop} {n m : ℕ} {a b : A}

lemma inf (ha : Tower P n a) (hb : Tower P m b) : ∃ k, Tower P k (a ⊓ b) := by
  induction hb with
  | test h => exact ⟨_, ha.more h⟩
  | more _ h ih =>
    obtain ⟨_, hx⟩ := ih
    rw [← inf_assoc]
    exact ⟨_, hx.more h⟩

lemma small (ha : Tower P n a) :
    ∃ s : Finset A, (∀ x ∈ s, P x) ∧ ∀ Q, (∀ x ∈ s, Q x) → Tower Q n a := by
  classical
  induction ha with
  | @test a h =>
    exact ⟨{a}, by simpa, fun _ hm => test (hm a (by simp))⟩
  | @more a b _ _ hb ih =>
    obtain ⟨s, hs, ht⟩ := ih
    refine ⟨insert b s, by simpa [hb], fun Q h => more ?_ (h b (by simp))⟩
    exact ht Q (fun x hx => h x (Finset.mem_insert_of_mem hx))

end Tower

variable [Add A]

/-- Distributive laws in a joint grid. -/
structure Dist (R : A → Prop) : Prop where
  inf {a b} : R a → R b → R (a ⊓ b)
  sup {a b} : R a → R b → R (a ⊔ b)
  add {a b} : R a → R b → R (a + b)
  sup_right {a b c} : R a → R b → R c → (a ⊓ b) ⊔ c = (a ⊔ c) ⊓ (b ⊔ c)
  add_right {a b c} : R a → R b → R c → (a ⊓ b) + c = (a + c) ⊓ (b + c)
  comm {a b} : R a → R b → (a ⊔ b) + (a ⊓ b) = a + b

variable {P : A → Prop}

/-- Induction over the number of scores in a meet. Sup and sum for
the final register use fewer inputs. -/
lemma Tower.check
    (localize : ∀ s : Finset A, (∀ a ∈ s, P a) → ∃ R, Dist R ∧ ∀ a ∈ s, R a)
    (plus : ∀ a b, P a → P b → P (a + b)) (max : ∀ a b, P a → P b → P (a ⊔ b))
    (T : A → Prop) (test : ∀ a, P a → T a)
    (step : ∀ a b, T a → T b → T (a ⊔ b) → T (a + b) →
      (a ⊔ b) + (a ⊓ b) = a + b → T (a ⊓ b))
    {n a} (h : Tower P n a) : T a := by
  obtain ⟨s, hs, ht⟩ := h.small
  obtain ⟨R, d, hr⟩ := localize s hs
  let Q x := P x ∧ R x
  have aux {n x} (hx : Tower Q n x) : R x := by
    induction hx with
    | test h => exact h.2
    | more _ h ih => exact d.inf ih h.2
  have sup {n x y} (hx : Tower Q n x) (hy : Q y) : Tower Q n (x ⊔ y) := by
    have t {x} (z : Q x) : Q (x ⊔ y) := ⟨max _ _ z.1 hy.1, d.sup z.2 hy.2⟩
    induction hx with
    | test z => exact .test (t z)
    | more hw z ih =>
      rw [d.sup_right (aux hw) z.2 hy.2]
      exact ih.more (t z)
  have add {n x y} (hx : Tower Q n x) (hy : Q y) : Tower Q n (x + y) := by
    have t {x} (z : Q x) : Q (x + y) := ⟨plus _ _ z.1 hy.1, d.add z.2 hy.2⟩
    induction hx with
    | test z => exact .test (t z)
    | more hw z ih =>
      rw [d.add_right (aux hw) z.2 hy.2]
      exact ih.more (t z)
  suffices ∀ k x, Tower Q k x → T x from
    this _ _ (ht _ (fun x h => ⟨hs _ h, hr _ h⟩))
  intro k
  induction k with
  | zero => rintro _ (_|_); exact test _ ‹Q _›.1
  | succ k ih =>
    intro x hx
    cases hx with
    | more hw z =>
      exact step _ _ (ih _ hw) (test _ z.1) (ih _ (sup hw z)) (ih _ (add hw z))
        (d.comm (aux hw) z.2)

lemma Dist.prod {B : Type} [Lattice B] [Add B] {Q : B → Prop}
    (u : Dist P) (v : Dist Q) : Dist (fun z : A × B => P z.1 ∧ Q z.2) where
  inf a b := ⟨u.inf a.1 b.1, v.inf a.2 b.2⟩
  sup a b := ⟨u.sup a.1 b.1, v.sup a.2 b.2⟩
  add a b := ⟨u.add a.1 b.1, v.add a.2 b.2⟩
  sup_right a b c := Prod.ext (u.sup_right a.1 b.1 c.1) (v.sup_right a.2 b.2 c.2)
  add_right a b c := Prod.ext (u.add_right a.1 b.1 c.1) (v.add_right a.2 b.2 c.2)
  comm a b := Prod.ext (u.comm a.1 b.1) (v.comm a.2 b.2)

end

variable {L M : Type} [CompleteLattice L] [Ranked L] [CutOK L]
  [CompleteLattice M] [Ranked M] [CutOK M]

lemma gridDist {Ω : Type} [Preorder Ω] [MeasurableSpace Ω] (G : Grid Ω L) :
    Dist (fun x => ∃ f, G.Realizes x f) where
  inf := by rintro _ _ ⟨_, a⟩ ⟨_, b⟩; exact ⟨_, a.inf b⟩
  sup := by rintro _ _ ⟨_, a⟩ ⟨_, b⟩; exact ⟨_, a.sup b⟩
  add := by rintro _ _ ⟨_, a⟩ ⟨_, b⟩; exact ⟨_, a.add b⟩
  sup_right := by
    rintro _ _ _ ⟨_, a⟩ ⟨_, b⟩ ⟨_, c⟩
    rw [((a.inf b).sup c).eq_iff ((a.sup c).inf (b.sup c))]
    exact Filter.Eventually.of_forall fun _ => sup_inf_right ..
  add_right := by
    rintro _ _ _ ⟨_, a⟩ ⟨_, b⟩ ⟨_, c⟩
    rw [((a.inf b).add c).eq_iff ((a.add c).inf (b.add c))]
    exact Filter.Eventually.of_forall fun _ => (min_add_add_right ..).symm
  comm := by
    rintro _ _ ⟨_, a⟩ ⟨_, b⟩
    rw [((a.sup b).add (a.inf b)).eq_iff (a.add b)]
    exact Filter.Eventually.of_forall fun _ => max_add_min ..

public structure OnRight (p : ScorePair L M) (S : Set (Score L)) : Prop where
  add {x x' y y'} : x ∈ S → x' ∈ S → p.rel x y → p.rel x' y' → p.rel (x + x') (y + y')
  joint {ι : Type} [Fintype ι] (x : ι → Score L) (y : ι → Score M) :
    (∀ i, x i ∈ S ∧ p.rel (x i) (y i)) → Grid.Cogrid y

@[expose] public def PairingFlat : Prop :=
  ∀ {L M : Type} [CompleteLattice L] [Ranked L] [CutOK L]
    [CompleteLattice M] [Ranked M] [CutOK M]
    {p : ScorePair L M} {S}, Flat p S → OnRight p S

@[expose] public def NeedAdd : Prop :=
  ∀ {L : Type} [CompleteLattice L] [Ranked L] [CutOK L] (d : Degree L), AddLaw d

variable {p : ScorePair L M} {S : Set (Score L)}

def Test (p : ScorePair L M) (S : Set (Score L)) (z : Score L × Score M) : Prop :=
  z.1 ∈ S ∧ p.rel z.1 z.2

lemma HitInf.witness {a b} (h : HitInf p S a b) :
    ∃ n z, Tower (Test p S) n z ∧ z.1.gt 0 = a ∧ z.2.gt 0 = b := by
  induction h with
  | hit h =>
    obtain ⟨x, hx, y, hy, rfl, rfl⟩ := h
    exact ⟨0, (x, y), .test ⟨hx, hy⟩, rfl, rfl⟩
  | inf _ _ i j =>
    obtain ⟨_, _, h, rfl, rfl⟩ := i
    obtain ⟨_, _, g, rfl, rfl⟩ := j
    obtain ⟨k, e⟩ := h.inf g
    exact ⟨k, _, e, Score.gt_inf .., Score.gt_inf ..⟩

lemma twin_bound (add : NeedAdd) (hf : Flat p S) (or : OnRight p S)
    (D : Degree L) (E : Degree M)
    (agree : ∀ x ∈ S, ∀ y, p.rel x y →
      ∀ t, 0 < t → D (x.gt t) + E (y.gt t) = 0)
    {a b} (h : HitInf p S a b) : 0 ≤ D a + E b := by
  obtain ⟨n, z, hz, rfl, rfl⟩ := h.witness
  refine Twin.support (Tower.check ?_ ?_ ?_ (Twin D E) ?_ ?_ hz)
  · intro s hs
    obtain ⟨G, hg⟩ := hf.joint
    obtain ⟨H, hh⟩ := or.joint (fun x : s => x.val.1) (fun x : s => x.val.2)
      (fun i => hs i.val i.property)
    refine ⟨_, (gridDist G).prod (gridDist H), fun x hx => ?_⟩
    exact ⟨⟨_, hg ⟨x.1, (hs x hx).1⟩⟩, ⟨_, hh ⟨x, hx⟩⟩⟩
  · exact fun _ _ u v => ⟨hf.add u.1 v.1, or.add u.1 v.1 u.2 v.2⟩
  · exact fun _ _ u v => ⟨hf.sup u.1 v.1, u.2.sup v.2⟩
  · intro x u
    have h0 := hf.nonneg u.1
    exact twin_of_gt ⟨h0, (p.zero.le u.2).mp h0⟩ u.2.bounded.1 u.2.bounded.2
      (agree _ u.1 _ u.2)
  · exact fun _ _ u v w m => u.inf v w m (add _) (add _)

public theorem theorem_of_flat (pf : PairingFlat) (add : NeedAdd) : Theorem := by
  intro L M _ _ _ _ _ _ p S a b hf h
  constructor
  · have t (r : ℝ) : 0 ≤ -(r * p.ratio) * rk a + r * rk b := by
      rw [← EReal.coe_nonneg, EReal.coe_add]
      refine twin_bound add hf (pf hf) (Degree.flat _) (Degree.flat _) ?_ h
      intro x _ y e u _
      rw [Degree.flat_apply, Degree.flat_apply, ← EReal.coe_add, p.rank_gt e]
      norm_cast
      ring
    linarith only [t (-1), t 1]
  · intro D E U cost frame
    obtain ⟨F, hF⟩ := frame.dual p.pos.le
    have k := twin_bound add hf (pf hf) F E
    have z : 0 ≤ F a + E b := by
      refine k ?_ h
      intro x hx y e t ht
      obtain ⟨_, he⟩ := cost (e.gt t)
      have n := frame.finite (frame.levels hx t ht.le)
      rw [he, hF _ (frame.levels hx t ht.le),
        ← EReal.coe_toReal (D.ne_top _) n, ← EReal.coe_mul]
      norm_cast
      ring
    have ha : a ∈ U := by
      clear z
      induction h with
      | hit h =>
        obtain ⟨_, hx, _, _, rfl, _⟩ := h
        exact frame.levels hx 0 le_rfl
      | inf _ _ i j => exact frame.inf i j
    rw [hF a ha, add_comm, ← sub_eq_add_neg] at z
    have n : ↑p.ratio * D a ≠ ⊥ := by
      rw [← EReal.coe_toReal (D.ne_top _) (frame.finite ha), ← EReal.coe_mul]
      exact EReal.coe_ne_bot _
    exact (EReal.sub_nonneg (.inl (E.ne_top b)) (.inr n)).mp z

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Meets
