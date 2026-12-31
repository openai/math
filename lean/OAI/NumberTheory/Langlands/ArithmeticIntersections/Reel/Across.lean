module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Marks
public import OAI.NumberTheory.Langlands.Base.Transport
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Lat
import Mathlib.RingTheory.Algebraic.Cardinality
import Mathlib.Analysis.Real.Cardinality

/-!
# Fixing installed archives

For maps of arithmetics. To retain the literal markings we use a
recognizable property involving only continuum many parameters. Thus
one can EC-return fixing a prescribed archive for this purpose; in
particular one can take an archive prescribed by ordinary coordinates
on the EC base and arrange joint tests there.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel

open Arith Filter Cardinal

namespace ReelCase

variable {p : ℕ} [Fact p.Prime]
  {R S T : Arith} {v : R.Place} {w : S.Place} {z : T.Place}

/-- Across a place-preserving map: there are carrier isomorphisms
identifying all imprints of valid literal twists (of controlled cost).
No specification of how to identify the arrows themselves. -/
def Across {m : Map R S} (h : m.place v = w)
    (d : ReelCase p v) (e : ReelCase p w) : Prop :=
  ∀ a X, ∃ i : IsoA (m.bundle (d.bundle a X)).obj (e.bundle a X).obj,
    ∀ (F : Twist p X X) (c : ℝ), F.Good → 0 ≤ c → F.Bound c →
      (m.lat h (d.imprint a F c)).via (e.bundle a X) i = e.imprint a F c

namespace Across

variable {m : Map R S} {n : Map S T}
  {h : m.place v = w} {k : n.place w = z}
  {d : ReelCase p v} {e : ReelCase p w} {f : ReelCase p z}

theorem refl (d : ReelCase p v) : Across (Map.id_place v) d d :=
  fun _ _ => ⟨.refl _, fun _ _ _ _ _ => Map.id_lat _⟩

theorem seq (H : Across h d e) (K : Across k e f) (hk : (m.seq n).place v = z) :
    Across hk d f := by
  intro a X
  obtain ⟨i, hi⟩ := H a X
  obtain ⟨j, hj⟩ := K a X
  refine ⟨(IsoA.refl _).trans ((n.c.iso i).trans j), ?_⟩
  intro F c hF hc hb
  rw [← hj F c hF hc hb, ← hi F c hF hc hb, n.lat_via, ← m.seq_lat h _ n k hk]
  erw [Place.Lat.via_via, Place.Lat.via_via]

end Across
end ReelCase

/-! Cardinal estimates for literal data. Importantly we needn't control
cardinality of requests or families, just single frames. -/

private def stripCode : Strip → ℕ
  | .width n => Nat.pair 0 n
  | .pair X Y => Nat.pair 1 (Nat.pair (stripCode X) (stripCode Y))
  | .copies n X => Nat.pair 2 (Nat.pair n (stripCode X))

theorem Strip.countable : Countable Strip := by
  suffices Function.Injective stripCode from this.countable
  intro x y
  induction x generalizing y <;> cases y <;>
    simp [stripCode, Nat.pair_eq_pair] <;> aesop

private theorem smallPi {ι : Type} [Countable ι] {X : ι → Type}
    (h : ∀ i, #(X i) ≤ 𝔠) : #(∀ i, X i) ≤ 𝔠 := by
  rw [mk_pi]
  apply (Cardinal.prod_le_prod _ (fun _ => 𝔠) h).trans
  rw [Cardinal.prod_const, lift_id, lift_id]
  exact (power_le_power_left continuum_ne_zero mk_le_aleph0).trans continuum_power_aleph0.le

private theorem smallProd {A B : Type} (h : #A ≤ 𝔠) (k : #B ≤ 𝔠) :
    #(A × B) ≤ 𝔠 := by
  rw [mk_prod, lift_id, lift_id]
  exact (mul_le_mul' h k).trans continuum_mul_self.le

private theorem smallCount {A : Type} [Countable A] : #A ≤ 𝔠 :=
  mk_le_aleph0.trans aleph0_lt_continuum.le

theorem Block.small : #Block ≤ 𝔠 := by
  have := Strip.countable
  suffices Function.Injective (fun X : Block => (X.strip, X.rank)) from
    (mk_le_of_injective this).trans (smallProd (smallPi (fun _ => smallCount)) mk_real.le)
  rintro ⟨_, _, _⟩ ⟨_, _, _⟩
  simp

theorem Twist.small (p : ℕ) [Fact p.Prime] (X Y : Block) : #(Twist p X Y) ≤ 𝔠 := by
  have qp : #ℚ_[p] ≤ 𝔠 :=
    calc
      _ ≤ #(PadicSeq p) := mk_quotient_le
      _ ≤ #(ℕ → ℚ) := mk_subtype_le _
      _ ≤ 𝔠 := smallPi (fun _ => smallCount)
  have q : #(QpBar p) ≤ 𝔠 :=
    (Algebra.IsAlgebraic.cardinalMk_le_max ℚ_[p] _).trans (max_le qp aleph0_lt_continuum.le)
  have i (X Y : Block) : #(Ink X Y (QpBar p)) ≤ 𝔠 := by
    change #(∀ n, Y.idx n → X.idx n → _) ≤ _
    exact smallPi (fun _ => smallPi (fun _ => smallPi (fun _ => q)))
  suffices Function.Injective (fun t : Twist p X Y => (t.hom, t.inv)) from
    (mk_le_of_injective this).trans (smallProd (i _ _) (i _ _))
  rintro ⟨_, _⟩ ⟨_, _⟩
  simp

namespace ReelCase.Across

variable {p : ℕ} [Fact p.Prime]
  {R S T : Arith} {v : R.Place} {w : S.Place} {z : T.Place}
  {m : Map R S} {n : Map S T} {h : m.place v = w}
  {d : ReelCase p v} {e : ReelCase p w} {f : ReelCase p z}

/-- Right factor. -/
theorem right {hk : (m.seq n).place v = z}
    (D : Across hk d f) (H : Across h d e) (k : n.place w = z) :
    Across k e f := by
  intro a X
  obtain ⟨i, hi⟩ := H a X
  obtain ⟨j, hj⟩ := D a X
  refine ⟨(n.c.iso i).symm.trans j, ?_⟩
  intro F c hF hc hb
  rw [← hi F c hF hc hb, n.lat_via, ← m.seq_lat h _ n k hk]
  erw [Place.Lat.via_via, ← IsoA.trans_assoc, IsoA.self_trans_symm, IsoA.refl_trans,
    Place.Lat.via_via, IsoA.refl_trans]
  exact hj F c hF hc hb

/-- Self-preservation along the round trip. -/
theorem roundTrip (d : ReelCase p v) {θ : Cardinal.{0}} (F : ReturnFilter m θ) (ht : 𝔠 < θ) :
    ∀ᶠ r in F.l, ∀ h' : (m.seq r.toMap).place v = v, Across h' d d := by
  have sm : #PosReal < θ := ((mk_subtype_le _).trans mk_real.le).trans_lt ht
  have isoC : ∀ᶠ r in F.l, ∀ a X, (r.backC (d.bundle a X).obj).IsIso :=
    (eventually_cardinal_forall sm).mpr fun _ =>
      (eventually_cardinal_forall (Block.small.trans_lt ht)).mpr fun _ => F.isoC _
  have back : ∀ᶠ r in F.l, ∀ a X (G : Twist p X X) c (k : r.place (m.place v) = v)
      (i : (r.backC (d.bundle a X).obj).IsIso),
      (r.lat k (m.lat rfl (d.imprint a G c))).via (d.bundle a X) i.iso =
        d.imprint a G c :=
    (eventually_cardinal_forall sm).mpr fun _ =>
      (eventually_cardinal_forall (Block.small.trans_lt ht)).mpr fun _ =>
        (eventually_cardinal_forall ((Twist.small _ _ _).trans_lt ht)).mpr fun _ =>
          (eventually_cardinal_forall (mk_real.trans_lt ht)).mpr fun _ => F.back_lat rfl _
  filter_upwards [isoC, back] with r ir br h' a X
  have k : r.place (m.place v) = v := (Map.seq_place ..).symm.trans h'
  refine ⟨(ir a X).iso, ?_⟩
  intro G c _ _ _
  have z := br a X G c k (ir a X)
  rw [← m.seq_lat rfl _ r.toMap k h', Place.Lat.via_via] at z
  erw [IsoA.refl_trans] at z
  exact z

theorem returning (H : Across h d e) {θ : Cardinal.{0}} (F : ReturnFilter m θ) (ht : 𝔠 < θ) :
    ∀ᶠ r in F.l, ∀ k : r.place w = v, Across k e d := by
  filter_upwards [roundTrip d F ht] with r hr k
  have hk : (m.seq r.toMap).place v = v := by rw [Map.seq_place, h, k]
  exact (hr hk).right H k

end ReelCase.Across

namespace Archive

variable {B C D : Base} {m : Map B.R C.R} {n : Map C.R D.R}

lemma prime_eq (h : B.Preserves C m) (p : Nat.Primes) :
    m.place (B.prime p) = C.prime p :=
  h.place _ _

/-- Across a map that preserves designations. -/
def Across (h : B.Preserves C m) (A : Archive B) (A' : Archive C) : Prop :=
  ∀ p, ReelCase.Across (prime_eq h p) (A p) (A' p)

namespace Across

variable {h : B.Preserves C m} {k : C.Preserves D n}
  {A : Archive B} {A' : Archive C} {A'' : Archive D}

theorem refl (A : Archive B) (h : B.Preserves B (Map.id _)) : Across h A A :=
  fun _ => .refl _

theorem seq (H : Across h A A') (K : Across k A' A'') (hk : B.Preserves D (m.seq n)) :
    Across hk A A'' :=
  fun p => (H p).seq (K p) (prime_eq hk p)

theorem right {hk : B.Preserves D (m.seq n)}
    (H : Across hk A A'') (H' : Across h A A') (k : C.Preserves D n) :
    Across k A' A'' :=
  fun p => (H p).right (H' p) (prime_eq k p)

theorem roundTrip (A : Archive B) {θ : Cardinal.{0}} (F : ReturnFilter m θ) (ht : 𝔠 < θ) :
    ∀ᶠ r in F.l, ∀ h' : B.Preserves B (m.seq r.toMap), Across h' A A := by
  have : ∀ᶠ r in F.l, ∀ p k, ReelCase.Across (m := m.seq r.toMap) k (A p) (A p) :=
    (eventually_cardinal_forall (smallCount.trans_lt ht)).mpr fun _ =>
      ReelCase.Across.roundTrip _ F ht
  exact this.mono fun _ hr h' p => hr p (prime_eq h' p)

theorem returning (H : Across h A A') {θ : Cardinal.{0}} (F : ReturnFilter m θ) (ht : 𝔠 < θ) :
    ∀ᶠ r in F.l, ∀ k : C.Preserves B r.toMap, Across k A' A := by
  have : ∀ᶠ r in F.l, ∀ p l, ReelCase.Across (m := r.toMap) l (A' p) (A p) :=
    (eventually_cardinal_forall (smallCount.trans_lt ht)).mpr fun p =>
      (H p).returning F ht
  exact this.mono fun _ hr k p => hr p (prime_eq k p)

end Across
end Archive
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel
