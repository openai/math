module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Pendulum.WidthAPI
public import OAI.NumberTheory.Langlands.BlochKato.TP.Pendulum.Travel
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR.Money
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Sharp
import OAI.NumberTheory.Langlands.BlochKato.TP.ACloud.PiRank
import OAI.NumberTheory.Langlands.BlochKato.TP.ACloud.Iso

/-!
# From projections and spectator splittings to width laws

Projection lets us use spectator calculations even when varying active
axes, comparing by projections at *fixed desks* before and after.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Pendulum

open Gait Studio.RR REC

variable {E : Point}

private lemma sumRankFamily {F : Bool → Type} {Z : Type}
    [∀ i, AddCommGroup (F i)] [∀ i, Module E.R (F i)]
    [AddCommGroup Z] [Module E.R Z]
    (f : ∀ i, ACloud E (F i)) (z : ACloud E Z)
    (e : ((f false).tame × (f true).tame) ≃ₗ[E.R] z.tame) :
    z.rank = (f false).rank + (f true).rank := by
  let pair : (∀ i, (f i).tame) ≃ₗ[E.R] ((f false).tame × (f true).tame) :=
    { toFun := fun u => (u false, u true)
      invFun := fun p => Bool.rec p.1 p.2
      left_inv := fun _ => funext (by rintro (_|_) <;> rfl)
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have eq : z.tame ≃ₗ[E.R] (ACloud.pi f).tame :=
    e.symm.trans (pair.symm.trans (ACloud.piFinite f).symm)
  rw [z.rank_congr _ eq, ACloud.pi_rank, Fintype.sum_bool, add_comm]

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  {O : Desk K → Orchestra K E}
  {b : ℕ → ℝ} {S : Finset (Place ℚ)}
  {d : Desk K} {A B : Finset ℕ} {J : Spin O b S}

def atPole (d : Desk K) (i : ℕ) (x : Pole K) : Desk K :=
  { d with v := d.v.update i x }

lemma Legal.atPole (h : Legal d b S A) {i : ℕ} {x : Pole K} (hx : 0 < b i + mass x) :
    Legal (atPole d i x) b S A := by
  refine ⟨h.base, h.stamp, ⟨fun j => ?_, h.valid.openWindow⟩, h.card⟩
  change 0 < d.b j + mass ((d.v.update i x) j)
  rw [Finsupp.update_apply]
  split
  · subst j; rwa [h.base]
  · exact h.valid.warm j

lemma Legal.resize (h : Legal d b S A) (h' : 2 ≤ B.card) : Legal d b S B :=
  ⟨h.base, h.stamp, h.valid, h'⟩

open scoped Classical in
def arm (J : Spin O b S) (d : Desk K) (A : Finset ℕ) : Arm E.R :=
  Arm.of (if h : Legal d b S A then J d A h else 0)

lemma arm_turn (J : Spin O b S) (h : Legal d b S A) :
    (arm J d A).turn = J d A h :=
  dite_eq_left h

structure Swing (J : Spin O b S) : Prop where
  shrink : ∀ {d A B}, Legal d b S A → Legal d b S B → B ⊆ A →
    (arm J d A).Turns (arm J d B)
  spectator : ∀ {d A}, Legal d b S A → ∀ i ∉ A,
    Travel (b i) (fun x => arm J (atPole d i x) A)

namespace Swing

lemma hop (s : Swing J) (h : Legal d b S A) (h' : Legal d b S B) :
    (arm J d A).Turns (arm J d B) :=
  have union : Legal d b S (A ∪ B) :=
    h.resize (h.card.trans (Finset.card_le_card Finset.subset_union_left))
  (s.shrink union h Finset.subset_union_left).symm.trans
    (s.shrink union h' Finset.subset_union_right)

lemma travel (s : Swing J) (h : Legal d b S A) (i : ℕ) :
    Travel (b i) (fun x => arm J (atPole d i x) A) := by
  let B : Finset ℕ := {i+1, i+2}
  have h' : Legal d b S B := h.resize (by simp [B])
  refine (s.spectator h' i (by simp [B])).congr ?_
  intro x hx
  exact s.hop (h'.atPole hx) (h.atPole hx)

private lemma legal {v : ℕ →₀ Pole K} (win : (window S).Nonempty)
    (card : 2 ≤ A.card) (hv : ∀ i, 0 < b i + mass (v i)) :
    Legal ⟨b, S, v⟩ b S A :=
  ⟨rfl, rfl, ⟨hv, win⟩, card⟩

private lemma literal (h : Legal d b S A) : (⟨b, S, d.v⟩ : Desk K) = d := by
  rw [← h.base, ← h.stamp]

private lemma form (h : Legal d b S A) :
    ∃ v, d = ⟨b, S, v⟩ :=
  ⟨d.v, (literal h).symm⟩

private lemma indices {e : Desk K} {I : Finset ℕ} :
    ∃ I' ⊇ I, ∀ i ∉ I', d.v i = e.v i := by
  refine ⟨I ∪ (d.v.support ∪ e.v.support), Finset.subset_union_left, ?_⟩
  intro i hi
  simp only [Finset.mem_union, not_or, Finsupp.notMem_support_iff] at hi
  rw [hi.2.1, hi.2.2]

private lemma enlarge {e : Desk K} (he : Legal e b S B) {I I' : Finset ℕ} (sub : I ⊆ I')
    (h : ∀ i ∉ I, d.width i = e.width i) :
    ratio d e I = ratio d e I' :=
  Finset.prod_subset sub (fun i _ hi => by rw [h i hi, div_self (he.valid.warm i).ne'])

lemma recut (s : Swing J) {e : Desk K} (hd : Legal d b S A) (he : Legal e b S B)
    {I m n} (h : Match d e I m n) :
    ((arm J d A).copies m).Turns ((arm J e B).copies n) := by
  refine Arm.Turns.trans ?_ ((s.hop (he.resize hd.card) he).copies _)
  obtain ⟨I', sub, off⟩ := indices (I := I) (d := d) (e := e)
  have bal := h.bal
  rw [enlarge he sub h.same] at bal
  have rat (i) (_ : i ∈ I') : ∃ p q : ℕ, 0 < p ∧ 0 < q ∧
      d.width i / e.width i * q = p := by
    by_cases hi : i ∈ I
    · exact h.rat i hi
    · rw [h.same i hi, div_self (he.valid.warm i).ne']
      exact ⟨1, 1, Nat.one_pos, Nat.one_pos, one_mul _⟩
  obtain ⟨v, rfl⟩ := form hd
  obtain ⟨w, rfl⟩ := form he
  exact Travel.product b (fun z => arm J ⟨b, S, z⟩ A)
    (fun i _ hz => s.travel (legal hd.valid.openWindow hd.card hz) i)
    I' v w off hd.valid.warm he.valid.warm rat m n bal

lemma rotary (s : Swing J) : Rotary J where
  rational {_ _ _ _} hd he {_ _ _} h := by
    rw [← arm_turn J hd, ← arm_turn J he]
    exact s.recut hd he h

private lemma ranks {e : Desk K} (h : (arm J d A).Turns (arm J e B)) :
    ((O d).auditorium A).rank = ((O e).auditorium B).rank := by
  obtain ⟨f, _⟩ := h
  exact ACloud.rank_congr _ _ f

lemma meter (s : Swing J) (h : Legal d b S A) (i : ℕ) :
    Meter (b i) (fun x => ((O (atPole d i x)).auditorium A).rank) where
  split {x y _} sp := by
    obtain ⟨f, _⟩ := (s.travel h i).split sp
    obtain ⟨p, rfl, rfl⟩ : ∃ p : Bool → Pole K, x = p false ∧ y = p true :=
      ⟨Bool.rec x y, rfl, rfl⟩
    exact sumRankFamily (fun j => (O (atPole d i (p j))).auditorium A) _ f
  cancel sp sp' := ranks ((s.travel h i).cancel sp sp')

lemma law (s : Swing J) : Law O b S where
  rational {_ _ _ _} hd he {_ _ _} h := by
    obtain ⟨f, _⟩ := s.rotary.rational hd he h
    exact ⟨f⟩
  rank {d A e B} hd he I same := by
    obtain ⟨I', sub, off⟩ := indices (I := I) (d := d) (e := e)
    rw [enlarge he sub same]
    rw [← ranks (s.hop (he.resize hd.card) he), ratio, ENNReal.ofReal_prod_of_nonneg
      (fun i _ => (div_pos (hd.valid.warm i) (he.valid.warm i)).le)]
    obtain ⟨v, rfl⟩ := form hd
    obtain ⟨w, rfl⟩ := form he
    exact Meter.product b (fun z => ((O ⟨b, S, z⟩).auditorium A).rank) Set.univ
      (fun i _ _ hz => s.meter (legal hd.valid.openWindow hd.card hz) i)
      I' (fun _ _ => .intro) v w off hd.valid.warm he.valid.warm

end Swing

end OAI.NumberTheory.Langlands.BlochKato.TP.Pendulum
