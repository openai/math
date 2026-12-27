module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Descent.Rate

/-!
# Pairs for an arithmetic projector with given coordinates

Record the pointed subsheaves in the exact-pair argument. Here we work
without a multiplier D: exact means cₚ x = y on the nose, with x in
the projector. We will need many lattice pairs in a ball that are exact,
with c∞ x − y small.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Descent
open _root_.CategoryTheory CategoryTheory Probe RAb P3.Vol P2 SharedCat Real Filter
open scoped ENNReal

abbrev Docket (r : Realization) (i j : Type) := (Q r i).prod (Q r j)

structure Desk (r : Realization) (p : Nat.Primes) (i j : Type) where
  E : Matrix i i r.AQ
  cp : Matrix j i (r.F p)
  cr : Matrix j i (End r.W.arch)

namespace Desk

variable {r : Realization} {p : Nat.Primes} {i j : Type} [Fintype i] [Fintype j]
  (D : Desk r p i j)

def fixed : (Docket r i j).Part :=
  Part.preimage 0 (fst _ _ ≫ (rat D.E - 𝟙 _))

def err : Docket r i j ⟶ A r p j :=
  (fst _ _ ≫ ad r p i ≫ vfin D.cp) - (snd _ _ ≫ ad r p j)

def diff : Docket r i j ⟶ (B r j).obj :=
  (fst _ _ ≫ ar r i ≫ (Ban.vecMat D.cr).hom) - (snd _ _ ≫ ar r j)

/-- Rational pairs, exact at p. -/
def perfect : (Docket r i j).Part :=
  D.fixed ⊓ Part.preimage 0 D.err

/-- Rational pairs, exact to depth n. -/
def congr (n : ℕ) : (Docket r i j).Part :=
  D.fixed ⊓ (depth r p j n).preimage D.err

def boxPair (s : ℝ) : (Docket r i j).Part :=
  (ball r i s).prod (ball r j s)

def ledger (s : ℝ) :=
  boxPair s ⊓ D.perfect

def close (t : ℝ) := ((B r j).ball t).preimage D.diff

def approx (s t : ℝ) (n : ℕ) :=
  boxPair s ⊓ D.congr n ⊓ D.close t

def target (s : ℝ) :=
  D.ledger s ⊓ D.close 1

variable {U : r.sat.C} {z : Docket r i j U}

section
omit [Fintype j]

lemma fixed_iff : D.fixed z ↔ rat D.E z.1 = z.1 := sub_eq_zero

lemma perfect_iff : D.perfect z ↔
    rat D.E z.1 = z.1 ∧ vfin D.cp (ad r p i z.1) = ad r p j z.2 :=
  and_congr (D.fixed_iff) sub_eq_zero

lemma perfect_group : D.perfect.IsGroup :=
  (Part.IsGroup.bot.preimage _).inf (Part.IsGroup.bot.preimage _)

lemma congr_group (n) : (D.congr n).IsGroup :=
  (Part.IsGroup.bot.preimage _).inf ((depth_group ..).preimage _)

end

variable {s t u v : ℝ}

lemma boxPair_mono : Monotone (boxPair (r := r) (i := i) (j := j)) :=
  fun _ _ h => Part.prod_mono (ball_mono h) (ball_mono h)

lemma close_mono : Monotone D.close :=
  fun _ _ h => Part.preimage_mono _ ((B r j).gauge.ball_mono h)

lemma ledger_mono : Monotone D.ledger :=
  fun _ _ h => inf_le_inf (boxPair_mono h) le_rfl

lemma target_mono : Monotone D.target :=
  fun _ _ h => inf_le_inf (D.ledger_mono h) le_rfl

lemma approx_mono (hs : s ≤ u) (ht : t ≤ v) (n) : D.approx s t n ≤ D.approx u v n :=
  inf_le_inf (inf_le_inf (boxPair_mono hs) le_rfl) (D.close_mono ht)

lemma approx_add (hs : 0 ≤ s) (ht : 0 ≤ t) (hu : 0 ≤ u) (hv : 0 ≤ v) (n) :
    D.approx s t n + D.approx u v n ≤ D.approx (s+u) (t+v) n := by
  rw [Part.add_le_iff]
  rintro U x y ⟨⟨⟨hx,hx'⟩,cx⟩,dx⟩ ⟨⟨⟨hy,hy'⟩,cy⟩,dy⟩
  exact ⟨⟨⟨ball_add hs hu hx hy, ball_add hs hu hx' hy'⟩, (D.congr_group n).add cx cy⟩,
    (by rw [close]; simp; exact (B r j).gauge.add_mem ht hv dx dy)⟩

lemma approx_sum_cost {ι : Type} {a : Finset ι} {n}
    (hs : 0 ≤ s) (ht : 0 ≤ t) (T : ι → (Docket r i j).Part) {c : ℝ≥0∞}
    (good : ∀ b ∈ a, h (T b) (D.approx s t n) ≤ c) :
    h (∑ b ∈ a, T b) (D.approx (a.card*s) (a.card*t) n) ≤ a.card*c := by
  classical
  induction a using Finset.induction_on with
  | empty => simp
  | insert b a hb ih =>
    rw [Finset.sum_insert hb,Finset.card_insert_of_notMem hb,add_comm a.card]
    push_cast
    simp only [add_mul,one_mul]
    exact (h_anti_right _ (D.approx_add hs ht (by positivity) (by positivity) _)).trans
      ((h_add_add_le ..).trans (add_le_add (good b (by simp))
        (ih fun x hx => good x (Finset.mem_insert_of_mem hx))))

lemma retain {n} {G : (Docket r i j).Part} {c : ℝ≥0∞}
    (cost : h (boxPair s) G ≤ c)
    (good : boxPair s ⊓ D.congr n ⊓ G ≤ D.perfect) :
    h (D.approx s 1 n) (D.target s) ≤ c := by
  have e : D.approx s 1 n ⊓ G ≤ D.target s :=
    fun _ _ h => ⟨⟨h.1.1.1,good ⟨h.1.1,h.2⟩⟩,h.1.2⟩
  refine (h_anti_right _ e).trans ?_
  rw [h_inf_self]
  exact (h_mono_left (inf_le_left.trans inf_le_left) _).trans cost

/-- On perfect pairs, y = 0 already implies x = 0. -/
def Detect :=
  D.perfect ⊓ Part.preimage 0 (snd _ _) ≤ 0

variable {D} (det : D.Detect)

include det

omit [Fintype j] in
lemma Detect.image {T : (Docket r i j).Part} (ht : T ≤ D.perfect) :
    h T 0 = h (T.image (snd _ _)) 0 := by
  rw [h_image, ← h_inf_self _ (Part.preimage ..)]
  exact congrArg (h T) (bot_unique ((inf_le_inf ht le_rfl).trans det)).symm

omit [Fintype j] in
lemma Detect.le {T : (Docket r i j).Part} {S : (Q r j).Part}
    (ht : T ≤ D.perfect) (sub : T ≤ S.preimage (snd _ _)) :
    h T 0 ≤ h S 0 := by
  rw [det.image ht]
  exact h_mono_left (Part.image_le_iff_le_preimage.mpr sub) _

lemma Detect.upper (hs : 1 ≤ s) :
    h (D.ledger s) 0 ≤ ENNReal.ofReal (Fintype.card j * (log s + log 2)) :=
  (det.le (T := D.ledger s) inf_le_right (fun _ _ h => h.1.2)).trans (h_ball s hs)

omit [Fintype j] in
lemma Detect.near
    {T : ℝ → (Docket r i j).Part} {S : ℝ → (Q r j).Part} {d : ℝ}
    (full : Near T d)
    (ht : ∀ t, T t ≤ D.perfect)
    (sub : ∀ t, T t ≤ (S t).preimage (snd _ _)) : Near S d := by
  intro a ha
  filter_upwards [full a ha] with t bound
  exact bound.trans (det.le (ht t) (sub t))

end Desk

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Descent
