module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Telescope.Model.Model
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Telescope.Meter.Burst
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Chain

/-!
# Rapid sequences

Dynamical operations uniformly controlled at both tests with a given
delay. In particular chains of polynomial length on the clock, with
uniformly positive delay, also have the paired bound (the long-path
estimate).

-/

@[expose] public noncomputable section

set_option maxHeartbeats 40000

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Telescope.Model
open CategoryTheory P3.Vol _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Chart SharedCat Depth

variable {C : Type*} [Category* C] [Preadditive C] [CostCat C]
  [Linear ℝ C] [CostLinear ℝ C] {I J : Type}

variable {X Y Z : I → Theater C} {A a b : ℝ} {d : I → ℝ}
  {f g : ∀ i, X i ⟶ Y i}

/-- Uniform paired estimate at the given delay, with rate
budget dilated by exp(A |d|) as in the meter. -/
def Rapid (A : ℝ) (d : I → ℝ) (a : ℝ) (f : ∀ i, X i ⟶ Y i) : Prop :=
  ∃ l : Label, a ≤ l.a ∧ Receipt d (bill A d l) a (fun i => (ray (f i)).mat)

namespace Rapid

lemma paid (h : Rapid A d a f) : Paid A d 0 (fun i => ray (f i)) := by
  obtain ⟨l,_,h⟩ := h
  exact ⟨l,h.test⟩

lemma del (h : Rapid A d a f) (i : I) : Del a (f i) := by
  obtain ⟨l,k,h⟩ := h
  exact ⟨bill A d l i,k,fun s hs => (h s hs).toBound i⟩

lemma pull (h : Rapid A d a f) (r : J → I) :
    Rapid A (d ∘ r) a (fun j => f (r j)) := by
  obtain ⟨l,k,h⟩ := h
  exact ⟨l,k,fun s hs => (h s hs).reindex r⟩

lemma add (h : Rapid A d a f) (k : Rapid A d a g) :
    Rapid A d a (fun i => f i + g i) := by
  obtain ⟨l,c,h⟩ := h
  obtain ⟨m,e,k⟩ := k
  exact ⟨l ⊔ m, le_min c e, (h.add k).weaken (regular ..) fun _ =>
    sup_le (widen_mono le_sup_left le_rfl) (widen_mono le_sup_right le_rfl)⟩

lemma comp (h : Rapid A d a f) {g : ∀ i, Y i ⟶ Z i} (k : Rapid A d b g) :
    Rapid A d (a+b) (fun i => f i ≫ g i) := by
  obtain ⟨l,c,h⟩ := h
  obtain ⟨m,e,k⟩ := k
  exact ⟨l * m, add_le_add c e,
    (h.comp k).weaken (regular ..) fun _ => (widen_mul ..).ge⟩

lemma const (hA : 0 ≤ A) (d : I → ℝ) {X Y : Theater C} {f : X ⟶ Y}
    (h : Del a f) : Rapid A d a (fun _ => f) := by
  obtain ⟨l,c,h⟩ := h
  exact ⟨l,c,fun s hs => (DBound.const (h s hs) d).weaken (regular ..)
    fun _ => le_widen _ (by positivity)⟩

lemma cases (p : I → Prop)
    (h : Rapid A (fun i : Subtype p => d i) a (fun i => f i))
    (k : Rapid A (fun i : {i // ¬p i} => d i) a (fun i => f i)) :
    Rapid A d a f := by
  obtain ⟨l,c,h⟩ := h
  obtain ⟨m,e,k⟩ := k
  exact ⟨l ⊔ m, le_min c e,fun s hs => DWt.glue p
    ((h s hs).weaken (regular ..) fun _ => widen_mono le_sup_left le_rfl)
    ((k s hs).weaken (regular ..) fun _ => widen_mono le_sup_right le_rfl)⟩

lemma empty (h : ∀ _ : I, False) : Rapid A d a f :=
  ⟨.single a 1 one_pos,le_rfl,fun _ _ =>
    (DWt.zero ⟨0,fun i => (h i.1).elim⟩ ⟨0,fun i => (h i.1).elim⟩ (regular ..)).congr
      fun i => (h i).elim⟩

-- Taking the underlying arrow only respects *nonempty* chains,
-- since identities secretly involve idempotents.
private lemma nested {n : ℕ} {X : Fin (n+1) → Theater C} (hn : 0 < n)
    (F : ∀ j, X (src j) ⟶ X (tgt j)) :
    ray (chain F) = chain (X := fun i => field (X i)) (fun j => ray (F j)) := by
  induction n with
  | zero => contradiction
  | succ n ih =>
    rw [chain_cons,chain_cons (X := fun i => field (X i))]
    by_cases h : 0 < n
    · rw [← ih (X := fun i => X (tgt i)) h (fun i => F (tgt i))]
      rfl
    · obtain rfl : n = 0 := by omega
      rw [chain_nil,chain_nil,Category.comp_id,Category.comp_id]

lemma chain {n : I → ℕ} {X : ∀ i, Fin (n i + 1) → Theater C}
    (F : ∀ i j, X i (src j) ⟶ X i (tgt j))
    (ha : 0 < a) (hne : ∀ i, 0 < n i) (hn : Poly d (fun i => n i))
    (h : Rapid A (fun ij : Σ i, Fin (n i) => d ij.1) a (fun ij => F ij.1 ij.2)) :
    Rapid A d 0 (fun i => BSD.chain (F i)) := by
  obtain ⟨l,k,h⟩ := h
  have b := h 0 (by rwa [map_zero])
  -- Force the upper endpoint to equal the lower.
  let r i := bill A d (.single a l.K l.pos) i
  let m i := Label.single (n i * a) _ (r i).pos
  have rk : Regular d r := regular ..
  have rm : Regular d m := ⟨hn.mul (.const ..), hn.mul (.const ..), rk.logK⟩
  have u := b.weaken_nonneg (fun ij => (X ij.1 (tgt ij.2)).X.nonneg)
    (rk.reindex Sigma.fst) (fun _ => k) (fun _ => le_rfl)
  have bd i : Label.ChainBound (fun _ : Fin (n i) => r i) (m i) := by
    constructor
    · change _ ≤ ∑ _ : Fin (n i), a
      simp [m]
    · change ∑ _ : Fin (n i), a ≤ _
      simp [m]
    · exact fun _ => mul_le_of_le_one_left (r i).pos.le (Real.exp_le_one_iff.mpr
        (neg_nonpos.mpr (Finset.sum_nonneg fun _ _ => ha.le)))
  have v : Trace d m 0 0 (fun i => ray (BSD.chain (F i))) := by
    have H := DWt.chain_bound (X := fun i j => (field (X i j)).seq)
      (F := fun i j => (ray (F i j)).mat) (r := fun _ _ => 0) (w := fun _ _ => 0) hn
      (b.source.comp (fun i => ⟨i, ⟨0,hne i⟩⟩)) u rm bd
    simp only [Finset.sum_const_zero] at H
    exact H.congr fun i => by dsimp only; rw [nested (hne i),MatSystem.mat_chain]
  refine ⟨.single 0 _ l.pos, le_rfl, ?_⟩
  refine (v.weaken_nonneg (fun i => (X i lastV).X.nonneg)
    (regular A d (.single 0 _ l.pos))
    (fun i => ?_) (fun _ => le_rfl)).receipt (a := 0) (by simp)
  exact mul_nonneg (Nat.cast_nonneg _) ha.le

end Rapid

variable (C) [ShrinkRank C]

/-- Dynamics for the long-path estimates at the model meter. -/
abbrev drive (hA : 0 ≤ A) : Meter.Drive (meter C hA) where
  Quick := Rapid A
  good h := Rapid.paid h |>.funded
  const d _ _ _ _ h := Rapid.const hA d h
  add := Rapid.add
  comp h k := Rapid.comp h k
  empty := Rapid.empty
  pull r h := Rapid.pull h r
  cases := Rapid.cases
  chain F := Rapid.chain F one_pos

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Telescope.Model
