module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Invisible.Surface
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Lat.Series
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Lat.Family
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Parts


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

attribute [-simp] End.one_def End.mul_def

namespace BSD.P3.Invisible

open Vol SharedCat
open Filter Topology _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

variable {T : Probe} [T.Saturated] {W : Lat T}

/-- Underlying lattice hom. -/
def run (x : W.A) : W ⟶ W := (W.actA x).coeHom

lemma run_injective : Function.Injective (run (W := W)) :=
  fun _ _ h => W.actA_injective (End.coeHom_injective h)

@[simp] lemma run_one : run (1 : W.A) = 𝟙 W := by simp [run]
@[simp] lemma run_zero : run (0 : W.A) = 0 := by simp [run]
@[simp] lemma run_mul (x y : W.A) : run (x * y) = run y ≫ run x := by simp [run]
@[simp] lemma run_add (x y : W.A) : run (x + y) = run x + run y := by simp [run]
@[simp] lemma run_sub (x y : W.A) : run (x - y) = run x - run y := by simp [run]
@[simp] lemma run_neg (x : W.A) : run (-x) = -run x := by simp [run]

@[simp] lemma run_sum {ι : Type*} (s : Finset ι) (f : ι → W.A) :
    run (∑ i ∈ s, f i) = ∑ i ∈ s, run (f i) := by simp [run]

lemma integral_run (x : W.A) : (run x).Integral := W.integral_actA x

/-- Single layer of sequential closure. (Stronger than just rank.) -/
def edge (L : Subring W.A) : Subring W.A where
  carrier := {x | ∃ f, (∀ j, f j ∈ L) ∧ Lat.Converges (fun j => run (f j)) (run x)}
  one_mem' := ⟨fun _ => 1, fun _ => L.one_mem, .const _⟩
  zero_mem' := ⟨fun _ => 0, fun _ => L.zero_mem, .const _⟩
  neg_mem' := by
    rintro x ⟨f,hf,h⟩
    exact ⟨fun j => -f j, fun j => L.neg_mem (hf j), by simpa using h.neg⟩
  add_mem' := by
    rintro x y ⟨f,hf,h⟩ ⟨g,hg,k⟩
    exact ⟨fun j => f j + g j, fun j => L.add_mem (hf j) (hg j), by simpa using h.add k⟩
  mul_mem' := by
    rintro x y ⟨f,hf,h⟩ ⟨g,hg,k⟩
    exact ⟨fun j => f j * g j, fun j => L.mul_mem (hf j) (hg j), by simpa using k.comp h⟩

lemma le_edge (L : Subring W.A) : L ≤ edge L :=
  fun _ hx => ⟨_, fun _ => hx, .const _⟩

abbrev Cog (j : ℕ) := Fin (2 ^ j)

def nextCog (j : ℕ) : ((_:Cog j) × Fin 2) ≃ Cog (j+1) :=
  (Equiv.sigmaEquivProd _ _).trans <| (Equiv.prodComm ..).trans <|
    finProdFinEquiv.trans (finCongr (pow_succ' 2 j).symm)

lemma next_pos (j i b) : (nextCog j ⟨i,b⟩).val = i.val + 2 ^ j * b.val := rfl

structure Wheel (W : Lat T) where
  tooth : ℕ → Lat T
  p (j : ℕ) : Parts (fun _ : Cog j => tooth j) W
  child (j : ℕ) : Parts (fun _ : Fin 2 => tooth (j+1)) (tooth j)
  next (j i b) : (p (j+1)).ι (nextCog j ⟨i,b⟩) = (child j).ι b ≫ (p j).ι i
  dim (j) : (tooth j).dim = W.dim / 2 ^ j
  incl (j i) : ((p j).ι i).Integral
  proj (j i) : ((p j).π i).Integral
  grip : Lat.Tame (fun t : Tiles => t.1) (fun t => (p t.1).π t.2.2 ≫ (p t.1).ι t.2.1)

namespace Wheel

variable (s : Wheel W)

def e (j) (i k : Cog j) : W.A := W.mkA _ (s.grip.single ⟨j,i,k⟩)
  ((s.proj j k).comp (s.incl j i))

lemma run_e (j i k) : run (s.e j i k) = (s.p j).π k ≫ (s.p j).ι i := rfl

lemma diag (j) : ∑ i, s.e j i i = 1 := by
  apply run_injective
  rw [run_sum, run_one]; exact (s.p j).total (by simp)

lemma mul (j i k l m) : s.e j i k * s.e j l m = if k = l then s.e j i m else 0 := by
  apply run_injective
  split_ifs with h
  · subst l; simp [run_e]
  · simp [run_e, Parts.ι_π_ne_assoc _ (Ne.symm h)]

def shift (r : ℤ) (j : ℕ) : W.A :=
  ∑ i, ∑ k, if (k.val : ℤ) = i.val + r then s.e j k i else 0

lemma ι_shift (r j i) :
    (s.p j).ι i ≫ run (s.shift r j) =
      ∑ k : Cog j, if (k.val : ℤ) = i.val + r then (s.p j).ι k else 0 := by
  simp only [shift, run_sum, Preadditive.comp_sum]
  rw [Finset.sum_eq_single i]
  · refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs <;> simp [run_e]
  · intro l _ h
    refine Finset.sum_eq_zero fun k _ => ?_
    split <;> simp [run_e, Parts.ι_π_ne_assoc _ (Ne.symm h)]
  · simp

lemma ι_nudge {r j} (i k) (h : (k.val : ℤ) = i.val + r) :
    (s.p j).ι i ≫ run (s.shift r j) = (s.p j).ι k := by
  simp [ι_shift, ← h, ← Fin.ext_iff]

lemma ι_later {r n j} (hjn : j ≤ n) (i k) (h : (k.val : ℤ) = i.val + r) :
    (s.p j).ι i ≫ run (s.shift r n) = (s.p j).ι k := by
  induction hjn using Nat.decreasingInduction with
  | self => exact s.ι_nudge i k h
  | @of_succ j hjn ih =>
    apply (s.child j).ι_ext
    intro b
    rw [← Category.assoc, ← s.next, ← s.next]
    apply ih
    simp only [next_pos]
    omega

lemma rank_fault {j : ℕ} {r : ℤ} (hr : r = 1 ∨ r = -1)
    (f : W ⟶ W)
    (h : ∀ i (k : Cog j), (k.val : ℤ) = i.val + r → (s.p j).ι i ≫ f = 0) :
    f.rank ≤ W.dim / 2 ^ j := by
  have hn : 0 < 2 ^ j := pow_pos (by decide) _
  let z : Cog j := ⟨if r = 1 then 2 ^ j - 1 else 0, by split <;> omega⟩
  have e : f = (s.p j).π z ≫ (s.p j).ι z ≫ f := by
    apply (s.p j).ι_ext
    intro i
    obtain rfl|hi := eq_or_ne i z
    · simp
    rw [Parts.ι_π_ne_assoc _ hi, zero_comp]
    have : i.val ≠ z.val := Fin.val_ne_of_ne hi
    simp only [z] at this
    exact h i ⟨(i.val+r).toNat, by split at this <;> omega⟩ (by simp; split at this <;> omega)
  rw [e, ← s.dim]
  exact (Lat.rank_comp_le_left ..).trans (Lat.Hom.rank_le_target _)

lemma cog_small : Moderate (fun j : ℕ => (j : ℝ)) (fun j => Fintype.card (Cog j)) := by
  refine ((Poly.refl _).mul (Poly.const _ (Real.log 2))).exp.congr fun j => ?_
  simp [Real.exp_nat_mul, Cog, Real.exp_log (by norm_num : (0:ℝ) < 2)]

lemma tame_shift (r) : Lat.Tame (fun j : ℕ => j) (fun j => run (s.shift r j)) := by
  simp only [shift, run_sum, apply_ite run, run_zero]
  refine Lat.Tame.sum cog_small (Lat.Tame.sum (cog_small.comp Sigma.fst) ?_)
  exact Lat.Tame.ite _ (s.grip.reindex
    (fun t : Σ p : Σ j, Cog j, Cog p.1 => ⟨t.1.1,t.2,t.1.2⟩)) .zero

lemma rank_move (j) {r : ℤ} (hr : r = 1 ∨ r = -1) :
    (run (s.shift r (j+1)) - run (s.shift r j)).rank ≤ W.dim / 2 ^ j := by
  refine s.rank_fault hr _ fun i k h => ?_
  rw [Preadditive.comp_sub, s.ι_later (Nat.le_succ j) i k h, s.ι_nudge i k h, sub_self]

lemma exists_turn (r) (hr : r = 1 ∨ r = -1) :
    ∃ u, Lat.Converges (fun j => run (s.shift r j)) (run u) := by
  have st : StretchedSeq (fun _ : Unit => 0)
      (fun t => ENNReal.ofReal (((2:ℝ)^t.2)⁻¹)) := by
    have h : 0 < Real.log 2 := Real.log_pos (by norm_num)
    refine ⟨Growth.id * Growth.const (Real.log 2)⁻¹, fun t y hy _ b => ENNReal.ofReal_le_ofReal ?_⟩
    have b' : y / Real.log 2 ≤ t.2 := by
      simpa [div_eq_mul_inv, max_eq_right (by linarith : 0 ≤ y), abs_of_pos h] using b
    rw [← Real.exp_log (by norm_num : (0:ℝ) < 2), ← Real.exp_nat_mul, ← Real.exp_neg,
      Real.exp_le_exp, neg_le_neg_iff]
    exact (div_le_iff₀ h).mp b'
  have k : Lat.Rapid (fun _ : Unit => 0) (fun _ j => run (s.shift r j)) := by
    refine ⟨?_, (st.mul_const (.ofReal W.dim) ENNReal.ofReal_ne_top).of_le fun t => ?_⟩
    · simpa using (s.tame_shift r).reindex (Prod.snd (α := Unit))
    · rw [← ENNReal.ofReal_mul (by positivity), mul_comm, ← div_eq_mul_inv]
      exact ENNReal.ofReal_le_ofReal (s.rank_move _ hr)
  obtain ⟨f,hf,h⟩ := k.exists_limit
  exact ⟨W.mkA _ (hf.single ()) ((h ()).integral (.of_forall fun _ => integral_run _)), h ()⟩

lemma ι_turn {u r}
    (h : Lat.Converges (fun j => run (s.shift r j)) (run u))
    {j} (i k : Cog j) (hik : (k.val : ℤ) = i.val + r) :
    (s.p j).ι i ≫ run u = (s.p j).ι k := by
  apply ((Lat.Converges.const ((s.p j).ι i)).comp h).unique
  exact (Lat.Converges.const _).congr ((eventually_ge_atTop j).mono fun n hn =>
    (s.ι_later hn i k hik).symm)

lemma turn_inv {u v r}
    (h : Lat.Converges (fun j => run (s.shift r j)) (run u))
    (g : Lat.Converges (fun j => run (s.shift (-r) j)) (run v))
    (hr : r = 1 ∨ r = -1) :
    v * u = 1 := by
  apply run_injective
  rw [run_mul, run_one, ← sub_eq_zero, ← Lat.rank_eq_zero_iff]
  apply le_antisymm _ (Lat.Hom.rank_nonneg _)
  have l : Tendsto (fun j : ℕ => W.dim / 2 ^ j) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  refine ge_of_tendsto' l fun j => s.rank_fault hr _ (fun i k e => ?_)
  rw [Preadditive.comp_sub, ← Category.assoc, s.ι_turn h i k e,
    s.ι_turn g k i (by omega), Category.comp_id, sub_self]

def turn : W.Aˣ :=
  let p := s.exists_turn 1 (.inl rfl)
  let q := s.exists_turn (-1) (.inr rfl)
  ⟨p.choose, q.choose,
    s.turn_inv q.choose_spec p.choose_spec (.inr rfl),
    s.turn_inv p.choose_spec q.choose_spec (.inl rfl)⟩

lemma pos : Lat.Converges (fun j => run (s.shift 1 j)) (run (s.turn : W.A)) :=
  (s.exists_turn 1 (.inl rfl)).choose_spec

lemma neg : Lat.Converges (fun j => run (s.shift (-1) j)) (run s.turn⁻¹.val) :=
  (s.exists_turn (-1) (.inr rfl)).choose_spec

variable {L : Subring W.A} (h : ∀ j i k, s.e j i k ∈ L)

include h in
lemma shift_mem (r j) : s.shift r j ∈ L :=
  L.sum_mem fun _ _ => L.sum_mem fun _ _ => iteInduction (fun _ => h ..) (fun _ => L.zero_mem)

def axis (h : ∀ j i k, s.e j i k ∈ L) : Axis W.A where
  lane := edge L
  u := s.turn
  pos := ⟨_, s.shift_mem h _, s.pos⟩
  neg := ⟨_, s.shift_mem h _, s.neg⟩
  e := s.e
  mem j i k := le_edge _ (h j i k)
  diag := s.diag
  mul := s.mul
  step j i k hik := by
    apply run_injective
    rw [run_mul, run_e, run_e, Category.assoc, s.ι_turn s.pos i k (by omega)]

theorem healthy : (s.axis h).Healthy := s.grip.weight

lemma nilpotent (j : ℕ) : s.shift 1 j ^ (2 ^ j) = 0 := by
  have h (n : ℕ) (i : Cog j) (hi : 2 ^ j ≤ i.val + n) :
      (s.p j).ι i ≫ run (s.shift 1 j ^ n) = 0 := by
    induction n generalizing i with
    | zero => omega
    | succ n ih =>
      rw [pow_succ, run_mul, ← Category.assoc, ι_shift, Preadditive.sum_comp]
      refine Finset.sum_eq_zero fun k _ => ?_
      split
      · exact ih k (by omega)
      · simp
  apply run_injective
  exact (s.p j).ι_ext fun i => by rw [h _ i (by omega), run_zero, comp_zero]

end Wheel

lemma edge_apart {L M : Subring W.A}
    (h : ∀ {x}, x ∈ L → ∀ {y}, y ∈ M → Commute x y) :
    ∀ {x}, x ∈ edge L → ∀ {y}, y ∈ edge M → Commute x y := by
  rintro x ⟨f,hf,a⟩ y ⟨g,hg,b⟩
  apply run_injective
  rw [run_mul, run_mul]
  apply (b.comp a).unique
  exact (a.comp b).congr (.of_forall fun j => by
    simpa using congrArg run (h (hf j) (hg j)).eq.symm)

end BSD.P3.Invisible

end OAI.NumberTheory.BirchSwinnertonDyer
