module

public import OAI.NumberTheory.BSD.AG.Jet.MatDefs

public section
noncomputable section

namespace OAI.NumberTheory.BSD.AG

open RankCircuits RankCircuits.EC ShaFiniteness Filter Topology

@[expose] section

structure PeakSpec (E : Geo) (n : ℕ) (g : AutC)
    (rate err : ℝ) (center : Fin n → Pt) (M : Matrix (Fin n) (Fin n) ℂ) : Prop where
  det : M.det ≠ 0
  mem {K : Amb} (h : Complex.I ∈ K) (i j : Fin n) : M i j ∈ K
  norm (i j : Fin n) : ‖g (M i j)‖ ≤ Real.exp err
  norm_inv (i j : Fin n) : ‖g (M⁻¹ i j)‖ ≤ Real.exp err
  decay (hn : 4 ∣ n) {F : Amb} [NumberField F] {P : Pt} (hP : P ∈ Defined E F)
      (p : Nat.Primes) (j i : Fin n) :
    ‖g ((jetMat E n F P p * M) j i)‖ ≤ Real.exp
      (n * height E P + jetCost E * j.val * Real.log (Real.exp 1 * n / j.val)
        + jetErr E F p n + err + min 0 ((j.val : ℝ) -
          rate * n * dist (E.auto g P) (center i) ^ 2))

structure PeakChoice where
  rate : ℝ
  err : ℕ → ℝ
  center (n : ℕ) (g : AutC) : Fin n → Pt
  mat (n : ℕ) (g : AutC) : Matrix (Fin n) (Fin n) ℂ

instance : Nonempty PeakChoice := ⟨⟨0,0,fun _ _ _ => 0,fun _ _ => 0⟩⟩

structure PeakChoice.Spec (E : Geo) (S : PeakChoice) : Prop where
  pos : 0 < S.rate
  nonneg (n : ℕ) : 0 ≤ S.err n
  lim : Tendsto (fun n => S.err n / n) atTop (𝓝 0)
  spec (n : ℕ) (g : AutC) :
    PeakSpec E n g S.rate (S.err n) (S.center n g) (S.mat n g)

end

def peakChoice (E : Geo) : PeakChoice := Classical.epsilon (PeakChoice.Spec E)

@[expose] def peakRate (E : Geo) : ℝ := (peakChoice E).rate

@[expose] def peakErr (E : Geo) : ℕ → ℝ := (peakChoice E).err

@[expose] def peakCenter (E : Geo) := (peakChoice E).center

@[expose] def peakMat (E : Geo) := (peakChoice E).mat

class PeakAPI : Prop where
  exists_spec (E : Geo) : ∃ S, PeakChoice.Spec E S

variable [PeakAPI] (E : Geo)

lemma peakChoice_spec : (peakChoice E).Spec E :=
  Classical.epsilon_spec (PeakAPI.exists_spec E)

lemma peakRate_pos : 0 < peakRate E :=
  (peakChoice_spec E).pos

lemma peakErr_nonneg (n : ℕ) : 0 ≤ peakErr E n :=
  (peakChoice_spec E).nonneg n

lemma peakErr_lim : Tendsto (fun n => peakErr E n / n) atTop (𝓝 0) :=
  (peakChoice_spec E).lim

lemma peakSpec (n : ℕ) (g : AutC) :
    PeakSpec E n g (peakRate E) (peakErr E n) (peakCenter E n g) (peakMat E n g) :=
  (peakChoice_spec E).spec n g

end OAI.NumberTheory.BSD.AG
