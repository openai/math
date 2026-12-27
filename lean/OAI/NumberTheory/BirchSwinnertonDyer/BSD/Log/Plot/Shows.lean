module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.PlotShows
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Columns
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Proj.Raw
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.AQSupport
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.WeightBasic

/-!
# Supported plots and raw base change

Families satisfying `Shows` / `ShowsObj` with a support palette.
Apply e.g. `hf.rational` or `hf.finite p`. Physical support sets.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Plot

open _root_.CategoryTheory CategoryTheory P3.Vol

variable {R : P2.Realization} {I : Type} {b : Budget I} {s : I → Set ℝ}

namespace Shows

section
variable {X Y : I → Raw R.W.AQ} {f : ∀ i, X i ⟶ Y i}

theorem toReal (h : R.W.plotAQ.Shows b (fun i => R.paletteAQ (s i)) f) :
    (archPlot R.W.arch).Shows b (fun i => R.paletteReal (s i)) (fun i => (f i).toReal) :=
  h.map R.W.archAQHom fun _ _ h => h

theorem toFinite (h : R.W.plotAQ.Shows b (fun i => R.paletteAQ (s i)) f) (p : Nat.Primes) :
    (R.plotF p).Shows b (fun i => R.paletteF p (s i)) (fun i => (f i).toFinite p) :=
  h.map (R.afHom p) fun _ _ => (R.af_mem_paletteF p _).mpr

end

variable {X Y : I → Raw R.A} {f : ∀ i, X i ⟶ Y i}

theorem rational (h : R.plot.Shows b (fun i => R.palette (s i)) f) :
    R.W.plotAQ.Shows b (fun i => R.paletteAQ (s i)) (fun i => (f i).rational) :=
  h.map R.W.aAQHom fun _ _ h => h

theorem real (h : R.plot.Shows b (fun i => R.palette (s i)) f) :
    (archPlot R.W.arch).Shows b (fun i => R.paletteReal (s i)) (fun i => (f i).real) :=
  h.rational.toReal

theorem finite (h : R.plot.Shows b (fun i => R.palette (s i)) f) (p : Nat.Primes) :
    (R.plotF p).Shows b (fun i => R.paletteF p (s i)) (fun i => (f i).finite p) :=
  h.rational.toFinite p

end Shows

namespace ShowsObj

section
variable {X : I → Raw R.W.AQ}

theorem toReal (h : R.W.plotAQ.ShowsObj b (fun i => R.paletteAQ (s i)) X) :
    (archPlot R.W.arch).ShowsObj b (fun i => R.paletteReal (s i)) (fun i => (X i).toReal) :=
  h.map R.W.archAQHom fun _ _ h => h

theorem toFinite (h : R.W.plotAQ.ShowsObj b (fun i => R.paletteAQ (s i)) X) (p : Nat.Primes) :
    (R.plotF p).ShowsObj b (fun i => R.paletteF p (s i)) (fun i => (X i).toFinite p) :=
  h.map (R.afHom p) fun _ _ => (R.af_mem_paletteF p _).mpr

end

variable {X : I → Raw R.A}

theorem rational (h : R.plot.ShowsObj b (fun i => R.palette (s i)) X) :
    R.W.plotAQ.ShowsObj b (fun i => R.paletteAQ (s i)) (fun i => (X i).rational) :=
  h.map R.W.aAQHom fun _ _ h => h

theorem real (h : R.plot.ShowsObj b (fun i => R.palette (s i)) X) :
    (archPlot R.W.arch).ShowsObj b (fun i => R.paletteReal (s i)) (fun i => (X i).real) :=
  h.rational.toReal

theorem finite (h : R.plot.ShowsObj b (fun i => R.palette (s i)) X) (p : Nat.Primes) :
    (R.plotF p).ShowsObj b (fun i => R.paletteF p (s i)) (fun i => (X i).finite p) :=
  h.rational.toFinite p

end ShowsObj

/-! ## Constant scalar multiples -/

section
variable {A K : Type*} [Ring A] [Field K] [Algebra K A] {L : Plot A}

theorem Good.scale_const {m n : I → Shape} {x : MF (fun _ : I => A) m n}
    (hx : L.Good b x) (a : K)
    (ha : L.Tame b (fun _ => algebraMap K A a)) :
    L.Good b (fun i => a • x i) := by
  refine ⟨hx.row, hx.col, ?_⟩
  change L.Tame _ (fun ij : Σ i, m i × n i => a • (x ij.1) ij.2.1 ij.2.2)
  simp only [Algebra.smul_def]
  exact L.mul (L.reindex Sigma.fst .rfl ha) hx.tame

theorem Shows.scale_const {X Y : I → Raw A} {f : ∀ i, X i ⟶ Y i} {S}
    (hf : L.Shows b S f) (a : K) (ha : L.Tame b (fun _ => algebraMap K A a))
    (hs : ∀ i, algebraMap K A a ∈ S i) :
    L.Shows b S (fun i => a • f i) := by
  refine ⟨fun i j k => ?_, hf.good.scale_const a ha⟩
  change a • (f i).matrix j k ∈ S i
  rw [Algebra.smul_def]
  exact mul_mem (hs i) (hf.over i j k)

end

theorem real_tame_algebraMap (R : P2.Realization) (b : Budget I) (a : ℝ) :
    (archPlot R.W.arch).Tame b (fun _ => algebraMap ℝ _ a) := by
  rw [Algebra.algebraMap_eq_smul_one]
  exact ScaledWeight.smul_moderate ((archPlot R.W.arch).bit (fun _ => Or.inr rfl))
    (.const _ _)

theorem Shows.qsmul {X Y : I → Raw R.W.AQ} {f : ∀ i, X i ⟶ Y i}
    (hf : R.W.plotAQ.Shows b (fun i => R.paletteAQ (s i)) f) (a : ℚ) :
    R.W.plotAQ.Shows b (fun i => R.paletteAQ (s i)) (fun i => a • f i) :=
  hf.scale_const a (R.W.plotAQ_tame_algebraMap b a)
    fun i => (R.aqSupport (s i)).algebraMap_mem a

theorem Shows.rsmul {X Y : I → Raw (End R.W.arch)} {f : ∀ i, X i ⟶ Y i}
    (hf : (archPlot R.W.arch).Shows b (fun i => R.paletteReal (s i)) f) (a : ℝ) :
    (archPlot R.W.arch).Shows b (fun i => R.paletteReal (s i)) (fun i => a • f i) :=
  hf.scale_const a (real_tame_algebraMap R b a)
    fun i => (R.realSupport (s i)).algebraMap_mem a

theorem Shows.psmul {p : Nat.Primes} {X Y : I → Raw (R.F p)} {f : ∀ i, X i ⟶ Y i}
    (hf : (R.plotF p).Shows b (fun i => R.paletteF p (s i)) f) (a : ℚ_[p]) :
    (R.plotF p).Shows b (fun i => R.paletteF p (s i)) (fun i => a • f i) :=
  hf.scale_const a (R.plotF_tame_const p b _)
    fun i => (R.Fsupport p (s i)).algebraMap_mem a

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Plot
