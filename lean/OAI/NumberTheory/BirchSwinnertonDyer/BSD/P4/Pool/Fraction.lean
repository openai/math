module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.Integral
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.AQSupport
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.GlassAQ
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Chart
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Fixed

/-!
# Joint tameness across AQ via adelic transfer
-/

public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool
open _root_.CategoryTheory CategoryTheory Log P3.Vol Filter Module


section

variable {K V R ι : Type} [NormedField K] [AddCommGroup V] [Module K V] [Ring R] [Algebra K R]
  [Fintype ι] {S X Y : Raw R} {c : Columns K V S X} {d : Columns K V S Y}
  {s : Subring R} {b : Basis ι K V}

theorem over_map (hc : c.IntegralAt s b) (hd : d.IntegralAt s b) :
    (c.map d .id).over s := by
  have h : c.map d .id = ∑ i, c.row (b.coord i) ≫ d.col (b i) := by
    calc
      _ = (∑ i, c.row (b.coord i) ≫ c.col (b i)) ≫ c.map d .id := by rw [c.total,Category.id_comp]
      _ = _ := by simp [Preadditive.sum_comp,Columns.col_map]
  rw [h]
  intro i j
  rw [Raw.matrix_sum, Matrix.sum_apply]
  exact s.sum_mem fun k _ => (hc.row k).comp (hd.col k) i j

end

private theorem matrix_nsmul {R : Type*} [Ring R] {X Y : Raw R} (d : ℕ) (f : X ⟶ Y) :
    (d • f).matrix = d • f.matrix := by
  induction d with
  | zero => rw [zero_nsmul,zero_nsmul]; rfl
  | succ d h => rw [succ_nsmul,succ_nsmul,← h]; rfl

section

variable {C : Context}

/-- Fixed over a countable subset. -/
def RealPin (s : Set ℝ) (x : End C.R.W.arch) : Prop :=
  ∃ t ⊆ physical s, t.Countable ∧ P3.Support.Fixed C.R.axis C.R.archAction.operPerm t x

theorem real_pin {s : Set ℝ} {x : End C.R.W.arch} (a : x ∈ C.R.paletteReal.live s) :
    RealPin s x := by
  obtain ⟨t,ts,c,m⟩ := C.R.realSupport_countable a
  exact ⟨t,ts,c,C.R.realSupport_fixed m⟩

theorem reserve_support (s : Set ℝ) (p : Nat.Primes) (f : C.R.AQ)
    (a : RealPin s (C.R.W.archAQ f))
    (h : C.R.af p f ∈ (C.R.paletteFPlus p).live s) :
    f ∈ C.R.paletteAQ.live s := by
  have global := (C.R.af_mem_paletteF p f).mp (C.R.paletteFPlus_le p _ h)
  refine C.R.aqΛ_mem_Λsupport.mp ?_
  exact (C.R.Λsupport_fixed_iff (f := C.R.W.aqΛ f)).mpr
    ⟨C.R.aqΛ_mem_Λsupport.mpr (C.R.paletteAQ.mono (Set.subset_univ _) global), a⟩

end

variable (C : Context)

/--
Local-to-global plots for families of arithmetic arrows: test at every place,
and for almost every prime require that an integral multiple read on one index
reads integrally on every index.
-/
theorem adelic {I : Type} {s : I → Set ℝ} {X Y : I → Raw C.R.W.AQ} {f : ∀ P, X P ⟶ Y P}
    (ar : (archPlot C.R.W.arch).Shows (.basic 0)
      (fun P => C.R.paletteReal.live (s P)) (fun P => (f P).toReal))
    (fi : ∀ p, (C.R.plotF p).Shows (.basic 0)
      (fun P => (C.R.paletteFPlus p).live (s P)) (fun P => (f P).toFinite p))
    (tr : ∀ᶠ p : Nat.Primes in cofinite, ∀ P Q (d : ℕ),
      (d • (f P).toFinite p).over (C.R.fi p) → (d • (f Q).toFinite p).over (C.R.fi p)) :
    C.R.W.plotAQ.Shows (.basic 0) (fun P => C.R.paletteAQ.live (s P)) f := by
  refine ⟨fun P i j =>
    reserve_support _ _ _ (real_pin (ar.over P i j)) ((fi ⟨2,Nat.prime_two⟩).over P i j),
    (C.R.W.plotAQ_good_iff ..).mpr ⟨ar.good, ?_⟩⟩
  intro t
  cases isEmpty_or_nonempty I with
  | inl h => exact ⟨1, Nat.one_pos, fun P => isEmptyElim P⟩
  | inr h =>
    obtain ⟨P⟩ := h
    obtain ⟨d,hd,clear⟩ := RatSpan.cleared_family
      (f := fun ij : (Y P).shape × (X P).shape => (f P).matrix ij.1 ij.2)
      (fun _ => C.R.W.clears_iAQ _)
    have clearF (p) : (d • (f P).toFinite p).over (C.R.fi p) := by
      intro i j
      rw [matrix_nsmul,Matrix.smul_apply]
      change d • C.R.af p ((f P).matrix i j) ∈ _
      rw [← map_nsmul]
      exact C.R.af_mem p (clear (i,j))
    have cof : ∀ᶠ p : Nat.Primes in cofinite, ∀ Q i j,
        d • C.R.af p ((f Q).matrix i j) ∈ C.R.fi p := by
      filter_upwards [tr] with p hp Q i j
      have := hp P Q d (clearF p) i j
      rw [matrix_nsmul,Matrix.smul_apply] at this
      exact this
    choose a ha ha' using fun p => ((C.R.plotF_good_iff ..).mp (fi p).good).2.2 t
    have s := mem_cofinite.mp cof
    let m := ∏ p ∈ s.toFinset, a p
    refine ⟨m*d, Nat.mul_pos (Finset.prod_pos (fun p _ => ha p)) hd, ?_⟩
    intro Q hQ i j
    rw [C.R.mem_iAQ_iff_fin]
    intro p
    rw [map_nsmul]
    by_cases hp : p ∈ s.toFinset
    · obtain ⟨r,e⟩ : a p ∣ m*d := dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem a hp) _
      rw [e,mul_comm,mul_smul]
      exact (C.R.fi p).nsmul_mem (ha' p Q hQ i j) r
    · rw [s.mem_toFinset, Set.mem_compl_iff,not_not] at hp
      rw [mul_smul]
      exact (C.R.fi p).nsmul_mem (hp Q i j) m

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool
