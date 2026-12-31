module

public import OAI.NumberTheory.Langlands.Calibration.BP
public import OAI.NumberTheory.Langlands.Law.Port
public import OAI.NumberTheory.Langlands.Law.Calc
import OAI.NumberTheory.Langlands.Calibration.Directions
import OAI.NumberTheory.Langlands.Law.Split
import OAI.NumberTheory.Langlands.MassSplit
import OAI.NumberTheory.Langlands.Price.Comparison
import OAI.NumberTheory.Langlands.Cuts.IntegralEuler

/-!
# Bipartite test implies probe

* Explicit arrow-reading formula in terms of the upper tail charge.
* It satisfies cone recurrence, hence reads each tested arrow rank.
* It doesn't change on padding by zeros. Thus port criterion applies.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.Calibration.BP

open Law _root_.CategoryTheory Filter
open scoped ZeroObject

variable {C : TriCat.{0}} (P : Price C) (p : ℝ)
  {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z}

def score (f : X ⟶ Y) : ℝ :=
  P.D p X + P.D (p+1) Y - P.D (p+1) (C.cone f).choose

lemma forward (t : C.tri f g) :
    score P p f = P.D p X + P.D (p+1) Y - P.D (p+1) Z := by
  obtain ⟨_, u⟩ := (C.cone f).choose_spec
  obtain ⟨e, -⟩ := u.cone_iso t
  rw [score, P.D_iso _ e]

lemma backward (t : C.tri f g) :
    score P p g = P.D p Y + P.D (p+1) Z - P.D p X := by
  obtain ⟨_, _, u⟩ := C.cone g
  rw [forward _ _ u, P.D_susp (t.susp u)]

lemma cohom (t : C.tri f g) :
    score P p f + score P p g = P.r p Y := by
  rw [forward _ _ t, backward _ _ t, P.r_eq]
  ring

lemma identity (X : C) : score P p (𝟙 X) = P.r p X := by
  rw [forward _ _ (C.id₁ X), P.D_low (P.low_zero _ (Limits.isZero_zero _)), sub_zero, P.r_eq]

lemma split (t : C.tri f g) (h : ∃ r, f ≫ r = 𝟙 X) :
    P.D p Y = P.D p X + P.D p Z := by
  obtain ⟨e, -⟩ := t.iso_biprod h.choose_spec
  rw [P.D_iso _ e, P.D_biprod]

lemma post {r} (e : g ≫ r = 𝟙 Y) :
    score P p (f ≫ g) = score P p f := by
  obtain ⟨_, _, t⟩ := C.cone f
  obtain ⟨_, _, u⟩ := C.cone g
  obtain ⟨_, k, v⟩ := C.cone (f ≫ g)
  obtain ⟨_, _, oct, -, h⟩ := t.oct u v
  obtain ⟨s, hs⟩ := u.splits ⟨_, e⟩
  rw [forward _ _ v, forward _ _ t, split _ _ u ⟨_, e⟩,
    split _ _ oct (oct.splits_iff.mpr ⟨s ≫ k, by rw [Category.assoc, h, hs]⟩)]
  ring

lemma pre {s} (e : s ≫ f = 𝟙 Y) :
    score P p (f ≫ g) = score P p g := by
  obtain ⟨_, _, t⟩ := C.fiber f
  obtain ⟨_, _, u⟩ := C.fiber g
  obtain ⟨_, k, v⟩ := C.fiber (f ≫ g)
  obtain ⟨_, _, oct, h, -⟩ := t.coct u v
  obtain ⟨r, hr⟩ := t.splits_iff.mpr ⟨_, e⟩
  rw [backward _ _ v, backward _ _ u, split _ _ t ⟨_, hr⟩,
    split _ _ oct ⟨k ≫ r, by rw [← Category.assoc, h, hr]⟩]
  ring

lemma respects :
    RespectsSplit (C := C.ac) (fun f => score P p f.untri) where
  pre h _ := pre P p (congrArg Mor.untri h)
  post h _ := post P p (congrArg Mor.untri h)

lemma far (X : C) : ∀ᶠ j in atBot, P.D p (C.shift X j) = 0 := by
  obtain ⟨_, b, _, h⟩ := P.bounded_lt X
  filter_upwards [eventually_le_atBot ⌊p-b⌋] with j hj
  have : (j : ℝ) ≤ p-b := le_trans (by exact_mod_cast hj) (Int.floor_le _)
  exact P.D_low (P.low_mono ((P.low_shift_int j).mpr h.2) (by linarith))

lemma recurrence {r : ℤ → ℝ} (h : OnCone (P.r p) f r) (nn : ∀ j, 0 ≤ r j) :
    score P p f = r 0 := by
  obtain ⟨Z, _, t⟩ := C.cone f
  let s (j : ℤ) :=
    P.D p (C.shift X j) + P.D (p+1) (C.shift Y j) - P.D (p+1) (C.shift Z j)
  have step (j) : s j + s (j+1) = r j + r (j+1) := by
    have e := h t j
    simp only [P.r_eq, P.D_susp (C.susp_shift _ _)] at e
    unfold s
    simp only [P.D_susp (C.susp_shift _ _)]
    linarith
  have eq (j) : s j = r j ↔ s (j+1) = r (j+1) := by constructor <;> intro <;> linarith [step j]
  have left : ∀ᶠ j in atBot, s j = 0 := by
    filter_upwards [far P p X, far P (p+1) Y, far P (p+1) Z] with j x y z
    simp [s, x, y, z]
  obtain ⟨i, hi⟩ := eventually_atBot.mp left
  have base : s (i-1) = r (i-1) := by
    linarith [hi (i-1) (by omega), hi (i-1+1) (by omega), step (i-1), nn (i-1), nn (i-1+1)]
  rw [forward _ _ t]
  suffices s 0 = r 0 by simpa [s] using this
  refine Int.inductionOn' (motive := fun j => s j = r j) 0 (i-1)
    base (fun k _ => (eq k).mp) (fun k _ ih => (eq (k-1)).mpr (by simpa))

variable {P p} [Serre.Available.{0}] {A : Ac.{0}}
variable [Abel A] [Tensor A] [Measured A] [TensorMeasured A]
variable {S : ActionA C.ac A} [PortCriterion]

lemma admissible (h : BP S (P.r p)) (X : C.ac) (n) (f : Fin n → Mor X X) :
    AdmissiblePort A (P.r p (C.unpack X)) (P.r p (C.unpack X))
      (fun q => score P p (Fmt.pair S ⟨X, X, f⟩ q).untri) := by
  obtain ⟨I, U, rep, a, b, cone⟩ := h X n f
  have k := PortCriterion.admissible
    (step_realizable (AF.id (Step U A))) (rep 0)
  let L := observe (AF.id (Step U A)) (U.rankedDiag A)
  have mass (X) : L.mass X = len _ X := observe_mass _ (U.rankedDiagT A) X
  change AdmissiblePort A (L.mass _) (L.mass _) (fun q => L ⟨n, rep 0, q⟩) at k
  rw [mass, mass, a, b] at k
  suffices ∀ q, score P p (Fmt.pair S ⟨X, X, f⟩ q).untri = L ⟨n, rep 0, q⟩ by
    rwa [funext this]
  intro q
  exact recurrence _ _ (cone q) (fun _ => Length.rk_nonneg _ _)

public theorem probe_of_bp (h : BP S (P.r p)) : Probe S (P.r p) := by
  let L := internal S (fun f => score P p f.untri)
  have rank {X Y : C.ac} (f : Mor X Y) : L.rk f = score P p f.untri :=
    (respects P p).rk_internal S f
  have mass (X) : L.mass (C.pack X) = P.r p X :=
    (rank _).trans (identity P p X)
  refine ⟨(floor_supported _ _).bounded, L, ?_, ?_, mass⟩
  · refine PortCriterion.of_endo _ _ (respects P p) ?_
    intro X n f
    change AdmissiblePort A (score P p (𝟙 (C.unpack X))) (score P p (𝟙 (C.unpack X))) _
    rw [identity]
    exact admissible h X n f
  · intro X Y Z f g t
    rw [mass, rank, rank]
    exact cohom _ _ t

open Price

public theorem bpDir_subsumed [Calc] (lit : Lit S P) : bpDir S P ≤ dir S P := by
  apply Submodule.span_le.mpr
  rintro x ⟨Q, d, ⟨K, k⟩, bp, rfl⟩
  have pr := probe_of_bp bp
  have eq : chi (Q.r (-1/2)) = fun X => (Q.Z X).re := by
    funext X
    rw [pr.chi_floor, show (-1:ℝ)/2 = 0 - 1/2 by norm_num, turnIm_sub_half, turnRe_zero_left]
  apply Submodule.sub_mem _ (x := fun X => (Q.Z X).re) _ lit.admits.1
  rw [← eq]
  refine pr.mem_dir ⟨Or.inr ⟨?_, ?_⟩, K / Real.cos (Real.pi * (1/4)), ?_⟩
  · intro X h
    exact Q.r_low (Q.low_mono (d.low h) (by norm_num))
  · intro X h
    exact Q.r_ge (Q.high_ge (Q.high_mono (d.high h) (by norm_num)))
  · intro X
    rw [abs_of_nonneg (Q.r_nonneg ..), div_mul_eq_mul_div]
    refine (Q.r_le_mass ..).trans ((le_div_iff₀' (cos_pi_mul_pos (by norm_num))).mpr ?_)
    exact d.sends.mass_upper C.exact_id (by norm_num) (by norm_num) k X

end OAI.NumberTheory.Langlands.Calibration.BP
