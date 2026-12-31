module

public import OAI.NumberTheory.Langlands.Fr.Bridge
public import OAI.NumberTheory.Langlands.Digit.ShellAPI
import OAI.NumberTheory.Langlands.Witt.Laurent.DigitTerm

/-!
Framed lattices define valid shells. Integrality lifts can be taken uniform
over bounded depth; this lets us express the shell as a join of a step
shell and a temperature.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Fr

open ArithmeticGeometry.Langlands

open Matrix Digit LatticeModifications.Period

variable {p : ℕ} [Fact p.Prime] {ι κ : Type}
local notation "A" => AinfC p
local notation "R" => FrameC p

section

open _root_.OAI.NumberTheory.Langlands.Witt
local notation "K" => Tilt p (Cp p)
local notation "L" => Laurent p (unitBall K)

private lemma uniform_lift_laurent (x : L) :
    ∃ a : A, ∀ d : ℝ, IsInt d (Frame.of x) →
      Frame.of x - algebraMap A R a ∈ ideal p d := by
  obtain ⟨y, hy⟩ := Laurent.exists_mask (· < 0) x
  have h : (x-y).Fil 0 := Laurent.fil_sub_iff.mpr fun i hi => by rw [hy, ite_eq_left hi]
  obtain ⟨a, ha⟩ := Laurent.fil_zero_iff.mp h
  use a
  rintro d ⟨b, hb⟩
  rw [Frame.algebraMap_eq, ← map_sub, ideal, Frame.of_mem_ideal] at hb ⊢
  rw [ha, sub_sub_cancel]
  rw [Laurent.mem_bracket] at hb ⊢
  intro i
  rw [hy]
  split
  · next hi =>
      have f : (x - (x - Laurent.of b)).Fil 0 := by
        rw [sub_sub_cancel]
        exact Laurent.fil_zero_iff.mpr ⟨b, rfl⟩
      rw [Laurent.fil_sub_iff.mp f i hi]
      exact hb i
  · exact deep_zero ..

lemma uniform_lift (D : ℝ) (x : R) :
    ∃ a : A, ∀ d ≤ D, IsInt d x → x - algebraMap A R a ∈ ideal p d := by
  obtain ⟨y, hy⟩ := Frame.approx x (D/logP p)
  obtain ⟨a, ha⟩ := uniform_lift_laurent y
  refine ⟨a, fun d hd h => ?_⟩
  have e : x - Frame.of y ∈ ideal p d := ideal_anti hd hy
  have h' : IsInt d (Frame.of y) := by
    simpa only [sub_sub_cancel] using h.sub (isInt_of_mem e)
  simpa only [sub_add_sub_cancel] using add_mem e (ha d h')

end

variable [Fintype ι] [DecidableEq ι]
variable (g b : GL ι ℚ_[p]) {M N : ℝ → Fr p ι} {t : ℝ}

lemma step_lift {S : Set ℝ} (hM : StepOn M S) (D : ℝ) :
    ∃ n : ℝ → Matrix ι ι A, StepOn n S ∧
      ∀ u d, d ≤ D → SubAt d (M u) (rat g) →
        ∀ i j, ((rat g)⁻¹ * M u).val i j - algebraMap A R (n u i j) ∈ ideal p d := by
  choose f hf using uniform_lift (p := p) D
  refine ⟨_, hM.map (fun x => ((rat g)⁻¹ * x).val.map f), ?_⟩
  intro u d hd h i j
  exact hf _ d hd (h i j)

variable [ShapeAPI p]

lemma path_between (M : ℝ → Fr p ι) (ht : 0 ≤ t) (a c : ℝ) :
    BetweenOn 0 t (path g b M t) a c := by
  intro u _
  rw [zero_mul]
  exact raw_between g b (by positivity)

variable [ShellAPI] [PPower p (Rel g b)]

lemma isShellOn_path {a c : ℝ}
    (hM : StepOn M (Set.Ioc a c)) (ht : 0 ≤ t)
    (h : ∀ u ∈ Set.Ioc a c, SubAt (t * Real.exp (-u)) (M u) (rat g)) :
    IsShellOn (path g b M t) a c := by
  let D := t * Real.exp (-a)
  have hD : 0 ≤ D := by unfold D; positivity
  obtain ⟨n, hn, hn'⟩ := step_lift g hM D
  let s := std p (DA p (Rel g b))
  let L (k : Matrix ι ι A) :=
    (LinearMap.range (Matrix.mulVecLin k)).map (dp g b) ⊔ shift D s
  have hL : IsShellOn (fun u => L (n u)) a c := by
    apply ShellFacts.step (hn.map L)
    intro u _
    refine ⟨0, D, le_sup_right, sup_le ?_ (shift_anti hD)⟩
    rw [shift_zero, ← range_dp]
    exact LinearMap.map_le_range
  refine (hL.sup ((show IsShellOn (fun _ => s) a c from isShellOn_std).delta t)).congr ?_
  intro u hu
  have hd : t * Real.exp (-u) ≤ D := mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (neg_le_neg hu.1.le)) ht
  change L (n u) ⊔ shift (t * Real.exp (-u)) s = path g b M t u
  rw [path, raw_lift g b (by positivity) (n u) (hn' u _ hd (h u hu))]
  unfold L
  rw [sup_assoc, sup_eq_right.mpr (shift_anti hd)]

lemma isShell_path (hM : StepOn M (slit p)) (ht : 0 ≤ t)
    (h : SubTo t M (fun _ => rat g)) :
    IsShell (path g b M t) := isShellOn_path g b hM ht h

variable {g b}

lemma Bounds.path_valid (h : Bounds g b M t) (ht : 0 ≤ t) :
    (physical p (Rel g b)).valid (path g b M t) :=
  isShell_path g b h.step ht h.upper

lemma Bounds.path_window (h : Bounds g b M t) (ht : 0 ≤ t) :
    (physical p (Rel g b)).Window 0 t (path g b M t) :=
  (path_between g b M ht _ _).window (h.path_valid ht)

lemma Bounds.path_clip (h : Bounds g b M t) {s : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    (physical p (Rel g b)).rank (path g b M s)
      (path g b M t ⊔ (physical p (Rel g b)).delta s (physical p (Rel g b)).std) = 0 := by
  let G := physical p (Rel g b)
  have v := (h.mono hst).path_valid hs
  have w := G.valid_sup (h.path_valid (hs.trans hst)) (G.valid_delta s G.valid_std)
  have e : Set.EqOn (path g b M s) (path g b M t ⊔ G.delta s G.std) (slit p) := by
    intro u hu
    exact raw_clip g b (mul_nonneg hs (Real.exp_pos _).le)
      (mul_le_mul_of_nonneg_right hst (Real.exp_pos _).le) (h.upper u hu)
  exact (congrArg₂ (· + ·)
    (gapOn_of_le v w (fun _ hu => (e hu).le))
    (gapOn_of_le w v (fun _ hu => (e hu).ge))).trans (zero_add _)

lemma SubTo.path_gap (h : SubTo t M N)
    (hM : Bounds g b M t) (hN : Bounds g b N t) (ht : 0 ≤ t) :
    (physical p (Rel g b)).gap (path g b M t) (path g b N t) = 0 :=
  gapOn_of_le (hM.path_valid ht) (hN.path_valid ht) fun _ => h.path_le g b

end OAI.NumberTheory.Langlands.Fr
