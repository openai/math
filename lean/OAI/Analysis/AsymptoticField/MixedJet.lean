module

public import OAI.Analysis.AsymptoticField.DirectionalJets
public import OAI.Analysis.AsymptoticField.Taylor
import OAI.Analysis.AsymptoticField.Derivative
import Mathlib.Analysis.Calculus.FDeriv.Linear

/-!
# Thin and thick jets: single-point calculus

`MixedJet P Q k` asks for one bound simultaneously valid for all directional
derivatives built from the following budget:
* any number of tests from P;
* up to k additional tests from Q.

We use this to track
* tangential vs. normal derivatives, recovering normal control by induction;
* thin vs. thick scales of testing, e.g. to have a handful of affordable
  label derivatives on top of all-order `JetBound` control for the iteration.
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis

@[expose] public noncomputable section
namespace AsymptoticField.MixedJet
open Filter Set Topology

variable [Scale]
variable {X : Type} {X₀ : ℕ → Type} [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X]
variable {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀] [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
variable {P P' Q Q' : Set X} {k k' : ℕ} {x v : X} {f g : X → Y} {A B : ℝ}

theorem cjet (h : MixedJet P Q k f x A) : JetBound P f x A :=
  h.jets [] (Nat.zero_le _) (by simp)

theorem reg (h : MixedJet P Q k f x A) : RegularAt f x := h.cjet.reg

theorem norm (h : MixedJet P Q k f x A) : ‖f x‖ ≤ A := h.cjet.norm

theorem nonneg (h : MixedJet P Q k f x A) : 0 ≤ A := h.cjet.nonneg

theorem mono (h : MixedJet P Q k f x A) (hAB : A ≤ B) : MixedJet P Q k f x B :=
  ⟨fun _ hl hv => (h.jets _ hl hv).mono hAB⟩

theorem restrict (h : MixedJet P Q k f x A) (hp : P' ⊆ P) (hq : Q' ⊆ Q) (hk : k' ≤ k) :
    MixedJet P' Q' k' f x A :=
  ⟨fun _ hl hv => (h.jets _ (hl.trans hk) fun w hw => hq (hv w hw)).mono_set hp⟩

theorem level (h : MixedJet P Q k f x A) (hk : k' ≤ k) : MixedJet P Q k' f x A :=
  h.restrict Subset.rfl Subset.rfl hk

theorem zero_iff : MixedJet P Q 0 f x A ↔ JetBound P f x A := by
  refine ⟨cjet, fun h => ⟨fun vs l _ => ?_⟩⟩
  obtain rfl : vs = [] := by simpa using l
  exact h

theorem bound (h : MixedJet P Q k f x A) (us vs : List X) (hu : ∀ u ∈ us, u ∈ P)
    (hv : ∀ v ∈ vs, v ∈ Q) (hl : vs.length ≤ k) :
    ‖cds univ (us ++ vs) f x‖ ≤ A := by
  rw [cds_append]
  exact (h.jets _ hl hv).bound us hu

theorem of_bound (hf : RegularAt f x)
    (h : ∀ us vs : List X, (∀ u ∈ us, u ∈ P) → (∀ v ∈ vs, v ∈ Q) → vs.length ≤ k →
      ‖cds univ (us ++ vs) f x‖ ≤ A) :
    MixedJet P Q k f x A := by
  refine ⟨fun vs l hv => ⟨hf.cds _, fun us hu => ?_⟩⟩
  rw [← cds_append]
  exact h us vs hu hv l

theorem congr (h : MixedJet P Q k f x A) (e : g =ᶠ[𝓝 x] f) : MixedJet P Q k g x A :=
  ⟨fun _ l hv => (h.jets _ l hv).congr
    (e.eventually_nhds.mono fun _ e' => cds_congr_nhds e' _)⟩

theorem thick_cds (h : MixedJet P Q k f x A) (vs : List X) (hv : ∀ v ∈ vs, v ∈ Q)
    (hk : k' + vs.length ≤ k) :
    MixedJet P Q k' (cds univ vs f) x A := by
  refine ⟨fun ws l hw => ?_⟩
  rw [← cds_append]
  exact h.jets _ (by rw [List.length_append]; exact (Nat.add_le_add_right l _).trans hk)
    (List.forall_mem_append.mpr ⟨hw, hv⟩)

theorem thick_dirDerivWithin (h : MixedJet P Q k f x A) (hv : v ∈ Q) (hk : k' + 1 ≤ k) :
    MixedJet P Q k' (dirDerivWithin univ v f) x A :=
  h.thick_cds [v] (by simpa) hk

theorem succ (h : JetBound P f x A) (hd : ∀ v ∈ Q, MixedJet P Q k (dirDerivWithin univ v f) x A) :
    MixedJet P Q (k + 1) f x A := by
  refine ⟨fun vs l hv => ?_⟩
  induction vs using List.reverseRecOn with
  | nil => exact h
  | append_singleton ws w =>
    obtain ⟨hw, e⟩ := List.forall_mem_append.mp hv
    rw [cds_append]
    exact (hd w (e w (by simp))).jets ws (by simpa using l) hw

theorem all (h : ∀ n, MixedJet P Q n f x A) : JetBound Q f x A :=
  ⟨(h 0).reg, fun vs hv => ((h _).jets vs le_rfl hv).norm⟩

section

variable [ModelVectorSpace X X₀] [ModelVectorSpace Y Y₀]

theorem thin_cds (h : MixedJet P Q k f x A) (vs : List X) (hv : ∀ v ∈ vs, v ∈ P) :
    MixedJet P Q k (cds univ vs f) x A :=
  ⟨fun _ l hw => ((h.jets _ l hw).cds _ hv).congr
    (h.reg.eventually.mono fun _ hr => hr.cds_comm _ _)⟩

theorem thin_dirDerivWithin (h : MixedJet P Q k f x A) (hv : v ∈ P) :
    MixedJet P Q k (dirDerivWithin univ v f) x A :=
  h.thin_cds [v] (by simpa)

theorem finish {R : Set X} (split : ∀ v ∈ R, ∃ a ∈ P, ∃ b ∈ Q, v = a + b)
    (hf : ∀ n, MixedJet P Q n f x A) :
    JetBound R f x A :=
  JetBound.combine (fun vs hv => (hf _).jets vs le_rfl hv) split

/-- To add thin directions to an estimate, it suffices to have full
estimates for those directional derivatives. -/
theorem union {R : Set X}
    (h : MixedJet P Q k f x A)
    (hd : ∀ w ∈ R, MixedJet (P ∪ R) Q k (dirDerivWithin univ w f) x A) :
    MixedJet (P ∪ R) Q k f x A := by
  refine .of_bound h.reg fun us vs hu hv l => ?_
  by_cases hup : ∀ u ∈ us, u ∈ P
  · exact h.bound us vs hup hv l
  push Not at hup
  obtain ⟨w, m, n⟩ := hup
  have wr := (hu w m).resolve_left n
  obtain ⟨ls, rs, rfl⟩ := List.append_of_mem m
  have e : ((ls ++ w :: rs) ++ vs).Perm (((ls ++ rs) ++ vs) ++ [w]) :=
    (List.perm_middle.append_right vs).trans
      (List.perm_append_comm (l₁ := [w]) (l₂ := (ls ++ rs) ++ vs))
  rw [h.reg.cds_perm e, cds_append, cds_singleton]
  refine (hd w wr).bound _ vs ?_ hv l
  rw [List.forall_mem_append] at hu ⊢
  exact ⟨hu.1, fun _ m => hu.2 _ (List.mem_cons_of_mem _ m)⟩

end

/-! ## Calculus -/

theorem of_cjet {R} (h : JetBound R f x A) (hp : P ⊆ R) (hq : Q ⊆ R) :
    MixedJet P Q k f x A :=
  ⟨fun _ _ hv => (h.cds _ (fun _ hw => hq (hv _ hw))).mono_set hp⟩

theorem const (c : Y) : MixedJet P Q k (fun _ => c) x ‖c‖ :=
  of_cjet (.const c) (subset_univ _) (subset_univ _)

theorem zero : MixedJet P Q k (fun _ => (0 : Y)) x 0 := (const 0).mono (norm_zero.le)

theorem apply {ι : Type} [Fintype ι] {f : X → ι → Y} (hf : MixedJet P Q k f x A) (i : ι) :
    MixedJet P Q k (fun y => f y i) x A :=
  ⟨fun _ l hv => ((hf.jets _ l hv).apply i).congr
    (hf.reg.eventually.mono fun _ h => h.cdr.cds_apply _ _)⟩

theorem pi {ι : Type} [Fintype ι] {f : X → ι → Y} (h : 0 ≤ A)
    (hf : ∀ i, MixedJet P Q k (fun y => f y i) x A) : MixedJet P Q k f x A := by
  have hr : RegularAt f x := .pi fun i => (hf i).reg
  exact ⟨fun _ l hv => .pi h fun i => ((hf i).jets _ l hv).congr
    (hr.eventually.mono fun _ hh => (hh.cdr.cds_apply i _).symm)⟩

section
variable [ModelVectorSpace Y Y₀]

theorem add (hf : MixedJet P Q k f x A) (hg : MixedJet P Q k g x B) :
    MixedJet P Q k (fun y => f y + g y) x (max A B) :=
  ⟨fun _ l hv => ((hf.jets _ l hv).add (hg.jets _ l hv)).congr
    ((hf.reg.eventually.and hg.reg.eventually).mono fun _ h => h.1.cdr.cds_add h.2.cdr _)⟩

theorem neg (hf : MixedJet P Q k f x A) : MixedJet P Q k (fun y => - f y) x A :=
  ⟨fun _ l hv => (hf.jets _ l hv).neg.congr (hf.reg.eventually.mono fun _ h => h.cdr.cds_neg _)⟩

theorem sub (hf : MixedJet P Q k f x A) (hg : MixedJet P Q k g x B) :
    MixedJet P Q k (fun y => f y - g y) x (max A B) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

end

section

variable {Z : Type} {Z₀ : ℕ → Type} [Model Z Z₀] [NormedAddCommGroup Z] [NormedSpace 𝓡 Z]

theorem prod {g : X → Z} (hf : MixedJet P Q k f x A) (hg : MixedJet P Q k g x B) :
    MixedJet P Q k (fun y => (f y, g y)) x (max A B) :=
  ⟨fun _ l hv => ((hf.jets _ l hv).prod (hg.jets _ l hv)).congr
    ((hf.reg.eventually.and hg.reg.eventually).mono fun _ h => h.1.cdr.cds_prod h.2.cdr _)⟩

theorem fst {f : X → Y × Z} (hf : MixedJet P Q k f x A) :
    MixedJet P Q k (fun y => (f y).1) x A :=
  ⟨fun _ l hv => (hf.jets _ l hv).fst.congr (hf.reg.eventually.mono fun _ h => h.cdr.cds_fst _)⟩

theorem snd {f : X → Y × Z} (hf : MixedJet P Q k f x A) :
    MixedJet P Q k (fun y => (f y).2) x A :=
  ⟨fun _ l hv => (hf.jets _ l hv).snd.congr (hf.reg.eventually.mono fun _ h => h.cdr.cds_snd _)⟩

/-- Restrict to an affine slice. -/
theorem pull {g : Y → Z} {p q : Set Y} {s : X → Y}
    (h : MixedJet p q k g (s x) A) (hs : RegularAt s x)
    (L : X →L[𝓡] Y) (hd : ∀ y, HasFDerivAt s L y)
    (hp : MapsTo L P p) (hq : MapsTo L Q q) :
    MixedJet P Q k (fun y => g (s y)) x A := by
  refine of_bound (h.reg.comp hs) fun us vs hu hv l => ?_
  rw [h.reg.cds_comp_const_fderiv L hd, List.map_append]
  exact h.bound _ _
    (List.forall_mem_map.mpr fun _ hm => hp (hu _ hm))
    (List.forall_mem_map.mpr fun _ hm => hq (hv _ hm)) (by simpa)

theorem comp_linear {f : X → Z} [ModelVectorSpace X X₀]
    [ModelVectorSpace Y Y₀] [FiniteDimensional 𝓡 Y]
    (l : Y →L[𝓡] X) {y : Y} {S U : Set Y}
    (hf : MixedJet P Q k f (l y) A) (hp : MapsTo l S P) (hq : MapsTo l U Q) :
    MixedJet S U k (fun z => f (l z)) y A :=
  hf.pull (s := l) (RegularAt.id.clm l) l (fun _ => l.hasFDerivAt) hp hq

/-- Lift product bounds by the Leibniz rule. -/
theorem leibniz {W : Type} {W₀ : ℕ → Type}
    [Model W W₀] [NormedAddCommGroup W] [NormedSpace 𝓡 W] [ModelVectorSpace W W₀]
    {f : X → Z} {g : X → Y} {C : ℝ} (hf : MixedJet P Q k f x A) (hg : MixedJet P Q k g x B)
    (m : Z → Y → W)
    (bounds : ∀ {f g}, JetBound P f x A → JetBound P g x B → JetBound P (fun y => m (f y) (g y)) x C)
    (rule : ∀ {y f g}, CDR f univ y → CDR g univ y → ∀ v : X,
      dirDerivWithin univ v (fun z => m (f z) (g z)) y =
        m (dirDerivWithin univ v f y) (g y) + m (f y) (dirDerivWithin univ v g y)) :
    MixedJet P Q k (fun y => m (f y) (g y)) x C := by
  induction k generalizing f g with
  | zero => exact zero_iff.mpr (bounds hf.cjet hg.cjet)
  | succ k ih =>
    refine succ (bounds hf.cjet hg.cjet) (fun v hv => ?_)
    have h := (ih (hf.thick_dirDerivWithin hv le_rfl) (hg.level k.le_succ)).add
      (ih (hf.level k.le_succ) (hg.thick_dirDerivWithin hv le_rfl))
    refine (h.mono (max_self _).le).congr ?_
    filter_upwards [hf.reg.eventually, hg.reg.eventually] with y h h'
    exact rule h.cdr h'.cdr v

end

theorem mul {K : Type} [RCLike K] {f g : X → Col K}
    (hf : MixedJet P Q k f x A) (hg : MixedJet P Q k g x B) :
    MixedJet P Q k (fun y => f y * g y) x (A * B) :=
  hf.leibniz hg _ (fun h k => h.mul k) (fun h k => h.dirDerivWithin_mul k)

theorem smul [ModelVectorSpace Y Y₀] {r : X → 𝓡}
    (hr : MixedJet P Q k r x A) (hf : MixedJet P Q k f x B) :
    MixedJet P Q k (fun y => r y • f y) x (A * B) :=
  hr.leibniz hf _ (fun h k => h.smul k) (fun h k => h.dirDerivWithin_smul k)

/-! ## Adjusting directions -/

section
variable [ModelVectorSpace X X₀] [ModelVectorSpace Y Y₀] {R : ℝ}

/-- Buy a derivative for a factor R by accessing a direction in P or Q. -/
theorem charge (h : MixedJet P Q k f x A) (hr : 0 < R) (hk : k' ≤ k)
    (hv : ∃ c : 𝓡, ‖c‖ = R⁻¹ ∧ (c • v ∈ P ∨ (k' < k ∧ c • v ∈ Q))) :
    MixedJet P Q k' (dirDerivWithin univ v f) x (R * A) := by
  obtain ⟨c, hc, hv⟩ := hv
  have nz : c ≠ 0 := norm_pos_iff.mp (hc.symm ▸ inv_pos.mpr hr)
  have g := hv.elim (fun t => (h.level hk).thin_dirDerivWithin t)
    (fun t => h.thick_dirDerivWithin t.2 t.1)
  rw [← inv_inv R, ← hc, ← norm_inv]
  refine ((const c⁻¹).smul g).congr (Eventually.of_forall fun _ => ?_)
  simp only [dirDerivWithin_smul_dir, inv_smul_smul₀ nz]

/-- Buy another level via access to scaled copies from P. -/
theorem promote (h : MixedJet P Q k f x A) (hr : 1 ≤ R)
    (hq : ∀ v ∈ Q, ∃ c : 𝓡, ‖c‖ = R⁻¹ ∧ c • v ∈ P) :
    MixedJet P Q (k + 1) f x (R * A) :=
  succ (h.cjet.mono (le_mul_of_one_le_left h.nonneg hr)) fun v hv =>
    let ⟨c, hc, t⟩ := hq v hv
    h.charge (zero_lt_one.trans_le hr) le_rfl ⟨c, hc, Or.inl t⟩

end

theorem insert_zero (h : MixedJet P Q k f x A) : MixedJet (insert 0 P) (insert 0 Q) k f x A := by
  refine of_bound h.reg fun us vs hu hv l => ?_
  by_cases he : 0 ∈ us ++ vs
  · obtain ⟨_, rs, e⟩ := List.append_of_mem he
    rw [e, cds_append, cds_cons,
      show dirDerivWithin univ 0 (cds univ rs f) =
        fun _ => 0 from funext fun _ => dirDerivWithin_zero_dir ..,
      cds_zero, norm_zero]
    exact h.nonneg
  refine h.bound _ _ (fun u m => ?_) (fun v m => ?_) l
  · exact (hu _ m).resolve_left fun e => he (List.mem_append_left _ (e ▸ m))
  · exact (hv _ m).resolve_left fun e => he (List.mem_append_right _ (e ▸ m))

end AsymptoticField.MixedJet

end

end OAI.Analysis
