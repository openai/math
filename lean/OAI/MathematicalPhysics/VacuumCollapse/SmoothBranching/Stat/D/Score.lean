module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.DPalette
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.EgDefs

/-!
# Launch Picard iteration

This file codes the exact Picard algorithm for a given launching symbol,
noise tag, evolution symbol and synthesis symbols. It uses a fixed box and
a fixed base solver; changes to the evolution generator are treated as a
forcing. The solver projects this forcing onto the box.

A `Score` is for one chart. Its symbols may depend on a seed parameter
(the metric and launch perturbations), but it is otherwise deterministic.
The iterates and emitted fields depend linearly on noise. To form a
`Backstage`, use one Score per chart and read out the columns for all
noise slots.

Here we focus on exact bookkeeping (finite Picard iterate): equivariance,
polynomial dependence and differentiation. Later we choose the score and
the Picard depth, and perform estimates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Ultra Micro Render
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

open EAlg
open scoped Matrix

/-- Make the left-quantized action slice-by-slice in time. -/
def play {n : ℕ} {ι κ : Type} [Fintype ι] (K : ℝ) :
    (ℝ → MSym n ι κ) →ₗ[ℂ]
      ((V (n+1) → ι → ℂ) →ₗ[ℂ] V (n+1) → κ → ℂ) where
  toFun a := LinearMap.pi fun y => LinearMap.proj (sp y) ∘ₗ act K 0 (a (y 0)) ∘ₗ
    LinearMap.pi (fun x => LinearMap.proj (tx (y 0) x))
  map_add' a b := by
    ext f y
    simp
  map_smul' c a := by
    ext f y
    simp

theorem play_tx {n : ℕ} {ι κ : Type} [Fintype ι] (K : ℝ) (a : ℝ → MSym n ι κ)
    (f : V (n+1) → ι → ℂ) (t : ℝ) (x : V n) :
    play K a f (tx t x) = act K 0 (a t) (fun y => f (tx t y)) x := by
  change act K 0 (a _) (fun y => f (tx _ y)) (sp (tx t x)) = _
  simp

attribute [irreducible] play

/-- Scalar symbol to identity matrix. -/
def rowId {ι : Type} [DecidableEq ι] {n : ℕ} :
    (PS n → ℝ) →ₗ[ℝ] MSym n ι ι :=
  LinearMap.pi fun z => LinearMap.smulRight (LinearMap.proj z) 1

/-- Symmetric mode index in 3D. -/
abbrev Note := Λ 3 × SymIx
abbrev Verse := ℝ → MSym 3 SymIx SymIx
abbrev Prelude := V 3 → Ten ℂ

structure Score (Ω : Type) where
  dye : Dye Ω
  tag : Op Ω Note
  K : ℝ
  box : Set Note
  page : Seed → PS 3 → ℝ
  gen : Seed → Verse
  sing : PartRole → Seed → Verse

namespace Score

variable {Ω : Type} (s : Score Ω)

def weigh (a : PS 3 → ℝ) : Op Note Note :=
  boxGen s.K s.box (rowId a)

def first (u : Seed) : Op Ω Note :=
  s.weigh (s.page u) ∘ₗ s.tag

def beginWith (u : Seed) : Arr Ω →ₗ[ℂ] Prelude := vsynth ∘ₗ s.first u

/-- Actual boxed generator, in left quantization. -/
def G (u : Seed) (t : ℝ) : Op Note Note :=
  projOp s.box ∘ₗ op s.K 0 (s.gen u t) ∘ₗ projOp s.box

def extra (u : Seed) : Verse := s.gen u - s.gen 0

section
variable [Duhamel]

/-- Picard solution; zeroth iterate is zero. -/
def sound : ℕ → Seed → Arr Ω →ₗ[ℂ] ComplexField
  | 0, _ => 0
  | n+1, u => Duhamel.solve s.box (s.G 0) ∘ₗ
      (s.beginWith u).prod (play s.K (s.extra u) ∘ₗ sound n u)

def music (n : ℕ) (r : PartRole) (u : Seed) : Arr Ω →ₗ[ℂ] ComplexField :=
  play s.K (s.sing r u) ∘ₗ s.sound n u

def stage (book : ℤ → Score Ω) (n : ℕ) : Backstage Ω where
  dye j := (book j).dye
  state u j ω := (book j).sound n u (unit ω)
  emit r u j ω := (book j).music n r u (unit ω)

end

section
variable [Duhamel] (n : ℕ) (r : PartRole) (u : Seed) (x : Arr Ω)

theorem sound_zero : s.sound 0 u x = 0 := by rw [sound]; rfl

theorem sound_succ : s.sound (n+1) u x =
    Duhamel.solve s.box (s.G 0) (s.beginWith u x, play s.K (s.extra u) (s.sound n u x)) := by
  rw [sound]; rfl

theorem music_apply : s.music n r u x =
    play s.K (s.sing r u) (s.sound n u x) := rfl

end

attribute [irreducible] sound music

/-! ## Echo and hue -/

structure Match (s s' : Score Ω) (u u' : Seed) : Prop where
  tag : s.tag = s'.tag
  K : s.K = s'.K
  box : s.box = s'.box
  page : s.page u = s'.page u'
  gen : s.gen u = s'.gen u'
  base : s.gen 0 = s'.gen 0
  sing (r) : s.sing r u = s'.sing r u'

section
variable [Duhamel] {s} {s' : Score Ω} {u u' : Seed}
    (h : Match s s' u u') (n : ℕ) (r : PartRole) (x : Arr Ω)
include h

theorem Match.sound : s.sound n u x = s'.sound n u' x := by
  have hb : s.beginWith u = s'.beginWith u' := by
    unfold beginWith first weigh
    rw [h.tag, h.K, h.box, h.page]
  have hg : s.G 0 = s'.G 0 := by unfold G; rw [h.box, h.K, h.base]
  have he : s.extra u = s'.extra u' := by unfold extra; rw [h.base, h.gen]
  induction n with
  | zero => rw [sound_zero, sound_zero]
  | succ n ih => rw [sound_succ, sound_succ, h.box, hg, hb, h.K, he, ih]

theorem Match.music : s.music n r u x = s'.music n r u' x := by
  rw [music_apply, music_apply, h.sound, h.K, h.sing]

end

section
variable [Duhamel] (hh : HueOp s.dye s.tag)
include hh

theorem hue_sound (n : ℕ) (u : Seed) : Hue s.dye (fun ω => s.sound n u (unit ω)) := by
  induction n with
  | zero => simpa only [sound_zero] using! (Hue.zero (d := s.dye) (E := ComplexField))
  | succ n ih =>
    have h := hh.cols.map (vsynth ∘ₗ s.weigh (s.page u))
    have g := ih.map (play s.K (s.extra u))
    have hp : Hue s.dye (fun ω => (s.beginWith u (unit ω),
        play s.K (s.extra u) (s.sound n u (unit ω)))) :=
      ⟨fun a ha => Prod.ext (h.off a ha) (g.off a ha), fun a => Prod.ext (h.turn a) (g.turn a)⟩
    simp only [sound_succ]
    exact hp.map _

theorem hue_music (n : ℕ) (r : PartRole) (u : Seed) :
    Hue s.dye (fun ω => s.music n r u (unit ω)) := by
  simp only [music_apply]
  exact (s.hue_sound hh n u).map _

end

/-! ## Polynomiality and differentiation -/

structure Algebraic (m : ℕ) (s : Score Ω) : Prop where
  page : LinePoly 1 s.page
  hold (u : Seed) (w : Tensor) : s.page (u + (w, 0)) = s.page u
  gen : LinePoly m s.gen
  sing (r) : LinePoly m (s.sing r)

def degree (m : ℕ) : ℕ → ℕ
  | 0 => 1
  | n+1 => m + degree m n

theorem one_le_degree (m n : ℕ) : 1 ≤ degree m n := by
  induction n with
  | zero => exact le_rfl
  | succ n h => exact h.trans (Nat.le_add_left _ _)

private def perform (s : Score Ω) : Verse →ₗ[ℝ] ComplexField →ₗ[ℝ] ComplexField :=
  (play s.K).restrictScalars₁₂ ℝ ℝ

namespace Algebraic

variable {s} {m : ℕ} (h : Algebraic m s)
include h

theorem poly_extra : LinePoly m s.extra := h.gen.sub (.const _)

theorem poly_begin (x : Arr Ω) :
    LinePoly 1 (fun u => s.beginWith u x) :=
  ((h.page.map rowId).map
    (((boxGen s.K s.box).flip (s.tag x)).restrictScalars ℝ)).map (vsynth.restrictScalars ℝ)

theorem diff_begin (x : Arr Ω) (u : Seed) (w : Tensor) :
    linDiff (fun v => s.beginWith v x) u (w, 0) = 0 := by
  unfold linDiff
  have he : (fun t : ℝ => s.beginWith (u + t • (w, 0)) x) =
      (fun _ => s.beginWith u x) := by
    funext t
    unfold beginWith first
    rw [Prod.smul_mk, smul_zero, h.hold]
  rw [he]
  apply Curve.coeff_one_const

variable [Duhamel]

theorem poly_sound (n : ℕ) (x : Arr Ω) :
    LinePoly (degree m n) (fun u => s.sound n u x) := by
  induction n with
  | zero => simp only [sound_zero]; exact .const _
  | succ n ih =>
    simp only [sound_succ]
    have hf := (h.poly_begin x).mono (one_le_degree m (n+1))
    exact (hf.prodMk (h.poly_extra.map₂ ih s.perform)).map
      ((Duhamel.solve s.box (s.G 0)).restrictScalars ℝ)

theorem poly_music (n : ℕ) (r : PartRole) (x : Arr Ω) :
    LinePoly (degree m (n+1)) (fun u => s.music n r u x) := by
  simp only [music_apply]
  exact (h.sing r).map₂ (h.poly_sound n x) s.perform

omit [Duhamel] h in
theorem diff_extra (s : Score Ω) (u v : Seed) :
    linDiff s.extra u v = linDiff s.gen u v := by
  calc
    _ = linDiff s.gen u v - linDiff (fun _ => s.gen 0) u v :=
      map_sub (Curve.coeff 1) _ _
    _ = _ := by rw [linDiff_const, sub_zero]

theorem diff_music (n : ℕ) (r : PartRole) (x : Arr Ω) (u v : Seed) :
    linDiff (fun a => s.music n r a x) u v =
      play s.K (linDiff (s.sing r) u v) (s.sound n u x) +
        play s.K (s.sing r u) (linDiff (fun a => s.sound n a x) u v) := by
  simp only [music_apply]
  exact (h.sing r).diff_map₂ (h.poly_sound n x) s.perform u v

theorem diff_sound (n : ℕ) (x : Arr Ω) (u : Seed) (w : Tensor) :
    linDiff (fun a => s.sound (n+1) a x) u (w, 0) =
      Duhamel.solve s.box (s.G 0)
        (0, play s.K (linDiff s.gen u (w, 0)) (s.sound n u x) +
          play s.K (s.extra u) (linDiff (fun a => s.sound n a x) u (w, 0))) := by
  simp only [sound_succ]
  let v : Seed := (w, 0)
  have hf := ((h.poly_begin x).mono (one_le_degree m (n+1))).prodMk
    (h.poly_extra.map₂ (h.poly_sound n x) s.perform)
  refine (hf.diff_map ((Duhamel.solve s.box (s.G 0)).restrictScalars ℝ) u v).trans
    (congrArg (Duhamel.solve s.box (s.G 0)) (Prod.ext ?_ ?_))
  · exact (hf.diff_map (LinearMap.fst ..) u v).symm.trans (h.diff_begin ..)
  · rw [← diff_extra]
    exact (hf.diff_map (LinearMap.snd ..) u v).symm.trans
      (h.poly_extra.diff_map₂ (h.poly_sound n x) s.perform u v)

end Algebraic

structure Coherent (P m : ℕ) (pool : Set Ω) (book : ℤ → Score Ω) : Prop where
  alg (j) : Algebraic m (book j)
  tags (j) : Tag (book j).dye (book j).box (book j).tag
  disjoint (j k : ℤ) : ¬ (P : ℤ) ∣ 2 * (j - k) →
    Disjoint (book j).dye.labels (book k).dye.labels
  reserve (j) : (book j).dye.labels ⊆ pool
  echo (k : ℤ) : (P : ℤ) ∣ k → ∀ u j,
    Match (book j) (book (k + j)) (scroll k u) u

namespace Coherent

variable [Duhamel] {P m : ℕ} {pool : Set Ω} {book : ℤ → Score Ω}
    (h : Coherent P m pool book) (n : ℕ)
include h

theorem exact : Backstage.Exact P (degree m (n+1)) (stage book n) where
  disjoint := h.disjoint
  hue_state _ j := (book j).hue_sound (h.tags j).hue ..
  hue_emit _ _ j := (book j).hue_music (h.tags j).hue ..
  echo_state _ hk _ j := funext fun _ => (h.echo _ hk _ j).sound ..
  echo_emit _ _ hk _ j := funext fun _ => (h.echo _ hk _ j).music ..
  poly_state := LinePoly.pi fun j => LinePoly.pi fun _ =>
    ((h.alg j).poly_sound n _).mono (by rw [degree]; exact Nat.le_add_left ..)
  poly_emit _ := LinePoly.pi fun j => LinePoly.pi fun _ => (h.alg j).poly_music ..

variable (N : ℝ) (c : Chart) (r : PartRole)

theorem off (u : Seed) {ω : Ω} (hω : ω ∉ pool) :
    ((stage book n).toTroupe N c).field r u ω = 0 := by
  have he : (fun j => (stage book n).emit r u j ω) = 0 :=
    funext fun j => ((h.exact n).hue_emit ..).off ω (fun hmem => hω (h.reserve j hmem))
  rw [Backstage.toTroupe_field, he, map_zero, map_zero, smul_zero]

theorem diff_field (u v : Seed) (ω : Ω) :
    linDiff (fun a => ((stage book n).toTroupe N c).field r a ω) u v =
      (noiseWeight N / N) • twiceReal (chorus c fun j =>
        linDiff (fun a => (book j).music n r a (unit ω)) u v) := by
  simp only [Backstage.toTroupe_field]
  have hp : LinePoly (degree m (n+1)) (fun a j => (book j).music n r a (unit ω)) :=
    LinePoly.pi fun j => (h.alg j).poly_music ..
  let L : (ℤ → ComplexField) →ₗ[ℝ] Tensor :=
    (noiseWeight N / N) • (twiceReal ∘ₗ (chorus c).restrictScalars ℝ)
  refine (hp.diff_map L u v).trans (congrArg L (funext fun j => ?_))
  exact (hp.diff_map (LinearMap.proj j) u v).symm

end Coherent
end Score

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D
