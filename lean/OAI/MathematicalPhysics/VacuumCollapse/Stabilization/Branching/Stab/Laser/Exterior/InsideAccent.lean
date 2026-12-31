module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.CarouselAPI
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.Decoder
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraChord
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior

/-!
# Leading terms from the exterior slow decoder

How decoding acts on families with a leading term. We inject an extra
3 coordinates to Taylor expand in the small amplitudes (also allowing
variation of the background in the tangent case).

For input with leading term σ c, write the dilated input (`strum`)

```
  x (σ/a) c + y (r - σ c)/a².
```

For the pair we also vary the background: `t s / a`. Here a² is of
smaller order than σ but dominates the error in the original input.
By tuning, the decoder has good control on these whole families. To
get the leading term of its output on the original inputs we Taylor
expand at the origin in the extra coordinates (x,y,t), using the mark
(a,a²,a). We need to identify only the derivative in x (line
property of the decoder; linearity in the pair case) and in t
(vanishes). Jet estimates on the error use chords and are done
directly in moving coordinates along the dilated path.

## Main results

`Accent.ahead_run`, `Accent.ahead_pair`.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped SmoothBranching.Ultra.Grow
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Exterior

open Filter Topology SmoothBranching.Ultra
open scoped ContDiff
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

namespace Accent

variable {X Y E P : Type}
variable [NormedAddCommGroup X] [NormedSpace ℝ X]
variable [NormedAddCommGroup Y] [NormedSpace ℝ Y]
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup P] [NormedSpace ℝ P]
variable {w a : Hy ℝ}

theorem taylor [CompleteSpace Y] {f : Hy (E → Y)} {x : Hy X} {g : Hy (X → E)} {d : Hy E}
    (hg : AllJetAt .base 1 (fun z => g z - g x) x)
    (hd : ‖d‖ ≲ a)
    (hf : ∀ t : Hy E, Ev (t ∈ segment ℝ (g x + d) (g x)) → AllJetAt .base w f t) :
    AllJetAt .base (a ^ 2 * w) (fun z =>
      f (g z + d) - f (g z) - fderiv ℝ f (g z) d) x := by
  have kd : AllJetAt .base a (fun _ => d) x := .const (Budget.bound_base.mpr hd)
  have h : AllJetAt .base (w * a) (fun z =>
      chord f (g z + d, g z) - chord f (g z, g z)) x := by
    refine AllJetAt.comp_sub_centered ?_ ?_ (hg.prodMk hg) (fun t ht => .chord ?_)
    · simp only [Prod.mk_sub_mk, sub_self, add_sub_cancel_left]
      exact kd.prodMk .zero
    · simp only [Prod.mk_sub_mk, add_sub_add_right_eq_sub]
      exact hg.prodMk hg
    · refine fun u hu => hf u ?_
      filter_upwards [ht, hu] with _ ht hu
      have S := convex_segment (g x + d) (g x) (𝕜 := ℝ)
      have k := (S.prod S).segment_subset
        ⟨left_mem_segment .., right_mem_segment ..⟩
        ⟨right_mem_segment .., right_mem_segment ..⟩ ht
      exact S.segment_subset k.1 k.2 hu
  simp only [show ∀ u v : ℝ, u ^ 2 * v = v * u * u from fun _ _ => by rw [mul_comm, sq, ← mul_assoc]]
  apply (h.clm_apply kd).congr
  have hc : Ev (∀ t ∈ segment ℝ (g x + d) (g x), ContDiffAt ℝ 1 f t) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun ht =>
      (hf _ ht 1).cd.mono fun hf => by rwa [Nat.cast_one] at hf
  filter_upwards [hc, (hg 0).cd] with _ hf hg
  have k := hg.continuousAt.add_const (g x)
  simp only [sub_add_cancel] at k
  have w' := (k.add_const d).prodMk_nhds k
  filter_upwards [w'.eventually (eventually_chord_apply_sub hf)] with z hz
  rw [add_sub_cancel_left] at hz
  rw [sub_apply, hz, chord_diag]

/-! ## The marked-point estimate -/

abbrev Q := ℝ × ℝ × ℝ

def mark (a : ℝ) : Q := (a, a ^ 2, a)

abbrev ball {D : Type} [SeminormedAddCommGroup D] : Set D := Metric.ball 0 6

omit [NormedSpace ℝ X] [NormedSpace ℝ P] in
lemma ball_pair {p : P} {x : X} : (p, x) ∈ ball ↔ p ∈ ball ∧ x ∈ ball := by
  simp only [ball, Metric.mem_ball, dist_zero_right, Prod.norm_def, max_lt_iff]

lemma mark_norm {a : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1) : ‖mark a‖ ≤ a := by
  simp only [mark, Prod.norm_def, Real.norm_eq_abs, abs_of_pos ha.1,
    abs_of_pos (pow_pos ha.1 2), max_le_iff]
  exact ⟨le_rfl, by rw [sq]; exact mul_le_of_le_one_right ha.1.le ha.2.le, le_rfl⟩

lemma mark_mem {a : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1) : mark a ∈ ball := by
  rw [ball, Metric.mem_ball, dist_zero_right]
  exact (mark_norm ha).trans_lt (ha.2.trans (by norm_num))

lemma line_eq {a : ℝ} {p : P} {x : X} {d : Y} {F : (P × Q) × X → Y}
    (h : DifferentiableAt ℝ F ((p, 0), x))
    (hd : HasDerivAt (fun s => F ((p, s, 0, 0), x)) d 0)
    (h0 : HasDerivAt (fun s => F ((p, 0, 0, s), x)) 0 0) :
    fderiv ℝ F ((p, 0), x) ((0, mark a), 0) = a • d +
      fderiv ℝ F ((p, 0), x) ((0, 0, a ^ 2, 0), 0) := by
  let L := fderiv ℝ F ((p, 0), x)
  have z := hasDerivAt_const (0 : ℝ) (0 : ℝ)
  have u := hasDerivAt_id' (0 : ℝ)
  have px := hasDerivAt_const (0 : ℝ) p
  have xx := hasDerivAt_const (0 : ℝ) x
  have v₁ := z.prodMk z
  have v₂ := z.prodMk u
  have q₁ := u.prodMk v₁
  have q₂ := z.prodMk v₂
  have p₁ := px.prodMk q₁
  have p₂ := px.prodMk q₂
  have g₁ := p₁.prodMk xx
  have g₂ := p₂.prodMk xx
  have h₁ : d = L ((0, 1, 0, 0), 0) := hd.unique (HasFDerivAt.comp_hasDerivAt _ h.hasFDerivAt g₁)
  have h₂ : (0 : Y) = L ((0, 0, 0, 1), 0) :=
    h0.unique (HasFDerivAt.comp_hasDerivAt _ h.hasFDerivAt g₂)
  rw [← add_zero d, h₁, h₂, ← map_add, ← map_smul]
  change L _ = L _ + L _
  rw [← map_add]
  simp [mark]

lemma ball_zero {D : Type} [SeminormedAddCommGroup D] : (0 : D) ∈ ball :=
  Metric.mem_ball_self (by norm_num)

private abbrev Z (P X : Type) := (P × Q) × X

private def embedding (z : P × X) : Z P X := ((z.1, 0), z.2)

private theorem marked_jet [CompleteSpace Y] {F : Hy (Z P X → Y)} {d : Hy (P × X → Y)}
    {p : Hy P} {x : Hy X}
    (ha : Ev (a ∈ Set.Ioo (0 : ℝ) 1))
    (hF : ∀ q : Hy Q, Ev (q ∈ ball) → AllJetAt .base w F ((p, q), x))
    (hd : Ev (∀ᶠ z in 𝓝 (p, x),
      HasDerivAt (fun t => F ((z.1, t, 0, 0), z.2)) (d z) 0 ∧
      HasDerivAt (fun t => F ((z.1, 0, 0, t), z.2)) 0 0)) :
    AllJetAt .base (a ^ 2 * w)
      (fun z => F ((z.1, mark a), z.2) - F ((z.1, 0), z.2) - a • d z) (p, x) := by
  let m : Hy (Z P X) := ((0, mark a), 0)
  have hg : AllJetAt .base 1 (fun z => embedding z - embedding (p, x)) (p, x) := by
    simp only [embedding, Prod.mk_sub_mk, sub_self]
    have hc := jet_center (b := .base) (p := (p, x))
    exact (hc.fst.prodMk .zero).prodMk hc.snd
  have hm : ‖m‖ ≲ a := .of_le (.of_forall fun [_] => norm_nonneg _) (by
    filter_upwards [ha] with _ ha
    rw [Prod.norm_def, Prod.norm_def, norm_zero, norm_zero, max_le_iff, max_le_iff]
    exact ⟨⟨ha.1.le, mark_norm ha⟩, ha.1.le⟩)
  have seg : ∀ t : Hy (Z P X), Ev (t ∈ segment ℝ (embedding (p, x) + m) (embedding (p, x))) →
      AllJetAt .base w F t := by
    intro t ht
    have kt : Ev (t ∈ ({p} ×ˢ ball) ×ˢ {x}) := by
      filter_upwards [ha, ht] with _ ha ht
      simp only [embedding, m, Prod.mk_add_mk, zero_add, add_zero] at ht
      have H : Convex ℝ (({p} ×ˢ (ball : Set Q)) ×ˢ {x}) :=
        ((convex_singleton _).prod (convex_ball ..)).prod (convex_singleton _)
      refine H.segment_subset ?_ ?_ ht
      · exact ⟨⟨rfl, mark_mem ha⟩, rfl⟩
      · exact ⟨⟨rfl, ball_zero⟩, rfl⟩
    apply (hF t.1.2 (kt.mono fun h => h.1.2)).congr_point
    exact kt.mono fun h => Eq.symm <| Prod.ext (Prod.ext h.1.1 rfl) h.2
  have h := taylor hg hm seg
  let n : Hy (Z P X) := ((0, 0, a ^ 2, 0), 0)
  have jn : AllJetAt .base (a ^ 2) (fun _ => n) (p, x) :=
    .const (.of_le (.of_forall fun [_] => norm_nonneg _) (.of_forall fun [_] => by
      simp [n, Prod.norm_def, sq_nonneg]))
  have hf := hF 0 (.of_forall fun [_] => ball_zero)
  have k := (hf.fderiv.comp_centered (f := embedding) hg).clm_apply jn
  have rule (u v : ℝ) : u * v ^ 2 = v ^ 2 * u := mul_comm ..
  simp only [rule] at k
  apply (h.add k).congr
  filter_upwards [hd, (hf 1).cd] with _ hd hF
  rw [Nat.cast_one] at hF
  have ct : ContinuousAt (@embedding X P) (p, x) :=
    (continuousAt_fst.prodMk continuousAt_const).prodMk continuousAt_snd
  filter_upwards [hd, ct.eventually (hF.eventually (by decide))] with z hd hF
  simp only [embedding, m, n, Prod.mk_add_mk, zero_add, add_zero]
  rw [line_eq (hF.differentiableAt (by decide)) hd.1 hd.2, ← sub_sub, sub_add_cancel]

/-! ## Through the moving-frame norms -/

open Branching.Wedge SmoothBranching.Wedge Branching.Stab.Laser.Next SmoothBranching.Stab.Laser.Next Branching.EAlg SmoothBranching.EAlg
variable {θ : Turf}

structure Marked (B : Board θ) (a : Hy ℝ)
    (f : Hy (P × Q → Lilt θ)) (d e : Hy (P → Lilt θ)) : Prop where
  small : Ev (a ∈ Set.Ioo (0 : ℝ) 1)
  line : Ev (∀ p ∈ ball,
    B.Line (fun x => f (p, x, 0, 0)) (d p) ∧
    (fun t => f (p, 0, 0, t)) = fun _ => f (p, 0))
  eq : Ev (∀ p, e p = f (p, mark a) - f (p, 0) - a • d p)

variable {B : Board θ} {f : Hy (P × Q → Lilt θ)} {d e : Hy (P → Lilt θ)}

def Reads (B : Board θ) (l : Lilt θ →ₗ[ℝ] Y) : Prop :=
  ∀ ⦃f d⦄, B.Line f d → HasDerivAt (fun x => l (f x)) (l d) 0

lemma Marked.jet [CompleteSpace Y] {p : Hy P} {x : Hy X} (h : Marked B a f d e)
    (l : Hy (X → Lilt θ →ₗ[ℝ] Y))
    (hl : Ev (∀ᶠ y in 𝓝 x, Reads B (l y)))
    (hp : Ev (p ∈ ball))
    (hj : ∀ t : Hy (P × Q), Ev (t ∈ ball) →
      AllJetAt .base (1 * w) (fun z => l z.2 (f z.1)) (t, x)) :
    AllJetAt .base (a ^ 2 * w) (fun z => l z.2 (e z.1)) (p, x) := by
  simp only [one_mul] at hj
  refine (marked_jet (F := fun z => l z.2 (f z.1)) (d := fun z => l z.2 (d z.1))
    h.small (fun q hq => hj (p, q) ?_) ?_).congr ?_
  · exact (hp.and hq).mono fun h => ball_pair.mpr h
  · filter_upwards [hp, h.line, hl] with _ hp hd hl
    have k : ∀ᶠ z in 𝓝 (p, x), Reads B (l z.2) := (continuousAt_snd (p := (p, x))).eventually hl
    have b : ∀ᶠ z in 𝓝 (p, x), z.1 ∈ ball :=
      continuousAt_fst.eventually (Metric.isOpen_ball.eventually_mem hp)
    filter_upwards [k, b] with z hz hb
    obtain ⟨kd, k0⟩ := hd _ hb
    refine ⟨hz kd, ?_⟩
    simp only [show ∀ t, f (z.1, 0, 0, t) = f (z.1, 0) from congrFun k0]
    exact hasDerivAt_const ..
  · filter_upwards [h.eq] with _ he
    exact .of_forall fun z => by dsimp only; rw [he, map_sub, map_sub, map_smul]

def slotsAt (x : ℝ) : Lilt θ →ₗ[ℝ] Cusp.Slots θ where
  toFun l := l.slots x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def pagesAt (j : ℤ) (x : V 3) : Lilt θ →ₗ[ℝ] (Fin 2 → ℝ) where
  toFun l := l.pages j x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def ξAt (x : Sp) : Lilt θ →ₗ[ℝ] Sp where
  toFun l := l.ξ x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def ζAt (x : Sp) : Lilt θ →ₗ[ℝ] Sp where
  toFun l := l.ζ x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def underAt (x : Sp) : Lilt θ →ₗ[ℝ] Ten ℝ where
  toFun l := l.under x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def gAt (x : Sp) : Lilt θ →ₗ[ℝ] Ten ℝ where
  toFun l := l.g x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def cuspAt (x : Sp) : Lilt θ →ₗ[ℝ] Ten ℝ where
  toFun l := l.cusp x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable {z : Hy ℂ} {D : ℝ}

lemma Marked.soft (h : Marked B a f d e) (hc : B.Axle) (l : Sp → Lilt θ →ₗ[ℝ] Ten ℝ)
    (hl : ∀ x ∈ B.E, Reads B (l x))
    (hf : B.SoftOn .base 1 z ball D (fun p x => l x (f p)) (fun p => (f p).under)) :
    B.SoftOn .base (a ^ 2) z ball D (fun p x => l x (e p)) (fun p => (e p).under) where
  flat p hp x hx := h.jet l
    (hx.mono fun hx => (hc.isOpen_E.eventually_mem hx.1).mono fun y => hl y)
    hp (fun t ht => hf.flat t ht x hx)
  band p hp x hx := by
    refine h.jet (fun y => l (B.cam x y) - underAt (B.cam x y)) ?_
      hp (fun t ht => hf.band t ht x hx)
    filter_upwards [hx] with _ hx
    have he := Board.uses_focus (B := B) hx
    have cam := (hc.cam_cd he).continuous.continuousAt.eventually
      (hc.isOpen_E.eventually_mem (hc.used he))
    exact cam.mono fun y hy _ _ hf =>
      (hl _ hy hf).sub (hf.under _)
  lower := by
    filter_upwards [h.small, h.line, h.eq, hf.lower] with _ ha hd he hf p hp x hx
    let y := B.X x
    have k (q : Q) (hq : q ∈ ball) : l y (f (p, q)) = underAt y (f (p, q)) :=
      hf (p, q) (ball_pair.mpr ⟨hp, hq⟩) hx
    have j : l y (d p) = underAt y (d p) := by
      have hl := hl y (hc.sector_sub ⟨_, hc.sector_valid.lower_subset hx, rfl⟩) (hd p hp).1
      apply HasDerivAt.unique _ ((hd p hp).1.under y)
      apply hl.congr_of_eventuallyEq
      have ct : ContinuousAt (fun x => ((x, 0, 0) : Q)) 0 :=
        continuousAt_id.prodMk continuousAt_const
      have mem : ∀ᶠ t : ℝ in 𝓝 0, ((t, 0, 0) : Q) ∈ ball :=
        ct.eventually (Metric.isOpen_ball.eventually_mem ball_zero)
      exact mem.mono fun t ht => (k _ ht).symm
    change l y (e p) = underAt y (e p)
    rw [he]
    simp only [map_sub, map_smul, k 0 ball_zero, k _ (mark_mem ha), j]

lemma Marked.grade (h : Marked B a f d e) (hc : B.Axle)
    (hf : B.LiltGrade .base 1 z ball D f) : B.LiltGrade .base (a ^ 2) z ball D e where
  slots _ hp x := h.jet slotsAt
    (.of_forall (.of_forall fun y _ _ h => h.slots y)) hp
    (fun t ht => hf.slots t ht x)
  pages _ hp j x := h.jet (pagesAt j)
    (.of_forall (.of_forall fun y _ _ h => h.pages j y)) hp
    (fun t ht => hf.pages t ht j x)
  ξ _ hp x := h.jet ξAt
    (.of_forall (.of_forall fun y _ _ h => h.ξ y)) hp
    (fun t ht => hf.ξ t ht x)
  ζ _ hp x := h.jet ζAt
    (.of_forall (.of_forall fun y _ _ h => h.ζ y)) hp
    (fun t ht => hf.ζ t ht x)
  under _ hp x := h.jet underAt
    (.of_forall (.of_forall fun y _ _ h => h.under y)) hp
    (fun t ht => hf.under t ht x)
  g := h.soft hc gAt (fun x hx _ _ h => h.g x hx) hf.g
  rem := h.soft hc (fun x => gAt x - cuspAt x)
    (fun x hx _ _ h => (h.g x hx).sub (h.cusp x hx)) hf.rem

lemma decrease (hc : B.Axle) {D' : ℝ} (hD : D' ≤ D)
    {r : Hy (P → Lilt θ)} {β : Budget} {U : Set P}
    (h : B.LiltGrade β a z U D r) : B.LiltGrade β a z U D' r := by
  refine ⟨h.slots, h.pages, h.ξ, h.ζ, h.under, h.g, h.rem.flat, ?_, h.rem.lower⟩
  intro p hp x hx
  refine (h.rem.band p hp x hx).mono (.of_abs_le ?_)
  filter_upwards [hx] with _ hx
  simp only [Board.feeBand, abs_mul]
  have k : 0 < B.S.ρ (sp x) := hc.r_pos (Board.uses_focus hx)
  have k' := hc.r_le (Board.uses_focus hx)
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  rw [abs_of_pos (Real.rpow_pos_of_pos k D), abs_of_pos (Real.rpow_pos_of_pos k D')]
  exact Real.rpow_le_rpow_of_exponent_ge k k' hD

/-! ## Dilation -/

/-- Interpolating scales for dilation of the path. One step in
`mark a` is tiny; `b` is also tiny but enough to majorize the
dilated inputs on the full auxiliary ball. -/
structure Pace (σ ε a b : Hy ℝ) : Prop where
  small : Ev (a ∈ Set.Ioo (0 : ℝ) 1)
  little : a ^ 2 ≺ σ
  pos : Ev (0 < b)
  tiny : b ≺ 1
  first : a⁻¹ * σ ≲[Budget.base] b
  second : (a ^ 2)⁻¹ * ε ≲[Budget.base] b

variable {σ ε b : Hy ℝ}

lemma Pace.exists_pair (ps : Ev (0 < σ)) (hs : σ ≺ 1) (he : ε ≺ σ) :
    ∃ a b, Pace σ ε a b := by
  let b : Hy ℝ := Real.sqrt (Real.sqrt (σ + |ε| / σ))
  have hb : Ev (0 < b) ∧ b ≺ 1 ∧ σ ≲ b ^ 4 ∧ |ε| / σ ≲ b ^ 4 := by
    unfold b
    ugrow [ps, hs, he]
  refine ⟨Real.sqrt (σ * b), b, ?_, ?_, hb.1, hb.2.1, ?_, ?_⟩
  · simp only [Set.mem_Ioo]
    ugrow [ps, hs, hb.1, hb.2.1]
  · ugrow [ps, hb.1, hb.2.1]
  · ugrow [ps, hb.1, hb.2.1, hb.2.2.1]
  · ugrow [ps, hb.1, hb.2.1, hb.2.2.2]

section Module
variable {R : Type} [AddCommGroup R] [Module ℝ R]

def strum (σ a : ℝ) (c r : P → R) (z : P × Q) : R :=
  z.2.1 • ((a⁻¹ * σ) • c z.1) + z.2.2.1 • ((a ^ 2)⁻¹ • (r z.1 - σ • c z.1))

def slack (a : ℝ) (s : P → R) (z : P × Q) : R :=
  z.2.2.2 • (a⁻¹ • s z.1)

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
lemma strum_mark {a : ℝ} (ha : a ≠ 0) (σ : ℝ) (c r : P → R) (p : P) :
    strum σ a c r (p, mark a) = r p := by
  unfold strum mark
  dsimp only
  rw [smul_smul, mul_inv_cancel_left₀ ha,
    smul_inv_smul₀ (pow_ne_zero _ ha), add_sub_cancel]

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
lemma slack_mark {a : ℝ} (ha : a ≠ 0) (s : P → R) (p : P) :
    slack a s (p, mark a) = s p := smul_inv_smul₀ ha _

lemma twin_ball : Twin (.unit ball) .base 1 (fun p : P => p) := by
  have h : Tests.Std (.unit ball) (fun p : P => p) := by
    refine tests_unit.mpr fun p hp => .id (.trans ?_ (.const 6))
    simp only [ball, Metric.mem_ball, dist_zero_right] at hp
    exact .of_le (.of_forall (norm_nonneg _)) (hp.mono fun h => h.le)
  exact ⟨h, .of_forall h⟩

variable {G : Screen R} {s c r : Hy (P → R)}

lemma family_expand (hG : G.Valid) (h : G.FamilyOk .base b ball s)
    {y : P × Q → ℝ} (hy : Twin (.unit ball) .base 1 y) :
    G.FamilyOk .base b ball (fun z => y z • s z.1) := by
  have hm : Set.MapsTo (fun z : P × Q => z.1) ball ball :=
    fun _ hz => (ball_pair.mp hz).1
  have k := hG.reparam h (t := fun z : P × Q => z.1) (.of_forall fun [_] => hm) twin_ball.fst
  simpa only [one_mul] using hG.fsmul k hy

lemma Pace.strum (h : Pace σ ε a b) (hG : G.Valid)
    (hc : G.FamilyOk .base 1 ball c)
    (hr : G.FamilyOk .base ε ball (fun p => r p - σ • c p)) :
    G.FamilyOk .base b ball (strum σ a c r) := by
  have k := (twin_ball (P := P × Q)).snd
  have hu := hG.fconst_smul hc h.first
  simp only [mul_one] at hu
  have hv := hG.fmono (hG.fconst_smul hr (.refl (a ^ 2)⁻¹)) le_rfl h.second
  exact hG.fadd (family_expand hG hu k.fst) (family_expand hG hv k.snd.fst)

lemma Pace.slack (h : Pace σ ε a b) (hG : G.Valid)
    (hs : G.FamilyOk .base σ ball s) : G.FamilyOk .base b ball (slack a s) :=
  family_expand hG (hG.fmono (hG.fconst_smul hs (.refl a⁻¹)) le_rfl h.first) twin_ball.snd.snd.snd

end Module

/-! ## Application -/

lemma repeats_dup {I R : Type} [Add I] [AddCommGroup R] [Module ℝ R]
    {v : I} {U : Set I} {g : Duo (I → R)} (h : Repeats 1 v U g) (i : Bool) :
    Repeats 1 v U (fun _ => g i) :=
  fun x hx => turns_one.mpr fun _ => turns_one.mp (h x hx) i

lemma slow_dup {pin : Bool} {D : ℝ} {β : Budget} {U : Hy (Set P)} {s : Hy (P → Duo (Slow θ))}
    (h : (B.slowPair pin 1 D).FamilyOk β a U s) (i : Bool) :
    (B.slowPair pin 1 D).FamilyOk β a U (fun p _ => s p i) := by
  simp only [Board.slowPair, Board.softPair, Board.pagesPair, Board.timesPair,
    Screen.familyOk_and, Screen.familyOk_pull, Screen.familyOk_tup,
    Screen.familyOk_require] at h ⊢
  obtain ⟨⟨hf, ef⟩, ⟨hs, es⟩, hg, eg⟩ := h
  exact ⟨⟨fun _ => hf i, ef.mono fun h p hp =>
    ⟨repeats_dup (h p hp).1 i, repeats_dup (h p hp).2 i⟩⟩,
    ⟨fun _ => hs i, es.mono fun h p hp => repeats_dup (h p hp) i⟩,
    fun _ => hg i, eg.mono fun h p hp => repeats_dup (h p hp) i⟩

lemma lilt_dup {l : Lilt θ} {dl : Duo (Lilt θ)} (h : B.LiltPair l 1 dl) (i : Bool) :
    B.LiltPair l 1 (fun _ => dl i) :=
  ⟨fun _ => h.fit i, fun _ => h.lit i, repeats_dup h.echo.slots i,
    repeats_dup h.echo.pages i, repeats_dup h.echo.ξ i, repeats_dup h.echo.ζ i,
    repeats_dup h.echo.under i, repeats_dup h.echo.cusp i, repeats_dup h.echo.g i⟩

lemma along_smul (Y v : X → X) (f df : X → E) (t : ℝ) :
    along Y (t • v) f (t • df) = t • along Y v f df := by
  funext x
  simp only [along, Pi.smul_apply, map_smul, smul_add]

lemma film_smul (l dl : Lilt θ) (t : ℝ) :
    l.dfilm (t • dl) = t • l.dfilm dl := by
  unfold Lilt.dfilm Lilt.follow
  conv_rhs =>
    change Lilt.mk (t • dl.slots) (t • dl.pages) (t • dl.ξ) (t • dl.ζ)
      (t • along l.Y dl.ξ l.under dl.under)
      (t • along l.Y dl.ξ l.g dl.g)
      (t • along l.Y dl.ξ l.cusp dl.cusp)
  rw [← along_smul, ← along_smul, ← along_smul]
  rfl

lemma film_zero (l : Lilt θ) : l.dfilm 0 = 0 := by
  simpa only [zero_smul] using film_smul l 0 0

variable {o : Organ θ}
variable {c r : Hy (P → Duo (Slow θ))}

def veil (o : Organ θ) (z : ℂ) (c : Duo (Slow θ)) (i : Bool) : Lilt θ :=
  (o.run 0).dfilm (o.drun z 0 c i)

lemma veil_smul (z : ℂ) (v : Duo (Slow θ)) (i : Bool) (t : ℝ) :
    veil o z (t • v) i = t • veil o z v i := by
  rw [veil, map_smul, Pi.smul_apply, film_smul, veil]

lemma deriv_smul (v : X) : HasDerivAt (fun t : ℝ => t • v) v 0 := by
  simpa only [one_smul] using (hasDerivAt_id' (0 : ℝ)).smul_const v

lemma line_smul (v : Lilt θ) : B.Line (fun t => t • v) v :=
  ⟨fun t => deriv_smul (v.slots t), fun j x => deriv_smul (v.pages j x),
    fun x => deriv_smul (v.ξ x), fun x => deriv_smul (v.ζ x),
    fun x => deriv_smul (v.under x), fun x _ => deriv_smul (v.g x),
    fun x _ => deriv_smul (v.cusp x)⟩

omit [NormedSpace ℝ P] in
lemma marked_pair (h : Ev (a ∈ Set.Ioo (0 : ℝ) 1)) (s : Hy (P → Slow θ)) (i : Bool) :
    Marked B a
      (fun t => (o.run (slack a s t)).dfilm
        (o.drun z (slack a s t) (strum σ a c r t) i))
      (fun p => veil o z ((a⁻¹ * σ) • c p) i)
      (fun p => (o.run (s p)).dfilm (o.drun z (s p) (r p) i) - σ • veil o z (c p) i) where
  small := h
  line := by
    refine .of_forall fun [_] p _ => ?_
    simp only [slack, strum, Prod.fst_zero, Prod.snd_zero,
      zero_smul, add_zero, map_zero, Pi.zero_apply, film_zero,
      map_smul, Pi.smul_apply, film_smul]
    rw [veil_smul]
    exact ⟨line_smul _, trivial⟩
  eq := by
    filter_upwards [h] with _ ha p
    rw [strum_mark ha.1.ne', slack_mark ha.1.ne', veil_smul]
    rw [smul_smul, mul_inv_cancel_left₀ ha.1.ne']
    simp only [strum, Prod.fst_zero, Prod.snd_zero, zero_smul, add_zero, map_zero,
      Pi.zero_apply, film_zero, sub_zero]

variable [Tracks] [Cusp.Engine] {p₀ : Page}

local notation "H" => (θ.prominence : ℝ)

lemma marked_run (ho : B.Tuned o p₀) (h : Pace σ ε a b)
    (hc : (B.slowPair false 1 (H + 4)).FamilyOk .base 1 ball c) (i : Bool) :
    Marked B a
      (fun t => (o.run (strum σ a c r t i)).film)
      (fun p => veil o 1 ((a⁻¹ * σ) • c p) i)
      (fun p => (o.run (r p i)).film - (o.run 0).film - σ • veil o 1 (c p) i) where
  small := h.small
  line := by
    refine ev_forall.mpr fun p => ev_imp.mpr fun hp => ?_
    have hG := B.slowPair_valid false 1 (H + 4)
    have hv := hG.smul (hG.slice hc hp) h.first
    simp only [mul_one] at hv
    filter_upwards [ho.line h.pos h.tiny hv] with _ k
    simp only [strum, Prod.fst_zero, Prod.snd_zero, zero_smul, add_zero,
      Pi.smul_apply, and_true]
    exact k i
  eq := by
    filter_upwards [h.small] with _ ha p
    rw [strum_mark ha.1.ne', veil_smul, smul_smul, mul_inv_cancel_left₀ ha.1.ne']
    simp only [strum, Prod.fst_zero, Prod.snd_zero, zero_smul, add_zero, Pi.zero_apply]

variable [FiniteDimensional ℝ P]

omit [Tracks] [Cusp.Engine] in
lemma six_pos : (0 : ℝ) < 6 := by norm_num

theorem ahead_run (ho : B.Tuned o p₀) (hclear : B.Axle)
    (ps : Ev (0 < B.ω.σ)) (hs : B.ω.σ ≺ 1) (he : ε ≺ B.ω.σ)
    (hz : B.Allowed false 1)
    (hc : (B.slowPair false 1 (H + 4)).FamilyOk .base 1 ball c) (hc0 : Ev (c 0 = 0))
    (hr : (B.slowPair false 1 (H + 4)).FamilyOk .base ε ball (fun p => r p - B.ω.σ • c p)) (i : Bool) :
    B.Ahead ball (o.run 0) (fun p => o.run (r p i))
      (fun p => o.drun 1 0 (c p) i) := by
  obtain ⟨a, b, pace⟩ := Pace.exists_pair ps hs he
  have hG := B.slowPair_valid false 1 (H + 4)
  have col := ((ho.play (X := P) (s := fun _ => 0) six_pos ps hs
    hG.fzero).2 hz (.inr rfl) hc).medium
  refine ⟨?_, ?_, col.lilt i, a ^ 2, pace.small.mono (fun h => pow_pos h.1 _),
    pace.little, ?_⟩
  · exact col.proper.mono fun h p hp => lilt_dup (h p hp) i
  · filter_upwards [hc0] with _ h
    rw [h, map_zero]; rfl
  have run := (ho.play (s := fun t => strum B.ω.σ a c r t i)
    six_pos pace.pos pace.tiny (slow_dup (pace.strum hG hc hr) i)).1
  have k := (marked_run (r := r) ho pace hc i).grade hclear run.medium.lilt
  exact decrease hclear (le_add_of_nonneg_right (by norm_num)) k

theorem ahead_pair {pin : Bool} {s : Hy (P → Slow θ)} (ho : B.Tuned o p₀)
    (hclear : B.Axle) (ps : Ev (0 < B.ω.σ)) (hs : B.ω.σ ≺ 1) (he : ε ≺ B.ω.σ)
    (hz : B.Allowed pin z)
    (hbg : (B.slowPair false 1 (H + 4)).FamilyOk .base B.ω.σ ball (fun p _ => s p))
    (hc : (B.slowPair pin z H).FamilyOk .base 1 ball c)
    (hr : (B.slowPair pin z H).FamilyOk .base ε ball (fun p => r p - B.ω.σ • c p)) :
    B.AheadPair z ball (o.run 0) (fun p => o.run (s p))
      (fun p => o.drun z (s p) (r p)) (fun p => o.drun z 0 (c p)) := by
  obtain ⟨a, b, pace⟩ := Pace.exists_pair ps hs he
  have hG := B.slowPair_valid false 1 (H + 4)
  have hv := B.slowPair_valid pin z H
  have col := ((ho.play (X := P) (s := fun _ => 0) six_pos ps hs
    hG.fzero).2 hz (.inl rfl) hc).medium
  refine ⟨col.proper, col.lilt, fun i => ⟨a ^ 2,
    pace.small.mono (fun h => pow_pos h.1 _), pace.little, ?_⟩⟩
  have fast := hv.fmono (pace.strum hv hc hr) le_rfl
    (Budget.bound_base.mpr pace.tiny.bound)
  have pair := (ho.play (s := slack a s) six_pos pace.pos pace.tiny
    (pace.slack hG hbg)).2 hz (.inl rfl) fast
  exact (marked_pair (c := c) (r := r) pace.small s i).grade hclear (pair.medium.lilt i)

end Accent

/-! ## Rate editing: scaling a profile or combining two grades -/

open Branching.Stab.Laser.Next SmoothBranching.Stab.Laser.Next

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {θ : Turf} {B : Board θ}
variable {β : Budget} {a b c d t : Hy ℝ}
variable {U : Set X} {z : Hy ℂ} {n : ℝ}

namespace Splice

/-- The amplitudes and multipliers to be used in a splice. -/
structure Price (β : Budget) (a b c d t : Hy ℝ) : Prop where
  first : c * a ≲[β] t
  second : d * b ≲[β] t

variable (h : Price β a b c d t)
include h

lemma jet {R : Type} [NormedAddCommGroup R] [NormedSpace ℝ R]
    {f g k : Hy (X → R)} {w : Hy ℝ} {x : Hy X}
    (hf : AllJetAt .base (a*w) f x) (hg : AllJetAt .base (b*w) g x)
    (e : Ev (∀ y, k y = c • f y + d • g y)) :
    AllJetAt β (t*w) k x := by
  have l := (hf.mono_budget β.base_le).const_smul (.refl c)
  have r := (hg.mono_budget β.base_le).const_smul (.refl d)
  simp only [← mul_assoc] at l r
  exact ((l.mono (h.first.mul .rfl)).add (r.mono (h.second.mul .rfl))).congr
    (e.mono fun E => Eventually.of_forall E)

lemma soft {R : Type} [NormedAddCommGroup R] [NormedSpace ℝ R]
    {f₁ f₂ g₁ g₂ k₁ k₂ : Hy (X → Sp → R)}
    (hf : B.SoftOn .base a z U n f₁ f₂)
    (hg : B.SoftOn .base b z U n g₁ g₂)
    (e₁ : Ev (∀ p, k₁ p = c • f₁ p + d • g₁ p))
    (e₂ : Ev (∀ p, k₂ p = c • f₂ p + d • g₂ p)) :
    B.SoftOn β t z U n k₁ k₂ where
  flat p hp y hy := jet h (hf.flat p hp y hy) (hg.flat p hp y hy)
    (e₁.mono fun e u => congrFun (e u.1) u.2)
  band p hp y hy := jet h (hf.band p hp y hy) (hg.band p hp y hy) (by
    filter_upwards [e₁,e₂] with _ e q u
    simp only [Pi.sub_apply, e u.1, q u.1, Pi.add_apply, Pi.smul_apply, smul_sub]
    exact add_sub_add_comm ..)
  lower := by
    filter_upwards [e₁,e₂,hf.lower,hg.lower] with _ e q l r p hp y hy
    have l := l p hp hy
    have r := r p hp hy
    simp only [Function.comp_apply] at l r
    simp only [Function.comp_apply, e p, q p, Pi.add_apply, Pi.smul_apply, l, r]

omit h in
lemma rem (l k : Lilt θ) (r s : ℝ) :
    (r • l + s • k).rem = r • l.rem + s • k.rem := by
  unfold Lilt.rem
  rw [smul_sub, smul_sub]
  exact add_sub_add_comm ..

end Splice

namespace Board.LiltGrade

open Splice

variable {f g k : Hy (X → Lilt θ)}

lemma combine (hf : B.LiltGrade .base a z U n f) (hg : B.LiltGrade .base b z U n g)
    (h : Price β a b c d t)
    (e : Ev (∀ p, k p = c • f p + d • g p)) :
    B.LiltGrade β t z U n k where
  slots p hp y := jet h (hf.slots p hp y) (hg.slots p hp y)
    (e.mono fun e u => congrArg (fun l => l.slots u.2) (e u.1))
  ξ p hp y := jet h (hf.ξ p hp y) (hg.ξ p hp y)
    (e.mono fun e u => congrArg (fun l => l.ξ u.2) (e u.1))
  ζ p hp y := jet h (hf.ζ p hp y) (hg.ζ p hp y)
    (e.mono fun e u => congrArg (fun l => l.ζ u.2) (e u.1))
  under p hp y := jet h (hf.under p hp y) (hg.under p hp y)
    (e.mono fun e u => congrArg (fun l => l.under u.2) (e u.1))
  pages p hp j y := jet h (hf.pages p hp j y) (hg.pages p hp j y)
    (e.mono fun e u => congrArg (fun l => l.pages j u.2) (e u.1))
  g := Splice.soft h hf.g hg.g (e.mono fun e p => congrArg Lilt.g (e p))
    (e.mono fun e p => congrArg Lilt.under (e p))
  rem := Splice.soft h hf.rem hg.rem (e.mono fun e p => by rw [e, Splice.rem])
    (e.mono fun e p => congrArg Lilt.under (e p))

lemma rescale (hf : B.LiltGrade .base a z U n f) (h : c * a ≲[β] t)
    (e : Ev (∀ p, k p = c • f p)) :
    B.LiltGrade β t z U n k :=
  hf.combine (d := 0) hf ⟨h, by ugrow []⟩
    (e.mono fun e p => by rw [e,zero_smul,add_zero])

end Board.LiltGrade

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior
