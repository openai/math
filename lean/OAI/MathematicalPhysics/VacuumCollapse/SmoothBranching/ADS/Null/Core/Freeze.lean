module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Core.Geometry
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsCapSysAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsCapSysTorus
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.APISlotsPlayer
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APISymbolPencil

/-!
# Freezing high-frequency single-scale operators

Core-scale comparison on a slice or in spacetime.

* `Link`: fields on the two spaces with comparison and support
  information (`Stereo`).
* Finite Fourier multipliers.
* `Freeze`: one such multiplier and the corresponding cylinder
  operator. This is in terms of the symbol at (or spatially under)
  the vertex. `Freeze.apply` transports `Link`s.
* `Splice`: such a comparison for continuous fields, the physical
  side given as mode data.
* `Candle`: model for an ordinary input. It gives a splice whenever
  the input is filtered in an annulus, including through the Hessian.
  Made using the `Forecast` (ordinary field represented in terms of
  a wave and an elliptic part), and a corresponding `Film` (two torus
  fields, before localization to the annulus). This is the
  interface with wave energy estimates later on.
* `ScreenLink`: comparison for an entire display (state, phase and
  scaled connection).
* Specializations to the multipliers we need for ordinary slots and
  for corrections; `Candle.screen`, `Splice.screen`, `Splice.through`
  etc.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Core

set_option autoImplicit false

@[expose] public section

noncomputable section
open scoped Extensions.Matrix Ultra.Grow

open Micro Ultra RM Action MeasureTheory
open scoped Real Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

/-! ## Links -/

/-- Conditions for matching and localization. -/
structure Zone (d : Page) where
  check : Prop
  left : Hy d.M → Prop
  right : Hy d.Vec → Prop

section
variable {d : Page} {Z Z' : Zone d}

def Zone.all : Zone d := ⟨True, fun _ => True, fun _ => True⟩

def Zone.meet (Z Z' : Zone d) : Zone d :=
  ⟨Z.check ∧ Z'.check, fun x => Z.left x ∧ Z'.left x, fun X => Z.right X ∧ Z'.right X⟩

/-- Radius on which we match physical model to torus. -/
abbrev sight : Page → WithTop ℝ
| .space => ⊤
| .cyl => view

section

variable [Request] [Design] [Scene]

def Zone.area (C : Hy Cell) (r : WithTop ℝ) : Zone d :=
  ⟨True, Here d C r, There d C r⟩

abbrev Zone.patch (C : Hy Cell) : Zone .cyl := area C booth

def Zone.pin (C : Hy Cell) (a : Hy Tag) : Zone .cyl :=
  ⟨False, fun _ => True, fun X => Follows a (C.offset X)⟩

structure Stable (C : Hy Cell) (Z : Zone d) : Prop where
  shift {x y : Hy d.M} : Z.left x → d.cdist y x ≺ C.R → Z.left y
  touch {X Y : Hy d.Vec} : Z.right X → Touch C X Y → Z.right Y

variable {C : Hy Cell}

theorem Stable.all : Stable C (.all (d := d)) :=
  ⟨fun _ _ => trivial, fun _ _ => trivial⟩

theorem Stable.meet (h : Stable C Z) (h' : Stable C Z') : Stable C (Z.meet Z') where
  shift hx hs := ⟨h.shift hx.1 hs, h'.shift hx.2 hs⟩
  touch hx hs := ⟨h.touch hx.1 hs, h'.touch hx.2 hs⟩

theorem Stable.area [LocalGeoAPI] (hc : Arena C) (r) : Stable C (.area (d := d) C r) :=
  ⟨fun hx => Here.shift hx hc, fun hx => There.touch hx hc⟩

theorem Stable.pin [LocalGeoAPI] (hc : Arena C) {a : Hy Tag} (ha : Ev a.sound) :
    Stable C (.pin C a) :=
  ⟨fun _ _ => trivial, fun hx => Follows.touch hx ha hc⟩

variable {E : Type} [NormedAddCommGroup E]

/-- Linked fields. If asked to compare (`Z.check`), values agree
to relative accuracy `dust` (times absolute cost A).
In any case we have polynomial bounds everywhere and negligibility
outside the indicated zones. -/
structure Link (C : Hy Cell) (Z : Zone d) (A : Hy ℝ)
    (f : Hy (d.M → E)) (g : Hy (d.Vec → E)) : Prop where
  stable : Stable C Z
  stereo (x : Hy d.M) (X : Hy d.Vec) :
    Stereo A (Z.check ∧ Match d C (sight d) x X) (Z.left x) (Z.right X) (f x) (g X)

namespace Link

variable {A B : Hy ℝ} {f f' : Hy (d.M → E)} {g g' : Hy (d.Vec → E)}

theorem left (h : Link C Z A f g) (x : Hy d.M) : Audible (Z.left x) (f x) :=
  (h.stereo x 0).left

theorem right (h : Link C Z A f g) (X : Hy d.Vec) : Audible (Z.right X) (g X) :=
  (h.stereo (C.center d) X).right

theorem echo (h : Link C Z A f g) (hc : Z.check) {x : Hy d.M} {X : Hy d.Vec}
    (hm : Match d C (sight d) x X) : Echo A (f x) (g X) :=
  (h.stereo x X).echo ⟨hc, hm⟩

theorem mk' (hz : Stable C Z)
    (hl : ∀ x : Hy d.M, Audible (Z.left x) (f x))
    (hr : ∀ X : Hy d.Vec, Audible (Z.right X) (g X))
    (he : Z.check → ∀ {x : Hy d.M} {X : Hy d.Vec}, Match d C (sight d) x X → Echo A (f x) (g X)) :
    Link C Z A f g :=
  ⟨hz, fun x X => ⟨hl x, hr X, fun h => he h.1 h.2⟩⟩

theorem all
    (hl : ∀ x : Hy d.M, ‖f x‖ ≲[coarse] 1)
    (hr : ∀ X : Hy d.Vec, ‖g X‖ ≲[coarse] 1)
    (he : ∀ {x : Hy d.M} {X : Hy d.Vec}, Match d C (sight d) x X → Echo A (f x) (g X)) :
    Link C .all A f g :=
  mk' .all (fun x => .full (hl x)) (fun X => .full (hr X)) (fun _ => he)

theorem relabel (h : Link C Z A f g) (hz : Stable C Z') (hc : Z'.check → Z.check)
    (hl : ∀ x : Hy d.M, Z.left x → Z'.left x)
    (hr : ∀ X : Hy d.Vec, Z.right X → Z'.right X) :
    Link C Z' A f g :=
  ⟨hz, fun x X => (h.stereo x X).relabel (fun p => ⟨hc p.1, p.2⟩) (hl x) (hr X)⟩

theorem mono (h : Link C Z A f g) (ha : A ≲[faint] B) : Link C Z B f g :=
  ⟨h.stable, fun x X => (h.stereo x X).mono ha⟩

theorem congr (h : Link C Z A f g) (hl : Ev (f' = f)) (hr : Ev (g' = g)) :
    Link C Z A f' g' :=
  ⟨h.stable, fun x X => (h.stereo x X).congr (hl.mono (congrFun · x)) (hr.mono (congrFun · X))⟩

theorem zero (hz : Stable C Z) : Link (E := E) C Z A 0 0 :=
  ⟨hz, fun _ _ => .zero⟩

theorem add (h : Link C Z A f g) (h' : Link C Z A f' g') : Link C Z A (f + f') (g + g') :=
  ⟨h.stable, fun x X => (h.stereo x X).add (h'.stereo x X)⟩

section
variable {K : Type} [NormedField K] [NormedSpace K E]
  {a : Hy (d.M → K)} {b : Hy (d.Vec → K)}

theorem smul (h : Link C Z A a b) (h' : Link C Z' B f g) :
    Link C (Z.meet Z') (A * B) (fun x => a x • f x) (fun X => b X • g X) :=
  ⟨h.stable.meet h'.stable, fun x X =>
    ((h.stereo x X).smul (h'.stereo x X)).relabel
      (fun p => ⟨⟨p.1.1, p.2⟩, ⟨p.1.2, p.2⟩⟩) id id⟩

theorem mul {a' : Hy (d.M → K)} {b' : Hy (d.Vec → K)}
    (h : Link C Z A a b) (h' : Link C Z' B a' b') :
    Link C (Z.meet Z') (A * B) (a * a') (b * b') :=
  h.smul h'

theorem const_smul (h : Link C Z A f g) (k : Hy K) {B : Hy ℝ}
    (hk : ‖k‖ ≲[faint] B) (hb : B ≲[coarse] 1) :
    Link C Z (B * A) (k • f) (k • g) := by
  have hl : Link (d := d) C .all B (fun _ => k) (fun _ => k) :=
    ⟨.all, fun _ _ => .full (.refl hk) hb⟩
  exact (hl.smul h).relabel h.stable (fun p => ⟨trivial, p⟩) (fun _ m => m.2) (fun _ m => m.2)

theorem scale (h : Link C Z A f g) {k : Hy K} (hk : ‖k‖ ≲[faint] 1) :
    Link C Z A (k • f) (k • g) :=
  (h.const_smul k hk .rfl).mono (by ugrow [])
end

section
variable {I : Type} [Fintype I]
  {u : Hy (d.M → I → E)} {v : Hy (d.Vec → I → E)}

theorem eval (h : Link C Z A u v) (i : Hy I) :
    Link C Z A (fun x => u x i) (fun X => v X i) :=
  ⟨h.stable, fun x X => (h.stereo x X).eval i⟩

theorem pi (hz : Stable C Z) (h : ∀ i : I, Link C Z A (fun x => u x i) (fun X => v X i)) :
    Link C Z A u v :=
  ⟨hz, fun x X => .pi fun i => (h i).stereo x X⟩

variable {a a' : Hy (d.M → I → ℂ)} {b b' : Hy (d.Vec → I → ℂ)}

theorem dot (h : Link C Z A a b) (h' : Link C Z' B a' b') :
    Link C (Z.meet Z') (A * B) (fun x => a x ⬝ᵥ a' x) (fun X => b X ⬝ᵥ b' X) :=
  ⟨h.stable.meet h'.stable, fun x X =>
    ((h.stereo x X).dot (h'.stereo x X)).relabel
      (fun p => ⟨⟨p.1.1, p.2⟩, ⟨p.1.2, p.2⟩⟩) id id⟩
end

variable [LocalGeoAPI] [BaseAPI]

theorem integral [NormedSpace ℝ E] (h : Link C Z A f g) (hc : Arena C)
    (hl : ∀ x : Hy d.M, Z.left x → Here d C (sight d) x)
    (hr : ∀ X : Hy d.Vec, Z.right X → There d C (sight d) X)
    (ha : 1 ≲[coarse] A)
    (hf : Ev (AEStronglyMeasurable f d.waves.μ))
    (hg : Ev (AEStronglyMeasurable g tvol)) :
    Stereo (C.R ^ d.dim * A) Z.check True (∃ X : Hy d.Vec, Z.right X)
      (∫ x, f x ∂d.waves.μ) (C.jac d • ∫ X, g X ∂tvol) :=
  (hc.pocket d (sight d)).integral ha hf hg fun x X =>
    (h.stereo x X).relabel id
      (fun hx => ⟨trivial, fun _ => hl x hx⟩)
      (fun hX => ⟨⟨X, hX⟩, fun _ => hr X hX⟩)

end Link

theorem WindowModel.link [LocalGeoAPI] [Mosaic] [Years.Span]
    {e : Hy Event} {w : Hy Shade} (h : WindowModel C e w) (hc : Arena C) :
    Link C (.patch C) 1 (fun x => Complex.ofReal (e.tile.weight x)) w :=
  ⟨.area hc _, fun x X => (h.stereo x X).relabel And.right id id⟩

end

/-! ## Finite multipliers -/

variable {I J : Type}

structure Dial (n : ℕ) (I J : Type) where
  set : Finset (Λ n)
  value : Λ n → Matrix J I ℂ

section
variable {n : ℕ}

/-- Coordinate-wise Fourier coefficient. -/
def listenCf (f : V n → I → ℂ) (k : Λ n) : I → ℂ :=
  fun i => analyze (fun X => f X i) k

def series {E : Type} [AddCommMonoid E] [Module ℂ E]
    (s : Finset (Λ n)) (a : Λ n → E) (X : V n) : E :=
  ∑ k ∈ s, osc k X • a k

theorem listenCf_series (s : Finset (Λ n)) (a : Λ n → I → ℂ) (k : Λ n) :
    listenCf (series s a) k = if k ∈ s then a k else 0 := by
  ext i
  simp only [listenCf, series, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    analyze_series]
  split <;> rfl

theorem listenCf_integral [Fintype I] {f : V n → I → ℂ} (hf : Integrable f tvol) (k : Λ n) :
    listenCf f k = ∫ X, osc (-k) X • f X ∂tvol := by
  have hi := hf.smul_of_top_right (memLp_tvol (continuous_osc (-k)) _)
  funext i
  refine (analyze_eq (hf.eval i) _).trans ?_
  exact (eval_integral hi.eval i).symm

namespace Dial

variable (M : Dial n I J)

/-- All frequencies outside the designated set have zero coefficient. -/
def Finite : Prop := ∀ k ∉ M.set, M.value k = 0

def pulse : V n → Matrix J I ℂ := series M.set M.value

theorem pulse_sum (hm : M.Finite) (X) : M.pulse X = ∑' k, osc k X • M.value k :=
  (tsum_eq_sum (s := M.set) fun k hk => by rw [hm k hk, smul_zero]).symm

variable [Fintype I] {f : V n → I → ℂ}

def play (f : V n → I → ℂ) : V n → J → ℂ :=
  series M.set fun k => M.value k *ᵥ listenCf f k

theorem play_cf (hm : M.Finite) (k) :
    listenCf (M.play f) k = M.value k *ᵥ listenCf f k := by
  rw [play, listenCf_series]
  split
  · rfl
  · rw [hm _ (by assumption), Matrix.zero_mulVec]

variable [Fintype J]

theorem pulse_continuous : Continuous M.pulse := continuous_series ..

theorem pulse_per : TPer M.pulse := per_series _ _ _

theorem continuous (g) : Continuous (M.play g) := continuous_series ..

theorem per (g) : TPer (M.play g) := per_series _ _ _

theorem eval (hf : Integrable f tvol) (X) :
    M.play f X = ∫ Y, M.pulse (X - Y) *ᵥ f Y ∂tvol := by
  let L (k : Λ n) : (I → ℂ) →L[ℂ] (J → ℂ) :=
    osc k X • (M.value k).mulVecLin.toContinuousLinearMap
  have hi (k : Λ n) : Integrable (fun Y => osc (-k) Y • f Y) tvol :=
    hf.smul_of_top_right (memLp_tvol (continuous_osc _) _)
  have eq (Y) : M.pulse (X - Y) *ᵥ f Y =
      ∑ k ∈ M.set, L k (osc (-k) Y • f Y) := by
    simp only [pulse, series, Matrix.sum_mulVec, sub_eq_add_neg, osc_at_add, osc_at_neg,
      Matrix.smul_mulVec, mul_smul, ← Matrix.mulVec_smul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.mulVec_smul]
    rfl
  simp_rw [eq]
  rw [integral_finsetSum _ (fun k _ => (L k).integrable_comp (hi k))]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [(L k).integral_comp_comm (hi k), ← listenCf_integral hf]
  rfl

end Dial
end

/-! ## Model kernel decay -/

open Matrix in
theorem fleet_freq [LocalGeoAPI]
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {b : Budget} {A : Hy ℝ} {n : ℕ} {a : Hy (d.Vec → E)}
    (h : Fleet b A n a) (s : Hy d.Chart) {x : Hy d.Vec} (hx : Ev (‖x‖ ≤ 25/64)) :
    Fleet b A n (fun ξ => a (d.freq s x *ᵥ ξ)) := by
  let T : Mat d.dim d.dim →L[ℝ] (d.Vec →L[ℝ] d.Vec) :=
    (LinearMap.toContinuousLinearMap.toLinearMap.comp
      Matrix.toLin'.toLinearMap).toContinuousLinearMap
  apply h.comp_clm (L := T (d.freq s x))
  · vgrow [(d.jet_freq s b hx 0).val]
  · intro ξ
    have he : Ev (T (d.cot s x) (T (d.freq s x) ξ) = ξ) := by
      apply Ev.of_forall
      intro
      change d.cot s x *ᵥ d.freq s x *ᵥ ξ = ξ
      rw [mulVec_mulVec, d.cot_freq, one_mulVec]
    vgrow [(d.jet_cot s b hx 0).val, he]

variable [Fintype I] [Fintype J]

theorem Dial.decay [SnapFleetTorus] {n k : ℕ} {b : Budget} {A p : Hy ℝ}
    {a : Hy (V n → Matrix J I ℂ)} {M : Hy (Dial n I J)}
    (hm : Ev M.Finite) (he : Ev (∀ j, M.value j = a (p⁻¹ • freq j)))
    (ha : Fleet b A (k+16) a) (hn : n ≤ 4) (hp : Ev (1 ≤ p)) (X : Hy (V n)) :
    ‖M.pulse X‖ ≲[b] A * p ^ n / (1 + p * ‖intoCube X‖) ^ k := by
  have eq : Ev (M.pulse X = ∑' j, osc j X • a (p⁻¹ • freq j)) := by
    filter_upwards [hm, he] with _ h eq
    simp_rw [M.pulse_sum h, eq]
  vgrow [eq, ha.osc_decay hn hp X]

omit [Fintype J] in
private theorem measurable_mulVec {X : Type} [MeasurableSpace X] {μ : Measure X}
    {f : X → Matrix J I ℂ} {g : X → I → ℂ}
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ) :
    AEStronglyMeasurable (fun x => f x *ᵥ g x) μ :=
  have c : Continuous (fun u : Matrix J I ℂ × (I → ℂ) => u.1 *ᵥ u.2) :=
    continuous_fst.matrix_mulVec continuous_snd
  c.comp_aestronglyMeasurable (hf.prodMk hg)

private theorem fn_mem [Period] [BaseAPI] {u : d.Field I} (hu : Fits 1 u) :
    MemLp (d.waves.fn u) 2 d.waves.μ := by
  cases d
  · exact (SRep.to_fn hu).memLp
  · exact (CRep.to_fn hu).memLp

/-! ## Frozen single-scale operators -/

namespace Cell

/-- Freezing point. -/
def peg (C : Cell) : (d : Page) → d.M
| .space => 1
| .cyl => C.vertex

variable [Period]

def pegX (C : Cell) (d : Page) := C.focus d (C.peg d)

/-- Chart mode to frame covector (at the freezing point). -/
def pegFreq (C : Cell) (d : Page) (k : Λ d.dim) : d.Vec :=
  d.freq (C.board d) (C.pegX d) *ᵥ freq k

theorem pegFreq_eq [StagePt] (C : Cell) : C.pegFreq .cyl = C.head.zeta := by
  funext k
  rw [Head.zeta, C.head_matrix]; rfl

end Cell

section

variable [Request] [Design] [Scene]

/-- Certificate of freezing by finite multiplier `M`. -/
structure Freeze (d : Page) (C : Hy Cell) (p A : Hy ℝ) (k : ℕ)
    (T : Hy (d.Op I J)) (a : Hy (d.Sym I J)) (M : Hy (Dial d.dim I J)) : Prop where
  studio : Studio C
  high : High C p
  cost : A ≐[coarse] 1
  snap (n : ℕ) : Snap d .base A p 1 n k T a
  finite : Ev M.Finite
  mode : Ev (∀ j, M.value j = a (C.peg d) (p⁻¹ • C.pegFreq d j))

variable {C : Hy Cell}

theorem Studio.peg [LocalGeoAPI] (hc : Studio C) (d) : Here d C ⊤ (C.peg d) := by
  apply hc.toArena.here_top
  suffices d.cdist (C.peg d) (C.center d) ≲ dist C.c C.vertex from this.trans hc.near
  suffices Ev (0 ≤ d.cdist (C.peg d) (C.center d) ∧
    d.cdist (C.peg d) (C.center d) ≤ dist C.c C.vertex) by ugrow [this]
  apply Ev.of_forall
  intro
  refine ⟨d.cdist_nonneg _ _, (d.cdist_le_dist _ _).trans ?_⟩
  rw [dist_comm]
  cases d
  · exact le_max_right ..
  · exact le_rfl

namespace Freeze

variable {p A : Hy ℝ} {k : ℕ} {T : Hy (d.Op I J)} {a : Hy (d.Sym I J)}
  {M : Hy (Dial d.dim I J)} (h : Freeze d C p A k T a M)

include h

theorem regular : Ev (RegularKernel d T) := (h.snap 0).swift.reg

theorem cost' : A * p ^ d.dim ≐[coarse] 1 := by
  have sc := h.studio.scale.fast
  have hp := h.high.fast
  have e : p ≐[coarse] 1 := by ugrow [sc, hp, faint_coarse]
  have f : p ^ d.dim ≐[coarse] 1 := by
    cases d
    · change p ^ 3 ≐[coarse] 1; ugrow [e]
    · change p ^ 4 ≐[coarse] 1; ugrow [e]
  ugrow [h.cost, f]

theorem bound (x y : Hy d.M) :
    ‖kernel d T x y‖ ≲[faint] A * p ^ d.dim := by
  have e := (h.snap 0).swift.bound x y
  ugrow [e]

variable [LocalGeoAPI]

theorem left (x y : Hy d.M) :
    Audible (d.cdist x y ≺ C.R) (kernel d T x y) := by
  have he := h.high.audible (.of_forall (d.cdist_nonneg x y)) h.cost'.1
    (x := kernel d T x y) (fun n => by ugrow [(h.snap n).swift.bound x y])
  exact he.mono fun hs => by ugrow [hs, pitch_scale]

theorem peg_norm : Ev (‖C.pegX d‖ ≤ 1/4) :=
  ((h.studio.peg d).chart h.studio.toArena).mono fun hm => hm.2.trans (by norm_num)

theorem pulse_decay [SnapFleetTorus] (n : ℕ) (X : Hy d.Vec) :
    ‖M.pulse X‖ ≲[faint] A * p ^ d.dim / (1 + p * ‖intoCube X‖) ^ n := by
  have hf := fleet_freq ((h.snap (n+16)).profile.fleet (C.peg d)) (C.board d)
    (h.peg_norm.mono fun h₁ => h₁.trans (by norm_num))
  have eq : Ev (∀ j, M.value j = a (C.peg d)
      (d.freq (C.board d) (C.pegX d) *ᵥ (p⁻¹ • freq j))) := by
    apply h.mode.mono
    intro i hi j
    rw [Matrix.mulVec_smul]
    exact hi j
  have hn : d.dim ≤ 4 := by cases d <;> decide
  ugrow [Dial.decay h.finite eq hf hn h.high.one_le X]

theorem right [SnapFleetTorus] (X Y : Hy d.Vec) :
    Audible (Touch C X Y) (M.pulse (X - Y)) :=
  h.high.audible (.of_forall (norm_nonneg _)) h.cost'.1 (fun n => h.pulse_decay n (X - Y))

variable [SnapAPI] [BaseAPI]

theorem chart_value : Ev (∀ j,
    d.chartSym (C.board d) a (C.pegX d) (p⁻¹ • freq j) = M.value j) := by
  filter_upwards [h.mode, (h.snap 0).profile.per,
    ((h.studio.peg d).paired h.studio.toArena).same] with _ hm hp he j
  rw [hm, Page.chartSym, Matrix.mulVec_smul]
  exact congrFun (hp.eq_of_cdist d he) _

variable [KernelAPI]
  {x y : Hy d.M} {X Y : Hy d.Vec}

theorem echo {r : WithTop ℝ} (hx : Match d C r x X) (hy : Match d C r y Y) :
    Echo (A * p ^ d.dim) (C.jac d • kernel d T x y) (M.pulse (X - Y)) := by
  have hc := h.studio.toArena
  have ex := hc.mem_halo (hx.near hc)
  have ey := hc.mem_halo (hy.near hc)
  have he := hc.half_pair ex ey
  have e₁ := (Echo.refl (h.bound x y)).scale he.symm
  apply e₁.replaceRight
  have hh := (h.snap _).torus (n := 0) (.one h.high.one_le) (C.board d)
    _ _ _ ((hx.cube hc).mono (by intro i hi; exact hi.trans (by norm_num)))
    h.peg_norm
    ((hy.cube hc).mono (by intro i hi; exact hi.trans (by norm_num)))
  have hs : ‖C.pegX d - C.base d‖ ≲ C.R := (h.studio.peg d).near hc
  have hs' : ‖intoCube X - C.pegX d‖ ≲ C.R := by
    have e : Ev (intoCube X - C.pegX d =
        (intoCube X - C.base d) - (C.pegX d - C.base d)) :=
      .of_forall (by intro; abel)
    vgrow [hs, hx.near hc, e]
  have hw : 1 / p + 1 * ‖intoCube X - C.pegX d‖ ≲[faint] dust := by
    ugrow [hs', hc.scale.fast, hc.scale.dust_scale, dust_scale, h.high.fast]
  refine Budget.Bound.trans ?_ (Budget.Bound.trans (hh.mono (Budget.base_le _))
    (by ugrow [hw]))
  apply Budget.Bound.of_ev_eq
  filter_upwards [h.chart_value, h.finite, (hx.paired hc).same, (hy.paired hc).same]
    with _ hv hf ex' ey'
  have per := kernel_per d T
  simp_rw [hv]
  rw [← M.pulse_sum hf, ← cube_per M.pulse_per (intoCube X - intoCube Y), cube_sub,
    cube_per M.pulse_per, ← (per.2 x).eq_of_cdist d ey', ← per.1.eq_of_cdist d ex']
  rfl

variable [SnapFleetTorus]

theorem stereo (x y : Hy d.M) (X Y : Hy d.Vec) :
    Stereo (A * p ^ d.dim)
      (Match d C (sight d) x X ∧ Match d C (sight d) y Y)
      (d.cdist x y ≺ C.R) (Touch C X Y)
      (C.jac d • kernel d T x y) (M.pulse (X - Y)) where
  left := (h.left x y).scale (by ugrow [h.studio.toArena.jac_rate d, faint_coarse])
  right := h.right X Y
  echo m := h.echo m.1 m.2

variable {B : Hy ℝ} {u : Hy (d.Field I)} {g : Hy (d.Vec → I → ℂ)}

/-- Compare the output fields. The volume gain combines with the kernel
scale, leaving only a power of the core's frequency-radius range. -/
theorem apply (hf : Link C Z B (d.waves.fn u) g) (hb : 1 ≲[coarse] B)
    (hu : Ev (Fits 1 u)) (hg : Ev (AEStronglyMeasurable g tvol)) :
    Link C Z (C.R ^ d.dim * (A * p ^ d.dim * B)) (d.waves.fn (T u)) (M.play g) := by
  refine ⟨hf.stable, fun x X => ?_⟩
  have hc := h.studio.toArena
  have hi := (room_tvol _).integrable hg (fun Y => (hf.right Y).poly)
  have ml : Ev (AEStronglyMeasurable (fun y => kernel d T x y *ᵥ d.waves.fn u y) d.waves.μ) := by
    filter_upwards [hu, h.regular] with _ fu fr
    have c : Continuous (kernel d T x) :=
      fr.cont.comp (continuous_const.prodMk continuous_id)
    exact measurable_mulVec c.aestronglyMeasurable (fn_mem fu).aestronglyMeasurable
  have mr : Ev (AEStronglyMeasurable (fun Y => M.pulse (X - Y) *ᵥ g Y) tvol) := by
    filter_upwards [hg] with _ hm
    have c : Continuous (fun Y => M.pulse (X - Y)) :=
      M.pulse_continuous.comp (continuous_const.sub continuous_id)
    exact measurable_mulVec c.aestronglyMeasurable hm
  refine ((hc.pocket d (sight d)).integral_absorb (by ugrow [hb, h.cost']) ml mr ?_).congr
    ((h.regular.and hu).mono (fun v => v.1.eval v.2 _)) (hi.mono (fun v => Dial.eval _ v _))
  intro y Y
  have hs := (h.stereo x y X Y).mulVec (hf.stereo y Y)
  refine (hs.relabel ?_ ?_ ?_).congr (.of_forall ((Matrix.smul_mulVec ..).symm))
    (.of_forall rfl)
  · exact fun e => ⟨⟨e.1.2, e.2⟩, e.1.1, e.2⟩
  · rintro ⟨hd, zl⟩
    have hd' : d.cdist y x ≺ C.R := by
      have e : Ev (d.cdist y x = d.cdist x y) := .of_forall (d.cdist_comm y x)
      ugrow [hd, e]
    exact ⟨hf.stable.shift zl hd, fun e => e.2.here.shift hc hd'⟩
  · rintro ⟨hd, zr⟩
    exact ⟨hf.stable.touch zr hd.symm, fun e => e.2.there.touch hc hd⟩

end Freeze
end
end

/-!
## Annular models

A film fills the input side before filtering. For frozen multipliers
the filtered output can be read as `sound`: one multiplier plays
the elliptic part directly, another preprocesses the wave by the
injection symbol. We only need the coefficients on `notes`, due
to the cone support of the injection.
-/

variable {I J : Type}

abbrev CylZone := Zone .cyl

def dial (H : Head) (p : ℝ) (m : V 4 → Matrix J I ℂ) : Dial 4 I J :=
  ⟨modes p, fun j => m (H.zeta j)⟩

def Ringed (p : ℝ) (m : V 4 → Matrix J I ℂ) : Prop :=
  ∀ ζ, m ζ ≠ 0 → rad ζ ∈ Set.Icc (p / 2) (2 * p)

theorem Ringed.right [Fintype I] {p : ℝ} {m : V 4 → Matrix J I ℂ} (hm : Ringed p m)
    {K : Type} (b : V 4 → Matrix I K ℂ) :
    Ringed p (fun ζ => m ζ * b ζ) :=
  fun ζ h => hm ζ fun e => h (by simp [e])

theorem dial_finite {p : ℝ} {m : V 4 → Matrix J I ℂ} {H : Head}
    (hh : H.Spherical) (hp : 0 < p) (hm : Ringed p m) :
    (dial H p m).Finite := by
  intro j hj
  by_contra e
  have hy := (hm (H.zeta j) e).2
  exact hj (hh.to_modes (by linarith))

def highDial [KitSym] (H : Head) (p : ℝ) (m : TorSel J) : Dial 4 WaveIx J :=
  dial H p fun ζ => m ζ * symU H.q H.e ζ

def waveFilm (f : Film) (X : V 4) (i : WaveIx) := f X (.inl i)
def ellFilm (f : Film) (X : V 4) (i : Ix.State) := f X (.inr i)

section
open Matrix

variable [KitSym] {p : ℝ} {m : TorSel J} {H : Head}

theorem seed_sum (H : Head) (ζ) (x : LeafIx → ℂ) :
    (∑ i, x i • seed H ζ i) =
      symU H.q H.e ζ *ᵥ (fun k => x (.inl k)) + fun k => x (.inr k) := by
  funext j
  simp [seed, unit_apply, mulVec, dotProduct, mul_comm]

theorem play_tape (hh : H.Symbolic) (hp : 0 < p) (hm : Ringed p m) (f : Film) :
    (highDial H p m).play (waveFilm f) + (dial H p m).play (ellFilm f) =
      sound H p m (tape p f) := by
  classical
  funext X
  let term (n : Note) :=
    osc n.1 X • listenCf f n.1 n.2 • (m (H.zeta n.1) *ᵥ seed H (H.zeta n.1) n.2)
  symm
  rw [sound]
  calc
    _ = ∑ n ∈ notes p, term n := Finset.sum_congr rfl fun n hn => by
      simp only [tape, hn, ↓reduceIte, listenCf, term]
    _ = ∑ n ∈ modes p ×ˢ Finset.univ, term n := by
      apply Finset.sum_subset
      · exact Finset.filter_subset ..
      · rintro ⟨j, i⟩ _ hn
        by_cases hz : m (H.zeta j) = 0
        · simp [term, hz]
        · have he : seed H (H.zeta j) i = 0 :=
            by_contra fun hne => hn (hh.seed_note hp j (hm _ hz) hne)
          simp [term, he]
    _ = _ := by
      simp only [Pi.add_apply, Dial.play, series, highDial, dial, Finset.sum_product,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [term, ← Finset.smul_sum]
      simp only [← smul_add, ← mulVec_mulVec, ← mulVec_add]
      congr 1
      simp only [← mulVec_smul, ← mulVec_sum, seed_sum]
      rfl

end

variable [Request] [Design] [Scene] {C : Hy Cell} {Z : CylZone} {A B p : Hy ℝ}

/-! ## Linked fields with mode data -/

structure Splice [Fintype I] (C : Hy Cell) (Z : CylZone) (A : Hy ℝ)
    (x : Hy (CField I)) (g : Hy (V 4 → I → ℂ)) : Prop where
  lit : Ev (Lit x)
  cont : Ev (Continuous g)
  link : Link C Z A (toFn x) g

namespace Splice

variable [Fintype I] {x y : Hy (CField I)} {f g : Hy (V 4 → I → ℂ)}

theorem mono (h : Splice C Z A x f) (hA : A ≲[faint] B) : Splice C Z B x f :=
  ⟨h.lit, h.cont, h.link.mono hA⟩

theorem congr (h : Splice C Z A x f) (hl : Ev (y = x)) (hr : Ev (g = f)) :
    Splice C Z A y g where
  lit := by filter_upwards [h.lit, hl] with _ hx e; rw [e]; exact hx
  cont := by filter_upwards [h.cont, hr] with _ hx e; rw [e]; exact hx
  link := h.link.congr (hl.mono (congrArg toFn)) hr

theorem smul (h : Splice C Z A x f) (k : Hy ℂ) (hk : ‖k‖ ≲[faint] B)
    (hb : B ≲[coarse] 1) : Splice C Z (B * A) (k • x) (k • f) where
  lit := h.lit.mono fun hx => hx.smul _
  cont := h.cont.mono fun hf => continuous_const.smul hf
  link := (h.link.const_smul k hk hb).congr (.of_forall (map_smul ..)) (.of_forall rfl)

theorem real_smul (h : Splice C Z A x f) (k : Hy ℝ) (hk : k ≲[coarse] 1) :
    Splice C Z (k * A) (k • x) (k • f) := by
  have hi := h.smul (Complex.ofReal k) (by simp; ugrow []) hk
  exact hi.congr (.of_forall (Complex.coe_smul ..).symm) (.of_forall (Complex.coe_smul ..).symm)

end Splice

theorem High.pos (hp : High C p) : Ev (0 < p) :=
  hp.one_le.mono (lt_of_lt_of_le zero_lt_one)

theorem High.poly (hp : High C p) (hc : BasicScale C) : p ≐[coarse] 1 := by
  ugrow [hp.fast, hc.fast, faint_coarse]

open Years
section
variable [Stage] [KitSym]

structure InTune (C : Hy Cell) : Prop extends Studio C where
  round : Round C.head
  symbol : Ev C.head.Symbolic

theorem Studio.tune [StageDuo] [Leak.Rays.RayShape] [VertexAPI] [LocalGeoAPI]
    [KitSymOK] (hc : Studio C) : InTune C :=
  ⟨hc, hc.round, hc.round.symbolic⟩

/-- Snap certificate for a symbol given in full frequencies. -/
theorem InTune.freeze [Fintype I] [Fintype J] (hc : InTune C) (hp : High C p)
    {T : Hy (COp I J)} {a : Hy (FSym I J)}
    (hs : ∀ n, Snap .cyl .base A p 1 n 1 T (expand p a)) (hA : A ≐[coarse] 1)
    {m : Hy (V 4 → Matrix J I ℂ)} (hm : Ev (Ringed p m)) (eq : Ev (m = a C.vertex)) :
    Freeze .cyl C p A 1 T (expand p a) (dial C.head p m) where
  studio := hc.toStudio
  high := hp
  cost := hA
  snap := hs
  finite := by
    filter_upwards [hc.round.spherical, hp.pos, hm] with _ hh h0 h
    exact dial_finite hh h0 h
  mode := by
    filter_upwards [eq, hp.pos] with _ he h0 j
    rw [he, C.pegFreq_eq, expand, smul_smul, mul_inv_cancel₀ h0.ne', one_smul]
    rfl

section
variable [LocalGeoAPI] [SnapAPI] [SnapFleetTorus] [BaseAPI] [KernelAPI] [Fintype J]
variable {O : Hy (COp Ix.State J)} {a : Hy (FSym Ix.State J)} {x : Hy Years.RawField}
  {f : Hy Signal} {m : Hy (TorSel J)}

theorem Splice.listens (h : Splice C Z B x f) (hc : InTune C) (hp : High C p)
    (hb : 1 ≲[coarse] B)
    (hs : ∀ n, Snap .cyl .base 1 p 1 n 1 O (expand p a))
    (hm : Ev (Ringed p m)) (eq : Ev (m = a C.vertex)) :
    Splice C Z ((C.R * C.P) ^ 4 * B) (O x) (listen C.head p m f) := by
  have hh := hc.freeze hp hs (by ugrow []) hm eq
  have hx := h.lit.mono fun hf => hf.fits
  refine ⟨?_, .of_forall (continuous_listen ..), ?_⟩
  · filter_upwards [hh.regular, hx] with _ hreg hu
    obtain ⟨_, bd⟩ := hreg.exists_mbd
    exact ⟨(bd.ap hu.choose_spec).fits, hreg.toFn_continuous hu⟩
  · have hl := hh.apply h.link hb hx (h.cont.mono fun hf => hf.aestronglyMeasurable)
    unfold Core.listen
    refine hl.mono ?_
    change C.R ^ 4 * (1 * p ^ 4 * B) ≲[faint] _
    ugrow [hp.high]

theorem Splice.select (h : Splice C Z B x f) (hc : InTune C) (hp : High C p)
    (hb : 1 ≲[coarse] B) (sel : Selector p O a) (eq : Ev (m = a C.vertex)) :
    Splice C Z ((C.R * C.P) ^ 4 * B) (O x) (listen C.head p m f) := by
  refine h.listens hc hp hb (fun n => sel.snap n _) ?_ eq
  filter_upwards [eq, sel.support] with _ e he
  rw [e]
  exact he _

end

/-! ## Ordinary inputs -/

variable [Kit]

/-- A slot and torus model: freezing works for any annular selector,
plain or after acting by the Hessian. -/
structure Candle (C : Hy Cell) (p : Hy ℝ) (Z : CylZone) (x : Hy RunField) (l : Hy Clip) :
    Prop where
  high : High C p
  modest : Modest x
  select {J : Type} [Fintype J] {O : Hy (COp Ix.State J)} {a : Hy (FSym Ix.State J)}
      (sel : Selector p O a) (w : Turn) {m : Hy (TorSel J)}
      (eq : Ev (m = w.baseSym a C.vertex)) :
    Splice C Z (C.P ^ 2 * (C.R * C.P) ^ 4)
      (O (w.field x)) (sound C.head p m l)

namespace Candle

variable {x : Hy RunField} {l : Hy Clip}

variable [SlotAPI]

/-- Soft slot: the zero model suffices. -/
theorem soft (hc : BasicScale C) (hp : High C p) (hx : Modest x) {q : Hy ℝ}
    (lo : q ≲[faint] p ^ (0.5 : ℝ)) (hf : Confined lam q x) :
    Candle C p .all x 0 := by
  refine ⟨hp, hx, ?_⟩
  intro j _ O a sel w m _
  have sc := hc.fast
  have fq := hp.fast
  have hh := hx.price_soft sel (hp.poly hc).1 (by ugrow [sc, fq]) lo hf w
  refine ⟨hh.lit, .of_forall (continuous_sound ..), ?_⟩
  have hz (X : Hy (V 4)) : Ev (sound C.head p m 0 X = 0) :=
    .of_forall (by intro; simp [sound])
  apply Link.all
  · intro y; ugrow [sc, fq, hh.point y, faint_coarse]
  · intro X; vgrow [hz X]
  · intro y X _
    apply Echo.tiny
    · ugrow [sc, fq, hh.point y, hc.dust_scale, Core.dust_scale]
    · vgrow [hz X]

section
variable [LocalGeoAPI] [SnapAPI] [SnapFleetTorus] [BaseAPI] [KernelAPI]

variable {g : Hy RawField} {f : Hy Film}

/-- General form allowing e.g. the `pin` zone (a single model piece;
localization rather than comparison). -/
theorem of_film' (hc : InTune C) (hp : High C p) (hx : Modest x)
    (hg : Forecast p x g) (hf : Ev (Measurable f)) (eq : Ev (tape p f = l))
    {v : Hy (CField WaveIx)} {u : Hy RawField} (hv : Ev (Fits 1 v)) (hu : Ev (Fits 1 u))
    (wave : Link C Z (C.P ^ (1.5 : ℝ)) (toFn v) (waveFilm f))
    (ell : Link C Z (C.P ^ 2) (toFn u) (ellFilm f))
    (agree : Z.check → Ev (v = rakeSquare p (wavePart x) ∧ u = g))
    (all : ∀ y : Hy ESU, Z.left y) :
    Candle C p Z x l := by
  refine ⟨hp, hx, ?_⟩
  intro j _ O a sel w m em
  obtain ⟨D, E, h⟩ := hg.predict sel w
  have sc := hc.scale.fast
  have fq := hp.fast
  have pc := hp.poly hc.scale
  have hr : Ev (Ringed p m) := by
    filter_upwards [em, sel.support] with _ e he
    rw [e]
    have r : Ringed p (a C.vertex) := he _
    cases w
    · exact r
    · exact r.right _
  have el := hc.freeze hp h.ell (by ugrow []) hr em
  have wa : Freeze .cyl C p (p ^ (0.5 : ℝ)) 1 D
      (expand p (w.waveSym a)) (highDial C.head p m) := by
    unfold highDial
    refine hc.freeze hp h.wave (by ugrow [fq, pc]) (hr.mono fun h => h.right _) ?_
    filter_upwards [em] with _ e
    rw [e]; rfl
  have m1 : Ev (AEStronglyMeasurable (waveFilm f) tvol) :=
    hf.mono fun hm => (Measurable.of_eval fun i =>
      (measurable_pi_apply (.inl i)).comp hm).aestronglyMeasurable
  have m2 : Ev (AEStronglyMeasurable (ellFilm f) tvol) :=
    hf.mono fun hm => (Measurable.of_eval fun i =>
      (measurable_pi_apply (.inr i)).comp hm).aestronglyMeasurable
  have w1 := wa.apply wave (by ugrow [sc]) hv m1
  have w2 := el.apply ell (by ugrow [sc]) hu m2
  have link : Link C Z (C.P ^ 2 * (C.R * C.P) ^ 4)
      (toFn (D v + E u)) (sound C.head p m l) := by
    refine ((w1.mono ?_).add (w2.mono ?_)).congr (.of_forall (map_add ..)) ?_
    · simp only [Page.dim]; ugrow [sc, fq]
    · simp only [Page.dim]; ugrow [sc, fq]
    · filter_upwards [eq, hc.symbol, hp.pos, hr] with _ e hh h0 hrr
      rw [← e]; exact (play_tape hh h0 hrr _).symm
  have pr := hx.price sel pc.1 w
  refine ⟨pr.lit, .of_forall (continuous_sound ..),
    Link.mk' wave.stable ?_ link.right ?_⟩
  · intro y
    exact (Audible.full (by ugrow [pr.point y, pc, faint_coarse])).mono fun _ => all y
  · intro check y X hm
    apply (link.echo check hm).replaceLeft
    have he : Ev (‖toFn (D v + E u) y - toFn (O (w.field x)) y‖ =
        ‖toFn (O (w.field x) - (D (wavePart x) + E g)) y‖) := by
      filter_upwards [agree check, h.square] with _ e he
      rw [norm_sub_rev, e.1, e.2, he, map_sub, Pi.sub_apply]
    ugrow [he, h.error.point y, sc, fq, hc.scale.dust_scale, Core.dust_scale]

/-- Build a model for comparison from a film (input fields before
applying the selector models). -/
theorem of_film (hc : InTune C) (hp : High C p) (hx : Modest x)
    (hg : Forecast p x g) (hf : Ev (Measurable f))
    (wave : Link (d := .cyl) C .all (C.P ^ (1.5 : ℝ))
      (toFn (rakeSquare p (wavePart x))) (waveFilm f))
    (ell : Link (d := .cyl) C .all (C.P ^ 2) (toFn g) (ellFilm f)) :
    Candle C p .all x (tape p f) :=
  of_film' hc hp hx hg hf (.of_forall rfl)
    ((hx.square_lit p).mono fun h => h.fits) (hg.price.lit.mono fun h => h.fits)
    wave ell (fun _ => .of_forall ⟨rfl, rfl⟩) (fun _ => trivial)

/-- Override the model slot with a pin. We no longer ask to compare in
this case; instead we obtain localization on the right. -/
theorem pin (hc : InTune C) (hp : High C p) (hx : Modest x)
    {a : Hy Tag} (ha : Pin C p a l) :
    Candle C p (.pin C a) x l := by
  obtain ⟨u, hu⟩ := hx.forecast hp.one_le (hp.poly hc.scale).1
  obtain ⟨f, hf, eq, loc⟩ := ha.loc
  have st := Stable.pin hc.toArena ha.sound
  have right (X : Hy (V 4)) : Audible ((Zone.pin C a).right X) (f X) :=
    ⟨hf.poly X, fun hn => by_contra fun h => hn (loc X h)⟩
  refine of_film' hc hp hx hu hf.meas eq (v := 0) (u := 0)
    (.of_forall .zero) (.of_forall .zero) ?_ ?_ (fun h => False.elim h) (fun _ => trivial)
  · refine Link.mk' st ?_ ?_ (fun h => False.elim h)
    · intro y; simp only [map_zero]; exact .zero
    · intro X; exact Audible.pi fun i => (right X).eval (.inl i)
  · refine Link.mk' st ?_ ?_ (fun h => False.elim h)
    · intro y; simp only [map_zero]; exact .zero
    · intro X; exact Audible.pi fun i => (right X).eval (.inr i)

end
end Candle
end

/-!
## Displays

The phase can be read off from the model state by the phase
extraction symbol. We keep an additional record for the connection,
using its own symbol: it is important to approximate this part
**after scaling** by the frequency.
-/

def extract (u : Display) := Pencil.main 1 *ᵥ state u

variable [RawKit]

/-- Comparison for an output field and its model display. -/
structure ScreenLink (C : Hy Cell) (Z : CylZone) (A p : Hy ℝ)
    (x : Hy RawField) (f : Hy PaneView) : Prop where
  body : Splice C Z A x (fun X => state (f X))
  phase : Splice C Z A (projectPhase x) (fun X => extract (f X))
  connection : Splice C Z A (p • projectConn x) (fun X => conn (f X))

namespace ScreenLink
variable {x y : Hy RawField} {f g : Hy PaneView}

theorem mono (h : ScreenLink C Z A p x f) (hA : A ≲[faint] B) : ScreenLink C Z B p x f :=
  ⟨h.body.mono hA, h.phase.mono hA, h.connection.mono hA⟩

theorem congr (h : ScreenLink C Z A p x f) (hl : Ev (y = x)) (hr : Ev (g = f)) :
    ScreenLink C Z A p y g := by
  refine ⟨h.body.congr hl ?_, h.phase.congr ?_ ?_, h.connection.congr ?_ ?_⟩
  all_goals filter_upwards [hl, hr] with _ e e'; first | rw [e] | rw [e']

theorem scale (h : ScreenLink C Z A p x f) (k : Hy ℝ) (hk : k ≲[coarse] 1) :
    ScreenLink C Z (k * A) p (k • x) (k • f) := by
  refine ⟨h.body.real_smul k hk, (h.phase.real_smul k hk).congr
    (.of_forall (LinearMap.map_smul_of_tower ..)) ?_,
    (h.connection.real_smul k hk).congr ?_ (.of_forall rfl)⟩
  · exact .of_forall (funext fun X => Matrix.mulVec_smul _ k (state (f X)))
  · apply Ev.of_forall
    intro
    rw [LinearMap.map_smul_of_tower, smul_comm p k]

end ScreenLink

section ScreenMultipliers
section
omit [RawKit]

open Matrix

def phaseSel (p : ℝ) : TorSel Ix.Phase := fun ζ => Pencil.main 1 * stateSel p ζ

omit [Request] [Design] [Scene]

theorem phase_sound [KitSym] (H p f X) :
    Pencil.main 1 *ᵥ sound H p (stateSel p) f X = sound H p (phaseSel p) f X := by
  simp only [sound, phaseSel, mulVec_sum, mulVec_smul, mulVec_mulVec]

theorem phase_listen (H p f X) :
    Pencil.main 1 *ᵥ listen H p (stateSel p) f X = listen H p (phaseSel p) f X := by
  simp only [listen, phaseSel, mulVec_sum, mulVec_smul, mulVec_mulVec]

variable [KitSym] [Primitive] [KitPencil]

theorem phase_at (C : Cell) (p : ℝ) :
    phaseSel p = fun ξ => emptySym symPhase0 C.vertex ξ * cutSym p C.vertex ξ := by
  funext ξ
  rw [emptySym, KitPencil.phase0]
  rfl

theorem conn_at [StagePt] (C : Cell) (p : ℝ) :
    connSel C.head p =
      fun ξ => p • (emptySym symConn C.vertex ξ * cutSym p C.vertex ξ) := by
  funext ξ
  rw [emptySym, connSel, cutSym, Matrix.mul_smul, Matrix.mul_one,
    smul_comm p, KitPencil.conn, KitPencil.conn]
  rfl

end

variable [Stage] [KitSym] [BandsAPI]

section
omit [RawKit]

variable [Kit] {x : Hy RunField} {l : Hy Clip}

theorem Candle.fast (h : Candle C p Z x l) :
    Splice C Z (C.P ^ 2 * (C.R * C.P) ^ 4)
      (cutT p (injectPair x)) (sound C.head p (fastSel p) l) := by
  refine h.select (BandsAPI.cutT h.high.one_le) .plain (.of_forall ?_)
  intro
  funext ξ
  rw [Turn.baseSym, cutTSym, cutTMask, mul_comm, mul_smul]
  rfl

theorem Candle.struck (h : Candle C p Z x l) :
    Splice C Z (C.P ^ 2 * (C.R * C.P) ^ 4)
      (cut p (opK (injectPair x))) (sound C.head p (kSel C.head p) l) := by
  refine h.select (BandsAPI.cut h.high.one_le) .struck (.of_forall ?_)
  intro
  funext ξ
  simp only [Turn.baseSym, cutSym, Matrix.smul_mul, Matrix.one_mul]
  rfl
end

variable [CutAPI]

omit [Stage] [KitSym] [BandsAPI] in
private theorem screen_cut (hp : Ev (1 ≤ p)) {x : Hy Years.RawField} {f : Hy PaneView}
    (hb : Splice C Z A (cut p x) (fun X => state (f X)))
    (hph : Splice C Z A ((projectPhase ⊚ cut p) x) (fun X => extract (f X)))
    (hc : Splice C Z A ((p • (projectConn ⊚ cut p)) x) (fun X => conn (f X))) :
    ScreenLink C Z A p (cut p x) f := by
  refine ⟨hb, hph.congr (hp.mono fun h => ((cut_laws h).finite.mul_ap ..).symm) (.of_forall rfl),
    hc.congr ?_ (.of_forall rfl)⟩
  filter_upwards [hp] with _ hi
  rw [MatOp.smul_ap, (cut_laws hi).finite.mul_ap]

variable [Primitive] [KitPencil] [ExtractionBandsAPI]

theorem Candle.screen [Kit] {x : Hy RunField} {l : Hy Clip}
    (h : Candle C p Z x l) (hp : Band C p) :
    ScreenLink C Z (C.P ^ 2 * (C.R * C.P) ^ 4) p (Null.band p x) (plain C.head p l) := by
  have sel := BandsAPI.cut h.high.one_le
  have hb := h.select sel .plain (m := stateSel p) (.of_forall rfl)
  have hph := h.select sel.phase .plain (m := phaseSel p) (.of_forall (phase_at ..))
  have hc := h.select sel.conn .plain (m := connSel C.head p) (.of_forall (conn_at ..))
  unfold plain
  refine ScreenLink.congr (x := cut p (injectPair x)) ?_ ?_ (.of_forall rfl)
  · apply screen_cut hp.one_le
    · exact hb
    · exact hph.congr (.of_forall rfl) (.of_forall (funext fun _ => phase_sound ..))
    · exact hc
  · filter_upwards [hp.band] with _ i
    rw [Null.band, cutTop_eq i]

variable [LocalGeoAPI] [SnapAPI] [SnapFleetTorus] [BaseAPI] [KernelAPI]

theorem Splice.screen {x : Hy RawField} {f : Hy Signal}
    (h : Splice C Z B x f) (hc : InTune C) (hp : High C p) (hb : 1 ≲[coarse] B) :
    ScreenLink C Z ((C.R * C.P) ^ 4 * B) p (cut p x)
      (display (listen C.head p (stateSel p) f) (listen C.head p (connSel C.head p) f)) := by
  have sel := BandsAPI.cut hp.one_le
  apply screen_cut hp.one_le
  · exact h.select hc hp hb sel (m := stateSel p) (.of_forall rfl)
  · have hph := h.select hc hp hb sel.phase (m := phaseSel p) (.of_forall (phase_at ..))
    exact hph.congr (.of_forall rfl) (.of_forall (funext fun _ => phase_listen ..))
  · exact h.select hc hp hb sel.conn (m := connSel C.head p) (.of_forall (conn_at ..))

/-! ## Test through the Hessian -/

omit [Primitive] [KitPencil] [ExtractionBandsAPI]

variable [Kit] [ThroughAPI]

theorem Splice.through {q : Hy ℝ} {x : Hy RawField} {f : Hy Signal}
    (h : Splice C Z B x f) (hc : InTune C) (hp : High C p) (hq : High C q)
    (hb : 1 ≲[coarse] B) (hpq : p ≐[.base] q) :
    Splice C Z ((C.R * C.P) ^ 4 * B)
      (cut q (opK (cut p x))) (listen C.head p (bothSel C.head p q) f) := by
  let a : Hy (FSym RawIx RawIx) :=
    fun y ξ => cutSym q y ξ * stageSym symK y ξ * cutSym p y ξ
  have sel := BandsAPI.cut hp.one_le
  have hs := ThroughAPI.actual.snap₂ hq.one_le hp.one_le (by ugrow [hpq]) (by ugrow [hpq])
    (BandsAPI.cut hq.one_le).focus sel.focus
  have eq : Ev (bothSel C.head p q = a C.vertex) := by
    apply Ev.of_forall
    intro
    funext ξ
    dsimp only [a]
    rw [bothSel, kSel, cutSym, cutSym, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.mul_one]
    rfl
  refine (h.listens hc hp hb (O := cut q ⊚ opK ⊚ cut p) ?_ ?_ eq).congr ?_ (.of_forall rfl)
  · intro n
    have hs' := ((hs (n+5)).rescale hq.one_le hp.one_le hpq.symm (by omega)).lower
      hp.one_le (show n ≤ _ by omega)
    refine hs'.congr (.of_forall rfl) ?_
    filter_upwards [hq.pos] with _ h0
    funext y ξ
    simp only [expand, smul_smul, mul_div_cancel₀ _ h0.ne']
    rfl
  · filter_upwards [eq, sel.support] with _ e hi
    rw [e]
    intro ξ hne
    refine hi C.vertex ξ (fun hz => hne ?_)
    simp [a, hz]
  · filter_upwards [hp.one_le, hq.one_le] with _ p1 q1
    rw [(cut_laws q1).rowFin.mul_ap, (cut_laws p1).finite.mul_ap]

end ScreenMultipliers

/-! ## Magnitudes and components -/

section
omit [Request] [Design] [Scene]

set_option backward.isDefEq.respectTransparency.types false in
theorem realize_conn [Period] (x : RawField) (y : ESU) (i : Ix.a) :
    realizePhase x y (.inl i) = toFn (projectConn x) y i := by
  simp only [realizePhase, toFn, Modes.fn_def]
  refine congrArg (fun z => cylWaves.fn₀ z y) ?_
  funext n
  simp only [pr_apply, MatOp.run_eq, liftK, liftWith_apply]
  rfl

theorem per_mag [Period] (p : ℝ) (x : RawField) : Per (fieldMag p x) := by
  intro y
  simp only [fieldMag, realizePhase]
  rw [toFn_per x y, toFn_per (projectPhase x) y, toFn_per (projectConn x) y]

theorem mag_eq [Period] {p : ℝ} (hp : 0 ≤ p) (x : RawField) :
    fieldMag p x = fun y => ‖toFn x y‖ + ‖toFn (projectPhase x) y‖ +
      ‖toFn (p • projectConn x) y‖ := by
  funext y
  rw [LinearMap.map_smul_of_tower, Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg hp]
  rfl

end

def mag (u : Display) := ‖state u‖ + ‖extract u‖ + ‖conn u‖

omit [Request] [Design] [Scene] [RawKit] in
theorem mag_bound (u : Hy Display) : mag u ≲ ‖u‖ := by
  unfold mag extract
  have hs : ‖state u‖ ≲ ‖u‖ :=
    .of_le (.of_forall (norm_nonneg _)) (.of_forall
      ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => norm_le_pi_norm u (.inl i)))
  have hc : ‖conn u‖ ≲ ‖u‖ :=
    .of_le (.of_forall (norm_nonneg _)) (.of_forall
      ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => norm_le_pi_norm u (.inr i)))
  let L := (Pencil.main 1).mulVecLin.toContinuousLinearMap
  have he : Ev (‖Pencil.main 1 *ᵥ state u‖ ≤ ‖L‖ * ‖state u‖) :=
    .of_forall (L.le_opNorm _)
  ugrow [hs, hc, he]

namespace ScreenLink

variable {x : Hy RawField} {f : Hy PaneView} (h : ScreenLink C Z A p x f)
include h

theorem magnitude (hp : High C p) :
    Link C Z A (fieldMag p x) (fun X => mag (f X)) := by
  refine ⟨h.body.link.stable, fun y X => ?_⟩
  have h₁ := (h.body.link.stereo y X).norm
  have h₂ := (h.phase.link.stereo y X).norm
  have h₃ := (h.connection.link.stereo y X).norm
  exact ((h₁.add h₂).add h₃).congr (hp.pos.mono fun hi => congrFun (mag_eq hi.le x) y)
    (.of_forall rfl)

theorem continuous (hp : High C p) : Ev (Continuous (fieldMag p x)) := by
  filter_upwards [h.body.lit, h.phase.lit, h.connection.lit, hp.pos] with _ hx hm hc hi
  rw [mag_eq hi.le]
  exact (hx.cont.norm.add hm.cont.norm).add hc.cont.norm

/-- Connection block of the phase, unscaled. -/
theorem low (hp : High C p) :
    Link C Z (p⁻¹ * A)
      (fun y i => realizePhase x y (.inl i))
      (fun X => p⁻¹ • conn (f X)) := by
  refine (h.connection.link.const_smul p⁻¹ (by ugrow []) (by ugrow [hp.one_le])).congr
    ?_ (.of_forall rfl)
  filter_upwards [hp.pos] with _ hi
  rw [LinearMap.map_smul_of_tower, smul_smul, inv_mul_cancel₀ hi.ne', one_smul]
  funext y i
  exact realize_conn x y i

end ScreenLink

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Core
