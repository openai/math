module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.DSS.Additional
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.DSS.Regularity
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierHaar
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierAlgebra
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Solve.InkCal.CalInk
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.DSS.FirstLPBounds
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobCBounds
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierCoeff
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobFourierSobolev
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierSmoothMul
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntTorusAlg
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Solve.Normalized

/-!
# Local representation and localization of pairings

Internal to `Cal`.

* `Local`: replicate a global operator on any window input in a patch.
  `Rich` (every fixed Sobolev level) suffices for arbitrary compositions.
* Brush a global normalized symbol onto each patch. Keep the full operator
  using its masked stencil; compute the two-term expansion with the
  unmasked symbol (difference smoothing). The slot calculation
  `here_stencil` handles both scalar and matrix leaves.
* `Snapshot`: extract internal, pointwise reproduction, for test inputs.
  Decompose such input into shuttered fields; by finite propagation only
  finitely many matter at a point. This converts periods to torus pairings,
  with the shutter on either side of the pairing.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Solve.InkCal

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Accelerate FastAdditive
open PDO Torus DSS Set Filter
open scoped Matrix.Norms.Elementwise Topology ContDiff

variable {r : Rate} {m n s : ℝ} {c d : ℋ ℝ}
variable {x y : ℋ Data} {a b : ℋ Paint}

/-! Torus input and output. -/

def view (u : Data) (x : X 4) (p : IX) : ℂ := syn (u p) x

abbrev Summed (u : Data) := ∀ p, Summable (u p)

lemma vector_has {s : ℝ} {u : Data} :
    VectorScale.Has s u ↔ ∀ p, (tor 4).Has s (u p) := by
  unfold VectorScale; rw [torR_one, HScale.pi_has_finite]

abbrev High (u : Data) := VectorScale.Has 3 u
lemma high_sum {u : Data} (hu : High u) : Summed u :=
  fun p => (vector_has.mp hu p).tor_summable (by norm_num)

lemma Rich.summed (hx : Rich x) : Ev (Summed x) := by
  exact (hx 3).mono fun h => high_sum h

lemma view_add {u v : Data} (hu : Summed u) (hv : Summed v) :
    view (u+v) = view u + view v :=
  funext fun x => funext fun p => congrFun (syn_add (hu p) (hv p)) x

lemma view_zero : view 0 = 0 :=
  funext fun x => funext fun _ => congrFun syn_zero x

lemma view_cont {u : Data} (hu : Summed u) : Continuous (view u) :=
  continuous_pi fun p => continuous_syn (hu p)

lemma view_fc {u : Data} (hu : Summed u) (p : IX) :
    fc (fun x => view u x p) = u p :=
  fc_syn (hu p)

lemma Rich.view_coord (hx : Rich x) (s : ℝ) :
    Ev (∀ p, Torus.Has s (syn (x p))) := by
  let k := ⌈s⌉₊
  obtain ⟨_, _, he⟩ := cBd_syn_of_bd 4 k (s := k + 3) (by norm_num)
  evt [hx (k+3), hx.summed] with h hs
  intro p
  have hh := he (vector_has.mp h p).bd
  refine ⟨per_syn _, continuous_syn (hs p), fun L => ?_⟩
  have hv := CBdD.of_fc ?_ (hh.clm (Complex.ofRealCLM.comp L))
  · exact hv.bd.has.lower (Nat.le_ceil _)
  · intro y i; dsimp only; rw [per_syn]

lemma Rich.view_has (hx : Rich x) (s : ℝ) : Ev (Torus.Has s (view x)) := by
  evt [hx.view_coord s] with h
  have hv : view x = ∑ p, (fun y => Pi.single p (syn (x p) y)) := by
    funext y p
    simp [view, Pi.single_apply]
  rw [hv]
  exact Torus.has_sum (fun p _ => (h p).clm (ContinuousLinearMap.single ℝ (fun _ : IX => ℂ) p))

lemma run_zero (a : Paint) : run a 0 = 0 := by
  simpa only [zero_smul] using opM_smul Weyl 0 a 0

def spread : Mat 4 →L[ℝ] (IX → ℂ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun f p => (f p.1 p.2 : ℂ)
      map_add' := by intros; funext; simp
      map_smul' := by intros; funext; simp }

lemma spread_inj : Function.Injective spread := by
  intro a b h
  funext i j
  exact Complex.ofReal_injective (congrFun h (i, j))

/-! Finite propagation representation. -/

def reach (ℓ : ℕ) : ℝ := 0.003 * ℓ

def zone (ℓ : ℕ) := {x : X 4 | 0.35 + reach ℓ ≤ len x ∧ len x ≤ 2.3 - reach ℓ}

/-- Local reproduction at a given torus input: extension-independent. -/
def Here (ℓ : ℕ) (i : ℤ) (a : Paint) (F : Met → Met) (u : Data) : Prop :=
  ∀ (x : X 4), x ∈ zone ℓ → ∀ f : Met,
    (∀ y : X 4, len (y-x) ≤ reach ℓ → view u y = spread (patch i f y)) →
    view (run a u) x = spread (patch i (F f) x)

def EchoFull (k : ℕ) (w : ℤ → Ink) : Prop :=
  ∀ i, (w (i+k)).full = (w i).full

abbrev Book := ℤ → Ink

structure Local (r : Rate) (k : ℋ ℕ) (ℓ : ℕ) (m : ℝ) (c : ℋ ℝ)
    (F : ℋ (Met → Met)) (A : ℋ Global) (w : ℋ Book) : Prop where
  expand (i : ℋ ℤ) : Expansion r m c (w i)
  align (i : ℋ ℤ) : Ev (Aligns (w i) i A)
  echo : Ev (EchoFull k w)
  here (i : ℋ ℤ) {x : ℋ Data} (hx : Rich x) : Ev (Here ℓ i (w i).full F x)

variable {k : ℋ ℕ} {ℓ ℓ' : ℕ}
variable {F G : ℋ (Met → Met)} {A B : ℋ Global} {w v : ℋ Book}

lemma reach_mono (h : ℓ ≤ ℓ') : reach ℓ ≤ reach ℓ' := by unfold reach; gcongr

lemma zone_anti (h : ℓ ≤ ℓ') : zone ℓ' ⊆ zone ℓ :=
  fun _ hx => ⟨(add_le_add le_rfl (reach_mono h)).trans hx.1,
    hx.2.trans (sub_le_sub_left (reach_mono h) _)⟩

lemma sleeve_zone (hl : ℓ ≤ 6) : sleeve ⊆ zone ℓ :=
  fun _ hx => zone_anti hl ⟨le_trans (by norm_num [reach]) hx.1,
    hx.2.trans (by norm_num [reach])⟩

lemma zone_annulus {x : X 4} (h : x ∈ zone ℓ) : len x ∈ Icc (1/3) (5/2) := by
  have hx := zone_anti (Nat.zero_le _) h
  exact ⟨le_trans (by norm_num [reach]) hx.1, hx.2.trans (by norm_num [reach])⟩

lemma zone_cube {x : X 4} (h : x ∈ zone ℓ) : x ∈ cube 4 :=
  mem_cube_of_lt ((norm_le_len x).trans_lt ((zone_annulus h).2.trans_lt
    (lt_trans (by norm_num) Real.pi_gt_three)))

lemma Local.mono (h : Local r k ℓ m c F A w) (hl : ℓ ≤ ℓ') (hm : m ≤ n)
    (hc : r.g.Dom c d) : Local r k ℓ' n d F A w := by
  refine ⟨fun i => (h.expand i).mono hm hc, h.align, h.echo, fun i _ hx => ?_⟩
  evt [h.here i hx] with here
  exact fun x hx f hf => here x (zone_anti hl hx) f
    (fun y hy => hf y (hy.trans (reach_mono hl)))

lemma Local.zero : Local r k ℓ m c 0 0 0 := by
  refine ⟨fun _ => .zero, fun i => Ev.all (fun z _ => ?_),
    Ev.all (fun _ => rfl), fun i u hu => ?_⟩
  · change (0 : Sheet) = shrink _ 0
    simp only [shrink, Sheet.a, Prod.fst_zero, Sheet.dx, Prod.snd_zero, smul_zero,
      Sheet.dk, Sheet.q]
    rfl
  evt []
  intro x _ f _
  change view (run 0 u) x = spread 0
  have : run 0 u = 0 := by simpa only [zero_smul] using opM_smul_left Weyl 0 (0 : Paint) u
  rw [this, view_zero, map_zero]; rfl

lemma Local.add (h : Local r k ℓ m c F A w) (h' : Local r k ℓ m c G B v) :
    Local r k ℓ m c (F+G) (A+B) (w+v) := by
  refine ⟨fun i => (h.expand i).add (h'.expand i), fun i => ?_, ?_, fun i u hu => ?_⟩
  · evt [h.align i, h'.align i] with ha hb
    exact ha.add hb
  · evt [h.echo, h'.echo] with ha hb
    exact fun i => congrArg₂ (· + ·) (ha i) (hb i)
  have ha := (h.expand i).full
  have hb := (h'.expand i).full
  evt [h.here i hu, h'.here i hu, ha.opM_add_left hb Weyl (hu 0),
    (hu.run' ha).summed, (hu.run' hb).summed] with h h' he hs hs'
  intro x hx f hf
  change view (opM _ ((w i).full + (v i).full) _) _ =
    spread (patch i (F f) x + patch i (G f) x)
  rw [he, view_add hs hs', Pi.add_apply, h _ hx f hf, h' _ hx f hf, map_add]

lemma reach_add (ℓ ℓ' : ℕ) : reach (ℓ+ℓ') = reach ℓ + reach ℓ' := by
  simp [reach, mul_add]

lemma zone_step {x y : X 4} (hx : x ∈ zone (ℓ+ℓ')) (hy : len (y-x) ≤ reach ℓ) :
    y ∈ zone ℓ' := by
  obtain ⟨hx, hx'⟩ := hx
  obtain ⟨h₁, h₂⟩ := abs_le.mp ((abs_len_sub_len_le _ _).trans hy)
  constructor <;> linarith only [h₁, h₂, hx, hx', reach_add ℓ ℓ']

lemma Local.comp (h : Local r k ℓ m c F A w) (h' : Local r k ℓ' n d G B v) :
    Local r k (ℓ+ℓ') (m+n) (c*d) (F ∘ G) (fun z => Sheet.hash (A z) (B z))
      (fun i => (w i).comp (v i)) := by
  refine ⟨fun i => (h.expand i).comp (h'.expand i), fun i => ?_, ?_, fun i u hu => ?_⟩
  · evt [h.align i, h'.align i] with ha hb
    exact ha.comp hb
  · evt [h.echo, h'.echo] with ha hb
    exact fun i => congrArg₂ (compM Weyl) (ha i) (hb i)
  have ha := (h.expand i).full
  have hb := (h'.expand i).full
  evt [h.here i (hu.run' hb), h'.here i hu, ha.opM_compM hb Weyl (hu 0)] with h h' he
  intro x hx f hf
  change view (opM _ (compM _ _ _) _) _ = _
  rw [he]
  apply h _ (zone_anti (by omega : ℓ ≤ ℓ+ℓ') hx) (G f)
  intro y hy
  apply h' y (zone_step hx hy) f
  intro z hz
  apply hf
  rw [reach_add, ← sub_add_sub_cancel z y x, add_comm (reach ℓ)]
  exact (len_add_le _ _).trans (add_le_add hz hy)

/-! Brush the symbol onto one torus. -/

def readEntry (a b : IX) : Staff →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => x a b
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

section brush

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {p : ℋ (Loc → E)} (L : E →L[ℝ] Staff)

def pigment (p : Loc → E) (a b : IX) : Symb 4 :=
  fun z => L (p z) a b

lemma pigment_S (hp : r.S m c p) (a b : IX) :
    r.S m c (pigment L p a b) := hp.clm ((readEntry a b).comp L)

def brush (φ : SpaceFun) (i : ℤ) (p : Loc → E) : Paint :=
  fun z => Matrix.of fun a b => draw φ i (pigment L p a b) z

def stencil (i : ℤ) (p : Loc → E) : Paint :=
  fun z => Matrix.of fun a b => model χBig i (pigment L p a b) z

variable {φ : SpaceFun}

lemma brush_cube (h : Window φ) (i : ℤ) (p : Loc → E) (z : Loc) (hz : z.1 ∈ cube 4) :
    brush L φ i p z = φ z.1 • L (p (chart i z)) :=
  Matrix.ext fun a b => draw_cube h i (pigment L p a b) hz z.2

lemma brush_S (hp : r.S m c p) (h : Window φ) (i : ℋ ℤ) :
    (plan r).S m c (brush L φ i p) :=
  .of_entry (fun a b => (pigment_S L hp a b).draw h i)

lemma stencil_S (hp : r.S m c p) (i : ℋ ℤ) :
    (plan r).S m c (stencil L i p) :=
  .of_entry (fun a b => (pigment_S L hp a b).model window_χBig i)

lemma stencil_diff (hp : r.S m c p) (i : ℋ ℤ) (n : ℝ) :
    (plan r).S n c (stencil L i p - brush L χBig i p) :=
  .of_entry (fun a b => (pigment_S L hp a b).model_sub window_χBig i n)

private lemma brush_deriv (i : ℤ) (x ξ : X 4) (hx : x ≠ 0) (hc : ‖x‖ < Real.pi)
    (p : Loc → E) (hp : DifferentiableAt ℝ p (chart i (x, ξ))) (h : Window φ) (a b : X 4) :
    fderiv ℝ (brush L φ i p) (x, ξ) (a, b) =
      φ x • L (fderiv ℝ p (chart i (x, ξ)) (zoom i a,
        len x • b + fderiv ℝ len x a • ξ)) +
      fderiv ℝ φ x a • L (p (chart i (x, ξ))) := by
  have f : HasFDerivAt Prod.fst _ (x, ξ) := hasFDerivAt_fst (𝕜 := ℝ)
  have dr := (contDiffAt_len (n := 1) hx).differentiableAt one_ne_zero
  have chain : HasFDerivAt (chart i) _ (x, ξ) :=
    (f.const_smul ((2 : ℝ)^i)).prodMk ((dr.hasFDerivAt.comp _ f).smul hasFDerivAt_snd)
  have d := ((h.smooth.differentiable (by simp) x).hasFDerivAt.comp _ f).smul
    (L.hasFDerivAt.comp _ (hp.hasFDerivAt.comp _ chain))
  have db : HasFDerivAt (brush L φ i p) _ (x, ξ) := d.congr_of_eventuallyEq
    ((continuousAt_fst.norm.eventually (gt_mem_nhds hc)).mono fun z hz =>
      brush_cube L h i p z (mem_cube_of_lt hz))
  exact DFunLike.congr_fun db.fderiv (a, b)

lemma punct_diff (hp : r.S m c p) : Ev (∀ z : Loc, z.1 ≠ 0 → DifferentiableAt ℝ p z) := by
  rw [Ev.forall_iff]
  intro z
  rw [Ev.imp_iff]
  exact fun hz => ((hp z hz).uc 1 le_top).mono (fun h => h.diff (by simp))

lemma window_len (h : Window φ) : Window (fun x => φ x * len x) :=
  h.mul_right (fun _ => contDiffAt_len)

lemma window_inv (h : Window φ) : Window (fun x => φ x * (len x)⁻¹) := by
  simpa only [div_eq_mul_inv] using h.div_len

private lemma punct_eq (ha : (plan r).S m c a) (hb : (plan r).S n d b)
    (he : Ev (∀ x ξ, x ≠ 0 → ‖x‖ < Real.pi → a (x, ξ) = b (x, ξ))) : Ev (a = b) := by
  evt [ha.per, hb.per, ha.continuous, hb.continuous, he] with pa pb ca cb he
  funext ⟨x, ξ⟩
  obtain ⟨j, hj⟩ := (existsUnique_cube x).exists
  refine (pa ξ x j).symm.trans (Eq.trans ?_ (pb ξ x j))
  have ca' : Continuous (fun x => a (x, ξ)) := ca.comp (continuous_id.prodMk continuous_const)
  have cb' : Continuous (fun x => b (x, ξ)) := cb.comp (continuous_id.prodMk continuous_const)
  have hc := (dense_compl_singleton (0 : X 4)).open_subset_closure_inter
    (show IsOpen (Metric.ball 0 Real.pi) from Metric.isOpen_ball)
  refine EqOn.closure ?_ ca' cb' (closure_minimal hc isClosed_closure
    (by rw [closure_ball _ Real.pi_ne_zero]; exact cube_subset_ball _ hj))
  exact fun y hy => he y ξ hy.2 (mem_ball_zero_iff.mp hy.1)

-- Globally exact identities of symbols, checked in the punctured open
-- cube. Their right hand sides are again brushed symbols, so these both
-- compute sheet values and give global S estimates.

lemma brush_dv (hp : r.S m c p) (h : Window φ) (i : ℋ ℤ) (j : Fin 4)
    (hv : r.S n c (nk j p)) :
    Ev (dv j (brush L φ i p) = brush L (fun x => φ x * len x) i (nk j p)) := by
  have ha := brush_S L hp h i
  apply punct_eq (ha.dv j) (brush_S L hv (window_len h) i)
  evt [punct_diff hp] with hp
  intro x ξ hx hc
  have hg := hp (chart i (x, ξ)) (smul_ne_zero (by positivity) hx)
  rw [brush_cube L (window_len h) i _ (x, ξ) (mem_cube_of_lt hc), Normalized.nk_eq]
  refine (brush_deriv L i x ξ hx hc p hg h 0 (axis _ j)).trans ?_
  have e : len x • Normalized.dk j = (zoom i 0, len x • axis (X 4) j) := by
    simp [Normalized.dk, zoom]
  rw [map_zero, map_zero, zero_smul, add_zero, zero_smul, add_zero, ← e, map_smul, map_smul,
    smul_smul]

lemma brush_dx (hp : r.S m c p) (h : Window φ) (i : ℋ ℤ) (j : Fin 4)
    (hx : r.S m c (nx j p)) :
    Ev (dx j (brush L φ i p) = brush L (pd j φ) i p +
      brush L (fun x => φ x * (len x)⁻¹) i (nx j p)) := by
  have ha := brush_S L hp h i
  apply punct_eq (ha.dx j)
    ((brush_S L hp (h.pd_field j) i).add (brush_S L hx (window_inv h) i))
  evt [punct_diff hp] with hp
  intro x ξ hx hc
  have hg := hp (chart i (x, ξ)) (smul_ne_zero (by positivity) hx)
  rw [Pi.add_apply, brush_cube L (h.pd_field j) i _ (x, ξ) (mem_cube_of_lt hc),
    brush_cube L (window_inv h) i _ (x, ξ) (mem_cube_of_lt hc), Normalized.nx_eq]
  refine (brush_deriv L i x ξ hx hc p hg h (axis _ j) 0).trans ?_
  rw [smul_zero, zero_add, ← pd, pd_len j hx, add_comm]
  have e : (len x)⁻¹ • Normalized.dx (chart i (x, ξ)) j =
      (zoom i (axis _ j), (x j / len x) • ξ) := by
    apply Prod.ext
    all_goals simp only [Normalized.dx, Normalized.n, chart, Prod.smul_fst, Prod.smul_snd,
      smul_smul, zoom_len]
    all_goals dsimp only [zoom, Pi.smul_apply, smul_eq_mul]; congr 1; field_simp
  rw [← e, map_smul, map_smul, smul_smul]
  rfl

lemma brush_mix (hp : Sharp r m c p) (h : Window φ) (i : ℋ ℤ) (j : Fin 4) :
    Ev (dv j (dx j (brush L φ i p)) =
      brush L (fun x => pd j φ x * len x) i (nk j p) +
      brush L (fun x => φ x * (len x)⁻¹ * len x) i (nk j (nx j p))) := by
  evt [brush_dx L hp.sym h i j (hp.dx j),
    brush_dv L hp.sym (h.pd_field j) i j (hp.dk j),
    brush_dv L (hp.dx j) (window_inv h) i j (hp.mix _ _),
    (brush_S L hp.sym (h.pd_field j) i).diff le_top,
    (brush_S L (hp.dx j) (window_inv h) i).diff le_top] with hx hv hv' h₁ h₂
  rw [hx, ← hv, ← hv']
  exact funext fun z => pd_add (.inr j : Letter 4) (h₁ z) (h₂ z)

/-- Sharp and low symbols give local expansions with the same full stencil. -/
def brushLeft (p : Loc → E) : Book :=
  fun i => leftInk (brush L χBig i p) (stencil L i p)

def brushLow (p : Loc → E) : Book :=
  fun i => lowInk (brush L χBig i p) (stencil L i p)

def globalLeft (p : Loc → E) : Global :=
  fun z => (L (p z), fun j => L (nx j p z), fun j => L (nk j p z),
    (Complex.I / 2) • ∑ j, L (nk j (nx j p) z))

lemma left_expand (hp : Sharp r m c p) (i : ℋ ℤ) :
    Expansion r m c (brushLeft L p i) := by
  have h : Window (χBig : SpaceFun) := window_χBig
  refine left_expansion (brush_S L hp.sym h i) (fun j => ?_) (fun j => ?_) (fun j => ?_)
    (stencil_diff L hp.sym i _)
  · exact ((brush_S L hp.sym (h.pd_field j) i).add
      (brush_S L (hp.dx j) (window_inv h) i)).congr
        ((brush_dx L hp.sym h i j (hp.dx j)).mono fun e => e.symm)
  · exact (brush_S L (hp.dk j) (window_len h) i).congr
      ((brush_dv L hp.sym h i j (hp.dk j)).mono fun e => e.symm)
  · exact ((brush_S L (hp.dk j) (window_len (h.pd_field j)) i).add
      (brush_S L (hp.mix j j) (window_len (window_inv h)) i)).congr
        ((brush_mix L hp h i j).mono fun e => e.symm)

lemma low_expand (hp : r.S (m-1) c p) (i : ℋ ℤ) :
    Expansion r m c (brushLow L p i) :=
  low_expansion (brush_S L hp window_χBig i) (stencil_diff L hp i _)

lemma sleeve_big {x : X 4} (h : x ∈ sleeve) :
    χBig =ᶠ[𝓝 x] fun _ => 1 :=
  χBig_one (zone_annulus (sleeve_zone le_rfl h))

lemma left_align (hp : Sharp r m c p) (i : ℋ ℤ) :
    Ev (Aligns (brushLeft L p i) i (globalLeft L p)) := by
  have h : Window (χBig : SpaceFun) := window_χBig
  evt [evfin (fun j => brush_dx L hp.sym h i j (hp.dx j)),
    evfin (fun j => brush_dv L hp.sym h i j (hp.dk j)),
    evfin (brush_mix L hp h i)] with hx hv hm
  intro z hz
  have hs := lapel_sleeve hz
  have hc := mem_cube_of_lt (sleeve_cube hs)
  have h₁ := (sleeve_big hs).self_of_nhds
  have h₀ (j) : pd j χBig z.1 = 0 :=
    (pd_congr _ (sleeve_big hs)).trans (pd_const j 1)
  dsimp only [brushLeft, leftInk, globalLeft, shrink, Sheet.a, Sheet.dx, Sheet.dk,
    Sheet.q, Pi.smul_def]
  simp only [hm]
  simp only [hx, hv, Pi.add_apply,
    brush_cube L h _ _ _ hc,
    fun j => brush_cube L (h.pd_field j) i p z hc,
    brush_cube L (window_inv h) _ _ _ hc,
    brush_cube L (window_len h) _ _ _ hc,
    fun j => brush_cube L (window_len (h.pd_field j)) i (nk j p) z hc,
    brush_cube L (window_len (window_inv h)) _ _ _ hc]
  simp [h₁, h₀, (sleeve_pos hs).ne']

lemma low_align (i : ℤ) (p : Loc → E) :
    Aligns (brushLow L p i) i (fun z => Sheet.sub (L (p z))) := by
  intro z hz
  have hs := lapel_sleeve hz
  have hc := mem_cube_of_lt (sleeve_cube hs)
  have h₁ := (sleeve_big hs).self_of_nhds
  simp [brushLow, lowInk, Sheet.sub, shrink, Sheet.a, Sheet.dx, Sheet.dk, Sheet.q,
    brush_cube L window_χBig _ _ _ hc, h₁]

lemma model_echo (i : ℤ) {p : Symb 4} {k : ℕ} (hp : echoSym k p) :
    model χBig (i+k) p = model χBig i p := by
  have he (x ξ : X 4) : p ((2 : ℝ)^k • x, ξ) = p (x, ξ) := hp ξ x
  funext z
  simp only [model, draw, masked, add_comm i, zpow_add₀ (show (2 : ℝ) ≠ 0 by norm_num),
    zpow_natCast, mul_smul, he]

lemma stencil_echo (i : ℤ) {p : Loc → E} {k : ℕ} (hp : ∀ a b, echoSym k (pigment L p a b)) :
    stencil L (i+k) p = stencil L i p := by
  funext z a b
  exact congrFun (model_echo i (hp a b)) z

end brush

/-!
Pass from the real global to the complex torus operator. Even with bad
input data we can extend output through an injective map. `Splitter`
holds a reading map into a space G *large enough* so that we can do
this extension slotwise (`Assembly`), then project output onto
coordinates, as in `DSS` localization.
-/

private lemma op_inject {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (a : Symb 4) (f : X 4 → E) (L : E →L[ℝ] F) (h : Function.Injective L) (x : X 4) :
    DSS.op a (fun x => L (f x)) x = L (DSS.op a f x) := by
  obtain ⟨_, _, h⟩ := L.toLinearMap.injective_iff_antilipschitz.mp h
  change AntilipschitzWith _ L at h
  unfold DSS.op
  split
  · rw [map_zero]
  · simp only [← map_smul, L.integral_comp_comm' h]

structure Splitter (G : Type) [NormedAddCommGroup G] [NormedSpace ℝ G] where
  read : IX → (IX → ℂ) →L[ℝ] G
  proj : IX → G →L[ℝ] ℂ
  sel : ∀ j v, proj j (read j v) = v j

section split

variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]

def Assembly (T : Splitter G) (q : IX → IX → Symb 4) (F : Met → Met) : Prop :=
  ∀ f x j, spread (F f x) j =
    ∑ k, T.proj k (DSS.op (q j k) (fun x => T.read k (spread (f x))) x)

lemma op_summed {a : ℋ Paint} (ha : (plan r).S m c a) (hx : Rich x) :
    Ev (∀ j k, Summable (PDO.op 0 (entry a j k) (x k))) := by
  have per (j k) : Ev (Summable (PDO.op 0 (entry a j k) (x k))) := by
    have hv : Ev ((torR 4 1).Has (3+m) (x k)) := (hx (3+m)).mono fun h =>
      HScale.pi_has_finite.mp h k
    have he : Ev ((torR 4 1).Has _ (PDO.op 0 (entry a j k) (x k))) :=
      (ha.entry j k).op_has 0 hv
    rw [torR_one, add_sub_cancel_right] at he
    exact he.mono fun h => h.tor_summable (by norm_num)
  exact evfin (fun j => evfin (per j))

variable [FiniteDimensional ℝ G]
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {p : ℋ (Loc → E)}

lemma here_stencil (T : Splitter G) (L : E →L[ℝ] Staff) (hp : r.S m c p)
    (hr : Ev (∀ a b, realSym (pigment L p a b)))
    (hf : Ev (Assembly T (pigment L p) F))
    (i : ℋ ℤ) (hx : Rich x) :
    Ev (Here 1 i (rebaseM (-Weyl) (stencil L i p)) F x) := by
  have hs := stencil_S L hp i
  have he := hs.opM_rebaseM 0 Weyl
  simp only [zero_sub] at he
  let s := 2 * (4 : ℕ) + 1 + max m 0
  have each := fun a b => (pigment_S L hp a b).localize (E := G)
    (hr.mono fun h => h a b) window_χBig (show Ready 4 m s from le_rfl)
  evt [evfin (fun a => evfin (each a)), he, hf, op_summed hs hx, hx.view_has s, hx.summed]
    with each he hf hh hv hs
  intro y hy f hg
  have hc := zone_cube hy
  have hb := (χBig_one (zone_annulus hy)).self_of_nhds
  have hy' : len y / 1000 ≤ reach 1 :=
    ((div_le_div_iff_of_pos_right (by norm_num)).mpr (zone_annulus hy).2).trans
      (by norm_num [reach])
  unfold run
  rw [he]
  funext j
  rw [view, opM, syn_sum _ (fun k _ => hh j k), Finset.sum_apply, patch, hf]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  have ha := each j k i (fun z => T.read k (spread (f z))) _ (T.proj k)
    (hv.clm (T.read k)) y hc (by
      intro _ z hz
      rw [hg z (hz.trans hy')]; rfl)
  have hsel : T.proj k ∘ (fun z => T.read k (view x z)) = fun z => view x z k :=
    funext (fun z => T.sel k _)
  rw [hsel, view_fc hs, hb, one_smul] at ha
  exact ha

lemma local_left (T : Splitter G) (L : E →L[ℝ] Staff) (hp : Sharp r m c p)
    (hr : Ev (Reality k (fun z => L (p z))))
    (hf : Ev (Assembly T (pigment L p) F)) :
    Local r k 1 m c F (globalLeft L p) (brushLeft L p) := by
  refine ⟨left_expand L hp, left_align L hp, ?_, fun i _ hx =>
    here_stencil T L hp.sym (hr.mono fun h a b => (h a b).1) hf i hx⟩
  evt [hr] with hr
  exact fun i => congrArg (rebaseM (-Weyl)) (stencil_echo L i (fun a b => (hr a b).2))

lemma local_low (T : Splitter G) (L : E →L[ℝ] Staff) (hp : r.S (m-1) c p)
    (hr : Ev (Reality k (fun z => L (p z))))
    (hf : Ev (Assembly T (pigment L p) F)) :
    Local r k 1 m c F (fun z => Sheet.sub (L (p z))) (brushLow L p) := by
  refine ⟨low_expand L hp, fun i => Ev.all (low_align L i p), ?_, fun i _ hx =>
    here_stencil T L hp (hr.mono fun h a b => (h a b).1) hf i hx⟩
  evt [hr] with hr
  exact fun i => congrArg (rebaseM (-Weyl)) (stencil_echo L i (fun a b => (hr a b).2))

end split

def slot (i : IX) : (IX → ℂ) →L[ℝ] ℂ := ContinuousLinearMap.proj i

def matrixSplit : Splitter ℂ :=
  ⟨slot, fun _ => ContinuousLinearMap.id ℝ ℂ, fun _ _ => rfl⟩

abbrev matrixL := ContinuousLinearMap.id ℝ Staff

lemma matrix_assembly (p : Paint) : Assembly matrixSplit (pigment matrixL p) (Solve.op p) := by
  intro f x j
  change Complex.ofReal (∑ k, DSS.op (entry p j k) (fun z => f z k.1 k.2) x) = _
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  exact (op_inject (entry p j k) (fun z => f z k.1 k.2)
    Complex.ofRealCLM Complex.ofReal_injective x).symm

def scalarSplit : Splitter (IX → ℂ) :=
  ⟨fun _ => ContinuousLinearMap.id ℝ _, slot, fun _ _ => rfl⟩

def scalarL : ℂ →L[ℝ] Staff :=
  (ContinuousLinearMap.id ℂ ℂ).smulRight (1 : Staff) |>.restrictScalars ℝ

lemma scalar_pigment (p : Symb 4) (j k : IX) :
    pigment scalarL p j k = if j = k then p else 0 := by
  funext z
  change (p z • (1 : Staff)) j k = _
  split <;> rename_i h <;> simp [h]

lemma scalar_assembly (p : Symb 4) :
    Assembly scalarSplit (pigment scalarL p) (DSS.op p) := by
  intro f x j
  rw [Finset.sum_eq_single j]
  · rw [scalar_pigment, ite_eq_left rfl]
    exact congrFun (op_inject p f spread spread_inj x).symm j
  · intro k _ hk
    rw [scalar_pigment, ite_eq_right (Ne.symm hk)]
    simp [DSS.op]
  · simp

lemma scalar_reality {p : Symb 4} {k : ℕ} (hp : realSym p ∧ echoSym k p) :
    Reality k (fun z => scalarL (p z)) := by
  intro a b
  change realSym (pigment scalarL p a b) ∧ echoSym k (pigment scalarL p a b)
  rw [scalar_pigment]
  split
  · exact hp
  · exact ⟨fun _ _ _ => (map_zero _).symm, fun _ _ => rfl⟩

lemma scalar_left (p : Symb 4) : globalLeft scalarL p = scalar p := by
  funext z
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_))
  change _ • (∑ j, nk j (nx j p) z • (1 : Staff)) = _ • (1 : Staff)
  rw [← Finset.sum_smul, smul_smul]

/-! Windowed inputs for witnesses and norm currency. -/

/-- All internal levels (stronger than `Rich` when lifted). -/
def Quick (u : Data) : Prop := ∀ s, VectorScale.Has s u
lemma Quick.summed {u : Data} (hu : Quick u) : Summed u :=
  high_sum (hu 3)

lemma rich_of_quick (hx : Ev (Quick x)) : Rich x :=
  fun s => hx.mono fun h => h s

section samples

variable {κ : ℕ} {f : Met} {φ : SpaceFun}

lemma test_has (hf : Solve.Test κ f) (s : ℝ) : DSS.Has κ s f :=
  (hf s).2.2

def coord (p : IX) : Mat 4 →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj p.2 : X 4 →L[ℝ] ℝ).comp
    (ContinuousLinearMap.proj p.1 : Mat 4 →L[ℝ] X 4)

def encode (u : Met) : Data := fun p => fcr (fun x => coord p (u x))

lemma encode_has {u : Met} (hu : Torus.Has s u) :
    VectorScale.Has s (encode u) :=
  vector_has.mpr fun p => hu.proj (coord p)

lemma encode_norm_sq {u : Met} (hu : Torus.Has s u) :
    VectorScale.norm s (encode u) ^ 2 =
      ∑ p, Torus.hnorm s (fun x => coord p (u x)) ^ 2 := by
  rw [(encode_has hu).pi_norm_sq, tsum_fintype, torR_one]
  simp_rw [fun p => (hu.clm (coord p)).hnorm_real]; rfl

lemma encode_upper {u : Met} (hu : Torus.Has s u) :
    VectorScale.norm s (encode u) ^ 2 ≤
      (∑ p, ‖coord p‖ ^ 2) * Torus.hnorm s u ^ 2 := by
  rw [encode_norm_sq hu, Finset.sum_mul]
  refine Finset.sum_le_sum (fun p _ => ?_)
  rw [← mul_pow]
  exact pow_le_pow_left₀ (Torus.hnorm_nonneg _ _) (hu.bd.clm (coord p)).le _

def unit (p : IX) : ℝ →L[ℝ] Mat 4 :=
  (ContinuousLinearMap.single ℝ (fun _ => X 4) p.1).comp
    (ContinuousLinearMap.single ℝ (fun _ => ℝ) p.2)

lemma sum_unit (x : Mat 4) : ∑ p, unit p (coord p x) = x := by
  funext i j
  change (∑ p : IX, (Pi.single p.1 (Pi.single p.2 (x p.1 p.2)) : Mat 4)) i j = _
  simp [Fintype.sum_prod_type, Pi.single_apply, ite_apply, Finset.sum_ite_irrel]

lemma encode_lower {u : Met} (hu : Torus.Has s u) :
    Torus.hnorm s u ^ 2 ≤ (∑ p, ‖unit p‖ ^ 2) * VectorScale.norm s (encode u) ^ 2 := by
  rw [encode_norm_sq hu]
  refine le_trans ?_ (Finset.sum_mul_sq_le_sq_mul_sq ..)
  have h := Torus.bd_sum (S := Finset.univ) (fun p _ => (hu.clm (coord p)).bd.clm (unit p))
  have he : ∑ p, (fun x => unit p (coord p (u x))) = u := by
    funext x; rw [Finset.sum_apply]; exact sum_unit _
  rw [he] at h
  exact pow_le_pow_left₀ (Torus.hnorm_nonneg _ _) h.le _

abbrev input (φ : SpaceFun) (i : ℤ) (f : Met) : Data :=
  encode (loc φ i f)

lemma input_quick (hf : Solve.Test κ f) (h : Window φ) (i : ℤ) :
    Quick (input φ i f) := fun s => encode_has ((test_has hf s).loc h i)

lemma view_input (hf : Solve.Test κ f) (h : Window φ) (i : ℤ) :
    view (input φ i f) = fun x => spread (loc φ i f x) := by
  funext x p
  have he := ((test_has hf 3).loc h i).clm (Complex.ofRealCLM.comp (coord p))
  exact congrFun (syn_fc he.per he.cont ((input_quick hf h i).summed p)) x

abbrev sample (i : ℤ) (f : Met) : Data := input χBig i f

lemma sample_upper (s : ℝ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {κ : ℕ} {f : Met}, Solve.Test κ f →
      ∑ i ∈ Finset.range κ, VectorScale.norm s (sample i f) ^ 2 ≤ C * Mn κ s f ^ 2 := by
  obtain ⟨B, _, hB⟩ := window_χBig.stripNorm_bound (d := 4) (Mat 4) s
  let D := ∑ p, ‖coord p‖ ^ 2
  have hD : 0 ≤ D := by unfold D; positivity
  refine ⟨D * B^2, by positivity, fun {κ f} hf => ?_⟩
  rw [mul_assoc, ← mul_pow]
  have ht := test_has hf s
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (periodNorm_nonneg _ _) (hB ht.bd) 2) hD)
  rw [periodNorm_sq, Finset.mul_sum]
  exact Finset.sum_le_sum (fun i _ => encode_upper (ht.loc window_χBig i))

lemma input_lower (s : ℝ) : ∃ b : ℝ, 0 < b ∧
    ∀ {κ : ℕ} {f : Met}, Solve.Test κ f →
      b * Mn κ s f ^ 2 ≤
        ∑ i ∈ Finset.range κ, VectorScale.norm s (input χ i f) ^ 2 := by
  let D := ∑ p, ‖unit p‖ ^ 2
  have hD : 0 < D + 1 := by unfold D; positivity
  refine ⟨(D+1)⁻¹, by positivity, fun {κ f} hf => ?_⟩
  rw [inv_mul_le_iff₀ hD, Finset.mul_sum]
  change periodNorm κ (fun i => Torus.hnorm s (loc χ i f)) ^ 2 ≤ _
  rw [periodNorm_sq]
  refine Finset.sum_le_sum (fun i _ => (encode_lower ((test_has hf s).has i)).trans ?_)
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (sq_nonneg _)

lemma run_pane {u : Data} (hu : Summed u) (h : Window φ) (p : IX) :
    run (pane φ).full u p = fc (fun x => Complex.ofReal (roll φ x) * view u x p) := by
  change opM Weyl (fun z => roll φ z.1 • 1) u p = _
  rw [opM_space Weyl (fun x => roll φ x • 1)]
  dsimp only
  rw [Finset.sum_eq_single p]
  · have hc := continuous_roll h.compact h.smooth.continuous
    simpa [view] using
      (fc_mul_syn (integrable_μ
        (show Continuous (fun x => Complex.ofReal (roll φ x)) by fun_prop)) (hu p)).symm
  · intro q _ hq
    simp [Ne.symm hq]
  · simp

lemma pane_sample (hf : Solve.Test κ f) (h : Window φ)
    (hs : ∀ x, φ x ≠ 0 → x ∈ sleeve) (i : ℤ) :
    run (pane φ).full (sample i f) = input φ i f := by
  have he (x : X 4) : roll φ x • loc χBig i f x = loc φ i f x := by
    obtain ⟨j, hj⟩ := (existsUnique_cube x).exists
    rw [← per_roll φ x j, ← per_loc χBig i f x j, ← per_loc φ i f x j]
    rw [roll_cube h hj, window_χBig.loc_apply i _ hj, h.loc_apply i _ hj]
    by_cases hz : φ (x + step j) = 0
    · simp [hz]
    rw [(sleeve_big (hs _ hz)).self_of_nhds, one_smul]
  funext p
  rw [run_pane (input_quick hf window_χBig i).summed h, view_input hf window_χBig i]
  refine congrArg fc (funext fun x => ?_)
  change Complex.ofReal _ * _ = spread (loc φ i f x) p
  rw [← he, map_smul]
  rfl

lemma pane_χ (hf : Solve.Test κ f) (i : ℤ) :
    run (pane χ).full (sample i f) = input χ i f :=
  pane_sample hf window_χ (fun _ h => lapel_sleeve (χ_lapel h)) i

lemma pane_shutter (hf : Solve.Test κ f) (i : ℤ) :
    run (pane shutter).full (sample i f) = input shutter i f :=
  pane_sample hf win_shutter
    (fun _ h => lapel_sleeve (χ_lapel (fun h' => h (by simp [shutter, h'])))) i

end samples

open MeasureTheory
open scoped ComplexConjugate

def zip (u v : IX → ℂ) : ℝ := ∑ p, (conj (u p) * v p).re

lemma zip_comm (u v : IX → ℂ) : zip u v = zip v u := by
  simp [zip, mul_comm]

private lemma pane_component {φ : SpaceFun} (h : Window φ)
    {u v : Data} (hu : High u) (hv : High v) (p : IX) :
    ((torR 4 1).pair (u p) (run (pane φ).full v p)).re =
      ∫ x, roll φ x * (conj (view u x p) * view v x p).re ∂μ 4 := by
  have hs := (vector_has.mp hu p).conjD.tor_summable (by norm_num)
  let f := fun x => Complex.ofReal (roll φ x) * view v x p
  have hf : Continuous f := by
    have hr := continuous_roll h.compact h.smooth.continuous
    have hc := continuous_syn (high_sum hv p)
    unfold f view; fun_prop
  rw [run_pane (high_sum hv) h]
  have he : (torR 4 1).pair (u p) (fc f) = Torus.pair (fc f) (conjD (u p)) := by
    change (∑' k, conj (u p k) * fc f k) = _
    simp [Torus.pair, conjD, mul_comm]
  change ((torR 4 1).pair _ (fc f)).re = _
  rw [he, pair_fc (integrable_μ hf) hs]
  refine (integral_re (integrable_μ (hf.mul (continuous_syn hs)))).symm.trans ?_
  rw [syn_conjD]
  congr 1; funext x
  change (Complex.ofReal _ * _ * conj (view u x p)).re = _
  rw [mul_assoc, Complex.re_ofReal_mul, mul_comm _ (conj _)]

lemma pane_inner {φ : SpaceFun} (h : Window φ)
    {u v : Data} (hu : High u) (hv : High v) :
    innerR u (run (pane φ).full v) =
      cvol 4 * ∫ x, φ x * zip (view u x) (view v x) := by
  have h0 := hu.lower (show (0 : ℝ) ≤ 3 by norm_num)
  have h1 : VectorScale.Has (-0) (run (pane φ).full v) := by
    have he : VectorScale.Has (3-0) (run (pane φ).full v) :=
      Ev.const_iff.mp ((expansion_pane std h).full.opM_has Weyl (Ev.all hv))
    exact he.lower (by norm_num)
  unfold innerR
  rw [h0.pair_pi h1, tsum_fintype, Complex.re_sum]
  have hi (p : IX) : Integrable (fun x =>
      roll φ x * (conj (view u x p) * view v x p).re) (μ 4) := by
    have hu := continuous_syn (high_sum hu p)
    have hv := continuous_syn (high_sum hv p)
    have hr := continuous_roll h.compact h.smooth.continuous
    apply integrable_μ; unfold view; fun_prop
  simp_rw [pane_component h hu hv]
  rw [← integral_finsetSum _ (fun p _ => hi p), integral_μ, smul_eq_mul]
  congr 1
  rw [← integral_indicator (measurableSet_cube _)]
  congr 1; funext x
  by_cases hx : x ∈ cube 4
  · rw [indicator_of_mem hx, ← Finset.mul_sum, roll_cube h hx]
    rfl
  · have he : φ x = 0 := by
      by_contra h'
      exact hx (h.in_cube (subset_tsupport _ h'))
    rw [indicator_of_notMem hx, he, zero_mul]

/-! Localize the global pairing. -/

/-- Reproduction, image regularity and additivity, uniformly for internally Quick inputs. -/
structure Snapshot (k : ℕ) (ℓ : ℕ) (F : Met → Met) (w : Book) : Prop where
  le : ℓ ≤ 6
  echo : EchoFull k w
  image (i : ℤ) {u : Data} (hu : Quick u) :
    High (run (w i).full u) ∧ Here ℓ i (w i).full F u
  add (i : ℤ) {u v : Data} (hu : Quick u) (hv : Quick v) :
    run (w i).full (u+v) = run (w i).full u + run (w i).full v

lemma Local.snapshot (h : Local r k ℓ m c F A w) (hl : ℓ ≤ 6) :
    Ev (Snapshot k ℓ F w) := by
  have h₁ : Ev (∀ (i : ℤ) (u : Data), Quick u →
      High (run (w i).full u) ∧ Here ℓ i (w i).full F u) := by
    simp only [Ev.forall_iff, Ev.imp_iff]
    intro i u hu
    have hu := rich_of_quick hu
    exact (hu.run' (h.expand i).full 3).and (h.here i hu)
  have h₂ : Ev (∀ (i : ℤ) (u v : Data), Quick u → Quick v →
      run (w i).full (u+v) = run (w i).full u + run (w i).full v) := by
    simp only [Ev.forall_iff, Ev.imp_iff]
    exact fun i _ _ hu hv =>
      (h.expand i).full.opM_add Weyl (rich_of_quick hu 0) (rich_of_quick hv 0)
  evt [h.echo, h₁, h₂] with he hv ha
  exact ⟨hl, he, hv, ha⟩

namespace Snapshot

variable {κ : ℕ} {H : Met → Met} {W : Book} {f : Met}

lemma radius (hl : ℓ ≤ 6) : reach ℓ ≤ 0.018 :=
  (reach_mono hl).trans (by norm_num [reach])

lemma near (hl : ℓ ≤ 6) {x y : X 4} (hx : x ∈ sleeve) (hy : len (y-x) ≤ reach ℓ) :
    y ∈ cube 4 ∧ χBig y = 1 := by
  have hz : y ∈ zone 0 := zone_step (sleeve_zone hl hx) hy
  exact ⟨zone_cube hz, (χBig_one (zone_annulus hz)).self_of_nhds⟩

lemma zoom_zoom (i j : ℤ) (x : X 4) :
    zoom i (zoom j x) = zoom (i+j) x := by
  simp [zoom, smul_smul, zpow_add₀ (show (2 : ℝ) ≠ 0 by norm_num)]

lemma unzoom (i : ℤ) (x : X 4) : zoom (-i) (zoom i x) = x := by
  rw [zoom_zoom, neg_add_cancel]; simp [zoom]

lemma rezoom (i : ℤ) (x : X 4) : zoom i (zoom (-i) x) = x := by
  rw [zoom_zoom, add_neg_cancel]; simp [zoom]

def piece (i : ℤ) (f : Met) : Met :=
  fun y => shutter (zoom (-i) y) • f y

private lemma covers {y : X 4} (h : y ≠ 0) :
    ∃ (j : ℤ) (x : X 4), len x ∈ Icc (1/2) 2 ∧ y = zoom j x := by
  obtain ⟨j, hj⟩ := exists_patch_χ h
  change _ ≤ χ (zoom j y) at hj
  exact ⟨-j, _, χ_range (ne_of_gt (lt_of_lt_of_le (by norm_num) hj)), (unzoom _ _).symm⟩

private lemma near_piece (hl : ℓ ≤ 6) {x y : X 4} (hx : len x ∈ Icc (1/2) 2)
    (hy : len (y-x) ≤ reach ℓ) (j i : ℤ)
    (hs : χ (zoom (-i) (zoom j y)) ≠ 0) :
    zoom (-i) (zoom j x) ∈ lapel := by
  obtain ⟨ha, hb⟩ := hx
  obtain ⟨h₁, h₂⟩ := abs_le.mp ((abs_len_sub_len_le _ _).trans (hy.trans (radius hl)))
  rw [zoom_zoom] at hs ⊢
  have hk := χ_range hs
  rw [zoom_len] at hk
  constructor
  · rw [zoom_len]
    linarith only [hk.1, mul_le_mul_of_nonneg_left
      (show 0.9 * len y ≤ len x by linarith only [ha, h₂])
      (show 0 ≤ (2 : ℝ)^(-i+j) by positivity)]
  · rw [zoom_len]
    linarith only [hk.2, mul_le_mul_of_nonneg_left
      (show len x ≤ 1.05 * len y by linarith only [ha, h₁])
      (show 0 ≤ (2 : ℝ)^(-i+j) by positivity)]

private lemma pocket {x : X 4} (hx : len x ∈ Icc (1/2) 2) : x ∈ sleeve :=
  Icc_subset_Icc (by norm_num) (by norm_num) hx

private lemma quick_zero : Quick 0 := fun _ => VectorScale.has_zero _

-- A propagated shutter term still vanishes outside the lapel. Use
-- arbitrary-patch reproduction on zero torus input.

lemma piece_zero (h : Snapshot κ ℓ H W) (i : ℤ) {y : X 4} (hy : y ≠ 0)
    (hx : zoom (-i) y ∉ lapel) : H (piece i f) y = 0 := by
  obtain ⟨j, x, hx', rfl⟩ := covers hy
  have hv := (h.image j quick_zero).2 x (sleeve_zone h.le (pocket hx')) (piece i f) (by
    intro z hz
    have he : χ (zoom (-i) (zoom j z)) = 0 :=
      not_ne_iff.mp (fun hs => hx (near_piece h.le hx' hz j i hs))
    change view 0 z = spread (shutter (zoom (-i) (zoom j z)) • _)
    simp [shutter, he, view_zero])
  rw [run_zero, view_zero, Pi.zero_apply] at hv
  exact spread_inj (hv.symm.trans (map_zero _).symm)

/-- Aggregate patch inputs and their output values at one point. -/
private lemma combine (h : Snapshot κ ℓ H W) (j : ℤ) {x : X 4} (hx : x ∈ sleeve)
    (hf : Solve.Test κ f) (s : Finset ℤ) :
    ∃ u : Data, Quick u ∧
      (∀ z, len (z-x) ≤ reach ℓ →
        view u z = spread (∑ i ∈ s, piece i f (zoom j z))) ∧
      view (run (W j).full u) x = spread (∑ i ∈ s, H (piece i f) (zoom j x)) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0, quick_zero, by simp [view_zero], by simp [run_zero, view_zero]⟩
  | @insert i s hi ih =>
    obtain ⟨u, hu, he, he'⟩ := ih
    let φ := fun z => χBig z * shutter (zoom (-i) (zoom j z))
    have hw : Window φ := window_χBig.mul_right (fun z _ => by
      apply win_shutter.smooth.contDiffAt.comp z
      unfold zoom; fun_prop)
    let v := input φ j f
    have hv : Quick v := input_quick hf hw _
    have he₂ (z : X 4) (hz : len (z-x) ≤ reach ℓ) :
        view v z = spread (piece i f (zoom j z)) := by
      obtain ⟨hc, hb⟩ := near h.le hx hz
      unfold v
      rw [view_input hf hw _]
      dsimp only; rw [hw.loc_apply _ _ hc]
      dsimp only [φ]; rw [hb, one_mul]; rfl
    have he₂' := (h.image j hv).2 x (sleeve_zone h.le hx) (piece i f) he₂
    refine ⟨v+u, fun t => (hv t).add (hu t), ?_, ?_⟩
    · intro z hz
      rw [view_add hv.summed hu.summed, Pi.add_apply, he₂ z hz, he z hz,
        Finset.sum_insert hi, map_add]
    · rw [h.add j hv hu, view_add (high_sum (h.image j hv).1) (high_sum (h.image j hu).1),
        Pi.add_apply, he₂', he', Finset.sum_insert hi, map_add]; rfl

-- Apply the operator to the partition of unity *inside* one patch.

lemma decompose (h : Snapshot κ ℓ H W) (hf : Solve.Test κ f)
    {y : X 4} (hy : y ≠ 0) :
    ∃ s : Finset ℤ, (∀ i ∉ s, H (piece i f) y = 0) ∧
      H f y = ∑ i ∈ s, H (piece i f) y := by
  obtain ⟨j, x, hx, rfl⟩ := covers hy
  have hs := (window_χBig.finite (zoom j x)).preimage
    (show InjOn (fun i : ℤ => -i) _ from neg_injective.injOn)
  let s := hs.toFinset
  have off (i : ℤ) (hi : i ∉ s) : zoom (-i) (zoom j x) ∉ lapel :=
    fun hz => hi (hs.mem_toFinset.mpr (show χBig (zoom (-i) (zoom j x)) ≠ 0 by
      rw [(sleeve_big (lapel_sleeve hz)).self_of_nhds]; norm_num))
  obtain ⟨u, hu, he, he'⟩ := h.combine j (pocket hx) hf s
  refine ⟨s, fun i hi => h.piece_zero i hy (off i hi), spread_inj (Eq.trans ?_ he')⟩
  symm
  apply (h.image j hu).2 x (sleeve_zone h.le (pocket hx)) f
  intro z hz
  rw [he z hz]
  have hb := (near h.le (pocket hx) hz).2
  have hz' : zoom j z ≠ 0 := smul_ne_zero (by positivity)
    (fun h => by rw [h, window_χBig.zero] at hb; exact zero_ne_one hb)
  have hone : ∑' i, shutter (zoom (-i) (zoom j z)) = 1 :=
    ((Equiv.neg ℤ).tsum_eq (fun i => patch i χ (zoom j z) ^ 2)).trans (sum_patch_χ_sq hz')
  rw [tsum_eq_sum (s := s)] at hone
  · unfold piece
    rw [← Finset.sum_smul, hone, one_smul]; rfl
  · intro i hi
    have he : χ (zoom (-i) (zoom j z)) = 0 :=
      not_ne_iff.mp (fun hχ => off i hi (near_piece h.le hx hz j i hχ))
    simp [shutter, he]

def preview (W : Book) (i : ℤ) (f : Met) : Data :=
  run (W i).full (sample i f)

def vignette (W : Book) (i : ℤ) (f : Met) : Data :=
  run (W i).full (input shutter i f)

lemma preview_high (h : Snapshot κ ℓ H W) (hf : Solve.Test κ f) (i : ℤ) :
    High (preview W i f) :=
  (h.image i (input_quick hf window_χBig i)).1

lemma vignette_high (h : Snapshot κ ℓ H W) (hf : Solve.Test κ f) (i : ℤ) :
    High (vignette W i f) :=
  (h.image i (input_quick hf win_shutter i)).1

lemma preview_eq (h : Snapshot κ ℓ H W) (hf : Solve.Test κ f) (i : ℤ)
    {x : X 4} (hx : x ∈ sleeve) :
    view (preview W i f) x = spread (H f (zoom i x)) := by
  apply (h.image i (input_quick hf window_χBig i)).2 x (sleeve_zone h.le hx) f
  intro y hy
  obtain ⟨hc, hb⟩ := near h.le hx hy
  simp only [view_input hf window_χBig, window_χBig.loc_apply _ _ hc, hb, one_smul]

lemma vignette_eq (h : Snapshot κ ℓ H W) (hf : Solve.Test κ f) (i : ℤ)
    {x : X 4} (hx : x ∈ sleeve) :
    view (vignette W i f) x = spread (H (piece i f) (zoom i x)) := by
  apply (h.image i (input_quick hf win_shutter i)).2 x (sleeve_zone h.le hx) (piece i f)
  intro y hy
  have hc := (near h.le hx hy).1
  simp only [view_input hf win_shutter, win_shutter.loc_apply _ _ hc]
  change _ = spread (shutter (zoom (-i) (zoom i y)) • _)
  rw [unzoom]; rfl

-- Density by term, still localized; its sum integrates over a DSS period.

private def signal (W V : Book) (f : Met) (i : ℤ) (x : X 4) :=
  len x ^ 4 * volumePane x *
    zip (view (preview W i f) x) (view (vignette V i f) x)

private lemma zip_spread (a b : Mat 4) :
    zip (spread a) (spread b) = ∑ i, ∑ j, a i j * b i j := by
  change (∑ p : IX, (conj (a p.1 p.2 : ℂ) * (b p.1 p.2 : ℂ)).re) = _
  simp [Fintype.sum_prod_type]

variable {V : Book} {J : Met → Met}

private lemma signal_eq (h : Snapshot κ ℓ H W) (k : Snapshot κ ℓ' J V)
    (hf : Solve.Test κ f) {y : X 4} (hy : y ≠ 0) (i : ℤ) :
    signal W V f i (zoom (-i) y) = ∑ a, ∑ b, H f y a b * J (piece i f) y a b := by
  unfold signal
  by_cases hs : zoom (-i) y ∈ sleeve
  · rw [h.preview_eq hf i hs, k.vignette_eq hf i hs, rezoom, zip_spread]
    by_cases hl : zoom (-i) y ∈ lapel
    · rw [(volume_density hl).self_of_nhds, density, mul_inv_cancel₀
        (pow_ne_zero _ (sleeve_pos hs).ne'), one_mul]
    · rw [k.piece_zero i hy hl]
      simp
  · have hz : volumePane (zoom (-i) y) = 0 := not_ne_iff.mp
      (fun h => hs (volume_supp (subset_tsupport _ h)))
    rw [hz, k.piece_zero i hy (fun hl => hs (lapel_sleeve hl))]
    simp

private lemma signal_pair (h : Snapshot κ ℓ H W) (k : Snapshot κ ℓ' J V)
    (hf : Solve.Test κ f) {y : X 4} (hy : y ≠ 0) :
    ∑ a, ∑ b, H f y a b * J f y a b = ∑' i, signal W V f i (zoom (-i) y) := by
  obtain ⟨s, hz, he⟩ := k.decompose hf hy
  simp_rw [signal_eq h k hf hy]
  rw [tsum_eq_sum (s := s)]
  · rw [he]
    simp only [Finset.sum_apply, Finset.mul_sum]
    rw [Finset.sum_comm (s := s)]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  · intro i hi
    simp [hz i hi]

lemma pair_identity (h : Snapshot κ ℓ H W) (k : Snapshot κ ℓ' J V)
    (hf : Solve.Test κ f) :
    cvol 4 * Solve.pair κ (H f) (J f) =
      ∑ i ∈ Finset.range κ, innerR (preview W i f)
        (run (pane volumePane).full (vignette V i f)) := by
  unfold Solve.pair
  rw [periodIntegral_identity _ _ (signal W V f) _ _ _ (fun _ => signal_pair h k hf)]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [pane_inner window_volume (h.preview_high hf i) (k.vignette_high hf i)]
    congr 2
    funext x
    unfold signal
    by_cases hx : x = 0
    · simp [hx, window_volume.zero]
    rw [smul_eq_mul, ← mul_assoc, inv_mul_cancel_left₀ (pow_ne_zero _ (len_pos.mpr hx).ne')]
  · intro i
    unfold signal zip
    have h₁ := view_cont (high_sum (h.preview_high hf i))
    have h₂ := view_cont (high_sum (k.vignette_high hf i))
    have h₃ := window_volume.smooth.continuous
    fun_prop
  · intro i x hx
    have hn : volumePane x ≠ 0 := fun he => hx (by simp [signal, he])
    exact Icc_subset_Icc (by norm_num) (by norm_num)
      (volume_supp (subset_tsupport _ hn))
  · intro i
    funext x
    have he (φ) : loc φ (i + κ) f = loc φ i f := (test_has hf 0).per.loc_periodic φ i
    simp only [signal, preview, vignette, h.echo i, k.echo i, sample, input, he]

lemma pair_identity' (h : Snapshot κ ℓ H W) (k : Snapshot κ ℓ' J V)
    (hf : Solve.Test κ f) :
    cvol 4 * Solve.pair κ (H f) (J f) =
      ∑ i ∈ Finset.range κ, innerR (vignette W i f)
        (run (pane volumePane).full (preview V i f)) := by
  rw [show Solve.pair κ (H f) (J f) = Solve.pair κ (J f) (H f) by simp [Solve.pair, mul_comm],
    k.pair_identity h hf]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pane_inner window_volume (k.preview_high hf i) (h.vignette_high hf i),
    pane_inner window_volume (h.vignette_high hf i) (k.preview_high hf i)]
  simp_rw [zip_comm (view (preview V i f) _)]

end Snapshot

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Solve.InkCal
