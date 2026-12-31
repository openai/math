module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Final.WingsSpec
import OAI.MathematicalPhysics.NewtonianGravity.Two.Final.Detect.Graph
import OAI.MathematicalPhysics.NewtonianGravity.AutoDiff.CConvRules.AutoCConv
import OAI.MathematicalPhysics.NewtonianGravity.Analytic
import OAI.MathematicalPhysics.NewtonianGravity.Compactness
import OAI.MathematicalPhysics.NewtonianGravity.VectorTactic.Vector
import OAI.MathematicalPhysics.NewtonianGravity.Symp.Basic
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Final.Detect.Depth

open Filter Set Metric
open scoped Topology ContDiff FastNormed FastBox

set_option maxSynthPendingDepth 3

variable {d : ℕ}

section

open scoped FastBoxCLM

variable {P : Plant d} {k N C : ℕ}

/-! ### Accuracy -/

def Decays (P : Plant d) := Tendsto P.τ atTop (𝓝 0)

theorem decay (hv : P.Valid k N C) : Decays P :=
  tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt
    (one_lt_pow₀ one_lt_two hv.radix.ne'))

theorem Decays.pow {m : ℕ} (h : Decays P) (hm : m ≠ 0) :
    Tendsto (fun i => P.τ i ^ m) atTop (𝓝 0) := by
  simpa [hm] using Tendsto.pow h m

variable {E F : Type} [FastBox E] [FastBox F]

/-- Tracking to within `o(τ³)`. -/
structure Tracks (P : Plant d) (k : ℕ) (x : E) (f : ℕ → E → F) (g : E → F) : Prop where
  conv : CConv k atTop x f g
  error : CConv k atTop x (fun i y => (P.τ i ^ 3)⁻¹ • (f i y - g y)) (fun _ => 0)

section

variable {x : E} {f : ℕ → E → F} {g : E → F}

theorem tracks (h : Decays P) (hn : 4 ≤ N) (hg : ContDiffAt ℝ k g x)
    (he : CEst k atTop (fun _ => x) 1 (fun i => f i - g) (fun i => P.τ i ^ N)) :
    Tracks P k x f g := by
  refine ⟨he.cConv_sub hg (h.pow (by omega)), ?_⟩
  let w i := (P.τ i ^ 3)⁻¹
  have c : CEst k atTop (fun _ => x) 1 (fun i _ => w i) w :=
    CEst.const (.of_forall fun _ => zero_lt_one) (Asymptotics.isBigO_refl _ _)
  refine (c.smul he).cConv_zero ((h.pow (show N-3 ≠ 0 by omega)).congr fun i => ?_)
  exact pow_sub₀ _ (P.τ_pos i).ne' (show 3 ≤ N by omega) |>.trans (mul_comm _ _)

theorem Tracks.smul {a : ℕ → E → ℝ} {b : E → ℝ}
    (ha : Tracks P k x a b) (hf : Tracks P k x f g) :
    Tracks P k x (fun i y => a i y • f i y) (fun y => b y • g y) := by
  have cb : CConv k atTop x (fun _ : ℕ => b) b :=
    cConv_fixed (ha.conv.eventually.mono fun _ h => h.contDiffAt)
  refine ⟨ha.conv.smul hf.conv,
    ((ha.error.smul hf.conv).add (cb.smul hf.error)).congr ?_ ?_⟩
  · exact .of_forall fun _ => by vector
  · simp

end

variable {J : Join d} {D : Draw d} {p : Param} {u : PC d} {L : Legs d}

/-- Setup for taking measurements. -/
structure Ready (P : Plant d) (k N C : ℕ) (J : Join d) (D : Draw d) (p : Param) : Prop where
  valid : P.Valid k N C
  two : 2 ≤ k
  power : 4 ≤ N
  join : J.At P k p
  draw : D.Valid P k N J p

theorem Ready.two' (h : Ready P k N C J D p) : (2 : ℕ∞ω) ≤ k := by
  exact_mod_cast h.two

def raw (D : Draw d) (L : Legs d) := D.X (mask L)

def loaded (P : Plant d) (D : Draw d) (L : Legs d) (i : ℕ) (z : Loc d) :=
  P.factor i z.1 • raw D L i z

def loaded₀ (P : Plant d) (J : Join d) (z : Loc d) :=
  P.χ z.1 • J.X z

theorem ordinary (h : Ready P k N C J D p) (L : Legs d) :
    Tracks P k (p, 0) (raw D L) J.X :=
  tracks (decay h.valid) h.power (h.join.cd.of_le le_self_add) (h.draw.rate _)

theorem weighted (h : Ready P k N C J D p) (L : Legs d) :
    Tracks P k (p, 0) (loaded P D L) (loaded₀ P J) := by
  have hp := interior_subset h.join.cross.params
  have ht : Tracks P k p P.factor P.χ :=
    tracks (decay h.valid) h.power (h.valid.scale.limit p hp).2.contDiffAt
      ((h.valid.scale.rate.reindex (a := fun i => (i, p))
        (tendsto_wide.mpr ⟨tendsto_top, .of_forall fun _ => hp⟩)).cEst k)
  have cx : Tracks P k (p, (0 : PC d)) (fun i z => P.factor i z.1) (fun z => P.χ z.1) := by
    have fy : CConv k atTop (p, (0 : PC d)) (fun _ : ℕ => Prod.fst) Prod.fst := by cd
    exact ⟨fy.post ht.conv, fy.post ht.error⟩
  exact cx.smul (ordinary h L)

/-- Rescale the wide arguments. -/
def zoom (P : Plant d) (i : ℕ) (z : Loc d) : Loc d := (z.1, P.τ i ^ 3 • z.2)

theorem Decays.zoom_conv (h : Decays P) (z : Loc d) (n : ℕ∞ω) :
    CConv n atTop z (zoom P) (fun z => (z.1, 0)) := by
  unfold zoom
  cd [h.pow (show 3 ≠ 0 by decide)]
  simp

theorem Ready.read (h : Ready P k N C J D p) (L : Legs d) (u : PC d) :
    CConv k atTop (p, u) (D.read P L) (fun z => J.X (z.1, 0)) :=
  ((decay h.valid).zoom_conv _ _).post (ordinary h L).conv

variable {i : ℕ} {z : Loc d}

theorem diff_zoom {f : Loc d → F} (hf : ContDiffAt ℝ 1 f (zoom P i z))
    (v : Param) :
    fderiv ℝ (fun w => f (zoom P i w)) z (v, 0) =
      fderiv ℝ f (zoom P i z) (v, 0) := by
  unfold zoom at hf ⊢; fd lhs [hf]; rw [smul_zero]

theorem variation_eq (h : Ready P k N C J D p) (L : Legs d) (u : PC d) :
    ∀ᶠ w in atTop ×ˢ 𝓝 (p, u), ∀ v,
      D.variation P L w.1 w.2 v =
        fderiv ℝ (raw D L w.1) (zoom P w.1 w.2) (v, 0) := by
  have t := (decay h.valid).zoom_conv (p, u) 0
  filter_upwards [(tendsto_fst.prodMk t.tendsto).eventually
    (ordinary h L).conv.eventually_contDiffAt] with w hw v
  exact diff_zoom (hw.of_le (le_trans (by decide) h.two')) v

theorem weighted_eq (h : Ready P k N C J D p) (L : Legs d) (u : PC d) :
    ∀ᶠ w in atTop ×ˢ 𝓝 (p, u), D.weighted P L w.1 w.2 =
      fderiv ℝ (loaded P D L w.1) (zoom P w.1 w.2) (ej, 0) := by
  have t := (decay h.valid).zoom_conv (p, u) 0
  filter_upwards [(tendsto_fst.prodMk t.tendsto).eventually
    (weighted h L).conv.eventually_contDiffAt] with w hw
  exact diff_zoom (hw.of_le (le_trans (by decide) h.two')) ej

theorem weighted_conv (h : Ready P k N C J D p) (L : Legs d) (u : PC d) :
    CConv k.pred atTop (p, u) (D.weighted P L)
      (fun z => fderiv ℝ (loaded₀ P J) (z.1, 0) (ej, 0)) := by
  have ck : (k.pred : ℕ∞ω) + 1 ≤ k := by
    exact_mod_cast (show k.pred + 1 ≤ k by rw [Nat.pred_eq_sub_one]; have := h.two; omega)
  have t := (decay h.valid).zoom_conv (p, u) k.pred
  exact ((t.post ((weighted h L).conv.fderiv ck)).clm_apply
    (by cd : CConv k.pred _ _ (fun _ _ => (ej, (0 : PC d))) (fun _ => _))).congr
      (weighted_eq h L u) (.refl _ _)

/-! ### Identities on a finite graph -/

-- Coordinate and signed coordinate.
def row (a : Axis d) : PC d →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj a.2).comp (side a.1)

def sign : Axis d → PC d →L[ℝ] ℝ
  | (false, k) => row (false, k)
  | (true, k) => -row (true, k)

theorem signed_sign (a : Axis d) (x : PC d) : signed a x = sign a x := by
  rcases a with ⟨_|_, _⟩ <;> rfl

-- Pairing narrow components against wide displacements.
def dot (x : Rn d) : Rn d →L[ℝ] ℝ :=
  (Prim.bil 0 (0, x)).comp (.inl ℝ _ _)

theorem bil_zero (z v : PC d) : Prim.bil 0 z v = z.2 ⬝ᵥ v.1 := by
  simp [Prim.bil_apply, dotProduct]

theorem unit_pair (x : PC d) (a : Axis d) :
    x.1 ⬝ᵥ (unit a).1 - x.2 ⬝ᵥ (unit a).2 = sign a x := by
  rcases a with ⟨_|_, k⟩ <;> simp [unit, eQ, eP, sign, row, side, dotProduct_single]

-- Actual endpoints of the call on a graph, when the nominal
-- legs are translations.
def loc (D : Draw d) (P : Plant d) (L : Legs d) (i : ℕ) (b : Bool)
    (z : Loc d) : PC d :=
  (side b z.2, P.τ i • side b (D.read P L i z)) + offset L b

theorem place (ht : Translations L) (b : Bool) (z : Loc d) :
    D.place P L b i z = (z.1, loc D P L i b z) := by
  unfold Draw.place Wing.seat loc offset
  cases e : L b with
  | none => dsimp; rw [add_zero]; rfl
  | some t => exact Prod.ext rfl (ht b t e _)

def delta (D : Draw d) (P : Plant d) (L : Legs d) (i : ℕ) (b : Bool)
    (z w : Loc d) : PC d :=
  (side b w.2, P.τ i • side b (fderiv ℝ (D.read P L i) z w))

structure Frame (D : Draw d) (P : Plant d) (J : Join d) (L : Legs d)
    (i : ℕ) (z : Loc d) : Prop where
  smooth : ContDiffAt ℝ 2 (D.read P L i) z
  trans : Translations L
  reg : (call P J L i).Reg (P.gauge i) (P.gauge i) (z.1, loc D P L i false z)
  graph : ∀ᶠ y in 𝓝 z, (call P J L i).f (y.1, loc D P L i false y) = loc D P L i true y

theorem fatten {G : ℕ × E → Prop} {x : E}
    (h : ∀ᶠ w in atTop ×ˢ 𝓝 x, G w) :
    ∀ᶠ w in atTop ×ˢ 𝓝 x, ∀ᶠ y in 𝓝 w.2, G (w.1, y) := by
  obtain ⟨_, ha, _, hb, sub⟩ := mem_prod_iff.mp h
  filter_upwards [tendsto_fst.eventually ha,
    tendsto_snd.eventually (eventually_eventually_nhds.mpr hb)]
    with w hw hy
  exact hy.mono fun _ hy => sub ⟨hw, hy⟩

theorem frames (h : Ready P k N C J D p)
    (hf : Fits P L u) (ht : Translations L) :
    ∀ᶠ w in atTop ×ˢ 𝓝 (p, u), Frame D P J L w.1 w.2 := by
  have hg := h.draw.agrees L u hf
  simp only [place ht] at hg
  filter_upwards [fatten hg, (h.read L u).eventually_contDiffAt] with w eq hc
  exact ⟨hc.of_le h.two', ht, eq.self_of_nhds.1,
    eq.mono fun _ hy => congrArg Prod.snd hy.2⟩

theorem Frame.cd (h : Frame D P J L i z) (b : Bool) :
    ContDiffAt ℝ 2 (loc D P L i b) z := by unfold loc; cd [h.smooth]

theorem Frame.dk (h : Frame D P J L i z) :
    AnalyticAt ℝ (P.S i) z.1 := h.reg.source.2

theorem Frame.delta_eq (h : Frame D P J L i z) (b : Bool) (w) :
    fderiv ℝ (loc D P L i b) z w = delta D P L i b z w := by
  unfold loc; fd [h.smooth]; rfl

theorem Frame.push (h : Frame D P J L i z) (w : Loc d) :
    fderiv ℝ (call P J L i).f (z.1, loc D P L i false z)
      (w.1, delta D P L i false z w) = delta D P L i true z w := by
  have dh := AutoDiff.diffEq ℝ h.graph w
  fd lhs [h.reg.analytic_f, h.cd false] at dh
  simpa only [h.delta_eq] using dh

/-! ### Yaw via the action -/

theorem exact_lift {A : Arr d} {s : Prim d} {x : Loc d}
    (hr : A.Reg s s x) (t : ℝ) (u : PC d) :
    fderiv ℝ A.K x (t • ej, u) =
      s.beta (A.eval x) (fderiv ℝ A.f x (t • ej, u)) - s.beta x u - t * A.yaw s x := by
  unfold Arr.yaw
  vector [hr.exact_nhds.self_of_nhds u]

def shift (L : Legs d) : PC d →L[ℝ] ℝ :=
  (dot (offset L false).2).comp (side false) - (dot (offset L true).2).comp (side true)

theorem shift_eq (u : PC d) :
    shift L u = (offset L false).2 ⬝ᵥ u.1 - (offset L true).2 ⬝ᵥ u.2 := by
  simp only [shift, sub_apply, dot, ContinuousLinearMap.comp_apply,
    bil_zero]
  rfl

-- Primitive contribution of a single end.
theorem beta_loc (w : Loc d) (b : Bool) :
    (P.gauge i).beta (z.1, loc D P L i b z) (delta D P L i b z w) =
      P.S i z.1 *
        (P.τ i * (side b (D.read P L i z) ⬝ᵥ side b w.2) +
         (offset L b).2 ⬝ᵥ side b w.2) := by
  change _ * (Prim.bil 0 _ _) = _
  rw [bil_zero]
  dsimp only [loc, delta, Prod.snd_add]
  rw [add_dotProduct, smul_dotProduct]
  rfl

-- Action including corrections for nominal translations.
def action (D : Draw d) (P : Plant d) (J : Join d) (L : Legs d) (i : ℕ)
    (z : Loc d) :=
  (call P J L i).K (z.1, loc D P L i false z) + P.S i z.1 * shift L z.2

theorem Frame.action_cd (h : Frame D P J L i z) :
    ContDiffAt ℝ 2 (action D P J L i) z := by
  unfold action; cd [h.reg.analytic_K, h.cd false, h.dk]

theorem Frame.law (h : Frame D P J L i z) (t : ℝ) (u : PC d) :
    fderiv ℝ (action D P J L i) z (t • ej, u) =
      -(t * D.yaw P J L i z) -
        P.S i z.1 * P.τ i *
          ((D.read P L i z).1 ⬝ᵥ u.1 - (D.read P L i z).2 ⬝ᵥ u.2) := by
  unfold action; fd [h.reg.analytic_K, h.cd false, h.dk]
  unfold Draw.yaw
  have ev : (call P J L i).eval (z.1, loc D P L i false z) =
      (z.1, loc D P L i true z) := Prod.ext rfl h.graph.self_of_nhds
  rw [place h.trans, h.delta_eq, exact_lift h.reg, h.push (t • ej, u), ev,
    beta_loc, beta_loc, shift_eq, shift_eq, map_smul]
  dsimp [side]
  ring

theorem yaw_eq (h : ∀ᶠ y in 𝓝 z, Frame D P J L i y) (a : Axis d) :
    D.yawSlope P J L i z a = P.τ i ^ 3 * signed a (D.weighted P L i z) := by
  let K := action D P J L i
  let V (y : Loc d) := P.factor i y.1 • D.read P L i y
  have h₀ := h.self_of_nhds
  have cK : ContDiffAt ℝ 2 K z := h₀.action_cd
  have cV : ContDiffAt ℝ 2 V z := by
    unfold V Stage.factor; cd [h₀.dk, h₀.smooth]
  have spin : D.yaw P J L i =ᶠ[𝓝 z] fun y => -(fderiv ℝ K y (ej, 0)) := by
    filter_upwards [h] with y hy
    simpa [K] using (congrArg Neg.neg (hy.law 1 0)).symm
  have wide : (fun y => -(fderiv ℝ K y (0, unit a))) =ᶠ[𝓝 z]
      fun y => P.τ i ^ 3 * sign a (V y) := by
    filter_upwards [h] with y hy
    have e := hy.law 0 (unit a)
    rw [zero_smul, zero_mul, neg_zero, zero_sub, unit_pair] at e
    unfold K V Stage.factor
    rw [e, neg_neg, map_smul, smul_eq_mul]
    have := P.τ_pos i
    field_simp
  have eq := AutoDiff.diffEq ℝ wide (ej, 0)
  fd [cK, cV] at eq
  rw [signed_sign, Draw.yawSlope, spin.fderiv_eq]
  fd [cK]
  rw [(cK.isSymmSndFDerivAt (by simp)).eq]
  exact eq

/-- The yaw variation identity and bounds. -/
public theorem gauge (hv : P.Valid k N C) (hk : 2 ≤ k) (hn : 4 ≤ N) :
    Gauge P k N := by
  intro J p hj D hd L u hf ht
  have h : Ready P k N C J D p := ⟨hv, hk, hn, hj, hd⟩
  exact ⟨(fatten (frames h hf ht)).mono fun _ hw => yaw_eq hw, weighted_conv h L u⟩

/-! ### Direct readings

For a narrow graph in root units with derivative `M`,
let `b = M (v,0)` be the narrow responses to the parameter
displacement `v`. The *direct* response — output displacement
at fixed input — in root units is the `(u,t)` satisfying
`(0,t) - M (0,0,u) = b`. Indeed, changing the receiving wide by `u`
anywhere on the graph moves the two narrows by `M (0,0,u)`; we
want the first narrow to remain fixed and the second to move by `t`.
-/

-- Conversion from direct to narrow.
def convert (M : Loc d →L[ℝ] PC d) : PC d →L[ℝ] PC d :=
  (.comp (.inr ℝ _ _) (side true)) -
    M.comp (.comp (.inr ℝ _ _) (.comp (.inr ℝ _ _) (side false)))

theorem convertible {X : Loc d → PC d}
    (hc : ContDiffAt ℝ 2 X z) (ht : Twist X z) :
    (convert (fderiv ℝ X z)).IsInvertible := by
  refine Symp.isInvertible_of_injective ((injective_iff_map_eq_zero _).mpr ?_) rfl
  rintro ⟨u, t⟩ h
  change (0, t) - fderiv ℝ X z (0, 0, u) = 0 at h
  have hz : u = 0 := by
    apply ht.1.injective
    rw [map_zero]
    fd [hc]
    exact congrArg Prod.fst (sub_eq_zero.mp h).symm
  subst u
  exact (sub_eq_zero.mp h).trans (map_zero _)

theorem Frame.direct_eq (h : Frame D P J L i z)
    (hc : ContDiffAt ℝ 2 (raw D L i) (zoom P i z)) (v : Param) (u t : Rn d) :
    let M := fderiv ℝ (raw D L i) (zoom P i z)
    convert M (u, t) = M (v, 0) →
    D.direct P J L i z v = ((P.τ i ^ 3)⁻¹ • u, P.τ i • t) := by
  intro M he
  change (0, t) - M (0, 0, u) = M (v, 0) at he
  let y := (P.τ i ^ 3)⁻¹ • u
  have dz : fderiv ℝ (D.read P L i) z (v, 0, y) = (0, t) := by
    change fderiv ℝ (fun w => raw D L i (zoom P i w)) _ _ = _
    unfold zoom at hc ⊢; fd [hc]
    have eq : P.τ i ^ 3 • ((0, y) : PC d) = (0, u) :=
      Prod.ext (smul_zero _) (smul_inv_smul₀ (pow_ne_zero _ (P.τ_pos i).ne') _)
    rw [eq]
    change M (v, 0, u) = _
    vector [he]
  have g := h.push (v, 0, y)
  unfold delta at g
  rw [dz] at g
  simp only [side, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_zero] at g
  rw [Draw.direct, place h.trans]
  exact g

theorem Frame.lower (h : Frame D P J L i z)
    (hc : ContDiffAt ℝ 2 (raw D L i) (zoom P i z)) (ht : P.τ i ≤ 1) :
    let M := fderiv ℝ (raw D L i) (zoom P i z)
    (convert M).IsInvertible → ∀ (v : Param) (a : Axis d),
      P.τ i * |row a ((convert M).inverse (M (v, 0)))| ≤
        |coord a (D.direct P J L i z v)| := by
  intro M hi v a
  obtain ⟨u, t, eq⟩ : ∃ u t, (convert M).inverse (M (v, 0)) = (u, t) := ⟨_, _, rfl⟩
  rw [eq, h.direct_eq hc v u t (hi.inverse_apply_eq.mp eq).symm]
  have hp := P.τ_pos i
  rcases a with ⟨_|_, k⟩
  · change P.τ i * |u k| ≤ |(P.τ i ^ 3)⁻¹ * u k|
    rw [abs_mul, abs_of_pos (by positivity : 0 < (P.τ i ^ 3)⁻¹)]
    exact mul_le_mul_of_nonneg_right
      (ht.trans ((one_le_inv₀ (pow_pos hp _)).mpr (pow_le_one₀ hp.le ht))) (abs_nonneg _)
  · change P.τ i * |t k| ≤ |P.τ i * t k|
    rw [abs_mul, abs_of_pos hp]

/-- Actual direct readings give lower bounds from direct readings in
root units (with a loss of `τ`). These latter are a linear transformation of
the narrow responses, converging to a fixed invertible transformation. -/
theorem direct (h : Ready P k N C J D p) :
    ∃ A : PC d →L[ℝ] PC d, Function.Injective A ∧
      ∀ (L : Legs d) (u : PC d), Fits P L u → Translations L →
        ∃ B : ℕ × Loc d → (PC d →L[ℝ] PC d),
          Tendsto B (atTop ×ˢ 𝓝 (p, u)) (𝓝 A) ∧
          ∀ᶠ w in atTop ×ˢ 𝓝 (p, u), ∀ (v : Param) (a : Axis d),
            P.τ w.1 *
              |row a (B w (fderiv ℝ (raw D L w.1) (zoom P w.1 w.2) (v, 0)))| ≤
                |coord a (D.direct P J L w.1 w.2 v)| := by
  let M := convert (fderiv ℝ J.X (p, 0))
  have hi : M.IsInvertible :=
    convertible (h.join.cd.of_le (h.two'.trans le_self_add)) h.join.twist
  refine ⟨M.inverse, hi.inverse.injective, fun L u hf ht => ?_⟩
  have dec := decay h.valid
  have cv := (ordinary h L).conv.of_le h.two'
  have x := dec.zoom_conv (p, u) 1
  let B (w : ℕ × Loc d) := convert (fderiv ℝ (raw D L w.1) (zoom P w.1 w.2))
  have t : Tendsto B (atTop ×ˢ 𝓝 (p, u)) (𝓝 M) := by
    have cc : Continuous (convert (d := d)) :=
      continuous_const.sub (continuous_id.clm_comp continuous_const)
    exact cc.continuousAt.tendsto.comp (x.post (cv.fderiv (by decide))).tendsto
  refine ⟨fun w => (B w).inverse,
    (hi.contDiffAt_map_inverse (n := 1)).continuousAt.tendsto.comp t, ?_⟩
  have bound : ∀ᶠ i in atTop, P.τ i ≤ 1 :=
    Tendsto.eventually dec (ge_mem_nhds zero_lt_one)
  filter_upwards [frames h hf ht, tendsto_fst.eventually bound,
    (tendsto_fst.prodMk x.tendsto).eventually cv.eventually_contDiffAt,
    t.eventually (ContinuousLinearEquiv.isOpen.mem_nhds hi)]
    with w hw hs hc hi'
  exact hw.lower hc hs hi'

end

/-!
## 2. Selecting independent readings from reserved bands

Use degree-one interpolation on each role's grid. The rows see a parameter
vector weighted two ways: through the *value* part of the jet (all limiting
reads assembled in one vector), and with a `τ³` weight (allowing the linear
term of the jet to be used). To ensure the choices can be made independently
for different roles, we reason about a limiting plane of the space of pairs
(value part, `τ³`-weighted input). At that limit, first-order interpolation
says the rows on the grid of any one role span the full dual. So we can
even choose a basis one vector per role.
-/

section

open Module
open scoped FastBoxCLM

variable {E F : Type} [FastBox E] [FastBox F]

variable {m loss : ℕ} {A : Type}

/-- A scalar measurement of a vector `v : E`, near parameter `p`
and level-wide node `u`. At a possible power loss it dominates its
model: a row converging to `r`, applied to the variation of an accurate
`F`-valued graph, in direction `e v`. -/
def Sensor (P : Plant d) (p : Param) (X : Loc d → F)
    (e : E →L[ℝ] Param) (loss : ℕ) (r : F →L[ℝ] ℝ) (u : PC d)
    (m : ℕ → Loc d → E →L[ℝ] ℝ) : Prop :=
  ∃ Y, Tracks P 2 (p, 0) Y X ∧
    ∃ R : ℕ × Loc d → (F →L[ℝ] ℝ),
      Tendsto R (atTop ×ˢ 𝓝 (p, u)) (𝓝 r) ∧
      ∀ᶠ w in atTop ×ˢ 𝓝 (p, u), ∀ v,
        P.τ w.1 ^ loss * |R w (fderiv ℝ (Y w.1) (zoom P w.1 w.2) (e v, 0))| ≤
          |m w.1 w.2 v|

/-- All one needs to select independent readings (see `select`).
`E` is our input space; `e` embeds it as the parameter vectors to detect.
`X` aggregates the readings at the limit, in a space `F`.
`r` gives rows on `F`, indexed by `A`; these are the possible limiting rows
for our sensors. Each role has each row available on its own grid. -/
structure Kit (P : Plant d) (p : Param) (X : Loc d → F)
    (e : E →L[ℝ] Param) (loss : ℕ)
    (g : Fin m → A → Grid d)
    (r : A → F →L[ℝ] ℝ)
    (read : A → Legs d → ℕ → Loc d → E →L[ℝ] ℝ) : Prop where
  small : Decays P
  dim : finrank ℝ E ≤ m
  smooth : ContDiffAt ℝ 2 X (p, 0)
  rank (v : E) : Invisible X p (e v) → v = 0
  full (y : F) : (∀ a, r a y = 0) → y = 0
  spans (j a) : Spans (g j a).u
  model (j a n) : Sensor P p X e loss (r a) ((g j a).u n) (read a ((g j a).legs n))

/-- Selected readings with a bound from below (cf. `TripleTest`). -/
def Strong (P : Plant d) (loss : ℕ) (g : Fin m → A → Grid d)
    (read : A → Legs d → ℕ → Loc d → E →L[ℝ] ℝ)
    (a : Fin m → A × Node d) (δ : ℝ) (i : ℕ) (q : Param) : Prop :=
  ∀ z : Fin m → Loc d, (∀ j, z j ∈ band P δ i q ((g j (a j).1).u (a j).2)) →
    ∀ v, δ * P.τ i ^ (loss + 3) * ‖v‖ ≤
      ‖fun j => read (a j).1 ((g j (a j).1).legs (a j).2) i (z j) v‖

variable {P : Plant d} {p : Param} {X : Loc d → F}
  {e : E →L[ℝ] Param}

/-! ### Combining value and first derivative -/

def value (X : Loc d → F) (e : E →L[ℝ] Param) (p : Param) : E →L[ℝ] F :=
  (fderiv ℝ X (p, 0)).comp ((.inl ℝ _ _ : Param →L[ℝ] Loc d).comp e)

def mark (P : Plant d) (X : Loc d → F) (e : E →L[ℝ] Param) (i : ℕ) (p : Param) :=
  (value X e p).prod (P.τ i ^ 3 • .id ℝ E)

-- Limiting variation at node `u` as a map on the pair space.
def eval (X : Loc d → F) (e : E →L[ℝ] Param) (p : Param) (u : PC d) :
    F × E →L[ℝ] F :=
  .fst ℝ _ _ +
    (fderiv ℝ (fderiv ℝ X) (p, 0) (0, u)).comp
      ((.inl ℝ _ _ : Param →L[ℝ] Loc d).comp (e.comp (.snd ℝ _ _)))

variable {g : Fin m → A → Grid d} {r : A → F →L[ℝ] ℝ}
  {read : A → Legs d → ℕ → Loc d → E →L[ℝ] ℝ}

-- One role suffices for rank (using all its samples).
theorem separates (h : Kit P p X e loss g r read) (j : Fin m) (w : F × E)
    (ker : value X e p w.2 = 0)
    (hz : ∀ a n, r a (eval X e p ((g j a).u n) w) = 0) : w = 0 := by
  let L := ((fderiv ℝ (fderiv ℝ X) (p, 0)).flip (e w.2, 0)).comp (.inr ℝ _ _)
  have sep a : r a w.1 = 0 ∧ (r a).comp L = 0 := by
    refine h.spans j a _ _ fun n => ?_
    rw [ContinuousLinearMap.comp_apply, ← map_add]
    exact hz a n
  have eq (u) : L u = 0 :=
    h.full _ fun a => DFunLike.congr_fun (sep a).2 u
  refine Prod.ext (h.full _ fun a => (sep a).1) (h.rank _ ?_)
  exact (invisible_iff h.smooth).mpr (Prod.ext ker (ContinuousLinearMap.ext eq))

/-! ### Limits -/

variable {I : Type} {l : Filter I}
  {i : I → ℕ} {q : I → Param} {δ : I → ℝ}

structure Path (p : Param) (l : Filter I) (i : I → ℕ) (q : I → Param) (δ : I → ℝ) : Prop where
  depth : Tendsto i l atTop
  base : Tendsto q l (𝓝 p)
  radius : Tendsto δ l (𝓝 0)

variable {u : PC d} {z : I → Loc d}

theorem band_limit (small : Decays P) (t : Path p l i q δ)
    (hz : ∀ᶠ j in l, z j ∈ band P (δ j) (i j) (q j) u) :
    Tendsto z l (𝓝 (p, u)) ∧
    Tendsto (fun j => (P.τ (i j) ^ 3)⁻¹ • (zoom P (i j) (z j) - (q j, 0))) l (𝓝 (0, u)) := by
  let r j := P.τ (i j) ^ 3
  have hp j : 0 < r j := pow_pos (P.τ_pos _) _
  have tr : Tendsto r l (𝓝 0) := (small.pow (by decide)).comp t.depth
  let v j := (r j)⁻¹ • ((z j).1 - q j)
  have tv : Tendsto v l (𝓝 0) := by
    refine squeeze_zero_norm' ?_ t.radius
    filter_upwards [hz] with j hj
    unfold v
    rw [norm_smul, norm_inv, Real.norm_of_nonneg (hp j).le, ← dist_eq_norm]
    exact (inv_mul_le_iff₀ (hp j)).mpr ((mul_comm ..).ge.trans' hj.1)
  have tu : Tendsto (fun j => (z j).2) l (𝓝 u) := by
    refine tendsto_iff_norm_sub_tendsto_zero.mpr
      (squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ t.radius)
    filter_upwards [hz] with j hj
    rw [← dist_eq_norm]
    exact hj.2
  constructor
  · have tx := (tr.smul tv).add t.base
    rw [zero_smul, zero_add] at tx
    refine (tx.prodMk_nhds tu).congr fun j => ?_
    refine Prod.ext ?_ rfl
    dsimp only [v]; rw [smul_inv_smul₀ (hp j).ne', sub_add_cancel]
  · refine (tv.prodMk_nhds tu).congr fun j => ?_
    refine Prod.ext rfl ?_
    change _ = (r j)⁻¹ • (r j • (z j).2 - 0)
    rw [sub_zero, inv_smul_smul₀ (hp j).ne']

theorem app {f : I → E →L[ℝ] F} {x : I → E} {f₀ x₀}
    (tf : Tendsto f l (𝓝 f₀)) (tx : Tendsto x l (𝓝 x₀)) :
    Tendsto (fun j => f j (x j)) l (𝓝 (f₀ x₀)) :=
  (continuous_fst.clm_apply continuous_snd).continuousAt.tendsto.comp (tf.prodMk_nhds tx)

/-- Difference quotient with moving bases. -/
theorem secant {f : E → F} {x y : I → E} {a v : E} {b : I → ℝ}
    (hc : ContDiffAt ℝ 1 f a) (tx : Tendsto x l (𝓝 a)) (ty : Tendsto y l (𝓝 a))
    (tv : Tendsto (fun j => b j • (y j - x j)) l (𝓝 v)) :
    Tendsto (fun j => b j • (f (y j) - f (x j))) l (𝓝 (fderiv ℝ f a v)) := by
  have t := tx.prodMk_nhds ty
  rw [← secantL_self]
  refine (app ((ContDiffAt.secantL (m := 0) hc (by decide)).continuousAt.tendsto.comp t) tv).congr' ?_
  filter_upwards [t.eventually (ContDiffAt.eventually_secantL_apply hc (by decide))] with j hj
  exact (map_smul _ _ _).trans (congrArg (b j • ·) hj)

-- Normalized gradient difference due to finite-depth error.
theorem grad_error {Y : ℕ → Loc d → F} (h : Tracks P 2 (p, 0) Y X) :
    Tendsto (fun t => (P.τ t.1 ^ 3)⁻¹ •
      (fderiv ℝ (Y t.1) t.2 - fderiv ℝ X t.2)) (atTop ×ˢ 𝓝 (p, 0)) (𝓝 0) := by
  have t := (h.error.fderiv (k' := 1) (by decide)).tendsto
  rw [fderiv_fun_const] at t
  refine t.congr' ?_
  filter_upwards [h.conv.eventually_contDiffAt,
    tendsto_snd.eventually h.conv.eventually] with z hy hx
  refine ContinuousLinearMap.ext fun v => ?_
  fd lhs [hy, hx.contDiffAt]; rfl

variable {v : I → E} {w : F × E}

/-- Key interpolation limit. If the marks converge, then
so do modeled variations (the inputs `v` need not be bounded). -/
theorem interpolate {Y : ℕ → Loc d → F} (small : Decays P)
    (h : Tracks P 2 (p, 0) Y X)
    (t : Path p l i q δ)
    (hz : ∀ᶠ j in l, z j ∈ band P (δ j) (i j) (q j) u)
    (hv : Tendsto (fun j => mark P X e (i j) (q j) (v j)) l (𝓝 w)) :
    Tendsto (fun j => fderiv ℝ (Y (i j)) (zoom P (i j) (z j)) (e (v j), 0))
      l (𝓝 (eval X e p u w)) := by
  let f := fderiv ℝ X
  let r j := P.τ (i j) ^ 3
  let y j := zoom P (i j) (z j)
  obtain ⟨tz, tv⟩ := band_limit small t hz
  have ty : Tendsto y l (𝓝 (p, 0)) :=
    (small.zoom_conv (p, u) 0).tendsto.comp (t.depth.prodMk tz)
  have hc : ContDiffAt ℝ 1 f (p, 0) := by unfold f; cd [h.conv.contDiffAt]
  have hd : Tendsto (fun j => (r j)⁻¹ •
      (fderiv ℝ (Y (i j)) (y j) - f (q j, 0))) l (𝓝 (fderiv ℝ f (p, 0) (0, u))) := by
    have a := (grad_error h).comp (t.depth.prodMk ty)
    have b := secant hc (t.base.prodMk_nhds tendsto_const_nhds) ty tv
    have sum := a.add b
    rw [zero_add] at sum
    refine sum.congr fun j => ?_
    exact ((smul_add _ _ _).symm.trans
      (congrArg ((r j)⁻¹ • ·) (sub_add_sub_cancel _ _ _)))
  have tu : Tendsto (fun j => (e (r j • v j), (0 : PC d))) l (𝓝 (e w.2, 0)) :=
    (e.continuous.continuousAt.tendsto.comp hv.snd_nhds).prodMk_nhds tendsto_const_nhds
  refine (hv.fst_nhds.add (app hd tu)).congr fun j => ?_
  have eq : (e (r j • v j), (0 : PC d)) = r j • (e (v j), 0) :=
    Prod.ext (map_smul _ _ _) (smul_zero _).symm
  rw [eq, smul_apply, map_smul,
    inv_smul_smul₀ (pow_ne_zero _ (P.τ_pos _).ne')]
  exact add_sub_cancel _ _

-- A failed estimate at an individual node means the model sees zero.
theorem vanishes [l.NeBot] (small : Decays P)
    {row : F →L[ℝ] ℝ} {f : ℕ → Loc d → E →L[ℝ] ℝ}
    (hs : Sensor P p X e loss row u f)
    (t : Path p l i q δ)
    (hz : ∀ᶠ j in l, z j ∈ band P (δ j) (i j) (q j) u)
    (hv : Tendsto (fun j => mark P X e (i j) (q j) (v j)) l (𝓝 w))
    (herr : ∀ᶠ j in l,
      |f (i j) (z j) (v j)| ≤ δ j * P.τ (i j) ^ (loss + 3) * ‖v j‖) :
    row (eval X e p u w) = 0 := by
  obtain ⟨Y, h, R, hr, lower⟩ := hs
  have tz := t.depth.prodMk (band_limit small t hz).1
  have a := app (hr.comp tz) (interpolate small h t hz hv)
  have b := t.radius.mul hv.snd_nhds.norm
  rw [zero_mul] at b
  refine abs_nonpos_iff.mp (le_of_tendsto_of_tendsto a.abs b ?_)
  filter_upwards [tz.eventually lower, herr] with j hj err
  have hle := (hj (v j)).trans err
  apply le_of_mul_le_mul_left _ (pow_pos (P.τ_pos (i j)) loss)
  apply hle.trans
  change _ ≤ _ * (_ * ‖P.τ (i j) ^ 3 • v j‖)
  rw [norm_smul, Real.norm_of_nonneg (pow_pos (P.τ_pos (i j)) 3).le, pow_add]
  exact le_of_eq (by ring)

/-! ### Choosing rows on a limiting plane -/

-- Attainable vectors: a plane of dimension at most that of `E`.
def attainable (l : Filter I) (T : I → E →L[ℝ] F) : Submodule ℝ F where
  carrier := {y | ∃ v : I → E, Tendsto (fun j => T j (v j)) l (𝓝 y)}
  zero_mem' := ⟨fun _ => 0, tendsto_const_nhds.congr fun _ => (map_zero _).symm⟩
  add_mem' := by
    rintro _ _ ⟨v, hv⟩ ⟨w, hw⟩
    exact ⟨_, (hv.add hw).congr fun _ => (map_add _ _ _).symm⟩
  smul_mem' := by
    rintro c _ ⟨v, hv⟩
    exact ⟨_, (hv.const_smul c).congr fun _ => (map_smul _ _ _).symm⟩

theorem attainable_dim [l.NeBot] (T : I → E →L[ℝ] F) :
    finrank ℝ (attainable l T) ≤ finrank ℝ E := by
  let W := attainable l T
  let b := finBasis ℝ W
  have h := b.linearIndependent.map' W.subtype (Submodule.ker_subtype _)
  choose v hv using fun j => (b j).property
  obtain ⟨i, hi⟩ := ((tendsto_pi_nhds.mpr hv).eventually
    (isOpen_setOfPred_linearIndependent.mem_nhds h)).exists
  have lin : LinearIndependent ℝ (fun j => v j i) :=
    .of_comp (T i).toLinearMap hi
  simpa using lin.fintype_card_le_finrank

theorem kernel [l.NeBot] (h : Kit P p X e loss g r read)
    (t : Path p l i q δ) (hw : w ∈ attainable l (fun j => mark P X e (i j) (q j))) :
    value X e p w.2 = 0 := by
  obtain ⟨v, hv⟩ := hw
  have cv : ContDiffAt ℝ 1 (value X e) p := by unfold value; cd [h.smooth]
  have a := app (cv.continuousAt.tendsto.comp t.base) hv.snd_nhds
  have b := ((h.small.pow (show 3 ≠ 0 by decide)).comp t.depth).smul hv.fst_nhds
  rw [zero_smul] at b
  exact tendsto_nhds_unique a (b.congr fun _ => (map_smul _ _ _).symm)

abbrev HitRows (p : Param) (X : Loc d → F) (e : E →L[ℝ] Param)
    (g : Fin m → A → Grid d) (r : A → F →L[ℝ] ℝ)
    (a : Fin m → A × Node d) (W : Submodule ℝ (F × E)) : Prop :=
  ∀ w ∈ W, (∀ j, r (a j).1 (eval X e p ((g j (a j).1).u (a j).2) w) = 0) → w = 0

theorem choose_rows [Nonempty A] (h : Kit P p X e loss g r read)
    {W : Submodule ℝ (F × E)} (dim : finrank ℝ W ≤ finrank ℝ E)
    (ker : ∀ w ∈ W, value X e p w.2 = 0) :
    ∃ a, HitRows p X e g r a W :=
  greedy (fun _ => inferInstance)
    (fun j (a : A × Node d) => ((r a.1).comp (eval X e p ((g j a.1).u a.2))).ker)
    W (dim.trans h.dim)
    (fun j w hw hz => separates h j w (ker w hw) (fun a n => hz (a, n)))

variable {a : Fin m → A × Node d} {l' : Ultrafilter I}

-- Witness to failing data (when nonzero with strict bounds).
-- Even with weak bounds, normalized failures will give
-- a nonzero vector not covered by our rows on the limiting plane.
def Failure (P : Plant d) (loss : ℕ) (g : Fin m → A → Grid d)
    (read : A → Legs d → ℕ → Loc d → E →L[ℝ] ℝ)
    (a : Fin m → A × Node d) (δ : ℝ) (i : ℕ) (q : Param) (v : E) : Prop :=
  ∀ j, ∃ z ∈ band P δ i q ((g j (a j).1).u (a j).2),
    |read (a j).1 ((g j (a j).1).legs (a j).2) i z v| ≤
      δ * P.τ i ^ (loss + 3) * ‖v‖

theorem normalized (X : Loc d → F) (e : E →L[ℝ] Param)
    {δ : ℝ} {i : ℕ} {q : Param} (h : ¬ Strong P loss g read a δ i q) :
    ∃ v, ‖mark P X e i q v‖ = 1 ∧ Failure P loss g read a δ i q v := by
  unfold Strong at h
  push Not at h
  obtain ⟨z, hz, v, hv⟩ := h
  have ne : v ≠ 0 := by
    intro eq
    rw [eq, norm_zero, mul_zero] at hv
    exact (not_lt_of_ge (norm_nonneg _)) hv
  have nz : mark P X e i q v ≠ 0 := fun eq =>
    smul_ne_zero (pow_ne_zero 3 (P.τ_pos i).ne') ne (congrArg Prod.snd eq)
  refine ⟨‖mark P X e i q v‖⁻¹ • v, ?_, fun j => ⟨_, hz j, ?_⟩⟩
  · rw [map_smul, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr nz)]
  · rw [← Real.norm_eq_abs, map_smul, norm_smul, norm_smul, mul_left_comm (δ * _)]
    exact mul_le_mul_of_nonneg_left ((norm_le_pi_norm _ j).trans hv.le) (norm_nonneg _)

theorem succeeds (h : Kit P p X e loss g r read)
    (t : Path p l' i q δ)
    (ha : HitRows p X e g r a (attainable l' (fun j => mark P X e (i j) (q j)))) :
    ∀ᶠ j in l', Strong P loss g read a (δ j) (i j) (q j) := by
  by_contra bad
  have fail : ∀ᶠ j in l', ¬ Strong P loss g read a (δ j) (i j) (q j) :=
    Ultrafilter.compl_mem_iff_notMem.mpr bad
  obtain ⟨v, hv⟩ := (fail.mono fun _ => normalized X e).choice
  let y j := mark P X e (i j) (q j) (v j)
  have hy : ∀ᶠ j in l', y j ∈ sphere 0 1 :=
    hv.mono fun _ h => mem_sphere_zero_iff_norm.mpr h.1
  obtain ⟨w, hw, tw⟩ := (isCompact_sphere _ _).ultrafilter_le_nhds' (l'.map y) hy
  suffices eq : w = 0 from (by simp [eq] at hw)
  refine ha w ⟨v, tw⟩ (fun j => ?_)
  obtain ⟨z, hz⟩ := (hv.mono fun _ hk => hk.2 j).choice
  exact vanishes h.small (h.model j _ _) t (hz.mono fun _ h => h.1)
    (v := v) tw (hz.mono fun _ h => h.2)

theorem pair_dim (T : E →ₗ[ℝ] F) :
    finrank ℝ (T.range.prod T.ker) ≤ finrank ℝ E := by
  let f : T.range.prod T.ker ≃ₗ[ℝ] T.range × T.ker :=
    { toFun := fun w => (⟨w.val.1, w.property.1⟩, ⟨w.val.2, w.property.2⟩)
      invFun := fun w => ⟨(w.1, w.2), w.1.property, w.2.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  rw [f.finrank_eq, finrank_prod, T.finrank_range_add_finrank_ker]

variable [Nonempty A]

-- At fixed parameter the attainable plane sits in a fixed
-- range × kernel, also of dimension at most that of `E`.
theorem fixed (h : Kit P p X e loss g r read) :
    ∃ a, ∀ᶠ w in (𝓝[>] (0 : ℝ)) ×ˢ atTop, Strong P loss g read a w.1 w.2 p := by
  let T := (value X e p).toLinearMap
  obtain ⟨a, ha⟩ := choose_rows h (pair_dim T) (fun _ hw => hw.2)
  refine ⟨a, mem_iff_ultrafilter.mpr fun l hl => ?_⟩
  have t : Path p l Prod.snd (fun _ => p) Prod.fst :=
    ⟨tendsto_snd.mono_left hl, tendsto_const_nhds, (tendsto_fst.mono_left hl).mono_right
      nhdsWithin_le_nhds⟩
  refine succeeds h t (fun w hw => ha w ⟨?_, kernel h t hw⟩)
  obtain ⟨v, hv⟩ := hw
  exact T.range.closed_of_finiteDimensional.mem_of_tendsto hv.fst_nhds
    (.of_forall fun j => ⟨v j, rfl⟩)

-- Moving parameter: a choice is available with uniform margin.
theorem uniform (h : Kit P p X e loss g r read) :
    ∀ᶠ w in (𝓝[>] (0 : ℝ)) ×ˢ (atTop ×ˢ 𝓝 p),
      ∃ a, Strong P loss g read a w.1 w.2.1 w.2.2 := by
  refine mem_iff_ultrafilter.mpr fun l hl => ?_
  have ts := tendsto_snd.mono_left hl
  have t : Path (I := ℝ × ℕ × Param) p l (fun w => w.2.1) (fun w => w.2.2) Prod.fst :=
    ⟨tendsto_fst.comp ts, tendsto_snd.comp ts,
      (tendsto_fst.mono_left hl).mono_right nhdsWithin_le_nhds⟩
  obtain ⟨a, ha⟩ := choose_rows h (attainable_dim _) (fun _ => kernel h t)
  exact (succeeds h t ha).mono fun _ hw => ⟨a, hw⟩

/-- Select one node per role giving a lower norm bound, both fixed
and uniformly. -/
theorem select (h : Kit P p X e loss g r read) :
    Selection p (Strong P loss g read) := by
  obtain ⟨a, ha⟩ := fixed h
  have pos : ∀ᶠ x in 𝓝[>] (0 : ℝ), 0 < x := self_mem_nhdsWithin
  exact ⟨⟨a, (pos.and ha.curry).exists⟩, (pos.and (uniform h).curry).exists⟩

end

/-!
## 3. Grid measurements from rank
-/

section

open Module
open scoped FastBoxCLM

open MeasureTheory in
theorem det_lower {E : Type} [FastBox E] (L : E →ₗ[ℝ] E) {c : ℝ} (hc : 0 < c)
    (h : ∀ v, c * ‖v‖ ≤ ‖L v‖) :
    c ^ finrank ℝ E ≤ |L.det| := by
  have sur : Function.Surjective L := by
    refine LinearMap.injective_iff_surjective.mp ((injective_iff_map_eq_zero _).mpr ?_)
    intro v eq
    by_contra nz
    have hv := h v
    rw [eq, norm_zero] at hv
    exact (mul_pos hc (norm_pos_iff.mpr nz)).not_ge hv
  have sub : ball 0 c ⊆ L '' ball 0 1 := by
    intro y hy
    obtain ⟨v, rfl⟩ := sur y
    refine ⟨v, mem_ball_zero_iff.mpr ((mul_lt_mul_iff_right₀ hc).mp ?_), rfl⟩
    rw [mul_one]
    exact lt_of_le_of_lt (h v) (mem_ball_zero_iff.mp hy)
  borelize E
  let μ := Measure.addHaar (G := E)
  have hvol := measure_mono (μ := μ) sub
  rw [μ.addHaar_image_linearMap, μ.addHaar_ball_of_pos 0 hc,
    ENNReal.mul_le_mul_iff_left (measure_ball_pos μ 0 zero_lt_one).ne' measure_ball_lt_top.ne,
    ENNReal.ofReal_le_ofReal_iff (abs_nonneg _)] at hvol
  exact hvol

theorem dim : finrank ℝ Param = 3 := by
  rw [finrank_prod, finrank_prod, finrank_self]

theorem measures (f : Fin 3 → Param →L[ℝ] ℝ) {c : ℝ} (hc : 0 < c)
    (h : ∀ v, c * ‖v‖ ≤ ‖fun j => f j v‖) :
    Measures c (fun v j => f j v) := by
  let L := ((f 0).prod ((f 1).prod (f 2))).toLinearMap
  refine ⟨h, L, fun _ => rfl, dim ▸ det_lower L hc (fun v => (h v).trans ?_)⟩
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j => ?_
  rw [Prod.norm_def, Prod.norm_def]
  fin_cases j
  · exact le_max_left _ _
  · exact le_max_of_le_right (le_max_left _ _)
  · exact le_max_of_le_right (le_max_right _ _)

variable {P : Plant d} {k N C : ℕ} {p : Param}

theorem changeTest {A B : Type} {ok : A → ℝ → ℕ → Param → Prop}
    {ok' : B → ℝ → ℕ → Param → Prop} (map : A → B) (h : Selection p ok)
    (step : ∀ a δ i q, 0 < δ → ok a δ i q → ok' (map a) δ i q) :
    Selection p ok' := by
  obtain ⟨⟨a, d, hd, ha⟩, e, he, hu⟩ := h
  refine ⟨⟨map a, d, hd, ha.mono fun _ => step _ _ _ _ hd⟩, e, he, ?_⟩
  filter_upwards [hu] with w hw
  obtain ⟨a, ha⟩ := hw
  exact ⟨_, step _ _ _ _ he ha⟩

variable {loss : ℕ} {F : Type} [FastBox F]

theorem Tracks.two {Y : ℕ → Loc d → F} {X : Loc d → F}
    (h : Tracks P k (p, 0) Y X) (hk : 2 ≤ k) :
    Tracks P 2 (p, 0) Y X :=
  have hk' : ((2 : ℕ) : ℕ∞ω) ≤ k := by exact_mod_cast hk
  ⟨h.conv.of_le hk', h.error.of_le hk'⟩

theorem Tracks.near {Y : ℕ → Loc d → F} {X : Loc d → F}
    (h : Tracks P 2 (p, 0) Y X) (hp : Decays P) (u : PC d) :
    ∀ᶠ w in atTop ×ˢ 𝓝 (p, u), DifferentiableAt ℝ (Y w.1) (zoom P w.1 w.2) := by
  filter_upwards [(tendsto_fst.prodMk (hp.zoom_conv (p, u) 0).tendsto).eventually
    h.conv.eventually_contDiffAt] with w hw using hw.differentiableAt (by decide)

/-! ### Single measurements -/

def ray {G : Type} [FastBox G] (x : G) : ℝ →L[ℝ] G :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight x

-- One reading via `select` with m = 1.
theorem single [Nonempty (Fin d)]
    {X : Loc d → PC d} {Y : Legs d → ℕ → Loc d → PC d}
    (hp : Decays P) (ht : ∀ L, Tracks P 2 (p, 0) (Y L) X)
    (hi : ¬ Invisible (fun z => (X z).1) p ej)
    {g : Fin d → Grid d} (hg : ∀ a, Spans (g a).u)
    {read : Fin d → Legs d → ℕ → Loc d → ℝ}
    (eq : ∀ a n, let L := (g a).legs n
      ∀ᶠ w in atTop ×ˢ 𝓝 (p, (g a).u n), read a L w.1 w.2 =
        P.τ w.1 ^ loss * (fderiv ℝ (Y L w.1) (zoom P w.1 w.2) (ej, 0)).1 a) :
    SingleTest P p (loss + 3) g read := by
  have hc := (ht (fun _ => none)).conv.contDiffAt.fst
  have kit : Kit P p (fun z => (X z).1) (ray ej) loss (fun _ : Fin 1 => g)
      ContinuousLinearMap.proj (fun a L i z => ray (read a L i z)) := by
    refine ⟨hp, (finrank_self ℝ).le, hc, ?_, fun _ hh => funext hh, fun _ => hg, ?_⟩
    · intro v hv
      by_contra ne
      change Invisible _ _ (v • ej) at hv
      exact hi (by simpa [inv_smul_smul₀ ne] using hv.smul hc v⁻¹)
    · intro _ a n
      let L := (g a).legs n
      refine ⟨_, ⟨(ht L).conv.fst, (ht L).error.fst⟩, _, tendsto_const_nhds, ?_⟩
      filter_upwards [eq a n, (ht L).near hp ((g a).u n)] with w he hy v
      rw [he]
      fd lhs [hy]
      rw [show (ray ej v, (0 : PC d)) = v • (ej, 0) from Prod.ext rfl (smul_zero _).symm, map_smul]
      change _ * |v * _| ≤ |v * (_ * _)|
      rw [mul_left_comm v, abs_mul (P.τ w.1 ^ loss), abs_of_pos (pow_pos (P.τ_pos _) _)]
  refine changeTest (fun a => a 0) (select kit) ?_
  intro a δ i q _ hs z hz
  have lower := hs (fun _ => z) (fun j => by simpa [Subsingleton.elim j 0]) 1
  rw [norm_one, mul_one] at lower
  refine lower.trans ((pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr ?_)
  intro j
  rw [Subsingleton.elim j 0]
  change ‖(1 : ℝ) • (_ : ℝ)‖ ≤ _
  rw [one_smul, Real.norm_eq_abs]

/-! ### Triple measurements -/

abbrev Label (d : ℕ) := Fin 3 × Axis d

-- Take coordinate after conversion in the chosen join.
def test (a : Label d) (M : PC d →L[ℝ] PC d) :
    (Fin 3 → PC d) →L[ℝ] ℝ :=
  (row a.2).comp (M.comp (.proj a.1))

theorem full {M : Fin 3 → PC d →L[ℝ] PC d} (hi : ∀ j, Function.Injective (M j))
    (y : Fin 3 → PC d) (h : ∀ a, test a (M a.1) y = 0) :
    y = 0 := by
  funext j
  apply hi j
  rw [Pi.zero_apply, map_zero]
  exact Prod.ext (funext fun i => h (j, false, i)) (funext fun i => h (j, true, i))

variable {J : Fin 3 → Join d} {D : Fin 3 → Draw d}

-- Three readings via `select` with m = 3.
theorem triple [Nonempty (Fin d)]
    (h : ∀ j, Ready P k N C (J j) (D j) p) (hr : Rank P J p)
    {g : Fin 3 → Label d → Grid d} (hg : ∀ j a, Spans (g j a).u)
    (read : Label d → Legs d → ℕ → Loc d → Param →L[ℝ] ℝ)
    {M : Fin 3 → PC d →L[ℝ] PC d} (hi : ∀ j, Function.Injective (M j))
    (lower : ∀ j a n,
      let L := (g j a).legs n
      let l := atTop (α := ℕ) ×ˢ 𝓝 (p, (g j a).u n)
      ∃ B : ℕ × Loc d → (PC d →L[ℝ] PC d), Tendsto B l (𝓝 (M a.1)) ∧
        ∀ᶠ w in l, ∀ v,
          P.τ w.1 ^ loss *
            |row a.2 (B w (fderiv ℝ (raw (D a.1) L w.1) (zoom P w.1 w.2) (v, 0)))| ≤
              |read a L w.1 w.2 v|) :
    TripleTest P p (loss + 3) g (fun a L i z v => read a L i z v) := by
  let X z j := (J j).X z
  let Y L i z j := raw (D j) L i z
  have small := decay (h 0).valid
  have tracks (L) : Tracks P 2 (p, 0) (Y L) X :=
    have t j := (ordinary (h j) L).two (h j).two
    ⟨.pi (fun j => (t j).conv), .pi (fun j => (t j).error)⟩
  have cx := (tracks (fun _ => none)).conv.contDiffAt
  have kit : Kit P p X (.id ℝ Param) loss g (fun a => test a (M a.1)) read := by
    refine ⟨small, dim.le, cx, ?_, full hi, hg, ?_⟩
    · exact fun v hv => hr.joint v fun j => hv.clm cx (.proj j)
    · intro j a n
      let L := (g j a).legs n
      obtain ⟨B, hB, hw⟩ := lower j a n
      have ct : Continuous (test a) :=
        continuous_const.clm_comp (continuous_id.clm_comp continuous_const)
      refine ⟨_, tracks L, _, ct.continuousAt.tendsto.comp hB, ?_⟩
      filter_upwards [hw, (tracks L).near small ((g j a).u n)] with w hw hy v
      let π : (Fin 3 → PC d) →L[ℝ] PC d := .proj a.1
      have eq : π (fderiv ℝ (Y L w.1) (zoom P w.1 w.2) (v, 0)) =
          fderiv ℝ (fun z => π (Y L w.1 z)) (zoom P w.1 w.2) (v, 0) := by
        fd rhs [hy]
      change _ * |row a.2 (B w (π (fderiv ℝ (Y L w.1) _ (v, 0))))| ≤ _
      rw [eq]
      exact hw v
  refine changeTest id (select kit) ?_
  intro a δ i q hδ hs z hz
  exact measures _ (mul_pos hδ (pow_pos (P.τ_pos i) _)) (hs z hz)

/-- All finite-depth detection conclusions. -/
public theorem detect (hd : d = 2 ∨ d = 3)
    (hv : P.Valid k N C) (hk : 2 ≤ k) (hn : 4 ≤ N)
    (p : Param) (J : Fin 3 → Join d) (D : Fin 3 → Draw d)
    (hj : ∀ j, (J j).At P k p) (hr : Rank P J p)
    (ht : ∀ j, (D j).Valid P k N (J j) p) :
    Detected P p J D := by
  have h (j) : Ready P k N C (J j) (D j) p := ⟨hv, hk, hn, hj j, ht j⟩
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  have small := decay (h 0).valid
  have ot L := (ordinary (h 0) L).two (h 0).two
  have wt L := (weighted (h 0) L).two (h 0).two
  constructor
  · intro g hg
    let read (a : Label d) L i z :=
      (row a.2).comp ((fderiv ℝ ((D a.1).read P L i) z).comp (.inl ℝ _ _))
    refine triple (loss := 0) (M := fun _ => .id ℝ _) h hr
      (fun j a => (hg j a).spans) read (fun _ => fun _ _ => id) ?_
    intro j a n L _
    refine ⟨fun _ => .id ℝ _, tendsto_const_nhds, ?_⟩
    filter_upwards [variation_eq (h a.1) L ((g j a).u n)] with w hw v
    rw [← hw, pow_zero, one_mul]
    exact le_rfl
  · intro g hg
    refine single (loss := 0) small ot hr.spin (fun a => (hg a).spans) ?_
    intro a n L
    filter_upwards [variation_eq (h 0) L ((g a).u n)] with w hw
    rw [hw, pow_zero, one_mul]
  · intro g hg
    refine single (loss := 0) small wt hr.weighted (fun a => (hg a).spans) ?_
    intro a n L
    filter_upwards [weighted_eq (h 0) L ((g a).u n)] with w hw
    rw [hw, pow_zero, one_mul]
  · intro g hg
    refine single (loss := 3) small wt hr.weighted (fun a => (hg a).spans) ?_
    intro a n L
    have h0 := h 0
    have eq := gauge h0.valid h0.two h0.power _ _ h0.join _ h0.draw L _
      ((hg a).fits n) ((hg a).translates n)
    filter_upwards [eq.1, weighted_eq h0 L ((g a).u n)] with w he hw
    rw [he, hw]
    rfl
  · intro g hg
    let read (a : Label d) L i z :=
      (row a.2).comp ((fderiv ℝ (call P (J a.1) L i).f
        ((D a.1).place P L false i z)).comp (.inl ℝ _ _))
    choose M inj lower using fun j => direct (h j)
    refine triple (loss := 1) h hr (fun j a => (hg j a).spans) read inj ?_
    intro j a n L _
    obtain ⟨B, hB, hw⟩ := lower a.1 L _ ((hg j a).fits n) ((hg j a).translates n)
    refine ⟨B, hB, ?_⟩
    filter_upwards [hw] with w hw v
    rw [pow_one]
    exact hw v a.2

end

end OAI.MathematicalPhysics.NewtonianGravity.Two.Final.Detect.Depth
