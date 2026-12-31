module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.Geo.Clout.Through
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.CapsJacAngel

/-!
# Jacobi columns: lens

Finish estimates for the phase and residual slopes.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.Geo.Clout

set_option autoImplicit false

@[expose] public section
noncomputable section

section
open Geo.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open Set
open Filter hiding map₂
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

open CEFE Action
open Recipe Reflection Years Ultra WGeo
set_option linter.unusedSectionVars false
open scoped Real
open scoped FastInstances.Euclidean ComplexConjugate
open ADS.Wave CEFE.Wave Wave.WStable Booth
attribute [local instance] stage

variable [GeoExterior] [ReflectionAPI] [CovarianceAPI] [PairingAPI] [Atlas] [Theory]
  [Quantitative] [ConformalAPI] [Adapter.RawAPI] [InitialAPI] [CurvatureAPI]
variable [SecMetric] [Request] [Design] [Scene] [Dial] [Rack] [Puffer] [Yard] [Lumen] [Sparse] [YardOK] [ViewOK] [YardGate] [References] [Pace] [RackOK]

open Skin (jet)
open scoped Skin
attribute [local instance] cal_nonempty

variable {x : Hy (V 4)} {s t : Hy ℝ} {i : [UIdx] → Cal} {c : Hy ℂ}

open Skin (inc full)
variable {A B C : Hy ℝ} {f g v w : Hy Rep}

/-! ## Rates through the lift -/

lemma cut {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {n k : ℕ}
    {f : Hy (V 4 → E)} (h : Cap n A f x) (hn : k ≤ n := by decide) :
    Cap k A f x := h.of_le (.of_forall hn)

lemma jet_price {n} (h : Cap (n+2) A f x) : Cap n A (jet f) x :=
  (cut h (by omega)).prodMk ((cut h.fderiv (by omega)).prodMk h.fderiv.fderiv)

lemma jet_delta (u : J 1 f x) (v : J 1 g x) (h : J A (f-g) x) :
    J A (jet f - jet g) x := by
  intro n
  apply (jet_price (h _)).congr
  filter_upwards [(u 2).cd, (v 2).cd] with _ a b
  filter_upwards [a.eventually (by decide), b.eventually (by decide)] with _ a b
  exact (Skin.jet_sub a b).symm

variable {R : Rep} {y : V 4}

lemma jet_meet (n : Near (𝓝 y) (foot x)) (c : ContDiffAt ℝ ∞ R y)
    (stat : ∀ q, jet R (foot q) = jet R q) (b : J 1 R x) (h : J √M (f-R) x) :
    Near (𝓝 (jet R y)) (jet f x) := by
  have r : Near (𝓝 (jet R y)) (jet R x) :=
    (n.map_nhds (Skin.cd_jet c).continuousAt).congr (.of_forall (stat _))
  have a : J 1 f x := fun _ => restore (h.mono wash _) (b _)
  simpa using (ash (jet_delta a b h)).add r

abbrev Fresh (f : Hy Rep) (x : Hy (V 4)) := J √M (f-disc.bg) x

lemma fresh_bg : Fresh disc.bg x := by
  unfold Fresh
  simp only [sub_self]
  exact fun _ => .zero

lemma full_info (u : Fresh f x) (n : Near (𝓝 y) (foot x)) :
    J 1 (full f) x ∧ Near (𝓝 (y, jet disc.bg y)) (full f x) :=
  ⟨fun k => (jfoot n k).prodMk (jet_price ((compare u n).1 _)),
    n.prodMk (jet_meet n disc.cd_bg.contDiffAt
      (fun q => congrArg Prod.snd (disc.baseline_foot q)) (baseline n).1 u)⟩

def film : disc.Forms := (Quantitative.forms disc).some

def kernel (f : Rep) (x) := fderiv ℝ film.phase (full f x)

lemma film_cd (y : V 4) :
    ContDiffAt ℝ ∞ (fderiv ℝ film.phase) (y, jet disc.bg y) :=
  (film.cd_phase (j := jet disc.bg y) (disc_dom y) (disc.near_bg (disc_dom _))).fderiv_right le_rfl

lemma kernel_price (a : Ev (0 ≤ z x)) (u : Fresh f x) :
    J 1 (kernel f) x := by
  obtain ⟨y, n⟩ := limit (strip a)
  obtain ⟨b, m⟩ := full_info u n
  exact b.comp_left (.of_near (film_cd y) m)

lemma chord_price {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H] {n : ℕ}
    {f g v w : Hy (V 4 → E)} {q : E} {L : E → E →L[ℝ] H}
    (f₁ : J 1 f x ∧ Near (𝓝 q) (f x)) (g₁ : J 1 g x ∧ Near (𝓝 q) (g x))
    (e : J A (f-g) x) (r : Cap n B w x) (d : Cap n C (v-w) x)
    (h : ContDiffAt ℝ ∞ L q) (b : A * B ≲[cuff] C) :
    Cap n C (fun y => L (f y) (v y) - L (g y) (w y)) x := by
  have m := e.comp_sub_of_near f₁.1 g₁.1 h f₁.2 g₁.2
  have t := f₁.1.comp_left (.of_near h f₁.2)
  apply ((((t n).clm_apply d (.const _)).mono (by price [])).add
    (((m n).clm_apply r (.const _)).mono b)).congr
  exact .of_forall (.of_forall fun _ => by dsimp only; rw [Pi.sub_apply, map_sub, sub_apply, sub_add_sub_cancel])

lemma full_delta (u : J 1 f x) (v : J 1 g x)
    (h : J A (f-g) x) : J A (full f - full g) x := by
  have m : J A (fun _ => (0:V 4)) x := fun _ => .zero
  exact (m.prodMk (jet_delta u v h)).congr
    (.of_forall (.of_forall fun _ => Prod.ext (sub_self _) rfl))

structure Scan (A : Hy ℝ) (F : Hy (ESU → Phase)) (x : Hy (V 4)) : Prop where
  cd : Ev (ContDiffAt ℝ ∞ (F ∘ disc.showP) x)
  price : Cap 83 A (fun y => z y ^ 3 • F (disc.showP y)) x

abbrev Shot (f v : Hy Rep) (F : Hy (ESU → Phase)) (x : Hy (V 4)) :=
  Ev (film.Slant f v (F ∘ disc.showP) x)

variable {F G : Hy (ESU → Phase)}

lemma scan (a : Ev (0 ≤ z x)) (u : Fresh f x)
    (h : Cap 100 A v x) (e : Shot f v F x) : Scan A F x := by
  refine ⟨e.mono fun p => p.output, ?_⟩
  have m : Cap 83 A (inc v) x := JetAt.zero.prodMk (jet_price (cut h))
  exact (((kernel_price a u 83).clm_apply m (.const _)).mono (by price [])).congr
    (e.mono fun p => p.eqn)

lemma stereo (a : Ev (0 ≤ z x)) (u : Fresh f x) (t : Fresh g x)
    (b : Shot f v F x) (d : Shot g w G x)
    (e : J A (f-g) x) (r : Cap 100 B w x) (h : Cap 99 C (v-w) x)
    (p : A * B ≲[cuff] C) :
    Scan C (F-G) x := by
  refine ⟨?_, ?_⟩
  · filter_upwards [b, d] with _ m n; exact m.output.sub n.output
  obtain ⟨y, n⟩ := limit (strip a)
  have g := full_delta (compare u n).1 (compare t n).1 e
  have k : Cap 83 B (inc w) x := JetAt.zero.prodMk (jet_price (cut r))
  have l : Cap 83 C (inc v - inc w) x := by
    have m : Cap 83 C (inc (v-w)) x := JetAt.zero.prodMk (jet_price (cut h))
    apply m.congr
    filter_upwards [b, d] with _ s r
    exact (Skin.inc_sub s.smooth r.smooth).symm
  apply (chord_price (full_info u n) (full_info t n) g k l (film_cd y) p).congr
  filter_upwards [b, d] with _ s r
  filter_upwards [s.eqn, r.eqn] with _ m n
  rw [Pi.sub_apply, smul_sub]
  exact congrArg₂ (· - ·) m n

abbrev idle [UIdx] (i : Cal) (c) := free i.tone c
abbrev ray [UIdx] (s i c) := column s i c

lemma free_slant [UIdx] {x : V 4} (a : 0 ≤ z x) (i : Cal) (c) :
    film.Slant disc.bg (bare i c) (idle i c ∘ disc.showP) x :=
  film.slant (Mode.pencil i.tone c a).choose_spec

lemma idleShot (a : Ev (0 ≤ z x)) (i : [UIdx] → Cal) :
    Shot disc.bg (bare i c) (idle i c) x :=
  a.mono fun z => free_slant z _ _

lemma rayShot (k : Ev (Slot s i)) (l : Ev (Look s x)) :
    Shot Yard.g (post s i c) (ray s i c) x := by
  filter_upwards [board, k, l] with _ b k l
  exact film.slant (b.pencil k l c).choose_spec

lemma scan_free (a : Ev (0 ≤ z x)) (i : [UIdx] → Cal) :
    Scan (P (-0.011) c) (idle i c) x :=
  scan a fresh_bg (free_price i a) (idleShot a i)

lemma scan_ray (k : Ev (Slot s i)) (l : Ev (Look s x)) :
    Scan (P (-0.011) c) (ray s i c) x :=
  scan l.right (jlong x) (post_price k l) (rayShot k l)

lemma scan_diff (k : Ev (Slot s i)) (l : Ev (Look s x)) :
    Scan (P 0.469 c) (ray s i c - idle i c) x :=
  stereo l.right (jlong x) fresh_bg (rayShot k l) (idleShot l.right i)
    (jlong x) (free_price i l.right) (post_diff k l) (by price [])

abbrev trail [UIdx] (s t : ℝ) (i c) := (t-s) • ∑ j, idle j (mix s i j * c)

lemma swell [UIdx] {x : V 4} (a : 0 ≤ z x) (s t i c) :
    film.Slant disc.bg (packet s t i c) (trail s t i c ∘ disc.showP) x := by
  let f j := mix s i j * c
  have zero := film.flat_slant disc.bg x
  have add (b : Finset Cal) : film.Slant disc.bg (∑ j ∈ b, bare j (f j))
      ((∑ j ∈ b, idle j (f j)) ∘ disc.showP) x := by
    induction b using Finset.induction with
    | empty => simpa only [Finset.sum_empty] using! zero
    | insert j b h ih =>
      rw [Finset.sum_insert h, Finset.sum_insert h]
      simpa only [zero_sub, sub_neg_eq_add] using! (free_slant a j (f j)).sub (zero.sub ih)
  rw [expand]
  exact (add _).scale (t-s)

lemma scan_cohere (k : Ev (Slot s i)) (j : Ev (Slot t i)) (l : Ev (Look s x)) (r : Ev (Look t x)) :
    Scan (P 1.4 c) (ray s i c - ray t i c - trail s t i c) x := by
  have b : Shot Yard.g (post s i c - post t i c) (ray s i c - ray t i c) x := by
    filter_upwards [rayShot k l (c := c), rayShot j r (c := c)] with _ a b; exact a.sub b
  have d : Shot disc.bg (packet s t i c) (trail s t i c) x :=
    l.mono fun a => swell a.2 _ _ _ _
  refine stereo l.right (jlong x) fresh_bg b d (jlong x)
    (packet_price k ?_ ?_) (post_cohere k j l r) (by price [])

  · filter_upwards [tape, l] with _ t l; exact t.within l
  · filter_upwards [tape, r] with _ t l; exact t.within l

lemma shiftShot (h : Shot f v F (go x)) :
    Shot (f ∘ go) (v ∘ go) (F ∘ ESU.shift hop) x := by
  filter_upwards [h] with _ h
  have e : (F ∘ ESU.shift hop) ∘ disc.showP = F ∘ disc.showP ∘ go := by
    funext y; simp only [Function.comp_apply, go, Jump, disc.showP_shift]
  rw [e]
  have t : ContDiffAt ℝ ∞ go x := contDiffAt_id.add contDiffAt_const
  refine ⟨t.then_geo h.smooth, t.then_geo h.output, ?_⟩
  filter_upwards [t.continuousAt.eventually h.eqn] with y u

  simpa only [go, Jump, disc.z_shift, full, inc, Function.comp_def, Skin.jet_add_right,
    Skin.foot, Skin.sp_shift] using u

lemma fresh_go : Fresh (Yard.g ∘ go) x := by
  intro k
  apply (walk Jump (jlong (go x) k)).congr
  exact .of_forall (.of_forall fun y => by simp [go, Jump, disc.bg_shift])

lemma scan_step (k : Ev (Slot s i)) (a : Ev (Here s x)) :
    Scan (P 0.9 c) (ray s i c ∘ ESU.shift hop - ray s i c) x := by
  have l := a.mono Here.look
  have r : Ev (Look s (go x)) := by filter_upwards [tape, a] with _ t a; exact t.shift a
  have e : J (powM 1.25) (Yard.g ∘ go - Yard.g) x := by
    apply (smallDelta (f := Yard.g - disc.bg) YardOK.long.small
      (tape.mono fun t => t.long.smooth.sub disc.cd_bg) (here_reach k l)).congr
    exact .of_forall (.of_forall fun _ => by simp [go, Jump, disc.bg_shift])
  exact stereo a.right fresh_go (jlong x) (shiftShot (rayShot k r)) (rayShot k l)
    e (post_price k l) (post_step k a) (by price [])

lemma descend {F : ESU → Phase} {x} (h : ContDiffAt ℝ ∞ (F ∘ disc.showP) x) :
    CmAt ESU ∞ F (disc.showP x) := by
  have a := disc.chartAt (disc_dom x)
  apply (a.back_cd.cmAt.postcomp (p := F ∘ disc.showP) (by rwa [a.back])).congr_of_eventuallyEq
  filter_upwards [((ESU.cm_z (k := ∞) _).continuousAt.eventually_ne a.off)] with q hq
  simp [disc.showP_back hq]

lemma read_scan (a : Ev (0 ≤ z x)) (word : Hy (List (Fin 4))) (l : Ev (word.length ≤ 80))
    (scan : ∀ y : Hy (V 4), Ev (y ∈ disc.checks x) → Scan A F y) :
    ‖Ederivs word F (disc.showP x)‖ ≲[cuff] A := by
  have c : Ev (∀ y ∈ disc.checks x, ContDiffAt ℝ ∞ (F ∘ disc.showP) y) :=
    ev_forall.mpr fun y => ev_imp.mpr fun h => (scan y h).cd
  obtain ⟨B, m, _, e⟩ := jetAt_uniform cuff (· ∈ disc.checks x) (fun _ => 83) (fun _ => A)
    (fun _ y => z y ^ 3 • F (disc.showP y)) id fun y h => (scan y h).price
  obtain ⟨C, _, b⟩ := disc.unweight Phase 80 3
  obtain ⟨w, k⟩ := Booth.words l
  obtain ⟨D, d, r⟩ := disc.ed_le_jnorm Phase w

  have t : Ev (‖Ederivs word F (disc.showP x)‖ ≤ D * (C * (B*|A|))) := by
    filter_upwards [strip a, l, c, e, k] with _ a l c e k
    rw [k] at l ⊢
    exact (r a (descend (c _ (disc.checks_self _)))).trans (mul_le_mul_of_nonneg_left
      ((jnorm_mono l).trans (b a c (fun y h => (e y h).2))) d.le)
  price [t, m]

lemma soften {t r : ℝ} (e : t < r) (h : A ≲[cuff] P r c) :
    Ev (A ≤ P t c) := by price [e, h, taperM]

variable {p : Hy ESU} {word : Hy (List (Fin 4))}

lemma view (half : Ev (p ∈ ESU.half)) (l : Ev (word.length ≤ 80)) {t r : ℝ} (e : t < r)
    (scan : ∀ y : Hy (V 4), Ev (y ∈ disc.checks (disc.back p)) → Scan (P r c) F y) :
    Ev (‖Ederivs word F p‖ ≤ P t c) := by
  have m := soften e (read_scan (half.mono disc.positive_half) _ l scan)
  filter_upwards [half, m] with _ h b
  rwa [(disc.chart_half h).showP] at b

lemma free_bound : Ev (∀ (i : Cal) c, ∀ p ∈ ESU.half, ∀ w : List (Fin 4), w.length ≤ 80 →
    ‖Ederivs w (idle i c) p‖ ≤ P (-0.02) c) := by
  refine ev_forall'.mpr fun i => ev_forall.mpr fun c => ev_forall.mpr fun p =>
    ev_imp.mpr fun a => ev_forall.mpr fun w => ev_imp.mpr fun l =>
      view a l ?_ (fun y e => scan_free ?_ i)
  · norm_num
  filter_upwards [a, e] with _ a e
  exact (disc.checks_half (disc_dom _) (disc.positive_half a) e).2.2

lemma checks (a : Ev (p ∈ window s)) (e : Ev (x ∈ disc.checks (disc.back p))) :
    Ev (Here s x) := by
  filter_upwards [a, e] with _ a e; exact (window_here _ a).check e

structure Score [UIdx] (s : ℝ) (i : Cal) (c : ℂ) (p : ESU) (w : List (Fin 4)) : Prop where
  bound : ‖Ederivs w (ray s i c) p‖ ≤ P (-0.02) c
  diff : ‖Ederivs w (ray s i c - idle i c) p‖ ≤ P 0.455 c
  step : ‖Ederivs w (ray s i c ∘ ESU.shift hop - ray s i c) p‖ ≤ P 0.88 c
  secular (t : ℝ) (ht : center t) (hp : p ∈ window t) :
    ‖Ederivs w (ray s i c - ray t i c - trail s t i c) p‖ ≤ P 1.36 c

lemma score (k : Ev (Slot s i)) : Ev (∀ c, ∀ p ∈ window s,
    ∀ w : List (Fin 4), w.length ≤ 80 → Score s i c p w) := by
  refine ev_forall.mpr fun c => ev_forall.mpr fun p =>
    ev_imp.mpr fun a => ev_forall.mpr fun w => ev_imp.mpr fun l => ?_
  have half := a.mono fun h => h.1
  have e : Ev (∀ t, center t → p ∈ window t →
      ‖Ederivs w (ray s i c - ray t i c - trail s t i c) p‖ ≤ P 1.36 c) := by
    refine ev_forall.mpr fun t => ev_imp.mpr fun j => ev_imp.mpr fun b =>
      view half l ?_ (fun _ e => scan_cohere k ?_ ((checks a e).mono Here.look) ((checks b e).mono Here.look))
    · norm_num
    filter_upwards [k, j] with _ k j; exact ⟨j, k.2⟩
  filter_upwards [e,
    view half l (c := c) (t := -0.02) (by norm_num)
      (fun _ e => scan_ray k ((checks a e).mono Here.look)),
    view half l (c := c) (t := 0.455) (by norm_num)
      (fun _ e => scan_diff k ((checks a e).mono Here.look)),
    view half l (c := c) (t := 0.88) (by norm_num)
      (fun _ e => scan_step k (checks a e))] with _ e a b c
  exact ⟨a, b, c, e⟩

/-! ## Varying the residual -/

lemma inv_price (n : Near (𝓝 y) (foot x)) (a : z y ≠ 0) : J 1 invZ x :=
  ((jfoot n).comp_left (.of_near (cd_invZ a) n)).congr
    (.of_forall (.of_forall fun _ => by simp [invZ, foot, z, Skin.foot_eq, disc.z_shift]))

lemma body_price (b : J 1 invZ x) (h : J A f x) : J A (body f) x :=
  (b.smul h).mono (by price [])

lemma body_diff (b : J 1 invZ x) (h : J A (f-g) x) : J A (body f - body g) x :=
  (body_price b h).congr (.of_forall (.of_forall fun _ => (smul_sub ..).symm))

lemma body_stat (y) : jet (body disc.bg) (foot y) = jet (body disc.bg) y := by
  rw [foot, Skin.foot_eq, ← Skin.jet_add_right]
  simp [body, Skin.physical, disc.z_shift, disc.bg_shift]
  rfl

lemma body_meet (n : Near (𝓝 y) (foot x)) (a : z y ≠ 0) (h : Fresh f x) :
    J 1 (jet (body f)) x ∧ Near (𝓝 (jet (body disc.bg) y)) (jet (body f) x) := by
  have b := inv_price n a
  exact ⟨fun _ => jet_price (body_price b (compare h n).1 _),
    jet_meet n (cd_body a disc.cd_bg.contDiffAt) body_stat
      (body_price b (baseline n).1) (body_diff b h)⟩

lemma op_cd (a : z y ≠ 0) : ContDiffAt ℝ ∞ slopeOp (jet (body disc.bg) y) :=
  (cd_ric (j := jet (body disc.bg) y) (body_det (det_bg y) a)).fderiv_right le_rfl

lemma tax_cap (n : Near (𝓝 y) (foot x)) (a : z y ≠ 0) (u : Fresh f x) (r : Fresh g x)
    (e : J A (f-g) x) (h : Cap 100 B v x) :
    Cap 98 (A*B) (fun y => invZ y • (slopeOp (jet (body f) y) (jet (body v) y) -
      slopeOp (jet (body g) y) (jet (body v) y))) x := by
  have b := inv_price n a
  have m := jet_delta (body_price b (compare u n).1) (body_price b (compare r n).1) (body_diff b e)
  have k : Cap 98 B (jet (body v)) x :=
    jet_price (((b 100).smul h (.const _)).mono (by price []))
  have l : Cap 98 (A*B) (jet (body v) - jet (body v)) x := by
    simp only [sub_self]
    exact .zero
  have c := chord_price (body_meet n a u) (body_meet n a r) m k l (op_cd a) (.refl _)
  exact ((b _).smul c (.const _)).mono (by price [])

lemma tax_price (k : Ev (Slot s i)) (l : Ev (Look s x)) :
    Cap 0 (P 1.4 c) (fun _ => tax x (post s i c)) x := by
  by_cases z : Ev (z x < 0.1)
  · apply JetAt.zero.congr
    filter_upwards [z] with _ a
    exact .of_forall (fun _ => ite_eq_left a)
  have e := ev_not.mpr z
  clear z
  obtain ⟨y, n⟩ := limit (strip l.right)
  have a : 0.1 ≤ z y := by
    refine (Near.const _).le (n.map_nhds disc.cd_z.continuous.continuousAt) ?_
    filter_upwards [e] with _ a
    rw [foot, Skin.foot_eq, z, disc.z_shift]
    exact not_lt.mp a
  have p := tax_cap n (by linarith) (jlong x) (turned_cost k l) (turn_gap k l)
    (post_price k l (c := c))
  apply ((JetAt.const p.val).mono (by price [])).congr
  filter_upwards [e] with _ e
  exact .of_forall (fun _ => by dsimp only; rw [tax, ite_eq_right e, sub_apply])

variable {r : Hy (ℝ → Rep)}
abbrev paid [UIdx] (c : ℂ) (r : ℝ → Rep) (x : V 4) :=
  ‖delta r (Yard.psi x)‖ ≤ P 1.4 c

lemma wt_price : Cap 0 1 (fun _ => (wt x)⁻¹) x := by
  have n : Near (𝓝 1) (Yard.scale x) := by
    simpa using (ash (x := x) scale_small).add (.const 1)
  obtain ⟨C, _, b⟩ := (n.map_nhds ((continuousAt_id.pow 2).inv₀ (by simp))).bounded
  change Ev (‖(wt x)⁻¹‖ < C) at b
  exact .const (by price [b])

lemma record_price (k : Ev (Slot s i)) (l : Ev (Look s x)) (p : Ev (paid c r x)) :
    Cap 0 (P 1.4 c) (fun _ => record x (post s i c) r) x := by
  have t : Cap 0 (P 1.4 c) (fun _ => delta r (Yard.psi x)) x :=
    .const (by unfold paid at p; price [p])
  exact ((wt_price.smul (cap_pull t (.const push_price.val)) (.const _)).mono
    (by price [])).add (tax_price k l)

lemma resid_price (a : Ev (0 ≤ z x)) (b : Ev (|x 0| ≤ Yard.reach)) :
    Cap 0 (m^2) (fun _ => Yard.resid x) x := by
  have p : Ev (‖Yard.resid x‖ ≤ m^2) := by
    filter_upwards [a, b, YardOK.negligible 0 2] with _ a b h
    exact (norm_le_jnorm 0 ..).trans (h x b a)
  exact .const (by price [p])

lemma receipt_cap (k : Ev (Slot s i)) (l : Ev (Look s x)) (p : Ev (paid c r x)) :
    Cap 0 (P 1.4 c) (fun _ => receipt s i c r x) x := by
  obtain ⟨y, n⟩ := limit (strip l.right)
  have q := n.prodMk (compare (jlong x) n).2
  have h := cd_port (disc.near_bg (disc_dom y))
  have b := AllJetAt.of_near (b := cuff) h q
  have d := AllJetAt.of_near (b := cuff) (h.fderiv_right (le_refl (∞:ℕ∞ω))) q

  have v : Cap 0 (P (-0.011) c) (fun _ => ((0:V 4), post s i c x)) x :=
    JetAt.zero.prodMk (.const (post_price k l).val)
  have e := (JetAt.const d.val).clm_apply v (.const _)
  have t := e.clm_apply (resid_price l.right (here_reach k l)) (.const _)
  exact (t.mono (by price [])).add
    (((JetAt.const b.val).clm_apply (record_price k l p) (.const _)).mono (by price []))

lemma kiosk (k : Ev (Slot s i)) :
    Ev (∀ c r x, Look s x → paid c r x → ‖receipt s i c r x‖ ≤ P 1.37 c) := by
  refine ev_forall.mpr fun c => ev_forall.mpr fun r => ev_forall.mpr fun x =>
    ev_imp.mpr fun l => ev_imp.mpr fun p => ?_
  exact soften (by norm_num) (receipt_cap k l p).val

lemma focus (k : Ev (Slot s i)) : Ev (Focus s i) := by
  filter_upwards [board, k, kiosk k, score k] with _ b k price score
  refine ⟨b.smooth k, b.linear k, ?_, b.shows k, b.flip k,
    fun c p h w l => (score c p h w l).bound,
    fun c p h w l => (score c p h w l).diff,
    fun c p h w l => (score c p h w l).step,
    fun c p h w l => (score c p h w l).secular⟩

  intro c
  obtain ⟨r, h⟩ := b.focuses.jacobi (b.active k.1) k.2 c
  refine ⟨path s i c, fun p a => ?_⟩
  have l := (window_here _ a).look
  obtain ⟨w, t⟩ := h _ (b.lab_range l)
  rw [← (disc.chart_half a.1).showP]
  exact ⟨_, b.receive k l w, price _ _ _ l ((norm_le_jnorm _ ..).trans t)⟩

theorem lens : Lens where
  free_bound := free_bound
  focus := ev_forall.mpr fun _ => ev_imp.mpr fun a =>
    ev_forall'.mpr fun _ => ev_imp.mpr fun b => focus (a.and b)

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Soft.Geo.Clout.lens

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.Geo.Clout
