module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Pairs.Play.Wind
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.Reads
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationDisc
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFair

/-!
Axial averaging and the steering game
=====================================

The strategy in `Sky.play` reduces to a moment calculation
(`Forecast`: the estimate for arbitrary profiles and a symmetry
of the prediction at the opening profiles). See also `Wind`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Pairs.Play

set_option autoImplicit false

@[expose] public section

noncomputable section

open Ultra ZoomCalc Cal Polaris
open scoped Matrix ZoomCalc.Fast.Table ZoomCalc.Fast
variable [Zoom] {P : Pier} {r : Rates} {g : Layer} {V : Vega P} {t k h : ℝ}
local notation "τ" => (2 * K.pi)

/-!
Moment linearity and averaging of readings.
-/

section Reading

def front : KMat 4 4 →ₗ[K] KMat 3 3 where
  toFun := Pier.tang
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def atPt (P : Pier) (z : KV 2) (R : K) := pt 0 z (3 + P.s * R)

def atClip (P : Pier) (z : KV 2) (R : K) := pt 0 z (max 1 (3 + P.s * R))

def lens (b : Bool) (n : ℕ) (R : K) (y : KV 4) : KMat 4 4 →ₗ[K] KMat 3 3 :=
  let j := Jac (embed b) y
  { toFun := fun M => R ^ n • front (|j.det| • (j⁻¹ * M * (j⁻¹)ᵀ))
    map_add' := by intros; simp only [Matrix.add_mul, Matrix.mul_add, smul_add, map_add]
    map_smul' := by
      intro c x; simp only [Matrix.smul_mul, Matrix.mul_smul, map_smul, RingHom.id_apply]
      rw [smul_comm _ c, smul_comm (R ^ n) c] }

def glance (b : Bool) (F : Layer) (n : ℕ) (R : K) (y : KV 4) : KMat 3 3 :=
  R ^ n • front (Pier.density b F y)

lemma lens_eq (b F n R y) :
    glance b F n R y = lens b n R y (F (embed b y)) := rfl

lemma moment_eq (P : Pier) (b F n z) :
    P.moment b F n z = ∫ᶻ R in P.lowEdge..P.highEdge, glance b F n R (atPt P z R) := by
  change front _ = _
  rw [map_integralZ]
  exact integralZ_congr' fun _ _ => front.map_smul _ _

def meter (P : Pier) (b : Bool) (n : ℕ) (z : KV 2) : Layer →ₗ[K] KMat 3 3 where
  toFun F := P.moment b F n z
  map_add' := by
    intro F G; simp_rw [moment_eq, lens_eq, Pi.add_apply, map_add]
    exact integralZ_add ..
  map_smul' := by
    intro c F; simp_rw [moment_eq, lens_eq, Pi.smul_apply, map_smul]
    exact integralZ_smul ..

lemma embed_det [Polaris.Book] (b) {y} (e : 0 < y 3) : (Jac (embed b) y).det ≠ 0 := by
  rw [Book.det_embed]
  have nz : sign b ≠ 0 := by cases b <;> simp [sign]
  exact mul_ne_zero (mul_ne_zero
    (mul_ne_zero nz (by zprice +sign [])) (pow_ne_zero _ e.ne'))
    (pow_ne_zero _ (Book.factor_pos _).ne')

lemma lift_Clip (P : Pier) (z) : Lifts (atClip P z) := by
  refine LiftsOn.pi (fun i => ?_)
  fin_cases i
  · exact LiftsOn.const 0
  · exact LiftsOn.const (z 0)
  · exact LiftsOn.const (z 1)
  · exact (LiftsOn.const 1).max ((LiftsOn.const 3).add ((LiftsOn.const P.s).mul LiftsOn.id))

lemma lift_tr : Lifts (fun m : KMat 4 4 => mᵀ) :=
  LiftsOn.matrix (fun i j => LiftsOn.id.entry j i)

def clipView (P : Pier) (b : Bool) (n : ℕ) (z : KV 2) (a : K × KMat 4 4) :=
  lens b n a.1 (atClip P z a.1) a.2

lemma lift_view [Polaris.Book] (P : Pier) (b n z) : Lifts (clipView P b n z) := by
  let j (a : K × KMat 4 4) := Jac (embed b) (atClip P z a.1)
  have nz a : (j a).det ≠ 0 := embed_det b (one_pos.trans_le (le_max_left ..))
  have l : Lifts j := (LiftsOn.id.fst.post (lift_Clip P z)).post (Book.lifts_jac_embed b)
  have d : Lifts (fun a => (j a).det) :=
    ⟨fun w => (l.model w).det, fun _ e _ h => (l.models e h).det⟩
  have i : Lifts (fun a => (j a)⁻¹) :=
    ⟨fun w => (l.model w)⁻¹, fun a e _ h => (l.models e h).inv_mat (nz a)⟩
  have v : Lifts front :=
    LiftsOn.matrix fun i j => LiftsOn.id.entry i.castSucc j.castSucc
  exact (LiftsOn.id.fst.pow n).smul
    ((d.abs.smul ((i.matMul LiftsOn.id.snd).matMul (i.post lift_tr))).post v)

def view (P : Pier) (b : Bool) (F : Layer) (n : ℕ) (z : KV 2) (R : K) :=
  glance b F n R (atClip P z R)

lemma lift_view_layer [Polaris.Book] (P : Pier) (b n z) {F : Layer} (hf : Lifts F) :
    Lifts (view P b F n z) :=
  (LiftsOn.id.pair (((lift_Clip P z).post (Book.lifts_embed b)).post hf)).post
    (lift_view P b n z)

lemma lift_view_joint [Polaris.Book] (P : Pier) (b n z) {F : K → Layer} (hf : Lifts (Function.uncurry F)) :
    Lifts (fun a : K × K => view P b (F a.2) n z a.1) :=
  (LiftsOn.id.fst.pair
    ((LiftsOn.id.snd.pair (LiftsOn.id.fst.post
      ((lift_Clip P z).post (Book.lifts_embed b)))).post hf)).post
        (lift_view P b n z)

namespace Sky

variable (H : Sky V r g)

include H

lemma ordering : P.lowEdge ≤ P.highEdge := by
  unfold Pier.lowEdge Pier.highEdge
  linarith only [H.ep_pos]

lemma window_price {R} (e : P.lowEdge ≤ R) (e' : R ≤ P.highEdge) : Price 0 R := by
  unfold Pier.lowEdge rp at e
  unfold Pier.highEdge rp at e'
  zprice +sign [e, e', H.ep_exact]

lemma pt_pos {R} (h : Price 0 R) : 0 < 3 + P.s * R :=
  lt_trans (by norm_num) (H.actual h).1

lemma clipped {R} (h : Price 0 R) (z) : atClip P z R = atPt P z R := by
  rw [atClip, max_eq_right (le_trans (by norm_num) (H.actual h).1.le)]
  rfl

lemma moment_clip (b F n z) :
    P.moment b F n z = integralZ (boxZ P.lowEdge P.highEdge) (view P b F n z) := by
  rw [moment_eq]
  apply integralZ_congr'
  intro R hR
  have e := bounds H.ordering hR
  rw [view, H.clipped (H.window_price e.1 e.2)]

variable [IntegrationTheory] [GenericTheory] [Polaris.Book] {F : K → Layer}

lemma moment_swap (hf : Lifts (Function.uncurry F)) (b n z) (a c : K) :
    P.moment b (fun x => ∫ᶻ θ in a..c, F θ x) n z = ∫ᶻ θ in a..c, P.moment b (F θ) n z := by
  simp_rw [H.moment_clip]
  refine Eq.trans ?_ (integralZ_swap_finite (f := fun R θ => view P b (F θ) n z R)
    ((lift_view_joint P b n z hf).mono (Set.subset_univ _)))
  refine integralZ_congr' (fun R _ => ?_)
  exact map_integralZ _ _ (lens ..)

lemma moment_lift (hf : Lifts (Function.uncurry F)) (b n z) :
    Lifts (fun θ => P.moment b (F θ) n z) := by
  simp_rw [H.moment_clip]
  apply LiftsOn.integralZ_finite (f := fun θ R => view P b (F θ) n z R)
  exact (LiftsOn.id.snd.pair LiftsOn.id.fst).post (lift_view_joint P b n z hf)

end Sky

/-- Candidate before imposing axial symmetry and reversal.
Besides ordinary requirements we control the two moments to
higher precision around a shared target `μ` (with scale `c`). -/
structure Tune (P : Pier) (r : Rates) (g : Layer) (h : ℝ)
    (μ : ℕ → KV 2 → KMat 3 3) (c : K) (F : Layer) : Prop where
  symm (x) : (F x).IsSymm
  time (x) : AxK.StationaryAt F x
  lifts : Lifts F
  wide (x) : Hol F (P.box r.w x)
  price (x) : Price h (F x)
  off {x} : x ∉ strip P → F x = 0
  div {x} : x ∉ tip P → EE.Spot.divDen g F x = 0
  close {b z} : z ∈ disk P → ∀ n ≤ 1,
    Price (h + r.extra) (P.moment b F n z - c • μ n z)

variable {μ : ℕ → KV 2 → KMat 3 3} {c : K} {F : Layer}
variable [AxK.Theory]

lemma Tune.niceM (f : Tune P r g h μ c F) (x) : niceM F x := boxed_nice (f.wide x)

variable [Cal.ZoomTheory]

lemma Tune.add (f : Tune P r g h μ c F) {d G} (j : Tune P r g h μ d G) :
    Tune P r g h μ (c + d) (F + G) where
  symm x := (f.symm x).add (j.symm x)
  time x t := congrArg₂ (· + ·) (f.time x t) (j.time x t)
  lifts := f.lifts.add j.lifts
  wide x := (f.wide x).add (j.wide x)
  price x := (f.price x).add (j.price x)
  off hn := by rw [Pi.add_apply, f.off hn, j.off hn, add_zero]
  div hn := ((EE.Spot.divDen_linear _).add (f.niceM _) (j.niceM _)).trans (by
    rw [f.div hn, j.div hn, add_zero])
  close {b z} hz n hn := by
    change Price _ (meter P b n z (F + G) - _)
    rw [map_add, add_smul, add_sub_add_comm]
    exact (f.close hz n hn).add (j.close hz n hn)

lemma Tune.scale (f : Tune P r g h μ c F) {d} (hd : Price 0 d) :
    Tune P r g h μ (d * c) (d • F) where
  symm x := (f.symm x).smul d
  time x t := congrArg (d • ·) (f.time x t)
  lifts := (LiftsOn.const d).smul f.lifts
  wide x := (Hol.const d).smul (f.wide x)
  price x := (hd.smul (f.price x)).mono (zero_add _).ge
  off hn := by rw [Pi.smul_apply, f.off hn, smul_zero]
  div hn := ((EE.Spot.divDen_linear _).smul d (f.niceM _)).trans (by
    rw [f.div hn, smul_zero])
  close {b z} hz n hn := by
    change Price _ (meter P b n z (d • F) - _)
    rw [map_smul, mul_smul, ← smul_sub]
    exact (hd.smul (f.close hz n hn)).mono (zero_add _).ge

section

variable [IntegrationTheory] {W : K → Layer}
variable (lift : Lifts (Function.uncurry W)) (tone : ∀ θ, Tune P r g h μ c (W θ))

def playSum (W : K → Layer) : Layer := fun x => ∫ᶻ θ in 0..τ, W θ x

omit [AxK.Theory] [Cal.ZoomTheory] [IntegrationTheory] in
private lemma sum_entry (f : K → KMat 4 4) (i j) :
    integralZ (boxZ 0 τ) f i j = ∫ᶻ θ in 0..τ, f θ i j := by
  let e : KMat 4 4 →ₗ[K] K :=
    { toFun := fun M => M i j, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  exact map_integralZ _ f e

include lift

omit [AxK.Theory] [Cal.ZoomTheory] [IntegrationTheory] in
private lemma joint_slice (x) : LiftsOn (fun θ => W θ x) (boxZ 0 τ).set :=
  (LiftsOn.id.pair (.const _)).post lift

include tone

omit [AxK.Theory] [Cal.ZoomTheory] in
private lemma sum_wide (x) : Hol (playSum W) (P.box r.w x) :=
  hol_integralZ (f := fun y θ => W θ y)
    (fun θ _ => (tone θ).wide x) (fun y _ => (joint_slice lift y).integrableZ)

open EE.Spot

private lemma sum_dm (x a i j) :
    dm (playSum W) x a i j = ∫ᶻ θ in 0..τ, dm (W θ) x a i j := by
  have n := boxed_nice (sum_wide lift tone x)
  have d := hasDifZ_integralZ_finite_hol (f := fun y θ => W θ y)
    (fun θ _ => (tone θ).wide x) (fun y _ => joint_slice lift y)
    (near_box P r.w x) (Pi.single a 1)
  rw [dm, Matrix.of_apply, ← n.difZ_D]
  unfold playSum
  rw [d.difZ, sum_entry]
  exact integralZ_congr' (fun θ _ => ((tone θ).niceM x).difZ_D a i j)

private lemma sum_div {x} (hx : x ∉ tip P) : divDen g (playSum W) x = 0 := by
  funext i
  trans ∫ᶻ θ in 0..τ, divDen g (W θ) x i
  · simp only [divDen, EE.divDen, integralZ_add, integralZ_sum, integralZ_const_mul, sum_dm lift tone]
    simp only [playSum, sum_entry]
  · exact (integralZ_congr' (fun θ _ => congrFun ((tone θ).div hx) i)).trans (integralZ_zero _)

variable [GenericTheory]

lemma Sky.sumTune [Polaris.Book] (H : Sky V r g) :
    Tune P r g h μ (τ * c) (playSum W) := by
  have mass : Price 0 (boxZ 0 τ).mass := by
    rw [boxZ_mass_k, sub_zero]; exact τ_cost.price
  refine {
    symm := ?_
    time := ?_
    lifts := LiftsOn.integralZ_finite (f := fun y θ => W θ y)
      ((LiftsOn.id.snd.pair LiftsOn.id.fst).post lift)
    wide := sum_wide lift tone
    price := fun x => (price_integralZ_finite mass (joint_slice lift x)
      (fun θ _ => (tone θ).price x)).mono (zero_add _).ge
    off := fun hx => (integralZ_congr' (fun θ _ => (tone θ).off hx)).trans (integralZ_zero _)
    div := sum_div lift tone
    close := ?_
  }
  · intro x; ext i j
    rw [Matrix.transpose_apply, playSum, sum_entry, sum_entry]
    exact integralZ_congr' (fun θ _ => ((tone θ).symm x).apply i j)
  · intro x t
    exact integralZ_congr' (fun θ _ => (tone θ).time x t)
  · intro b z e n hn
    have l := H.moment_lift lift b n z
    have d := integralZ_const (boxZ 0 τ) (c • μ n z)
    rw [boxZ_mass_k, sub_zero, smul_smul] at d
    unfold playSum
    rw [H.moment_swap lift, ← d, ← integralZ_sub]
    exact (price_integralZ_finite mass ((l.sub (.const _)).mono (Set.subset_univ _))
      (fun θ _ => (tone θ).close e n hn)).mono (zero_add _).ge

end

end Reading

/-!
Axial symmetries and the two caps.
-/

section Spin

section

variable {m n : ℕ}

/-- Congruence action. -/
def swing (G : KMat m n) : KMat n n →ₗ[K] KMat m m where
  toFun X := G * X * Gᵀ
  map_add' _ _ := by rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' _ _ := by rw [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]

lemma swing_eq (G : KMat m n) (X) : swing G X = G * X * Gᵀ := rfl

lemma swing_mul {l} (D : KMat l m) (G : KMat m n) (X) :
    swing D (swing G X) = swing (D * G) X := by
  simp only [swing_eq, Matrix.transpose_mul, Matrix.mul_assoc]

lemma swing_one (X : KMat n n) : swing 1 X = X := by simp [swing_eq]

lemma swing_rank (G : KMat m n) (x) :
    swing G (Matrix.vecMulVec x x) = Matrix.vecMulVec (G *ᵥ x) (G *ᵥ x) := by
  rw [swing_eq, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.vecMul_transpose]

lemma swing_cancel {D G : KMat n n} (e : D * G = 1) (X) :
    swing D (swing G X) = X := by rw [swing_mul, e, swing_one]

lemma tr_price {G : KMat m n} (p : Price k G) : Price k Gᵀ :=
  price_matrix_iff.mpr fun i j => p.entry j i

lemma swing_price {G : KMat m n} (p : Price 0 G) {X} (q : Price k X) :
    Price k (swing G X) :=
  ((p.matMul q).matMul (tr_price p)).mono (by simp)

end

def top (x : KV 4) : KV 3 := fun i => x i.castSucc

lemma front_tr (F) : front Fᵀ = (front F)ᵀ := rfl

lemma front_rank (x) : front (Matrix.vecMulVec x x) = Matrix.vecMulVec (top x) (top x) := rfl

lemma front_one : front 1 = 1 := by
  ext i j
  change (1 : KMat 4 4) i.castSucc j.castSucc = _
  simp only [Matrix.one_apply, (Fin.castSucc_injective _).eq_iff]

def NoRad (F : KMat 4 4) := ∀ i : Fin 3, F i.castSucc 3 = 0

lemma NoRad.mul {F} (e : NoRad F) (G) :
    front (F * G) = front F * front G := by
  ext i j
  change (F * G) i.castSucc j.castSucc = _
  rw [Matrix.mul_apply, Fin.sum_univ_castSucc, show Fin.last 3 = 3 from rfl, e, zero_mul, add_zero]
  rfl

lemma NoRad.vec {F} (e : NoRad F) (x) : top (F *ᵥ x) = front F *ᵥ top x := by
  funext i
  change ∑ j, F i.castSucc j * x j = _
  rw [Fin.sum_univ_castSucc, show Fin.last 3 = 3 from rfl, e, zero_mul, add_zero]
  rfl

lemma NoRad.front_swing {F} (e : NoRad F) (G) :
    front (swing F G) = swing (front F) (front G) := by
  have right : front (G * Fᵀ) = front G * (front F)ᵀ := by
    apply Matrix.transpose_injective
    rw [← front_tr, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.transpose_transpose, e.mul, front_tr]
  rw [swing_eq, Matrix.mul_assoc, e.mul, right, ← Matrix.mul_assoc]; rfl

def spin (θ : K) (z : KV 2) : KV 2 :=
  ![K.cos θ * z 0 - K.sin θ * z 1, K.sin θ * z 0 + K.cos θ * z 1]

def turn3 (θ : K) := front (AxK.rotM θ)

lemma spin_dot (θ) (z w) : spin θ z ⬝ᵥ spin θ w = z ⬝ᵥ w := by
  simp [spin, dotProduct, Fin.sum_univ_two]
  linear_combination (z 0 * w 0 + z 1 * w 1) * K.sin_sq_add_cos_sq θ

lemma spin_factor (θ z) : factor (spin θ z) = factor z := by rw [factor, spin_dot]; rfl

lemma disk_spin (θ) {z} (e : z ∈ disk P) : spin θ z ∈ disk P := by
  change _ ⬝ᵥ _ ≤ _
  rw [spin_dot]; exact e

lemma spin_smul (θ c : K) (z) : spin θ (c • z) = c • spin θ z := by
  funext i; fin_cases i <;> simp [spin] <;> ring

lemma flat_rot (θ) : NoRad (AxK.rotM θ) := by intro i; fin_cases i <;> rfl

lemma rot_pt (θ t z r) : AxK.rot θ (pt t z r) = pt t (spin θ z) r := by
  funext i; fin_cases i <;> rfl

lemma top_pt (t z r) : top (pt t z r) = ktx t z := by
  funext i; fin_cases i <;> rfl

lemma rot_chart_zero (θ y) : AxK.rot θ (embed false y) = embed false (AxK.rot θ y) := by
  have qrot : q (AxK.rot θ y) = spin θ (q y) := by
    funext i; fin_cases i <;> rfl
  rw [embed, embed, qrot, Polaris.unit, Polaris.unit, spin_factor]
  funext i
  fin_cases i
  · rfl
  · change K.cos θ * (y 3 * (factor (q y) * q y 0)) - K.sin θ * (y 3 * (factor (q y) * q y 1)) =
      y 3 * (factor (q y) * (K.cos θ * q y 0 - K.sin θ * q y 1))
    ring
  · change K.sin θ * (y 3 * (factor (q y) * q y 0)) + K.cos θ * (y 3 * (factor (q y) * q y 1)) =
      y 3 * (factor (q y) * (K.sin θ * q y 0 + K.cos θ * q y 1))
    ring
  · rfl

section
variable [AxK.Theory]

lemma ortho_rot (θ) : (AxK.rotM θ)ᵀ * AxK.rotM θ = 1 := by
  rw [AxK.transpose_rotM, ← AxK.rotM_add, neg_add_cancel, AxK.rotM_zero]

lemma turn_price (θ) : Price 0 (turn3 θ) :=
  price_matrix_iff.mpr fun i j => (AxK.price_rotM θ).entry i.castSucc j.castSucc

lemma turn_vec (θ t z) : turn3 θ *ᵥ ktx t z = ktx t (spin θ z) := by
  rw [turn3, ← top_pt _ _ 0, ← (flat_rot θ).vec, AxK.rotM_mulVec, rot_pt, top_pt]

lemma turn_ortho (θ) : (turn3 θ)ᵀ * turn3 θ = 1 := by
  have flat : NoRad (AxK.rotM θ)ᵀ := by rw [AxK.transpose_rotM]; exact flat_rot _
  rw [turn3, ← front_tr, ← flat.mul, ortho_rot, front_one]

end

/-- Orthogonal symmetry of the set-up. We need rotations and
reversal, and in particular their action in each polar chart. -/
structure Motion (g : Layer) where
  f : KV 4 → KV 4
  G : KMat 4 4
  pole : Bool → Bool
  angle : Bool → K
  embed (b y) : f (Polaris.embed b y) = Polaris.embed (pole b) (AxK.rot (angle b) y)
  mul (x) : G *ᵥ x = f x
  hol : Hol f Set.univ
  lifts : Lifts f
  jac (x) : Jac f x = G
  price : Price 0 G
  orth : Gᵀ * G = 1
  det : |G.det| = 1
  metric (x) : g (f x) = swing G (g x)
  srad (x) : AxK.srad (f x) = AxK.srad x
  cyl (x) : AxK.cylrad (f x) = AxK.cylrad x
  shift (x t) : ∃ t', f (AxK.shiftT t x) = AxK.shiftT t' (f x)

section

variable [AxK.Theory]

def Sky.reverse (H : Sky V r g) : Motion g where
  f := AxK.rev
  G := AxK.revM
  pole b := !b
  angle _ := 0
  embed b y := by
    rw [AxK.rot_zero]
    cases b
    · rfl
    · exact AxK.rev_rev _
  mul := AxK.revM_mulVec
  hol := AxK.hol_rev
  lifts := AxK.model_rev.lifts
  jac := AxK.jac_rev
  price := AxK.price_revM
  orth := by rw [AxK.transpose_revM, AxK.revM_mul_self]
  det := by rw [AxK.det_revM, abs_neg, abs_one]
  metric x := by rw [swing_eq, AxK.transpose_revM]; exact H.cloud.rev x
  srad := AxK.srad_rev
  cyl := AxK.cylrad_rev
  shift x t := ⟨_, AxK.rev_shiftT t x⟩

def Sky.rotate (H : Sky V r g) (θ : K) : Motion g where
  f := AxK.rot θ
  G := AxK.rotM θ
  pole b := b
  angle b := if b then -θ else θ
  embed b y := by
    cases b
    · exact rot_chart_zero θ y
    · change AxK.rot θ (AxK.rev (embed false y)) = AxK.rev (embed false (AxK.rot (-θ) y))
      rw [← rot_chart_zero, AxK.rev_rot, neg_neg]
  mul := AxK.rotM_mulVec θ
  hol := AxK.hol_rot_const θ
  lifts := ((LiftsOn.const θ).pair LiftsOn.id).post AxK.model_rot.lifts
  jac := AxK.jac_rot θ
  price := AxK.price_rotM θ
  orth := ortho_rot θ
  det := by rw [AxK.det_rotM, abs_one]
  metric x := (H.cloud.toric x).axial θ
  srad := AxK.srad_rot θ
  cyl := AxK.cylrad_rot θ
  shift x t := ⟨_, AxK.rot_shiftT θ t x⟩

end

namespace Motion

variable (m : Motion g)

def act (F : Layer) : Layer := fun x => swing m.Gᵀ (F (m.f x))

lemma det_ne : m.G.det ≠ 0 := abs_ne_zero.mp (m.det.symm ▸ one_ne_zero)

lemma R (P : Pier) (x) : P.R (m.f x) = P.R x := by rw [Pier.R, m.srad]; rfl

lemma tilt (x) : u (m.f x) = u x := by rw [u, m.cyl, m.srad]; rfl

lemma strip_iff (x) : m.f x ∈ strip P ↔ x ∈ strip P := by simp only [strip, Set.mem_ofPred, R, tilt]

lemma tip_iff (x) : m.f x ∈ tip P ↔ x ∈ tip P := by simp only [tip, band, Set.mem_ofPred, R, tilt]

lemma box (x) : Set.MapsTo m.f (P.box t x) (P.box t (m.f x)) := by
  intro y h
  refine ⟨?_, by rw [m.R, m.R]; exact h.2⟩
  rw [← m.mul, ← m.mul, ← Matrix.mulVec_sub]
  obtain ⟨a, ha, p⟩ := h.1
  exact (m.price.mulVec p).high (by simpa using ha)

lemma inv : m.G⁻¹ = m.Gᵀ := Matrix.inv_eq_left_inv m.orth

lemma chart (x) : EE.Spot.IsChartAt m.f x :=
  ⟨niceV_zoom.mpr ⟨0, m.hol.mono (Set.subset_univ _)⟩, by rw [m.jac]; exact m.det_ne⟩

lemma pull : EE.Spot.pull m.f g = g := by
  funext x
  rw [EE.Spot.pull, EE.Spot.jac_self, m.jac, EE.pull, m.metric, swing_eq]
  simp only [Matrix.mul_assoc, m.orth, Matrix.mul_one]
  rw [← Matrix.mul_assoc, m.orth, Matrix.one_mul]

lemma pulled (F) : EE.Spot.pullDen m.f F = fun x => m.G.det • m.act F x := by
  funext x
  rw [EE.Spot.pullDen, EE.Spot.jac_self, m.jac, m.inv]; rfl

variable [AxK.Theory] [Polaris.Book] [Cal.ZoomTheory]

lemma jac_chart (b y) :
    m.G * Jac (Polaris.embed b) y =
    Jac (Polaris.embed (m.pole b)) (AxK.rot (m.angle b) y) * AxK.rotM (m.angle b) := by
  have n (c w) : niceV (Polaris.embed c) w := niceV_zoom.mpr ⟨0, Book.hol_embed c w⟩
  have rot : niceV (AxK.rot (m.angle b)) y :=
    niceV_zoom.mpr ⟨0, (AxK.hol_rot_const _).mono (Set.subset_univ _)⟩
  rw [← m.jac (Polaris.embed b y), ← Jac_comp (m.chart _).nice (n _ _), funext (m.embed b),
    Jac_comp (n _ _) rot, AxK.jac_rot]

lemma det_chart (b y) :
    |(Jac (Polaris.embed b) y).det| = |(Jac (Polaris.embed (m.pole b)) (AxK.rot (m.angle b) y)).det| := by
  have e := congrArg (fun j => |Matrix.det j|) (m.jac_chart b y)
  simpa only [Matrix.det_mul, abs_mul, m.det, AxK.det_rotM, abs_one, mul_one, one_mul] using e

lemma density (b F y) :
    Pier.density b (m.act F) y =
      swing (AxK.rotM (m.angle b))ᵀ
        (Pier.density (m.pole b) F (AxK.rot (m.angle b) y)) := by
  simp only [Pier.density, ← swing_eq]
  rw [act, m.embed, swing_mul, ← m.inv, ← Matrix.mul_inv_rev, m.jac_chart, m.det_chart,
    Matrix.mul_inv_rev, Matrix.inv_eq_left_inv (ortho_rot _), ← swing_mul, map_smul]

lemma glance_rotate (P : Pier) (b F n z R) :
    glance b (m.act F) n R (atPt P z R) =
      swing (turn3 (m.angle b))ᵀ
        (glance (m.pole b) F n R (atPt P (spin (m.angle b) z) R)) := by
  have flat : NoRad (AxK.rotM (m.angle b))ᵀ := by rw [AxK.transpose_rotM]; exact flat_rot _
  rw [glance, glance, m.density, flat.front_swing, atPt, rot_pt, front_tr, map_smul]
  rfl

lemma moment (P : Pier) (b F n z) :
    P.moment b (m.act F) n z =
      swing (turn3 (m.angle b))ᵀ (P.moment (m.pole b) F n (spin (m.angle b) z)) := by
  rw [moment_eq, moment_eq, map_integralZ]
  exact integralZ_congr' (fun _ _ => m.glance_rotate ..)

end Motion

def Axial (μ : ℕ → KV 2 → KMat 3 3) : Prop :=
  ∀ n ≤ 1, ∀ θ z, μ n (spin θ z) = swing (turn3 θ) (μ n z)

variable {μ : ℕ → KV 2 → KMat 3 3} {c : K} {F : Layer}

lemma Motion.act_lifts (m : Motion g) (l : Lifts F) : Lifts (m.act F) :=
  ((LiftsOn.const _).matMul (m.lifts.post l)).matMul (.const _)

lemma Sky.act_tune [AxK.Theory] [Polaris.Book] [Cal.ZoomTheory] [EE.Theory]
    (H : Sky V r g) (m : Motion g) (a : Axial μ) (f : Tune P r g h μ c F) :
    Tune P r g h μ c (m.act F) := by
  have wide (x) : Hol (m.act F) (P.box r.w x) :=
    ((f.wide _).comp (f := m.f) (m.hol.mono (Set.subset_univ _)) (m.box x)).linear (swing _)
  refine {
    symm := ?_
    time := ?_
    lifts := m.act_lifts f.lifts
    wide := wide
    price := fun _ => swing_price (tr_price m.price) (f.price _)
    off := ?_
    div := ?_
    close := ?_
  }
  · intro x
    rw [Motion.act, Matrix.IsSymm, swing_eq, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose (m.Gᵀ), (f.symm _).eq, Matrix.mul_assoc]
  · intro x t
    obtain ⟨u, e⟩ := m.shift x t
    rw [Motion.act, e, f.time _ u]; rfl
  · intro x hx
    rw [Motion.act, f.off (mt (m.strip_iff x).mp hx), map_zero]
  · intro x hx
    have e := (m.chart x).divDen_pull (H.cloud.metric _) (f.niceM _)
    rw [f.div (mt (m.tip_iff x).mp hx), Matrix.mulVec_zero, smul_zero, m.pull, m.pulled,
      (EE.Spot.divDen_linear _).smul _ (boxed_nice (wide x))] at e
    exact (smul_eq_zero.mp e).resolve_left m.det_ne
  · intro b z hz n hn
    have d := swing_price (tr_price (turn_price (m.angle b)))
      (f.close (b := m.pole b) (disk_spin (m.angle b) hz) n hn)
    rw [map_sub, a n hn, map_smul, swing_cancel (turn_ortho _)] at d
    rw [m.moment]
    exact d

end Spin

/-!
Toric reservation by axial averaging.
-/

section Chorus

variable {μ : ℕ → KV 2 → KMat 3 3} {c : K} {F : Layer}

def orbit (F : Layer) (θ : K) : Layer := fun x => swing (AxK.rotM θ)ᵀ (F (AxK.rot θ x))

def circle (F : Layer) := playSum (orbit F)

def mirror (F : Layer) : Layer := fun x => swing AxK.revMᵀ (F (AxK.rev x))

def chorus (F : Layer) : Layer := (τ + τ)⁻¹ • (circle F + mirror (circle F))

variable [AxK.Theory]

lemma lift_orbit (l : Lifts F) : Lifts (Function.uncurry (orbit F)) :=
  have r := (LiftsOn.id (A := K × KV 4) (U := Set.univ)).fst.post AxK.model_rotM.lifts
  have tr := r.post lift_tr
  (tr.matMul (AxK.model_rot.lifts.post l)).matMul (tr.post lift_tr)

omit [AxK.Theory] in
lemma sin_period (x : K) : K.sin (x + τ) = K.sin x ∧ K.cos (x + τ) = K.cos x := by
  have e : τ = K.real (2 * Real.pi) := by simp [K.pi, map_ofNat]
  rw [K.sin_add, K.cos_add, e, K.sin_real, K.cos_real]
  simp

lemma orbit_loop (l : Lifts F) (x) : Loop (fun θ => orbit F θ x) where
  lifts := (LiftsOn.id.pair (.const x)).post (lift_orbit l)
  period θ := by
    rw [orbit, orbit, AxK.rotM, AxK.rot, (sin_period θ).1, (sin_period θ).2]; rfl

lemma orbit_shift (F θ x t) :
    orbit F θ (AxK.rot t x) = swing (AxK.rotM t) (orbit F (θ + t) x) := by
  rw [orbit, orbit, AxK.rot_add, swing_mul, AxK.rotM_add, Matrix.transpose_mul,
    ← Matrix.mul_assoc, mul_eq_one_comm.mp (ortho_rot t), Matrix.one_mul]

lemma circle_spin [IntegrationTheory] (l : Lifts F) (θ x) :
    circle F (AxK.rot θ x) = swing (AxK.rotM θ) (circle F x) := by
  have e := (orbit_loop l x).shift θ
  unfold circle playSum
  rw [← e, map_integralZ]
  exact integralZ_congr' fun _ _ => orbit_shift ..

lemma mirror_circle_spin [IntegrationTheory] (l : Lifts F) (θ x) :
    mirror (circle F) (AxK.rot θ x) = swing (AxK.rotM θ) (mirror (circle F) x) := by
  have e : AxK.revM * AxK.rotM (-θ) = AxK.rotM θ * AxK.revM := by
    refine Matrix.ext_of_mulVec_single fun _ => ?_
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, AxK.rotM_mulVec,
      AxK.revM_mulVec, AxK.rev_rot, neg_neg, AxK.rotM_mulVec, AxK.revM_mulVec]
  rw [mirror, AxK.rev_rot, circle_spin l, AxK.transpose_revM, swing_mul, e,
    mirror, AxK.transpose_revM, swing_mul]

lemma chorus_spin [IntegrationTheory] (l : Lifts F) (θ x) :
    chorus F (AxK.rot θ x) = swing (AxK.rotM θ) (chorus F x) := by
  simp only [chorus, Pi.smul_apply, Pi.add_apply, circle_spin l, mirror_circle_spin l,
    map_add, map_smul]

lemma chorus_reverse (F x) : AxK.ReversibleAt (chorus F) x := by
  have e : chorus F (AxK.rev x) = swing AxK.revM (chorus F x) := by
    simp only [chorus, mirror, Pi.smul_apply, Pi.add_apply, AxK.rev_rev, AxK.transpose_revM,
      map_smul, map_add, swing_cancel AxK.revM_mul_self]
    rw [add_comm (circle F _)]
  rw [swing_eq, AxK.transpose_revM] at e
  exact e

variable [Cal.ZoomTheory] [IntegrationTheory] [GenericTheory] [EE.Theory] [Polaris.Book]

lemma Sky.chorus_tune (H : Sky V r g) (a : Axial μ) (f : Tune P r g h μ c F) :
    Tune P r g h μ c (chorus F) := by
  have avg : Tune P r g h μ (τ * c) (circle F) :=
    H.sumTune (lift_orbit f.lifts) (fun θ => H.act_tune (H.rotate θ) a f)
  have d : Price 0 (τ + τ)⁻¹ := by rw [← two_mul]; zprice [τ_cost]
  have combo := (avg.add (H.act_tune H.reverse a avg)).scale d
  rw [← add_mul τ, inv_mul_cancel_left₀ (add_pos τ_pos τ_pos).ne'] at combo
  exact combo

lemma Sky.reserve (H : Sky V r g) (a : Axial μ) (f : Tune P r g h μ c F) :
    ∃ J, Resonant P g r.w h J ∧
      ∀ b z, z ∈ disk P → ∀ i ≤ 1, Price (h + r.extra) (P.moment b (F - J) i z) := by
  have j := H.chorus_tune a f
  refine ⟨chorus F, {
    symm := j.symm
    toric := fun x => ⟨j.time x, fun θ => chorus_spin f.lifts θ x⟩
    rev := chorus_reverse F
    lifts := j.lifts
    wide := j.wide
    price := price_pi_iff.mpr j.price
    support := fun e => not_not.mp (mt j.off e)
    conservation := j.div }, ?_⟩
  intro b z hz i hi
  have d := (f.close (b := b) hz i hi).sub (j.close (b := b) hz i hi)
  rw [sub_sub_sub_cancel_right] at d
  change Price _ (meter P b i z _)
  rw [map_sub]
  exact d

end Chorus

/-!
Steering using a moment estimate.
-/

section Game

def center (V : Vega P) : Two.Weight := fun a => V.c a.2

def delta (V : Vega P) : Two.Weight := fun a => center V a - rp

/-- Angle-averaged prediction. The first launch moment used in
`Two` is relative to `V.c`, so we have a two-by-two triangular
change from our input profiles. -/
def oracle (V : Vega P) (p : Pair) (n : ℕ) (z : KV 2) : KMat 3 3 :=
  if n = 0 then Two.zeroMoment p.1 z
  else Two.firstMoment (p.2 - delta V * p.1) z + Two.zeroMoment (center V * p.1) z

/-- The moment estimate and symmetry of the opening prediction. -/
structure Forecast (V : Vega P) (r : Rates) : Prop where
  axial (h : ℝ) : Axial (oracle V (opening h))
  reading {k : ℝ} {s : Score} : (∀ b, Thrum P.T k (s b)) → ∀ b n, n ≤ 1 → ∀ z ∈ disk P,
    Price (k + r.model - P.T) (P.moment b (load V s) n z - oracle V (s b) n z)

/-- The invariant set of programs. -/
def repertoire (V : Vega P) (h : ℝ) : Set Voice :=
  {w | ∃ s, (∀ b, Buoyant P.T h (s b)) ∧ w = sing V h s}

lemma Profile.ofSolver {u} (h : Two.Profile t k u) : Profile t k u :=
  ⟨⟨h.toRegular⟩, fun x i => by simpa using (h.periodic x i 1 .one)⟩

lemma Profile.product {u v} (h : Profile t 0 u) (j : Profile t k v) : Profile t k (u * v) :=
  ⟨h.toReg.mul j.toReg, fun _ _ => by simp only [Pi.mul_apply, h.periodic, j.periodic]⟩

lemma disk_mono {a b : K} (p : 0 ≤ a) (e : a ≤ b) : Two.disk a ⊆ Two.disk b :=
  fun _ h => le_trans h (pow_le_pow_left₀ p e 2)

lemma offer_sub (o : Offer P k t) : Two.disk o.ρ ⊆ disk P :=
  disk_mono o.radius.1 o.radius.2

lemma den_bound (z) : 1 ≤ Two.den z :=
  le_add_of_nonneg_right (Finset.sum_nonneg (fun _ _ => mul_self_nonneg _))

lemma den_exact {z} (p : Price 0 z) : ExactPrice 0 (Two.den z) := by
  have d : Price 0 (Two.den z) :=
    Price.one.add ((p.dotZ p).mono (by simp))
  zprice +sign [d, den_bound z]

lemma gamma_price {z} (p : Price 0 z) : Price 0 (Two.gamma z) := by
  rw [Two.gamma, price_matrix_iff]
  intro i
  cases i using Fin.cases with
  | zero =>
    exact price_pi_iff.mp (Price.ktx (Price.one.neg) Price.zero)
  | succ i =>
    have row : Price 0 (fun j => ((if i = j then 1 else 0) - z i * z j / Two.den z) / Two.den z) :=
      price_pi_iff.mpr fun j => by
        split <;> zprice [den_exact p, p.apply i, p.apply j]
    simp only [Matrix.of_apply, Fin.cases_succ]
    exact price_pi_iff.mp (Price.ktx Price.zero row)

lemma lower_price {z} (p : Price 0 z) {F} (u : Price k F) : Price k (Two.lower z F) := by
  have v : Price 0 (Two.vol z)⁻¹ := by rw [Two.vol]; zprice +sign [den_exact p, den_bound z]
  exact (v.smul (((gamma_price p).matMul u).matMul (gamma_price p))).mono (by simp)

lemma lower_sub (z X Y) : Two.lower z X - Two.lower z Y = Two.lower z (X - Y) := by
  unfold Two.lower; rw [Matrix.mul_sub, Matrix.sub_mul, smul_sub]

lemma disk_price {a z} (p : Price 0 a) (e : z ∈ Two.disk a) : Price 0 z := by
  refine price_pi_iff.mpr fun i => ?_
  have d : (z i) ^ 2 ≤ a ^ 2 := by
    rw [pow_two]
    exact le_trans (Finset.single_le_sum (f := fun i => z i * z i)
      (fun _ _ => mul_self_nonneg _) (Finset.mem_univ i)) e
  zprice +sign [p, d]

lemma regular_mono {E R : Type} [Prices E] [Arcs E] [Reps E R] {f : KV 2 → E}
    (h : Two.Regular t k f) {j} (e : j ≤ k) : Two.Regular t j f :=
  {h with price := fun _ => (h.price _).mono e}

namespace Sky

variable (H : Sky V r g)

include H

lemma broad_model : r.extra + 101 * P.T ≤ r.model := by
  linarith only [H.cloud.medium, H.cloud.large, H.cloud.fine, H.T_pos]

lemma model_gt : P.T < r.model := by
  linarith only [H.broad_model, H.extra_pos, H.T_pos]

lemma disk_cost {z} (e : z ∈ disk P) : Price 0 z :=
  disk_price (by zprice [H.p_exact]) e

lemma center_reg : Reg P.T 0 (center V) :=
  ⟨⟨fun x => (H.sun.pitch.hol x.2).comp Hol.id.snd
      (fun _ d => (High.snd d).mono H.T_pos.le),
    LiftsOn.id.snd.post H.sun.pitch.lifts,
    fun _ => H.sun.pitch.price _⟩⟩

lemma delta_profile : Profile P.T 0 (delta V) :=
  ⟨H.center_reg.sub (Reg.const (by unfold rp; zprice [])), fun _ _ => rfl⟩

/-- Solve for the two profile increments at this pole. Successful
regardless of increments used at the other pole. -/
lemma adjust [Two.Theory] (m : Forecast V r) (b : Bool) (o : Offer P k r.extra) :
    ∃ p, Thrum P.T (k - 100 * P.T) p ∧
      ∀ s : Score, (∀ a, Thrum P.T (k - 100 * P.T) (s a)) → s b = p →
        o.Met b (k - r.gain / 1000) (k + r.extra) (-load V s) := by
  obtain ⟨u, v, X, f, U, D, hX, hf, inc, slope⟩ :=
    Two.solve o.radius.1 (o.radius.2.trans H.solve_radius) H.T_pos.le
      o.base o.top o.approx H.center_reg.toRegular
  have fst := Profile.ofSolver U
  have snd := (Profile.ofSolver D).add (H.delta_profile.product fst) le_rfl
  refine ⟨(u, v + delta V * u), ⟨fst, snd⟩, ?_⟩
  intro s good eq
  have err (z) (hz : z ∈ Two.disk o.ρ) (n) (hn : n ≤ 1) :
      Price (k + r.extra) (oracle V (u, v + delta V * u) n z - -P.moment b (-load V s) n z) := by
    have lin : -P.moment b (-load V s) n z = P.moment b (load V s) n z := by
      change -meter P b n z (-_) = _
      rw [map_neg, neg_neg]; rfl
    rw [lin, ← eq]
    exact (m.reading good b n hn z (offer_sub o hz)).sub_symm.mono
      (by linarith only [H.broad_model])
  have fee : k - r.gain / 1000 ≤ k - 100 * P.T := by linarith only [H.cloud.medium, H.T_pos]
  refine ⟨?_, X, f, regular_mono hX fee, regular_mono hf fee, ?_⟩
  · intro z hz
    rw [← sub_neg_eq_add (o.inc z)]
    exact (inc z hz).sub_trans (err z hz 0 (by decide))
  · intro z hz
    rw [← slope z hz, lower_sub]
    have c := err z hz 1 le_rfl
    simp only [oracle, Nat.reduceEqDiff, ite_false, add_sub_cancel_right] at c
    apply lower_price (H.disk_cost (offer_sub o hz))
    convert c using 1
    abel

variable [ElemTheory] [ArcTheory] [AxK.Theory] [Cal.ZoomTheory] [EE.Theory]

lemma opening_tune (m : Forecast V r) (h) :
    Tune P r g h (oracle V (opening h)) 1 (load V (fun _ => opening h)) := by
  have hp (b : Bool) := (opening_good r.w h).toThrum
  exact {
    symm := H.load_isSymm _
    time := fun _ => H.load_time
    lifts := H.load_lifts H.w_pos.le hp
    wide := fun _ => H.load_wide (.inl rfl) hp
    price := price_pi_iff.mp (H.load_price H.w_pos.le hp)
    off := fun e => not_ne_iff.mp (mt H.strip_load e)
    div := H.conserve (.inl rfl) hp
    close := fun hz n hn => by
      rw [one_smul]
      exact (m.reading (s := fun _ => opening h)
        (fun _ => (opening_good P.T h).toThrum) _ n hn _ hz).mono
          (by linarith only [H.broad_model, H.T_pos]) }

lemma opening_heat (m : Forecast V r) (h) :
    Tune P r g h (oracle V (opening h)) (-1)
      (heat V h (sing V h (fun _ => opening h))) := by
  rw [H.heat_eq (t := P.T) (fun _ => opening_good _ _)]
  simpa only [neg_one_smul, mul_one] using (H.opening_tune m h).scale Price.one.neg

lemma play [IntegrationTheory] [GenericTheory] [Polaris.Book] [Two.Theory]
    (m : Forecast V r) (h) : ∃ J S, Game V r g h J S := by
  obtain ⟨J, res, init⟩ := H.reserve (m.axial h) (H.opening_heat m h)
  refine ⟨J, repertoire V h, {
    reserved := res
    vocal := ?_
    init := ⟨_, ⟨_, fun _ => opening_good P.T h, rfl⟩, init⟩
    steer := ?_
  }⟩
  · rintro _ ⟨_, ok, rfl⟩; exact H.vocal ok
  · rintro _ ⟨s, ok, rfl⟩ k hk o
    choose d reg met using fun b => H.adjust m b (o b)
    let s' := s + d
    have ok' (b) : Buoyant P.T h (s' b) :=
      (ok b).update (reg b) (by linarith only [H.cloud.medium, H.T_pos, hk])
    refine ⟨sing V h s', ⟨_, ok', rfl⟩, ?_, ?_⟩
    · have dr (b) : Thrum P.T (k - 100 * P.T) (s' b - s b) := by
        rw [show s' b = s b + d b from rfl, add_sub_cancel_left]
        exact reg b
      exact (H.sing_change H.T_pos.le ok' ok dr).mono
        (by linarith only [H.cloud.medium, H.T_pos])
    · rw [H.heat_eq ok', H.heat_eq ok, ← neg_sub', load_sub, show s' - s = d by exact add_sub_cancel_left ..]
      exact fun b => met b d reg rfl

end Sky

end Game

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Pairs.Play
