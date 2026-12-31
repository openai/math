module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Vertical.Band.Setup


open OAI.Analysis.AsymptoticField GaugeSpace
open SeparatedParameters
open scoped Hyperfinite MovingDomain
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.Asymptotic

lemma cMat_crossHat [Scale] (x : AsymptoticVector3) : cMat (crossHat x) = crossHat (cVec x) := by
  ext i j
  simp only [cMat_apply, crossHat, Matrix.of_apply, cVec_apply]
  split_ifs <;> simp

end PressureFeedback.Asymptotic

namespace PressureFeedback.Vertical.Band

open PressureFeedback Analysis.AsymptoticField Set PolarPhase MovingDomain NonlinearStack Principal
open Wrapper Realm Matrix
open Real (exp)
open scoped FastCol Matrix.Norms.Elementwise Principal.Fast

namespace Problem

open Ladder

variable [Scale] [par : Params] [Separated par]
  (r : Problem) {e : r.Port} {t : 𝓡}

lemma readB (n) (e : r.Port) (ht : t ∈ r.w.c.dom) (θ) :
    r.R.me (r.basePath e t) θ (r.N n).B = cMat (DifferentialLayer.beta (r.l n (e.pt t θ))) :=
  PhaseCrossingData.frame_B (b := r.bridge) (r.readF n e ht θ) (r.readD n e ht θ)

def skew (n) (e : r.Port) (θ) := DifferentialLayer.beta (r.l n (e.pt r.w.anchor θ))

lemma static (n y θ) : r.R.me y θ (r.N n).B = cMat (r.skew n y.port θ) :=
  r.static_mat fun _ ht => (r.readB _ _ ht _).trans
    (congrArg cMat
      ((r.grade.node n).static (y.port.x, θ) ⟨r.label y.port, trivial⟩ _ ht _ r.rig.anchor))

lemma horizontal (n) (e : r.Port) (θ) :
    ∃ v : AsymptoticVector3, v 2 = 0 ∧ r.skew n e θ = crossHat v := by
  let q := e.pt r.w.anchor θ
  let v := axial ((r.l n q).1ᵀ * (r.l n q).2)
  have b : r.skew n e θ = crossHat v := by rw [crossHat_axial, transpose_mul]; rfl
  have hz : -v 2 = 0 := calc
    _ = r.skew n e θ 0 1 := by rw [b]; rfl
    _ = 0 := (r.grade.node n).horizontal _ (r.sheet e r.rig.anchor θ)
  exact ⟨v, neg_eq_zero.mp hz, b⟩

private lemma alignment {j : PS} {k : AsymptoticVector3} {θ} (a : r.Aperture j e θ k) :
    ∃ v : AsymptoticVector3, v 2 = 0 ∧ v ⬝ᵥ k = 0 ∧
      ‖r.skew j.castSucc e θ - crossHat v‖ ≤ (r.p.C ^ 10000)⁻¹ := by
  rcases a.plane with rfl | ⟨v, hv, hk, close⟩
  · obtain ⟨v, hv, eq⟩ := r.horizontal j.castSucc e θ
    refine ⟨v, hv, by simp [asymptoticUnitVec, hv], ?_⟩
    rw [eq, sub_self]
    trop []
  · refine ⟨v, hv, hk, le_trans (b := exp (-par.B 360.9)) ?_ (by trop [])⟩
    rw [← norm_transpose]
    refine (pi_norm_le_iff_of_nonneg (Real.exp_nonneg _)).mpr fun i => ?_
    rw [← mulVec_asymptoticUnitVec, sub_mulVec, crossHat_mulVec]
    exact close i

variable {q : ℕ} {T : Tube r.Point}

lemma across (P : Fiber r.p q T) {v : AsymptoticVector3} (hv : v 2 = 0) :
    cVec v ⬝ᵥ P.xi = 0 := by
  simp [Fiber.xi, r.eval_ξ, cVec_dot, asymptoticUnitVec, hv]

lemma plan (P : Fiber r.p r.p.b T) (n) :
    Plan P (r.stack.N n) univ := by
  intro t _ θ _ a b ha hb
  let y := T.path t
  obtain ⟨v, hv, eq⟩ := r.horizontal (index 5 n) y.port θ
  change a ⬝ᵥ (r.R.me y θ (r.N (index 5 n)).B *ᵥ b) = _
  rw [r.static, eq, Asymptotic.cMat_crossHat, crossHat_mulVec]
  refine triple_tangent _ _ _ _ ?_ ha ((dotProduct_comm ..).trans (r.across P hv)) hb
  exact P.xi_ne r.ready.valid

lemma cases (hq : q ∈ r.p.slots) :
    q = 1 ∨ ∃ j : PS, q = j.val + 2 :=
  slot_cases (r.d.leaf.trans hq.1) hq.2

lemma here : r.p.b ∈ r.p.slots := ⟨le_rfl, r.stage.valid.b_lt⟩

section
variable {j : PS} {k : AsymptoticVector3} {θ : Ang KP}
variable (hT : T ∈ r.R.tubes)
include hT

lemma mask (a : r.Aperture j (T.path T.o).port θ k) (t) :
    r.bridge.Mask j (r.bridge.peg (T.path t)) θ k := by
  change r.bridge.Mask j (T.path t).port θ k
  rw [r.along hT t]
  exact a.mask

lemma line (P : Fiber r.p q T) (slot : q = j.val + 2)
    (a : r.Aperture j (T.path T.o).port P.center k) :
    P.Line (.main j) (cVec k) := by
  subst q
  exact ⟨r.main j, fun t _ _ hθ _ _ _ =>
    r.cross.line r.gated (r.mask hT a t) hθ _ _⟩

/-- Parent skew nearly planar with respect to the layer differentiation,
also for silent apertures or blank layer. -/
lemma planar (hq : q ∈ r.p.slots) (P : Fiber r.p q T) : P.Planar r.stack := by
  have here := (r.stage.layer hq).here
  intro t ht
  change ∃ b, P.Kills t b ∧
    ‖r.R.me (T.path t) P.center (r.N (index 5 q)).B - crossHat b‖ ≤ _
  rw [r.static, r.along hT t]
  rcases r.cases hq with rfl | ⟨j, rfl⟩
  · obtain ⟨v, hv, eq⟩ := r.horizontal (index 5 1) (T.path T.o).port P.center
    have nil : r.p.D₀ 1 = 0 := r.cross.dummy
    have kill : P.Kills t (cVec v) := by
      intro θ _ a _
      have z : Principal.grad (r.p.D₀ 1) a = 0 := by rw [nil]; rfl
      change cVec v ⬝ᵥ P.ve t θ (Principal.grad (r.p.D 1) a) = 0
      rw [Packet.grad_split, z, add_zero, map_smul, ve_smul, P.ve_xi here hT ht]
      simp [r.across P hv]
    refine ⟨_, kill, ?_⟩
    rw [eq, Asymptotic.cMat_crossHat, sub_self]
    trop []
  · obtain ⟨k, a⟩ := r.aperture j (T.path T.o).port P.center
    obtain ⟨v, hv, hk, close⟩ := r.alignment a
    refine ⟨_, (r.line hT P rfl a).kills here hT ht (r.across P hv)
      (by rw [cVec_dot, hk]; simp), ?_⟩
    rw [index_prev, ← Asymptotic.cMat_crossHat, ← map_sub, norm_cMat]
    exact close

lemma fast (hq : q ∈ Ioo r.p.b r.R.n) (P : Fiber r.p q T) : P.Slim r.stack := by
  have hz : q ∈ r.p.slots := ⟨hq.1.le, hq.2⟩
  refine ⟨r.planar hT hz _, ?_⟩
  obtain ⟨j, eq⟩ := (r.cases hz).resolve_left (r.d.leaf.trans_lt hq.1).ne'
  obtain ⟨_, a⟩ := r.aperture j (T.path T.o).port P.center
  exact ⟨_, _, r.line hT P eq a⟩

end

/-! ## Blanks -/

lemma readH (j : PS) (e : r.Port) (ht : t ∈ r.w.c.dom) (θ) :
    r.R.me (r.basePath e t) θ (r.stack.H (j.val + 2)) =
      cMat (Ladder.jumpMatrix (r.l j.castSucc (e.pt t θ)) (r.l j.succ (e.pt t θ))) := by
  change r.R.me _ _ ((r.F (index _ _)).adjugate * r.F (index _ _) - 1) = _
  rw [index_prev, index_next, jumpMatrix, map_sub, map_one, map_sub, map_one,
    map_mul, map_mul, me_adjugate, r.readF _ _ ht, r.readF _ _ ht, r.cMat_inv _ _ ht]

lemma dummy (slot : r.p.b = 1) : r.p.Blank r.stack := by
  have rise : r.stack.N (r.p.b + 1) = r.stack.N r.p.b := by rw [slot]; rfl
  refine ⟨?_, ?_, fun _ hT => r.planar hT r.here⟩ <;>
    intro _ _ <;> rw [rise, sub_self, map_zero] <;> trop []

lemma raw : r.p.Layer r.stack r.p.b := r.stage.layer r.here

lemma blank {j : PS} (slot : r.p.b = j.val + 2) (weak : ¬ Strong j) :
    r.p.Blank r.stack where
  planar _ hT := r.planar hT r.here
  gram y θ := by
    have small : ‖r.R.me y θ (r.stack.H r.p.b)‖ ≤ exp (-par.B 360.9) := by
      rw [slot]
      exact r.arc_bound (M := fun q => jumpMatrix (r.l j.castSucc q) (r.l j.succ q))
        (fun _ ht => r.readH j _ ht θ)
        (((r.grade.edge j).weak weak _ (r.sheet y.port y.time θ)).1 _ y.width)
    rw [r.raw.gram, Stack.shear, map_sub, map_mul, map_mul,
      me_transpose, map_add, map_one, mul_add, Matrix.mul_one]
    rw [transpose_add, transpose_one, add_mul, Matrix.one_mul, add_assoc, add_sub_cancel_left]
    trop [r.raw.parent.sizeG y θ, small]
  skew y θ := by
    rw [slot, map_sub]
    change ‖r.R.me _ _ (r.N (index _ _)).B - r.R.me _ _ (r.N (index _ _)).B‖ ≤ _
    rw [index_prev, index_next, r.static, r.static, ← map_sub, norm_cMat, norm_sub_rev]
    exact ((r.grade.edge j).weak weak _ (r.sheet y.port r.rig.anchor θ)).2.trans (by trop [])

/-!
## The strong slot of the RX leaf

Strong slot with near-vertical pitch. This is where the tilt estimate
enters the vertical-band argument. After the column checks, the key
comparisons are:

* the angle rate (in slot units) is small compared to the tilt-inverse —
  so the large or moderate strategies together cover all shifts;
* the choice uses the band frequency (not a point-wise or time-wise choice),
  since for RX we need a global alternative for inversion;
* at moderate shift, the tilt estimates throughout the cabin give the
  exponential on every temporal arc (rate control), and our ledger rates
  are broad enough to include the exponential (local phase stability).

-/

variable {j : PS}

abbrev threshold := exp (2.70 * par.B 360)
abbrev margin := exp (2.701 * par.B 360)

/-- Shift not too big. -/
def Mild : Prop := ‖r.d.ℓ r.p.b‖ * exp r.h ≤ threshold

lemma size (m : r.Mild) (e : r.Port) : ‖r.ρ e‖ ≤ margin := by
  rw [ρ, norm_mul]
  unfold Mild at m
  trop [m, (r.high.range _ e.mem).2]

lemma vertical (y θ) :
    r.R.ve y θ (r.p.ξ r.p.b) = (r.ρ y.port : 𝓒) • up := by
  rw [r.eval_ξ, shift, ite_eq_left rfl, map_smulₛₗ, up_asymptoticUnitVec]

lemma factor (e : r.Port) (t θ) :
    r.R.eval (r.basePath e t) θ (r.p.ξ r.p.b 2) = r.ρ e := by
  rw [← ve_apply, r.vertical, r.port_path]
  simp [up]

lemma sight (slot : r.p.b = j.val + 2) (g : Strong j)
    (hT : T ∈ r.R.tubes) (P : Fiber r.p r.p.b T) :
    ∃ k, Sight P r.stack (.main j) k univ γ ∧ ‖k - up‖ ≤ tilt := by
  obtain ⟨k, a⟩ := r.aperture j (T.path T.o).port P.center
  obtain ⟨one, close⟩ := a.vertical g
  refine ⟨cVec k, ⟨r.raw, ?_, by trop [], r.breeze hT _ _, r.breeze hT _ _⟩, ?_⟩
  · exact r.cross.pitch slot (r.line hT P slot a) one (fun t _ => r.mask hT a t)
  · rwa [← up_asymptoticUnitVec, ← map_sub, norm_cVec]

lemma large_case (slot : r.p.b = j.val + 2) (g : Strong j)
    (m : ¬ r.Mild) (hT : T ∈ r.R.tubes) (P : Fiber r.p r.p.b T) :
    P.Large (r.stack.N (r.p.b + 1)) univ γ := by
  obtain ⟨k, s, close⟩ := r.sight slot g hT P
  refine s.large_columns (Z := height) (r.vertical ..) (by trop [close]) (r.plan P _) ?_
    (fun _ _ _ _ => r.columns ..)
  rw [show r.R.rate r.p.b = exp Wind.aLog from rfl, norm_algebraMap, ρ, norm_mul]
  have lt := lt_of_not_ge m
  trop [lt, (r.high.range _ (T.path T.o).port.mem).1]

/-! ## Preparing the phase at moderate shift -/

section
variable (slot : r.p.b = j.val + 2) (g : Strong j) (m : r.Mild)
include slot g m

lemma tunable : Tunable r.base r.p r.stack (.main j) :=
  r.cross.tunable slot rfl r.raw (fun e => r.ρ e) r.vertical r.port_path
    (fun e => by rw [norm_algebraMap]; trop [r.size m e])
    (fun _ hT P => (r.sight slot g hT P).imp fun _ a => a.1.pitch)

lemma see (hT : T ∈ r.R.tubes) (P : Fiber r.p r.p.b T) :
    ∃ k, Sight P r.stack (.main j) k univ γ ∧
      ∃ η, ‖η‖ ≤ r.p.C ∧ See P r.stack k univ γ η := by
  obtain ⟨k, s, close⟩ := r.sight slot g hT P
  have size := r.size m (T.path T.o).port
  obtain ⟨η, price, e⟩ := s.see_columns (Z := height) (r.vertical ..) (by trop [close])
    (fun _ _ => r.columns ..) (by rw [norm_algebraMap]; trop [size, close])
  rw [norm_algebraMap] at price
  exact ⟨k, s, η, by trop [price, size], e⟩

variable {φ ψ : r.R.A}

/-- Gauge exponent has cheap speed, including at disk points. -/
lemma tiny (d : Tone r.base r.p r.stack (.main j) φ ψ) :
    ‖ψ‖ < 1 := by
  refine lt_of_le_of_lt (b := (γ ^ 100)⁻¹)
    (r.R.norm_le (by trop []) ?_) (by trop [])
  intro x θ
  obtain ⟨T, hT, t, ht, rfl⟩ := r.R.cover x
  let P : Fiber r.p r.p.b T := ⟨θ⟩
  obtain ⟨k, s, η, _, see⟩ := r.see slot g m hT P
  exact (d.tiny hT s see ⟨ht, trivial⟩ P.mem).1

/-! ## Local phase stability -/

omit slot g m in
private lemma saw {a i} (s : Saw i a φ)
    (ha : r.Varies (fun x y => ‖y - x‖ ≤ 1) a) :
    r.Varies (fun x y => ‖y - x‖ ≤ 1) φ := by
  intro e e' δ n t ht θ
  have ni x β := NearlyInternalOn.id.smul (Principal.sweep a i x β)
  rw [s.eval, s.eval, ← intervalIntegral_sub (ni ..) (ni ..)]
  apply (norm_intervalIntegral_le (A := 1) ((ni ..).sub (ni ..)) _).trans (by simp)
  intro u hu
  rw [← smul_sub, add_right_comm θ δ]
  trop [dc_norm_step hu, ha n t ht (θ + u • axis i)]

/-- Spatial variation of the exponent is affordable because its
derivative (in the main angle) sees just a vertical-vertical
increment, for which we have the drift hypothesis. -/
lemma stability (d : Tone r.base r.p r.stack (.main j) φ ψ) :
    r.Varies (fun x y => ‖y - x‖ ≤ 1) φ := by
  apply r.saw d.phase
  intro e e' δ n t ht θ
  have eq : r.ρ e' = r.ρ e := by rw [ρ, ρ, n.carrier]
  rw [map_mul, map_mul, Principal.factor,
    map_neg, map_neg, r.factor, r.factor, eq, ← mul_sub, norm_mul, norm_neg,
    slot, ← me_apply, ← me_apply, r.readH _ _ ht, r.readH _ _ ht,
    cMat_apply, cMat_apply, ← map_sub, norm_algebraMap, norm_algebraMap, ← e.shift e']
  trop [(r.grade.edge j).drift g _ (r.sheet e ht θ) _ n.small, r.size m e]

lemma moderate :
    ∃ g : Principal.Gauge r.p r.stack, ∀ T ∈ r.R.tubes, ∀ P : Fiber r.p r.p.b T,
      P.Moderate g univ γ := by
  obtain ⟨φ, ψ, d⟩ := (r.tunable slot g m).tone
  have small := r.tiny slot g m d
  have stable := r.stability slot g m d
  obtain ⟨_, u⟩ := r.spark d.derivative stable small
  obtain ⟨_, v⟩ := r.spark d.derivative.neg (by
    intro _ _ _ n t ht θ
    rw [map_neg, map_neg, ← neg_sub', norm_neg]
    exact stable n t ht θ) (by rwa [norm_neg])
  obtain ⟨G, eq⟩ := d.gauge u v
  refine ⟨G, fun T hT P => ?_⟩
  obtain ⟨_, s, _, b, see⟩ := r.see slot g m hT P
  exact d.moderate hT s (r.planar hT r.here P) b see eq

end

/-! ## The RX label -/

/-- Certification of the encounter and all faster slots, with temporal arcs. -/
theorem rx : r.p.RX r.stack where
  recip q hq _ hm :=
    r.reciprocal_cofactor ⟨hq.1, hq.2.le⟩ (r.firm_mode hq hm)
  leaf := by
    rcases r.cases r.here with eq | ⟨j, slot⟩
    · exact .inl (r.dummy eq)
    by_cases g : ¬ Strong j
    · exact .inl (r.blank slot g)
    push Not at g
    refine .inr ⟨γ, ⟨by trop [], by trop []⟩, ?_⟩
    by_cases m : r.Mild
    · exact .inr (r.moderate slot g m)
    · exact .inl
        ⟨r.reciprocal_cofactor ⟨Nat.le_succ _, r.here.2⟩ r.firm_ξ,
          fun _ hT => r.large_case slot g m hT⟩
  fast _ hq _ hT := r.fast hT hq

/-!
## The true coefficients

After the band geometry and crossing, it remains to check the actual
coefficients, which are also symbols and close to the top of our
stack. This follows immediately by their filing and the required
leading agreement on temporal arcs.
-/

lemma readG (n) (e : r.Port) (ht : t ∈ r.w.c.dom) (θ) :
    r.R.me (r.basePath e t) θ (r.N n).G = cMat (DifferentialLayer.gram (r.l n (e.pt t θ))) := by
  change r.R.me _ _ ((r.F n)ᵀ * r.F n) = _
  rw [map_mul, me_transpose, r.readF _ _ ht, DifferentialLayer.gram, map_mul]
  rfl

def trueG := r.writeM r.w.G
def trueB := r.writeM r.w.B

lemma very_cheap : par.B 454.99 ≤ width r.h :=
  le_trans (by separate) r.slack

private lemma read_M {M} (tag : r.Tagged M)
    (hf : MovingDomain.HasLineExtensionBound (r.w.ledger (par.B 454.99)) M)
      (e : r.Port) (ht : t ∈ r.w.c.dom) (θ) :
    r.R.me (r.basePath e t) θ (r.writeM M) = cMat (M (e.pt t θ)) :=
  r.readM tag (hf.restrict (Wind.ledger_sub (r.very_cheap.trans (le_max_right ..)))) e ht θ

lemma actual : ∀ ξ ∈ r.I, ∀ p ∈ r.w.sky, ∀ i j,
    r.amp (r.trueG i j) ξ p = r.w.G p i j ∧ r.amp (r.trueB i j) ξ p = r.w.B p i j := by
  refine sites (fun e _ ht θ i j => ?_)
  rw [r.amp_base e ht, r.amp_base e ht]
  exact ⟨congrArg (· i j) (r.read_M r.filed.tagG r.filed.G e ht θ),
    congrArg (· i j) (r.read_M r.filed.tagB r.filed.B e ht θ)⟩

/-- Top of the leading stack. -/
abbrev top := r.stack.N r.R.n

/-- Discrepancy bound, transferred to algebra evaluations. -/
lemma close (y θ) :
    ‖r.R.me y θ (r.trueG - r.top.G)‖ ≤ (pr 363)⁻¹ ∧
    ‖r.R.me y θ (r.trueB - r.top.B)‖ ≤ (pr 363)⁻¹ := by
  obtain ⟨g, b⟩ := r.matches' _ (y.port.here y.time θ) _ y.width
  change ‖r.R.me y θ (r.writeM r.w.G - (r.N 6).G)‖ ≤ _ ∧
    ‖r.R.me y θ (r.writeM r.w.B - (r.N 6).B)‖ ≤ _
  refine ⟨r.arc_bound (M := r.w.G - _) (fun _ ht => ?_) g,
    r.arc_bound (M := r.w.B - _) (fun _ ht => ?_) b⟩
  · rw [map_sub, r.read_M r.filed.tagG r.filed.G _ ht, r.readG _ _ ht,
      Pi.sub_apply, map_sub, Function.comp_apply]
  · rw [map_sub, r.read_M r.filed.tagB r.filed.B _ ht, r.readB _ _ ht,
      Pi.sub_apply, map_sub, Function.comp_apply]

end Problem
end PressureFeedback.Vertical.Band

end

end OAI.MathematicalPhysics.NavierStokes
