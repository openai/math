module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ChargingGeometry.GeodesicFlowAndLinearization
public import OAI.Analysis.AsymptoticField.ConormalBounds.Algebra

/-!
# Frame for the geodesic jet estimates

We work with jets on (strip × parameters), in the frame
`S=g⁻¹∂x, T=∂t`, together with specified parameter directions.
Each differentiation by T can have a cost (the rate); S
and the parameters always count as cheap.

We give finite-order jet estimates in that frame and
the relation to CJet for all orders. Then work with a
regular family of geodesic speeds (`Patch`), establishing
commutation rules for transport.
-/

open OAI.Analysis.AsymptoticField.ConormalBounds
open scoped OAI.Analysis.AsymptoticField.StandardScale OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer.ChargingGeometry

open Analysis.AsymptoticField MovingLoop Set Filter
open scoped Topology

variable [Scale]

/-- Time-derivative scale: unit or remaining time. -/
def tick (slow : Bool) (t : 𝓡) := if slow then 1 else 1 - t
def rate (slow : Bool) (t : 𝓡) := ‖tick slow t‖⁻¹

variable {t : 𝓡}

lemma tick_pos (slow) (h : t ∈ window) : 0 < tick slow t := by
  unfold tick; split
  · exact zero_lt_one
  · exact sub_pos.mpr h.2

lemma tick_le (slow) (h : t ∈ window) : ‖tick slow t‖ ≤ 1 := by
  unfold tick; split <;> trop [norm_time (Ioo_subset_Icc_self h)]

lemma one_rate (slow) (h : t ∈ window) : 1 ≤ rate slow t :=
  (one_le_inv₀ (norm_pos_iff.mpr (tick_pos slow h).ne')).mpr (tick_le slow h)

/-! ## Differential operators -/

abbrev Stage (Z : Type) := (𝓡 × 𝓡) × Z
abbrev Script (Z 𝕜 : Type) [RCLike 𝕜] := Stage Z → Col 𝕜

/-- One frame derivative. -/
inductive Tool (Z : Type)
  | time
  | space
  | param (y : Z)

variable {Z 𝕜 : Type} [RCLike 𝕜]

def Tool.ok (C : Set Z) : Tool Z → Prop
  | .time | .space => True
  | .param y => y ∈ C

variable [MovingLoop] [NormedAddCommGroup Z] [NormedSpace 𝓡 Z]

-- Geometry fields, simply pulled back by projection.
abbrev density (x : Stage Z) : 𝓡 := g x.1
abbrev strainM (x : Stage Z) := m x.1
abbrev bend (x : Stage Z) := jacobi x.1

abbrev et : Stage Z := ((1, 0), 0)
abbrev ex : Stage Z := ((0, 1), 0)

def Tool.dir (x : Stage Z) : Tool Z → Stage Z
  | .time => et
  | .space => (density x)⁻¹ • ex
  | .param y => (0, y)

def Tool.act (e : Tool Z) (u : Script Z 𝕜) (x) := dirDerivWithin univ (e.dir x) u x

abbrev T : Script Z 𝕜 → Script Z 𝕜 := Tool.act .time
abbrev S : Script Z 𝕜 → Script Z 𝕜 := Tool.act .space
abbrev Y (y : Z) : Script Z 𝕜 → Script Z 𝕜 := Tool.act (.param y)

lemma S_apply (u : Script Z 𝕜) (x) :
    S u x = (density x)⁻¹ • dirDerivWithin univ ex u x :=
  dirDerivWithin_smul_dir ..

lemma density_S (u : Script Z 𝕜) (x) :
    density x • S u x = dirDerivWithin univ ex u x := by
  rw [S_apply, smul_inv_smul₀ (g_pos _).ne']

variable {u : Script Z 𝕜}
variable {Z₀ : ℕ → Type} [Model Z Z₀]

lemma regular_density : Regular (density (Z := Z)) := regular_g.after RegularOn.id.fst

lemma regular_strain : Regular (strainM (Z := Z)) := regular_m.after RegularOn.id.fst

lemma jet_jacobi (x) : JetBound (cap x) jacobi x 1 :=
  (((jet_m _).cd (v := (1, 0)) ⟨by simp, by simp⟩).add ((jet_m _).pow 2)).mono (by simp)

lemma Tool.reg (e : Tool Z) {Ω} (o : IsOpen Ω) (r : RegularOn u Ω) : RegularOn (e.act u) Ω := by
  cases e with
  | time => exact r.cds_univ o [et]
  | param y => exact r.cds_univ o [(0, y)]
  | space =>
    exact (((regular_density.mono (subset_univ _)).inv (fun _ _ => (g_pos _).ne')).smul
      (r.cds_univ o [ex])).congr (fun _ _ => S_apply _ _)

lemma Tool.at_reg (e : Tool Z) {x} (h : RegularAt u x) : RegularAt (e.act u) x := by
  obtain ⟨U, o, k, r⟩ := h
  exact ⟨_, o, k, e.reg o r⟩

/-! ## Frame jets -/

/-- Point and directional data (for a jet estimate here).
`C`: preferred parameter directions. `slow`: whether time counts as cheap. -/
structure Post (Z : Type) [Zero Z] where
  x : Stage Z
  slow : Bool
  C : Set Z
  time : x.1.1 ∈ window
  zero : 0 ∈ C

namespace Post

/-- Test directions in the constant frame. -/
abbrev tests (p : Post Z) := test p.slow p.x.1 ×ˢ p.C

abbrev Jet (p : Post Z) (u : Script Z 𝕜) := JetBound p.tests u p.x

/-- Finite-order version. Use conormal estimates on the corresponding
constant vector fields. We'll characterize these through the tools. -/
abbrev Reads (p : Post Z) (n : ℕ) (u : Script Z 𝕜) :=
  CoLe n (constFields p.tests) u p.x

variable (p : Post Z)

def fee : Tool Z → ℝ
  | .time => rate p.slow p.x.1.1
  | .space | .param _ => 1

omit [MovingLoop] [Model Z Z₀] [NormedSpace 𝓡 Z] in
lemma fee_nn (e : Tool Z) : 0 ≤ p.fee e := by
  cases e <;> simp [fee, rate]

section
omit [Model Z Z₀] [NormedSpace 𝓡 Z]

lemma mem_tests {z : Stage Z} : z ∈ p.tests ↔
    (‖z.1.1‖ ≤ ‖tick p.slow p.x.1.1‖ ∧ ‖z.1.2‖ ≤ ‖density p.x‖⁻¹) ∧ z.2 ∈ p.C := by
  have e : ‖tick p.slow p.x.1.1‖ = (if p.slow then 1 else ‖1 - p.x.1.1‖) := by
    unfold tick; split <;> simp
  rw [e]; rfl

lemma tests_zero : 0 ∈ p.tests := p.mem_tests.mpr ⟨⟨by simp, by simp⟩, p.zero⟩

lemma tests_fst {z} (hz : z ∈ p.tests) : z.1 ∈ cap p.x.1 :=
  ⟨(p.mem_tests.mp hz).1.1.trans (tick_le _ p.time), hz.1.2⟩

end

lemma passive : PositiveOrderJetBound p.tests Prod.snd p.x p.C :=
  (PositiveOrderJetBound.id p.tests_zero Subset.rfl).snd

lemma strip : PositiveOrderJetBound p.tests Prod.fst p.x (cap p.x.1) :=
  (PositiveOrderJetBound.id p.tests_zero Subset.rfl).fst_set (fun _ hz => p.tests_fst hz)

lemma jet_density : p.Jet density ‖density p.x‖ :=
  JetBound.comp (f := Prod.fst) (jet_g _) p.strip

lemma jet_strain : p.Jet strainM 1 :=
  JetBound.comp (f := Prod.fst) (jet_m _) p.strip

lemma jet_bend : p.Jet bend 1 :=
  JetBound.comp (f := Prod.fst) (jet_jacobi _) p.strip

/-!
## Frame characterization

We can take one derivative in a frame direction and keep
bounds through one fewer order, paying the prescribed fee.
Conversely, that property gets us up a derivative order
by `Reads.next`. Straightforward, relying also on the
density itself having the right jets.
-/

variable {p : Post Z} {n : ℕ} {a : ℝ}

lemma read (h : p.Jet u a) (n : ℕ) : p.Reads n u a :=
  (CJet.coAt h).coLe n

lemma all (h : ∀ n, p.Reads n u a) : p.Jet u a :=
  (coAt_iff_coLe.mpr h).cjet

namespace Reads

lemma start (r : RegularAt u p.x) (h : ‖u p.x‖ ≤ a) : p.Reads 0 u a :=
  coLe_step r h (fun _ e => by cases e)

private lemma dirDerivWithin_test (h : p.Reads (n + 1) u a) {z} (k : z ∈ p.tests) :
    p.Reads n (dirDerivWithin univ z u) a :=
  (h.cv (v := fun _ => z) ⟨z, k, rfl⟩).congr (.of_forall fun _ => dirDerivWithin_univ u z)

private lemma paid (h : p.Reads (n + 1) u a) {w : 𝓡} {z} (nz : w ≠ 0) (k : w • z ∈ p.tests) :
    p.Reads n (dirDerivWithin univ z u) (a * ‖w‖⁻¹) := by
  refine (((read (JetBound.const w⁻¹) n).smul (h.dirDerivWithin_test k)).mono ?_).congr ?_
  · rw [norm_inv, mul_comm]
  · exact Eventually.of_forall fun _ => by simp only [dirDerivWithin_smul_dir, inv_smul_smul₀ nz]

lemma time (h : p.Reads (n + 1) u a) : p.Reads n (T u) (a * rate p.slow p.x.1.1) := by
  apply paid (z := et) h (tick_pos p.slow p.time).ne'
  apply p.mem_tests.mpr; simp [et, p.zero]

lemma space (h : p.Reads (n + 1) u a) : p.Reads n (S u) a := by
  have ng : density p.x ≠ 0 := (g_pos _).ne'
  refine (((read (p.jet_density.inv ng le_rfl) n).smul
    (paid h (z := ex) (inv_ne_zero ng) ?_)).mono ?_).congr
      (Eventually.of_forall fun x => S_apply u x)
  · apply p.mem_tests.mpr; simp [ex, p.zero]
  · trop [h.nonneg, norm_ne_zero_iff.mpr ng]

lemma param (h : p.Reads (n + 1) u a) {y} (k : y ∈ p.C) : p.Reads n (Y y u) a :=
  h.dirDerivWithin_test (z := (0, y)) ⟨p.tests_zero.1, k⟩

lemma act (h : p.Reads (n + 1) u a) (e : Tool Z) (k : e.ok p.C) :
    p.Reads n (e.act u) (a * p.fee e) := by
  cases e with
  | time => exact h.time
  | space => exact h.space.mono (mul_one _).symm.le
  | param y => exact (h.param k).mono (mul_one _).symm.le

omit [Model Z Z₀] in
private lemma decomp (z : Stage Z) (u : Script Z 𝕜) (x) :
    dirDerivWithin univ z u x =
      z.1.1 • T u x + z.1.2 • density x • S u x + Y z.2 u x := by
  rw [density_S]
  change _ = _ • dirDerivWithin univ et u x + _ + dirDerivWithin univ (0, z.2) u x
  rw [← dirDerivWithin_smul_dir, ← dirDerivWithin_smul_dir,
    ← dirDerivWithin_add_dir, ← dirDerivWithin_add_dir]
  simp [et, ex]

lemma next (h : p.Reads n u a)
    (kt : p.Reads n (T u) (a * rate p.slow p.x.1.1))
    (ks : p.Reads n (S u) a)
    (ky : ∀ y ∈ p.C, p.Reads n (Y y u) a) :
    p.Reads (n + 1) u a := by
  refine coLe_step h.reg h.le ?_
  rintro _ e _ ⟨z, k, rfl⟩
  cases e
  obtain ⟨⟨t, s⟩, y⟩ := p.mem_tests.mp k
  have ht : p.Reads n (fun x => z.1.1 • T u x) a := by
    refine ((read (JetBound.const _) n).smul kt).mono ?_
    unfold rate
    trop [t, h.nonneg]
  have hs : p.Reads n (fun x => z.1.2 • density x • S u x) a := by
    refine ((read (JetBound.const _) n).smul ((read p.jet_density n).smul ks)).mono ?_
    trop [s, h.nonneg]
  refine ((ht.add_same hs).add_same (ky _ y)).congr (.of_forall fun x => ?_)
  exact (dirDerivWithin_univ u z).symm.trans (decomp z u x)

end Reads

lemma jetT (h : p.Jet u a) : p.Jet (T u) (a * rate p.slow p.x.1.1) :=
  all fun _ => (read h _).time

lemma jetS (h : p.Jet u a) : p.Jet (S u) a :=
  all fun _ => (read h _).space

end Post
end HarmonicTransfer.ChargingGeometry
end

/-!
## Geodesic derivative in families and commutations

We work on a fixed strip × parameters, with geodesics of
terminal speed v(parameter). We develop the commutation rules for the
geodesic derivative D in the frame. It will be important to
rewrite the T commutator in terms of T and D themselves.
-/

public noncomputable section
namespace HarmonicTransfer.ChargingGeometry

open Analysis.AsymptoticField MovingLoop Set Filter
open scoped Topology

variable [Scale]

section Geometry

variable [MovingLoop] {Z : Type}
variable {Z₀ : ℕ → Type} [Model Z Z₀] [NormedAddCommGroup Z] [NormedSpace 𝓡 Z]
variable {𝕜 : Type} [RCLike 𝕜] {u : Script Z 𝕜} {x : Stage Z}

private lemma Tool.act_pair {v : Script Z 𝕜} {c : Script Z ℝ} (e : Tool Z)
    (ru : RegularAt u x) (rc : RegularAt c x) (rv : RegularAt v x) :
    e.act (fun y => u y + c y • v y) x =
      (e.act u x + c x • e.act v x) + e.act c x • v x := by
  unfold Tool.act
  rw [ru.cdr.dirDerivWithin_add (rc.smul rv).cdr, rc.cdr.dirDerivWithin_smul rv.cdr,
    add_comm (_ • v x), add_assoc]

variable [ModelVectorSpace Z Z₀]

private lemma comm_S (h : RegularAt u x) (v : Stage Z) {r : 𝓡}
    (e : dirDerivWithin univ v density x = density x * r) :
    S (dirDerivWithin univ v u) x = dirDerivWithin univ v (S u) x + r • S u x := by
  have g : RegularAt density x := regular_density.atPoint
  have s : RegularAt (S u) x := Tool.space.at_reg h
  apply smul_right_injective _ (g_pos x.1).ne'
  change density x • _ = density x • _
  rw [density_S, h.dirDerivWithin_comm, ← show _ = dirDerivWithin univ ex u from funext (density_S u),
    g.cdr.dirDerivWithin_smul s.cdr, e, smul_add, mul_smul, add_comm]

private lemma ST (h : RegularAt u x) :
    S (T u) x = T (S u) x + strainM x • S u x := by
  apply comm_S h et
  have g : RegularAt density (x.1, x.2) := regular_density.atPoint
  exact (g.dirDerivWithin_left (1, 0)).symm.trans (dirDerivWithin_g_eq _)

private lemma SY (h : RegularAt u x) (y : Z) : S (Y y u) x = Y y (S u) x := by
  have e : dirDerivWithin univ (0, y) density x = density x * 0 := by
    have g : RegularAt density (x.1, x.2) := regular_density.atPoint
    rw [mul_zero]
    exact (g.dirDerivWithin_right y).symm.trans (dirDerivWithin_const (density x) y)
  exact (comm_S h _ e).trans (by rw [zero_smul, add_zero]; rfl)

private lemma TY (h : RegularAt u x) (y : Z) : T (Y y u) x = Y y (T u) x :=
  h.dirDerivWithin_comm et (0, y)

end Geometry

/-! ## Families -/

/-- Regular family of geodesics given by terminal speed. -/
structure Patch [Selected] (Z : Type) {Z₀ : ℕ → Type} [Model Z Z₀]
    [NormedAddCommGroup Z] [NormedSpace 𝓡 Z] where
  I : Set 𝓡
  band : TimeBand I
  U : Set Z
  op : IsOpen U
  v : Z → 𝓡
  safe : ∀ z ∈ U, SafeOn I (v z)
  reg : RegularOn v U

namespace Patch

variable [Selected]
variable {Z : Type} {Z₀ : ℕ → Type} [Model Z Z₀] [NormedAddCommGroup Z] [NormedSpace 𝓡 Z]
variable (p : Patch Z)
variable {𝕜 : Type} [RCLike 𝕜] {u : Script Z 𝕜} {x : Stage Z}

abbrev Ω := strip p.I ×ˢ p.U

lemma open_Ω : IsOpen p.Ω := p.band.open_strip.prod p.op

lemma base (hx : x ∈ p.Ω) : p.Ω ∈ 𝓝 x := p.open_Ω.mem_nhds hx

lemma usable (hx : x ∈ p.Ω) : Usable x.1.1 (p.v x.2) :=
  p.band.usable (p.safe _ hx.2) hx.1.1

lemma tool [MovingLoop] (r : RegularOn u p.Ω) (e : Tool Z) : RegularOn (e.act u) p.Ω :=
  e.reg p.open_Ω r

lemma pull_reg {W : Type} {W₀ : ℕ → Type} [Model W W₀]
    [NormedAddCommGroup W] [NormedSpace 𝓡 W]
    {u : State × 𝓡 → W} (r : RegularOn u scope) :
    RegularOn (fun x => u (x.1, p.v x.2)) p.Ω :=
  r.comp (RegularOn.id.fst.prod p.reg.liftRight) fun _ h => p.usable h

variable [MovingLoop] [Pilot]

-- Eulerian fields from the geodesic flow, now evaluated in families.
abbrev P (x : Stage Z) := Pilot.P (p.v x.2) x.1
abbrev Q (x : Stage Z) := Pilot.Q (p.v x.2) x.1
abbrev J (x : Stage Z) := Pilot.J (p.v x.2) x.1

/-- Geodesic derivative in the extended frame. -/
@[expose] def D (u : Script Z 𝕜) (x) := T u x + p.P x • S u x

lemma D_slice (r : RegularAt u x) :
    p.D u x = Pilot.D (p.v x.2) (fun q => u (q, x.2)) x.1 := by
  change dirDerivWithin univ et u x + _ = _
  rw [S_apply, Pilot.D, dt, dx]
  have r' : RegularAt u (x.1, x.2) := r
  rw [r'.dirDerivWithin_left, r'.dirDerivWithin_left, div_eq_mul_inv, mul_smul]

/-- Transport with potential c. -/
@[expose] def drive (c : Script Z ℝ) (u : Script Z 𝕜) (x) :=
  p.D u x + c x • u x

variable [Timed]

lemma regP : RegularOn p.P p.Ω := p.pull_reg Pilot.regP
lemma regQ : RegularOn p.Q p.Ω := p.pull_reg Pilot.regQ
lemma regJ : RegularOn p.J p.Ω := p.pull_reg Pilot.regJ

lemma regD (r : RegularOn u p.Ω) : RegularOn (p.D u) p.Ω :=
  (p.tool r .time).add (p.regP.smul (p.tool r .space))

lemma DP (hx : x ∈ p.Ω) : p.D p.P x = -strainM x * p.P x := by
  rw [p.D_slice (p.regP.regAt (p.base hx))]
  exact Pilot.DP (p.usable hx)

lemma DJ (hx : x ∈ p.Ω) : p.D p.J x = -p.Q x * p.J x := by
  rw [p.D_slice (p.regJ.regAt (p.base hx))]
  exact Pilot.DJ (p.usable hx)

lemma driveQ : EqOn (p.drive p.Q p.Q) bend p.Ω := by
  intro x hx
  rw [drive, smul_eq_mul, ← sq, ← eq_sub_iff_add_eq, p.D_slice (p.regQ.regAt (p.base hx))]
  exact Pilot.DQ (p.usable hx)

lemma Q_eq (hx : x ∈ p.Ω) : p.Q x = strainM x + S p.P x := by
  have r : RegularAt p.P (x.1, x.2) := p.regP.regAt (p.base hx)
  rw [S_apply]
  have e : dx (Pilot.P (p.v x.2)) x.1 = dirDerivWithin univ ex p.P x := r.dirDerivWithin_left (0, 1)
  rw [← e, Q, Pilot.Q_eq (p.usable hx), div_eq_inv_mul]
  rfl

lemma TP (hx : x ∈ p.Ω) : T p.P x = -(p.Q x * p.P x) := by
  rw [p.Q_eq hx, add_mul, neg_add, ← neg_mul, ← p.DP hx,
    D, smul_eq_mul, mul_comm, add_neg_cancel_right]

lemma YP (hx : x ∈ p.Ω) (y) : Y y p.P x = p.J x * dirDerivWithin univ y p.v x.2 := by
  have r : RegularAt p.P (x.1, x.2) := p.regP.regAt (p.base hx)
  have k : RegularAt (fun V => Pilot.P V x.1) (p.v x.2) :=
    (Pilot.regP.regAt (p.usable hx).locality).holdLeft
  refine (r.dirDerivWithin_right y).symm.trans
    ((k.cdr.dirDerivWithin_after (p.reg.regAt (p.op.mem_nhds hx.2)).cdr y).trans ?_)
  rw [dirDerivWithin_as_smul_deriv, (Pilot.P_V (p.usable hx)).deriv, smul_eq_mul, mul_comm]

/-! ## Commutations -/

/-- Source expression used to bound the commuted transport:
differentiate `D u`, but leave `c` alone. So it would just be
`(D+c) e u` if `e` commuted with `D`.
Works also for Riccati by taking c equal to twice the field there. -/
@[expose] def spill (c : Script Z ℝ) (e : Tool Z) (u : Script Z 𝕜) (x) :=
  e.act (p.D u) x + c x • e.act u x

lemma linear {c} (rc : RegularOn c p.Ω) (r : RegularOn u p.Ω) (e) :
    EqOn (p.spill c e u) (fun x => e.act (p.drive c u) x - e.act c x • u x) p.Ω := by
  intro x hx
  exact eq_sub_iff_add_eq.mpr (e.act_pair ((p.regD r).regAt (p.base hx))
    (rc.regAt (p.base hx)) (r.regAt (p.base hx))).symm

lemma riccati (e) :
    EqOn (p.spill (p.Q + p.Q) e p.Q) (e.act (p.drive p.Q p.Q)) p.Ω := by
  intro x hx
  have k := eq_sub_iff_add_eq.mp (p.linear p.regQ p.regQ e hx)
  rw [← k, spill, spill, Pi.add_apply, add_smul, add_assoc,
    smul_eq_mul, smul_eq_mul, mul_comm (p.Q x)]

/-!
Next the identities `driveS`, `driveT`, `driveY`, corresponding to:

* `[D, S] = -Q S`
* `[D, T] = (Q+m) (D-T)` since `T P = -Q P` and `[S, T] = m S`
* `[D, Y] = -(Y P) S`.

We put the new diagonal terms on the left with the drive;
we'll want spill and remaining commutator terms to afford
suitable lower-order estimates.
-/

private lemma actD (hx : x ∈ p.Ω) (r : RegularAt u x) (e : Tool Z) :
    e.act (p.D u) x = e.act (T u) x +
      p.P x • e.act (S u) x + e.act p.P x • S u x :=
  e.act_pair (Tool.time.at_reg r) (p.regP.regAt (p.base hx)) (Tool.space.at_reg r)

variable [ModelVectorSpace Z Z₀]

lemma driveS (c) (r : RegularOn u p.Ω) :
    EqOn (p.drive (c + p.Q) (S u)) (p.spill c .space u) p.Ω := by
  intro x hx
  have h := r.regAt (p.base hx)
  rw [spill, p.actD hx h, ← S, ST h, drive, D, Pi.add_apply, p.Q_eq hx]
  simp only [add_smul]
  abel

lemma driveT (c) (r : RegularOn u p.Ω) :
    EqOn (p.drive (c + (p.Q + strainM)) (T u))
      (fun x => p.spill c .time u x + (p.Q x + strainM x) • p.D u x) p.Ω := by
  intro x hx
  dsimp only
  have h := r.regAt (p.base hx)
  rw [spill, p.actD hx h, show Tool.time.act p.P x = _ from p.TP hx,
    drive, D, ST h, D, Pi.add_apply, Pi.add_apply]
  simp only [smul_add, add_smul, neg_smul, mul_smul, smul_comm (p.P x) (strainM x)]
  abel

lemma driveY (c) (r : RegularOn u p.Ω) (y) :
    EqOn (p.drive c (Y y u))
      (fun x => p.spill c (.param y) u x - Y y p.P x • S u x) p.Ω := by
  intro x hx
  have h := r.regAt (p.base hx)
  dsimp only
  rw [spill, p.actD hx h, drive, D, TY h, SY h]
  abel

end Patch
end HarmonicTransfer.ChargingGeometry

end

end OAI.MathematicalPhysics.NavierStokes
