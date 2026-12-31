module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.SingleStress.ScrollAlgebra
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Plane
import OAI.Analysis.AsymptoticField.VectorIdentities

/-!
# Sector geometry in the charging reel

Continuing `Take` and `Scroll`. We check the determinant and covariant
spatial velocity identities in the chamber, including the kinematics
and the bank traces of the fields in question.

* Use sectors. Read identities on a real meridian chart, bring them
  back to the chamber.
* Differentiate chart functions. Verify determinant directly.
* Verify vertical kinematics via matching primitive: compare at inner
  bank, differentiate vertically and use continuity of density.
  Thus decompose the full velocity into imposed velocity and
  a combination of coordinate vectors.
* Compute the covariant components of the latter using the expression
  for meridian arclength speed in terms of the shear (`slide_dot`).
* Recognize the potential in the contribution from imposed velocity.

Sector tests (`Test`) throughout read quantities at a specified point and
character. This makes some formulas useful also when verifying the traces
and curl law governing a display of the archive.
-/

open OAI.Analysis AsymptoticField.SeparatedParameters
open scoped NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer.SingleStress

open AsymptoticField LayerCharging FiberEquations Set
open scoped FastPack Fast

-- We fix one solver context here.

/-! ## Sector calculus -/

variable [Scale] [Params] [FarApart]

/-- Look at the fields in a single real meridian chart
(a point with a packet character).

`eval` is the resulting complex value, `val` its real part.
We use `Reads` throughout for algebraic operations: a field
reads as a certain *real* value. -/
structure Test where
  b : Block
  i : Strip
  χ : Label →+ 𝓡
  x : PlainPt
  dom : x ∈ mike.dom

namespace Test

variable (s : Test)

abbrev field (f : Volume) := Pack.sector s.χ (f s.b s.i)

def eval (f : Volume) := s.field f s.x

def val (f : Volume) : 𝓡 := cre (s.eval f)

def Reads (f : Volume) (a : 𝓡) : Prop := s.eval f = a

lemma reads {f} (r : star f = f) : s.Reads f (s.val f) := by
  refine (ofReal_cre ?_).symm
  have e := congrArg (s.eval) r
  simpa only [eval, field, Pi.star_apply, Pack.sector_star, TrigonometricField.star_apply] using e

namespace Reads

variable {s} {f g : Volume} {a b : 𝓡}

lemma val (h : s.Reads f a) : s.val f = a :=
  (congrArg cre h).trans (cre_ofReal _)

lemma of_eq (h : s.Reads f a) (e : a = b) : s.Reads f b := e ▸ h

lemma compare (h : s.Reads f a) (h' : s.Reads f b) : a = b :=
  h.val.symm.trans h'.val

lemma same (h : s.Reads f a) (k : s.Reads g b) (e : a = b) :
    s.eval f = s.eval g :=
  Eq.trans (h.of_eq e) (Eq.symm k)

lemma zero : s.Reads 0 0 := by simp [Reads, eval, field]
lemma one : s.Reads 1 1 := by simp [Reads, eval, field]

lemma add (h : s.Reads f a) (k : s.Reads g b) : s.Reads (f + g) (a + b) := by
  simp only [Reads, eval, field, Pi.add_apply, map_add, TrigonometricField.add_apply]
  exact congrArg₂ _ h k

lemma sub (h : s.Reads f a) (k : s.Reads g b) : s.Reads (f - g) (a - b) := by
  simp only [Reads, eval, field, Pi.sub_apply, map_sub, TrigonometricField.sub_apply]
  exact congrArg₂ _ h k

lemma mul (h : s.Reads f a) (k : s.Reads g b) : s.Reads (f * g) (a * b) := by
  simp only [Reads, eval, field, Pi.mul_apply, map_mul, TrigonometricField.mul_apply]
  exact congrArg₂ _ h k

lemma pow (h : s.Reads f a) (n : ℕ) : s.Reads (f ^ n) (a ^ n) := by
  simp only [Reads, eval, field, Pi.pow_apply, map_pow, TrigonometricField.pow_apply]
  exact congrArg (· ^ n) h

end Reads

lemma ext {f g} (eq : ∀ s : Test, s.eval f = s.eval g) : f = g :=
  funext fun b => funext fun i => Packet.ext_sector fun
    χ => TrigonometricField.ext fun x hx => eq ⟨b, i, χ, x, hx⟩

/-- Varying the test point. -/
abbrev fn (f : Volume) (x : PlainPt) : 𝓡 := cre (s.field f x)

lemma cd (v) (f) : HasRegularDerivAlongAt s.x v (s.fn f) (s.val (pd v f)) :=
  let j : HasRegularDerivAlongAt s.x v (s.field f) (s.eval (pd v f)) :=
    ⟨(s.field f).reg.regAt (mike.isOpen.mem_nhds s.dom), by
      change _ = s.field (pd v f) s.x
      unfold field
      simp only [pd_apply, Packet.sector_pd, TrigonometricField.pd_apply _ _ s.dom]⟩
  j.clm cre

abbrev here (x) (hx : x ∈ mike.dom) : Test := { s with x := x, dom := hx }

lemma reads_pd {f v g a}
    (h : ∀ x hx, (s.here x hx).Reads f (g x))
    (j : HasRegularDerivAlongAt s.x v g a) : s.Reads (pd v f) a := by
  change s.field (pd v f) s.x = _
  unfold field
  rw [pd_apply, Packet.sector_pd, TrigonometricField.pd_apply _ _ s.dom]
  refine Eq.trans ?_ j.ofReal.eqn
  apply dirDerivWithin_congr_near
  filter_upwards [mike.isOpen.mem_nhds s.dom] with x hx using h x hx

abbrev base := point s.x
lemma ok : s.x ∈ plain.dom := to_plain s.dom
lemma skin : s.base ∈ skin.dom := s.ok.1.1

lemma reads_ink {f : Skin} {a : 𝓡} (e : f s.base = a) : s.Reads (ink f) a := by
  change Pack.sector s.χ (ink f s.b s.i) s.x = _
  rw [Packet.sector_apply, ink_eval _ _ _ s.dom, Pack.sector_embed]
  exact e

end Test

lemma real_pd (v) {f : Volume} (h : star f = f) : star (pd v f) = pd v f := by
  funext b i
  rw [Pi.star_apply, Pi.star_apply, pd_apply, ← Packet.pd_star,
    ← Pi.star_apply, ← Pi.star_apply, h]

open MovingLoop (chartY chart offY vstar vprim vert height lHat)
open Meridian (wedge dot_smul_left dot_smul_right dot_add_left)
open MovingLoop (rev potential)

/-- Reading a meridian vector. -/
def Test.Pair (s : Test) (f g : Volume) (p : 𝓡 × 𝓡) : Prop :=
  s.Reads f p.1 ∧ s.Reads g p.2

namespace Test.Pair
variable {s : Test} {f g h i m : Volume} {p q : 𝓡 × 𝓡} {a : 𝓡}

lemma of_eq (t : s.Pair f g p) (e : p = q) : s.Pair f g q := e ▸ t

lemma add (t : s.Pair f g p) (u : s.Pair h i q) :
    s.Pair (f + h) (g + i) (p + q) :=
  ⟨t.1.add u.1, t.2.add u.2⟩

lemma mul (u : s.Pair f g p) (t : s.Reads m a) :
    s.Pair (m * f) (m * g) (a • p) :=
  ⟨t.mul u.1, t.mul u.2⟩

lemma dot (t : s.Pair f g p) (u : s.Pair h i q) :
    s.Reads (f * h + g * i) (Meridian.dot p q) :=
  (t.1.mul u.1).add (t.2.mul u.2)

lemma wedge (t : s.Pair f g p) (u : s.Pair h i q) :
    s.Reads (f * i - g * h) (wedge p q) :=
  (t.1.mul u.2).sub (t.2.mul u.1)

end Test.Pair

open ContinuousLinearMap renaming map_add → cl_add, map_sub → cl_sub, map_zero → cl_zero

/-! ## Algebraic preliminaries -/

section
variable {A : Type} [NormedCommRing A] [NormedAlgebra 𝓒 A]

omit [Params] [FarApart] in
lemma jac_wall (x q : A →L[𝓒] A)
    (xm : ∀ a b, x (a*b) = x a*b + a*x b) (qm : ∀ a b, q (a*b) = q a*b + a*q b)
    (T : Wall A) (qr : q T.R = 0) (qz : q T.Z = 0) (qn : q T.nr = 0) (qn' : q T.nz = 0)
    (H : A) :
    T.jac x H * q H =
      T.r H * (q (T.r H) * x (T.z H) - q (T.z H) * x (T.r H)) := by
  rw [Wall.jac, mul_assoc]
  refine congrArg (T.r H * ·) ?_
  simp only [Wall.g, Wall.er, Wall.ez, Wall.r, Wall.z, cl_add, xm, qm, qr, qz, qn, qn']
  ring

end

omit [Params] [FarApart] in
lemma motion_calc
    (T X A : 𝓡 × 𝓡)
    (yt yx yq μ g P v b c : 𝓡) :
    (T + yt • A) + (g⁻¹ * v) • (X + yx • A) + c • yq • A =
      (T + (b / g) • X - (μ + P / g) • A) +
      ((v - b) • g⁻¹ • (X + yx • A) +
        (yt + μ + g⁻¹ * (P + yx * b) + c * yq) • A) := by
  rw [div_eq_mul_inv, div_eq_mul_inv]
  module

variable [MovingLoop] [MovingLoop.Wind] [MovingLoop.Room]

omit [FarApart] in
lemma dirDerivWithin_phi (t : 𝓡) (p v : 𝓡 × 𝓡) :
    dirDerivWithin univ (0, rev 0 v) potential (t, rev 0 p) =
      Meridian.dot (MovingLoop.u (t, p)) v := by
  rw [← Cavity.rev_dot 0, ← MovingLoop.Room.grad_potential, cgrad_dotProduct]
  have r := MovingLoop.Room.regular_potential.regAt (x := (t, rev 0 p)) Filter.univ_mem
  exact (r.dirDerivWithin_right _).symm

omit [FarApart] in
lemma potential_rev (t θ : 𝓡) (v) :
    potential (t, rev θ v) = potential (t, rev 0 v) := by
  let f := fun x => potential (t, x)
  have r : Regular f := MovingLoop.Room.regular_potential.after (.prod (.const t) .id)
  refine (r.after (Cavity.reg_rev (S := uIcc 0 θ) .id (.const v))).ni.eq_of_deriv_zero ?_
  intro a _
  refine HasRegularDerivAlongAt.hasDerivAt ?_ |>.hasDerivWithinAt
  refine ((Cavity.cd_revolve a v).after f (r.regAt Filter.univ_mem)).of_eq ?_
  unfold f
  rw [← cgrad_dotProduct, MovingLoop.Room.grad_potential, dotProduct_smul, Cavity.rev_dot_az,
    smul_zero]

/-! ## Bank readings

Fields read from the performance have traces tied by the solver.
We record those needed, including the trace of the defect (`residue`)
in vertical kinematics.
-/

open Cavity (psiTrace cTrace gTrace)

omit [Params] [FarApart] [MovingLoop] [MovingLoop.Wind] [MovingLoop.Room] in
lemma endpt_e (i) : (endpt i).e = 0 := by cases i <;> rfl

variable [Engine]

abbrev bidOf (l) := (perform l).offer
abbrev bankY (l) := Cavity.bank (bidOf l)

variable [Protocol] [BankJump] [EngineLaw] [Meter]

def index (l) (i) (g : MovingLoop.Off → 𝓡) :=
  indexHat g (bankY l i) (stride (bankY l i))

/-- Gauge correction at outer bank. -/
def gauge (l : Load) : Side → Skin
  | .inner => 0
  | .outer => (perform l).phi

variable [Choir]

/-- Vertical flux defect. -/
def residue (l : Load) :=
  (dt (area l) + ink strain * area l + ds (vp l) + w l * dq (area l)) - normal l

namespace Take

variable [Play] [Riff] [EngineSpec] [Layout] [Skyline] [Mallet] [ChargingGeometry.Selected]
    [ChargingGeometry.Ray] [Finale] [BankGood] [SkylineLaw] [ProtocolLaw] [PlayPrice] [MalletLaw]
    [MeterLaw]

variable {slow red : Bool} {l : Load} (t : Take slow red l)
include t

variable (i : Side)

omit [MovingLoop.Room] [BankJump] [EngineLaw] [Layout] [Skyline] [Mallet]
  [ChargingGeometry.Selected] [ChargingGeometry.Ray] [Finale] [BankGood]
  [SkylineLaw] [ProtocolLaw] [PlayPrice] [MalletLaw] [MeterLaw] in
lemma site : Site slow (bankY l i) (stride (bankY l i)) := by
  cases i
  · exact t.anchor.inner
  · exact t.coda.outer

omit [MovingLoop.Room] [Layout] [Skyline] [Mallet] [ChargingGeometry.Selected] [ChargingGeometry.Ray]
  [Finale] [BankGood] [SkylineLaw] [ProtocolLaw] [PlayPrice] [MalletLaw] [MeterLaw] in
lemma bank : Reel.Bank (endpt i).F ((perform l).atFace (endpt i).F)
    (bankY l i) (gTrace (bidOf l) i)
    (psiTrace (bidOf l) i - BankJump.potential (bidOf l) - gauge l i)
    (cTrace (bidOf l) i - stride (gauge l i)) (stride (gauge l i))
      (-TrigonometricField.dt (gauge l i)) := by
  cases i
  · simp only [bidOf, gTrace, psiTrace, cTrace, gauge, sub_self, sub_zero,
      cl_zero, neg_zero, ← t.fixed]
    exact t.coda.first
  · simp only [bidOf, gTrace, psiTrace, cTrace, gauge, add_sub_cancel_left, ← t.fixed]
    rw [add_sub_assoc, ← cl_sub]
    rw [t.coda.phi_eq]
    exact t.coda.last

omit [BankJump] [EngineLaw] [Layout] [Skyline] [Mallet] [ChargingGeometry.Selected]
  [ChargingGeometry.Ray] [Finale] [BankGood] [SkylineLaw] [ProtocolLaw] [MalletLaw] [MeterLaw] in
lemma lip_of {o : Reel → Echo}
    (c : ∀ b j, ClearEcho slow (dial b j) (o (spool l b j))) {z}
    (a : (endpt i).F.At (o ((perform l).atFace (endpt i).F)) z) :
    (endpt i).lip (read l o) = simple z := by
  let j := endpt i
  rw [j.lip_cut t (c _ _) (f := read l o) rfl]
  apply congrArg simple
  apply TrigonometricField.ext; intro x hx
  rw [j.F.cut_apply j.hy j.he _ hx, endpt_e]
  exact a x hx

section

omit [Layout] [Skyline] [Mallet] [ChargingGeometry.Selected] [ChargingGeometry.Ray] [Finale] [BankGood] [SkylineLaw] [ProtocolLaw] [MalletLaw] [MeterLaw]

lemma lip_area : (endpt i).lip (area l) = simple (bankY l i) :=
  t.lip_of i (fun b j => (t.work b j).spot.y_ok.toClearEcho) (t.bank i).y_at

lemma lip_normal : (endpt i).lip (normal l) = simple (gTrace (bidOf l) i) :=
  t.lip_of i (fun b j => (t.work b j).g.toClearEcho) (t.bank i).g_at

lemma lip_momentum :
    (endpt i).lip (cov l + shear l) = simple (cTrace (bidOf l) i) := by
  rw [cl_add, cov, shear,
    t.lip_of i (fun b j => (t.work b j).c.toClearEcho) (t.bank i).c_at,
    t.lip_of i (fun b j => (t.work b j).price.u.toClearEcho) (t.bank i).u_at,
    ← cl_add, sub_add_cancel]

lemma lip_flux : (endpt i).lip (flux l) = simple (-TrigonometricField.dt (gauge l i)) :=
  t.lip_of i (fun b j => (t.work b j).flux.toClearEcho) (t.bank i).flux_at

end

omit t [MovingLoop.Wind] [MovingLoop.Room] [Engine] [BankJump] [EngineLaw] [Meter]
  [EngineSpec] [Layout] [Skyline] [Mallet] [ChargingGeometry.Selected] [ChargingGeometry.Ray]
  [Finale] [BankGood] [SkylineLaw] [ProtocolLaw] [MalletLaw] [MeterLaw] in
lemma lip_weight : (endpt i).lip (weight l) = 0 := by
  let j := endpt i
  have e : j.F.End := by cases i; exact .inl rfl; exact .inr rfl
  apply Packet.ext_ev; intro x hx
  have k : thread j.F.block j.F.strip (j.pt x) = 0 := by
    rw [Mouth.pt, endpt_e, PlayPrice.thread_end e x (to_skin hx)]
  change Packet.ev x (j.lip _) = _
  simp only [j.ev hx, weight, Algebra.smul_def, map_mul,
    audible_apply _ (to_plain (j.maps.mapsTo hx)), k, map_zero, mul_zero]

section

omit [Layout] [Skyline] [Mallet] [ChargingGeometry.Selected] [ChargingGeometry.Ray] [Finale] [BankGood] [SkylineLaw] [ProtocolLaw] [MalletLaw]

lemma lip_radial {g} (s : MovingLoop.Symbol g) :
    (endpt i).lip (radial l g) = simple (index l i g) := by
  refine t.lip_of i (fun b j => ((t.work b j).spot.voice s).toClearEcho) ?_
  intro p hp
  let j := endpt i
  let F := j.F
  have m : F.pt p 0 ∈ plain.dom := Face.pad j.hy hp Face.center_mem
  rw [Reel.read, (t.work _ _).spot.avg_meter_off s m (PlayPrice.face_off F Face.center_mem),
    (t.bank i).y_at _ hp, (t.bank i).z_at _ hp, index, (t.site i).index_apply s _ hp]
  rfl

lemma lip_h : (endpt i).lip (h l) = simple (rise l i) := by
  change (endpt i).lip (ink radius * radial l MovingLoop.hHat) = _
  rw [Mouth.lip_mul, Mouth.lip_ink, t.lip_radial i MovingLoop.symbol_hHat, rise, simple_mul]
  rfl

lemma lip_vp : (endpt i).lip (vp l) = simple (driftPot (bankY l i)) := by
  rw [vp, Mouth.lip_mul, Mouth.lip_ink, t.lip_radial i MovingLoop.symbol_vpHat,
    driftPot, simple_mul]
  rfl

lemma lip_primitive : (endpt i).lip (primitive l) = simple (traceφ l i - gauge l i) := by
  let bp := BankJump.potential (bidOf l)
  change (endpt i).lip (radial l MovingLoop.phiHat + (ink bp + psi l)) =
    simple (index l i MovingLoop.phiHat + psiTrace (bidOf l) i - gauge l i)
  rw [cl_add, cl_add, t.lip_radial i MovingLoop.symbol_phiHat, Mouth.lip_ink, psi,
    t.lip_of i (fun b j => (t.work b j).psi.toClearEcho) (t.bank i).psi_at, ← cl_add, ← cl_add]
  unfold bp
  rw [← add_sub_assoc, add_sub_cancel, add_sub_assoc]

end

omit [BankGood] [ProtocolLaw] [MalletLaw] in
lemma lip_residue :
    (endpt i).lip (residue l) = simple (bankFlux (bankY l i) - gTrace (bidOf l) i) := by
  have e : (endpt i).lip (dx (vp l)) = simple (TrigonometricField.dz (driftPot (bankY l i))) := by
    rw [Mouth.lip_dx, t.lip_vp]
    rw [simple_eq, simple_eq]
    exact (Packet.pd_single ..).trans (congrArg _ (dz_fromSkin _))
  simp only [residue, ds, cl_sub, cl_add, Mouth.lip_mul, t.mute (endpt i), zero_mul, add_zero,
    Mouth.lip_dt, t.lip_area, Mouth.lip_ink, e, t.lip_normal, dt_simple,
    bankFlux, simple_mul, stride_apply]

end Take

/-! ## The sector chart -/

namespace Test
variable (s : Test)

section

omit [Engine] [Protocol] [BankJump] [EngineLaw] [Meter] [Choir]

lemma metric : s.Reads (ink metric) (MovingLoop.g s.base) := s.reads_ink (metric_apply s.skin)
lemma radius : s.Reads (ink radius) (MovingLoop.r s.base) := s.reads_ink (radius_apply s.skin)
lemma invG : s.Reads (ink invG) (MovingLoop.g s.base)⁻¹ := s.reads_ink (invG_apply s.skin)
lemma invR : s.Reads (ink invR) (MovingLoop.r s.base)⁻¹ := s.reads_ink (invR_apply s.skin)
lemma strain : s.Reads (ink strain) (MovingLoop.m s.base) := s.reads_ink (strain_apply s.skin)

end

variable (l : Load)

/-- For evaluation of geometric symbols.
We use `arg` for chart evaluation (no dependence on slope). -/
def mark := aim s.base (s.val (area l)) (s.val (slopeY l))
def arg := (s.base, s.val (area l))

abbrev pos := chartY (s.arg l)
abbrev vert := MovingLoop.vert (s.arg l)
abbrev line := lHat (s.mark l)
abbrev imposed := MovingLoop.u (s.base.1, s.pos l)

abbrev reel := spool l s.b s.i
abbrev place := (s.x, (dial s.b s.i).angle (s.reel l).note.phase s.x)

omit [Protocol] [BankJump] [EngineLaw] [Meter] in
lemma offY : offY (s.mark l) = s.arg l :=
  Prod.ext rfl (mul_div_cancel₀ _ (pow_ne_zero _ (MovingLoop.Room.r_pos s.base).ne'))

omit [Protocol] [BankJump] [EngineLaw] [Meter] in
lemma line_eq :
    s.line l =
      (MovingLoop.g s.base)⁻¹ • AsymptoticField.dirDerivWithin univ ((0, 1), 0) chartY (s.arg l)
      + s.val (slopeY l) • s.vert l := by
  rw [line, lHat, s.offY]
  simp only [mark, aim, mul_div_cancel₀ _ (pow_ne_zero _ (MovingLoop.Room.r_pos s.base).ne')]
end Test

section

variable (s : Test) (l : Load)

abbrev Test.argFn (x : PlainPt) := (point x, s.fn (area l) x)

def Test.displacement (v : PlainPt) :=
  AsymptoticField.dirDerivWithin univ (point v, 0) chartY (s.arg l) + s.val (pd v (area l)) • s.vert l

omit [MovingLoop] [MovingLoop.Wind] [MovingLoop.Room] [Protocol] [BankJump] [EngineLaw]
    [Meter] in
lemma chartChain {E : Type} {E₀ : ℕ → Type} [Model E E₀] [NormedAddCommGroup E]
    [NormedSpace 𝓡 E] {g : SkinPt × 𝓡 → E} (r : RegularAt g (s.arg l)) (v) :
    HasRegularDerivAlongAt s.x v (fun x => g (s.argFn l x))
      (dirDerivWithin univ (point v, 0) g (s.arg l) +
        s.val (pd v (area l)) • dirDerivWithin univ (0, 1) g (s.arg l)) := by
  have inArg : HasRegularDerivAlongAt s.x v (s.argFn l) (point v, s.val (pd v (area l))) :=
    HasRegularDerivAlongAt.id.fst.fst.prod (s.cd v (area l))
  refine (inArg.after g r).of_eq ?_
  rw [← dirDerivWithin_smul_dir, ← dirDerivWithin_add_dir]
  simp
  rfl

end

omit [MovingLoop.Room] [Protocol] [BankJump] [EngineLaw] [Meter] in
lemma displacement_q (s : Test) (l) :
    s.displacement l (0, 1) = s.val (dq (area l)) • s.vert l := by
  change dirDerivWithin univ 0 _ _ + _ = _
  rw [dirDerivWithin_zero_dir, zero_add]

/-- Meridian induced velocity. -/
def Test.induced (s : Test) (l) :=
  s.val (slide l) • s.line l + s.val (normal l) • s.vert l

variable [Play] [Riff] [EngineSpec] [Layout] [Skyline] [Mallet] [ChargingGeometry.Selected]
    [ChargingGeometry.Ray] [Finale] [BankGood] [SkylineLaw] [ProtocolLaw] [PlayPrice] [MalletLaw]
    [MeterLaw]

namespace Take

variable {slow red : Bool} {l : Load} (t : Take slow red l)
include t

variable (s : Test)

section

omit [MovingLoop.Room] [BankJump] [EngineLaw] [Layout] [Skyline] [Mallet] [ChargingGeometry.Selected] [ChargingGeometry.Ray] [Finale] [BankGood] [SkylineLaw] [ProtocolLaw] [PlayPrice] [MalletLaw] [MeterLaw]

lemma reads {f n} (sc : Scroll f n) : s.Reads (f l) (s.val (f l)) :=
  s.reads (sc.lift t).real

lemma reads_d {f n} (sc : Scroll f n) (v) : s.Reads (pd v (f l)) (s.val (pd v (f l))) :=
  s.reads (real_pd _ (sc.lift t).real)

lemma eval_read (o) :
    s.eval (read l o) = Pack.sector s.χ (o (s.reel l)) (s.place l) := by
  change Pack.sector _ ((dial _ _).sample _ _) _ = _
  rw [Packet.sector_apply, Packet.sector_apply,
    Dial.sample_apply _ (t.bound s.b s.i) _ s.ok]

lemma mark_eq : s.mark l = aimSector s.χ (s.reel l).y (s.reel l).z (s.place l) := by
  unfold Test.mark Test.val area slopeY
  rw [t.eval_read, t.eval_read]; rfl

lemma place_ok : s.place l ∈ drum.dom :=
  (Dial.sample_maps _ (t.bound s.b s.i)).mapsTo s.dom

end

omit [MovingLoop.Room] [BankJump] [EngineLaw] [Layout] [Skyline] [Mallet] [ChargingGeometry.Selected]
  [ChargingGeometry.Ray] [Finale] [BankGood] [SkylineLaw] [ProtocolLaw] [PlayPrice] [MalletLaw] in
lemma mark_mem : s.mark l ∈ MovingLoop.offTube := by
  rw [t.mark_eq]
  exact (t.work _ _).spot.aimSector_mem _ _ (t.place_ok s)

omit [MovingLoop.Room] [BankJump] [EngineLaw] [Layout] [Skyline] [Mallet] [ChargingGeometry.Selected]
  [ChargingGeometry.Ray] [Finale] [BankGood] [SkylineLaw] [ProtocolLaw] [PlayPrice] [MalletLaw] in
lemma reads_radial {f} (symb : MovingLoop.Symbol f) :
    s.Reads (radial l f) (f (s.mark l)) := by
  rw [Test.Reads, radial, t.eval_read, t.mark_eq]
  exact (t.work _ _).spot.sector_meter symb _ _ (t.place_ok s)

section

omit [BankJump] [EngineLaw] [Layout] [Skyline] [Mallet] [ChargingGeometry.Selected] [ChargingGeometry.Ray] [Finale] [BankGood] [SkylineLaw] [ProtocolLaw] [PlayPrice] [MalletLaw]

lemma arg_ok : s.arg l ∈ MovingLoop.areaTube :=
  (s.offY l) ▸ MovingLoop.offY_mem (t.mark_mem s)

lemma height : s.Reads (h l) (height (s.arg l)) := by
  refine (s.radius.mul (t.reads_radial s MovingLoop.symbol_hHat)).of_eq ?_
  rw [MovingLoop.hHat, s.offY]
  exact mul_div_cancel₀ _ (MovingLoop.Room.r_pos s.base).ne'

lemma pos_r : s.Reads (r l) (s.pos l).1 :=
  (s.reads_ink (dress_R.eval s.skin)).add
    ((t.height s).mul (s.reads_ink (dress_nr.eval s.skin)))

lemma pos_z : s.Reads (z l) (s.pos l).2 :=
  (s.reads_ink (dress_Z.eval s.skin)).add
    ((t.height s).mul (s.reads_ink (dress_nz.eval s.skin)))

lemma rr : read l (·.rr) = r l := by
  rw [t.rr_eq]
  refine Test.ext fun s => (s.radius.mul
    (t.reads_radial s MovingLoop.symbol_rHat)).same (t.pos_r s) ?_
  rw [MovingLoop.rHat, s.offY]
  exact mul_div_cancel₀ _ (MovingLoop.Room.r_pos s.base).ne'

lemma radius_k : r l * k l = 1 := by
  refine Test.ext fun s => ((t.pos_r s).mul (s.invR.mul
    (t.reads_radial s MovingLoop.symbol_inv_rHat))).same .one ?_
  rw [MovingLoop.rHat, s.offY, inv_div]
  change (s.pos l).1 * (_ * (MovingLoop.r s.base / (s.pos l).1)) = _
  have pos : 0 < (s.pos l).1 := MovingLoop.pos_chart (MovingLoop.height_mem (t.arg_ok s))
  have := MovingLoop.Room.r_pos s.base
  field_simp

lemma reads_vp : s.Reads (vp l) (vprim (s.arg l)) := by
  have r : s.Reads (ink (radius ^ 4)) (MovingLoop.r s.base ^ 4) :=
    s.reads_ink (by rw [TrigonometricField.pow_apply, radius_apply s.skin, map_pow]; rfl)
  refine (r.mul (t.reads_radial s MovingLoop.symbol_vpHat)).of_eq ?_
  rw [MovingLoop.vpHat, s.offY]
  exact mul_div_cancel₀ _ (pow_ne_zero _ (MovingLoop.Room.r_pos s.base).ne')

lemma reads_drift : s.Reads (drift l) (vstar (s.arg l)) := by
  rw [t.drift_eq]
  refine ((s.radius.pow _).mul (t.reads_radial s MovingLoop.symbol_vHat)).of_eq ?_
  rw [MovingLoop.vHat, s.offY]
  exact mul_div_cancel₀ _ (pow_ne_zero _ (MovingLoop.Room.r_pos s.base).ne')

/-! ### Differentiation of chart expressions -/

lemma tube : MovingLoop.areaTube ∈ nhds (s.arg l) :=
  MovingLoop.areaTube_open.mem_nhds (t.arg_ok s)

lemma position_cd (v) :
    HasRegularDerivAlongAt s.x v (fun x => chartY (s.argFn l x)) (s.displacement l v) :=
  chartChain s l (MovingLoop.reg_chartY.regAt (t.tube s)) v

lemma d_position (v) :
    s.Pair (pd v (r l)) (pd v (z l)) (s.displacement l v) := by
  constructor
  · refine s.reads_pd ?_ (t.position_cd s v).fst
    exact fun x hx => t.pos_r (s.here x hx)
  · refine s.reads_pd ?_ (t.position_cd s v).snd
    exact fun x hx => t.pos_z (s.here x hx)

lemma d_vp (v) :
    s.Reads (pd v (vp l)) (dirDerivWithin univ (point v, 0) vprim (s.arg l) +
      s.val (pd v (area l)) * vstar (s.arg l)) := by
  rw [← MovingLoop.dirDerivWithin_vprim (t.arg_ok s)]
  refine s.reads_pd ?_ (chartChain s l (MovingLoop.reg_vprim.regAt (t.tube s)) v)
  exact fun x hx => t.reads_vp (s.here x hx)

end

omit [Layout] [Skyline] [Mallet] [ChargingGeometry.Selected] [ChargingGeometry.Ray]
  [Finale] [BankGood] [SkylineLaw] [ProtocolLaw] [MalletLaw] in
lemma dq_vp : dq (vp l) = dq (area l) * drift l := by
  refine Test.ext fun s => (t.d_vp s _).same
    ((t.reads_d s rec_area _).mul (t.reads_drift s)) ?_
  change dirDerivWithin univ 0 _ _ + _ = _
  rw [dirDerivWithin_zero_dir, zero_add]

omit [Layout] [Skyline] [Mallet] [ChargingGeometry.Selected] [ChargingGeometry.Ray]
  [Finale] [BankGood] [SkylineLaw] [ProtocolLaw] [MalletLaw] [MeterLaw] in
lemma line_def :
    s.line l = (MovingLoop.g s.base)⁻¹ • s.displacement l Frame.ez := by
  have slope : s.val (slopeY l) = (MovingLoop.g s.base)⁻¹ * s.val (dx (area l)) := by
    rw [← t.ds_area]
    exact (s.invG.mul (t.reads_d s rec_area _)).val
  rw [s.line_eq, slope, Test.displacement, smul_add, mul_smul]
  rfl

omit [Layout] [Skyline] [Mallet] [ChargingGeometry.Selected] [ChargingGeometry.Ray]
  [Finale] [BankGood] [SkylineLaw] [ProtocolLaw] [MalletLaw] [MeterLaw] in
lemma displacement_x :
    s.displacement l Frame.ez = MovingLoop.g s.base • s.line l := by
  rw [t.line_def, smul_smul, mul_inv_cancel₀ (MovingLoop.g_pos _).ne', one_smul]

omit [Layout] [Skyline] [Mallet] [ChargingGeometry.Selected] [ChargingGeometry.Ray]
  [Finale] [BankGood] [SkylineLaw] [ProtocolLaw] [MalletLaw] in
lemma dx_position : s.Pair (dx (r l)) (dx (z l)) (MovingLoop.g s.base • s.line l) :=
  (t.d_position s _).of_eq (t.displacement_x s)

omit [BankJump] [EngineLaw] [Layout] [Skyline] [Mallet] [ChargingGeometry.Selected]
  [ChargingGeometry.Ray] [Finale] [BankGood] [SkylineLaw] [ProtocolLaw] [PlayPrice] [MalletLaw] in
lemma dq_position : s.Pair (dq (r l)) (dq (z l)) (s.val (dq (area l)) • s.vert l) :=
  (t.d_position s _).of_eq (displacement_q s l)

/-! ### Jacobian -/

omit [BankJump] [EngineLaw] [Layout] [Skyline] [Mallet] [ChargingGeometry.Selected]
  [ChargingGeometry.Ray] [Finale] [BankGood] [SkylineLaw] [ProtocolLaw] [PlayPrice] [MalletLaw] in
lemma wedge_line : (s.pos l).1 * wedge (s.vert l) (s.line l) = 1 := by
  rw [s.line_eq, Meridian.wedge_add_right, Meridian.wedge_smul_right,
    Meridian.wedge_smul_right, Meridian.wedge_self, mul_zero, add_zero, mul_left_comm]
  exact (congrArg ((MovingLoop.g s.base)⁻¹ * ·) (MovingLoop.det_chartY (t.arg_ok s))).trans
    (inv_mul_cancel₀ (MovingLoop.g_pos _).ne')

omit [Layout] [Skyline] [Mallet] [ChargingGeometry.Selected] [ChargingGeometry.Ray]
  [Finale] [BankGood] [SkylineLaw] [ProtocolLaw] [MalletLaw] in
lemma jac : (page.wall wall).jac dx (h l) * dq (h l) = pitch * m l := by
  refine (jac_wall dx dq (pd_mul _) (pd_mul _) (page.wall wall)
    (dq_ink backdrop.R) (dq_ink backdrop.Z) (dq_ink backdrop.nr) (dq_ink backdrop.nz)
    (h l)).trans ?_
  have rhs : pitch * m l = ink metric * dq (area l) := by
    rw [t.dq_area]
    exact mul_left_comm _ _ _
  rw [rhs]
  change r l * (dq (r l) * dx (z l) - dq (z l) * dx (r l)) = _
  refine Test.ext fun s =>
    ((t.pos_r s).mul ((t.dq_position s).wedge (t.dx_position s))).same
      (s.metric.mul (t.reads_d s rec_area _)) ?_
  rw [Meridian.wedge_smul_left, Meridian.wedge_smul_right, mul_left_comm,
    mul_left_comm (s.pos l).1, t.wedge_line s, mul_one, mul_comm]

/-! ## Kinematics -/

omit [BankGood] [SkylineLaw] [ProtocolLaw] [MalletLaw] in
lemma dq_residue : dq (residue l) = 0 := by
  rw [residue, cl_sub, cl_add, cl_add, cl_add, t.dq_normal, sub_neg_eq_add,
    pd_comm, pd_mul, dq_ink, zero_mul, zero_add, dq_ds, t.dq_vp,
    add_right_comm _ (dq (w l * dq (area l))), add_assoc _ (ds (_ * drift l)), ← ds_add, ← mul_add,
    slide_eq, add_sub_cancel, t.dq_area, pd_pitch, mul_left_comm (ink _),
    mul_left_comm (w l), pd_pitch, mul_assoc, ds_pitch, mul_comm (width l),
    ← mul_add, ← mul_add, ← mul_add, t.continuity, mul_zero]

omit [BankGood] [ProtocolLaw] in
/-- The vertical kinematic law.

After differentiating vertically (using the density equation
and through-primitive identities for the velocity), it suffices
to check inner trace and hemming across seams. -/
lemma kinematic : residue l = 0 := by
  have s : Scroll residue 4 :=
    (((rec_area.dt.add (rec_strain.mul rec_area)).add (rec_invG.mul rec_vp.dx)).add
      (rec_w.mul_dq rec_area fun t => t.mute)).sub rec_normal
  refine (s.hem t).eq_zero t.dq_residue ?_
  rw [t.lip_residue, gTrace, ← t.fixed, show bankFlux (bankY l .inner) = _ from
    t.anchor.inner_eq, sub_self, cl_zero]

omit [BankGood] [ProtocolLaw] in
lemma bank_flux :
    bankFlux (perform l).yo = (LayerCharging.bank l).2 + (perform l).offer.2.2 := by
  have h := t.lip_residue .outer
  rw [gTrace, ← t.fixed, t.kinematic, cl_zero, ← cl_zero simple] at h
  exact sub_eq_zero.mp (simple_inj h.symm)

/-! ### Physical velocity -/

omit [Layout] [Skyline] [Mallet] [ChargingGeometry.Selected]
  [ChargingGeometry.Ray] [Finale] [SkylineLaw] [ProtocolLaw] [MalletLaw] in
lemma reads_slide :
    s.Reads (slide l) (s.val (speed l) - vstar (s.arg l)) :=
  slide_eq (l := l) ▸ (t.reads s rec_speed).sub (t.reads_drift s)

omit [BankGood] [ProtocolLaw] in
lemma normal_expr :
    s.val (normal l) =
      s.val (dt (area l)) + MovingLoop.m s.base * s.val (area l) +
        (MovingLoop.g s.base)⁻¹ * (dirDerivWithin univ ((0, 1), 0) vprim (s.arg l) +
          s.val (dx (area l)) * vstar (s.arg l)) +
        s.val (w l) * s.val (dq (area l)) := by
  have k := t.kinematic
  rw [residue, sub_eq_zero] at k
  rw [← k]
  exact ((((t.reads_d s rec_area _).add (s.strain.mul (t.reads s rec_area))).add
    (s.invG.mul (t.d_vp s _))).add
      ((t.reads s rec_w).mul (t.reads_d s rec_area _))).val

omit [ProtocolLaw] in
lemma crossing :
    s.displacement l Frame.et + s.val (u l) • s.displacement l Frame.ez +
      s.val (w l) • s.displacement l (0, 1) = s.imposed l + s.induced l := by
  have su : s.Reads (u l) ((MovingLoop.g s.base)⁻¹ * s.val (speed l)) :=
    s.invG.mul (t.reads s rec_speed)
  rw [su.val, displacement_q]
  rw [Test.induced, (t.reads_slide s).val, t.normal_expr, t.line_def]
  have imposed := MovingLoop.move_chartY (t.arg_ok s)
  change s.imposed l = _ at imposed
  rw [imposed]
  exact motion_calc ..

omit [ProtocolLaw] in
lemma velocity :
    s.Pair (V l).r (V l).z (s.imposed l + s.induced l) := by
  rw [V_r, V_z, ← t.crossing s]; unfold material
  exact ((t.d_position s _).add ((t.d_position s _).mul (t.reads s rec_u))).add
    ((t.d_position s _).mul (t.reads s rec_w))

/-! ### Covariant components of the induced velocity -/

section

omit [BankJump] [EngineLaw] [Layout] [Skyline] [Mallet] [ChargingGeometry.Selected] [ChargingGeometry.Ray] [Finale] [BankGood] [SkylineLaw] [ProtocolLaw] [PlayPrice] [MalletLaw]

lemma reads_mHat : s.Reads (radial l MovingLoop.mHat) (Meridian.dot (s.line l) (s.vert l)) :=
  (t.reads_radial s MovingLoop.symbol_mHat).of_eq (by rw [MovingLoop.mHat, s.offY])

lemma reads_nHat :
    s.Reads (ink invR ^ 2 * radial l MovingLoop.nHat) (Meridian.dot (s.vert l) (s.vert l)) := by
  refine ((s.invR.pow _).mul (t.reads_radial s MovingLoop.symbol_nHat)).of_eq ?_
  rw [MovingLoop.nHat, s.offY, inv_pow]
  exact inv_mul_cancel_left₀ (pow_ne_zero _ (MovingLoop.Room.r_pos s.base).ne') _

lemma reads_cA : s.Reads (1 + cA l) (Meridian.dot (s.line l) (s.line l))⁻¹ := by
  rw [t.cA_eq]
  refine (Test.Reads.one.add ((s.radius.pow _).mul
    (t.reads_radial s MovingLoop.symbol_aHat))).of_eq ?_
  rw [MovingLoop.aHat, show (s.mark l).1 = s.base from rfl,
    mul_div_cancel₀ _ (pow_ne_zero _ (MovingLoop.Room.r_pos _).ne'), add_sub_cancel]

end

section

omit [Layout] [Skyline] [Mallet] [ChargingGeometry.Selected] [ChargingGeometry.Ray] [Finale] [SkylineLaw] [ProtocolLaw] [MalletLaw]

lemma slide_dot :
    s.Reads (slide l)
      ((Meridian.dot (s.line l) (s.line l))⁻¹ *
        (s.val (shear l) + (s.val (cov l) -
          Meridian.dot (s.line l) (s.vert l) * s.val (normal l)))) := by
  rw [slide_eq, t.speed_eq, t.cB_eq, add_sub_assoc, add_sub_cancel_left, ← mul_add]
  exact (t.reads_cA s).mul ((t.reads s rec_shear).add
    ((t.reads s rec_cov).sub ((t.reads_mHat s).mul (t.reads s rec_normal))))

lemma induced_vert :
    s.Reads (bend l) (Meridian.dot (s.induced l) (s.vert l)) := by
  rw [t.bend_eq]
  have v : s.Reads (slide l) (s.val (slide l)) := (t.reads_slide s).of_eq (t.reads_slide s).val.symm
  refine (((t.reads_mHat s).mul v).add ((t.reads_nHat s).mul (t.reads s rec_normal))).of_eq ?_
  rw [Test.induced, dot_add_left, dot_smul_left, dot_smul_left, mul_comm,
    mul_comm _ (s.val (normal l))]

lemma component_line :
    Meridian.dot (s.induced l) (s.line l) = s.val (cov l) + s.val (shear l) := by
  have d : Meridian.dot (s.line l) (s.line l) ≠ 0 :=
    norm_ne_zero_iff.mp ((MovingLoop.norm_dot_lHat (t.mark_mem s)).trans_ne one_ne_zero)
  rw [Test.induced, dot_add_left, dot_smul_left, dot_smul_left, (t.slide_dot s).val,
    Meridian.dot_comm (s.vert l), mul_right_comm, inv_mul_cancel₀ d, one_mul]
  ring

lemma induced_line :
    s.Reads (cov l + shear l) (Meridian.dot (s.induced l) (s.line l)) :=
  t.component_line s ▸ (t.reads s rec_cov).add (t.reads s rec_shear)

end

/-! ### Imposed potential and the full covariant identity -/

omit [BankJump] [EngineLaw] [Layout] [Skyline] [Mallet] [ChargingGeometry.Selected]
  [ChargingGeometry.Ray] [Finale] [BankGood] [SkylineLaw] [ProtocolLaw] [PlayPrice] [MalletLaw] in
lemma reads_phi :
    s.Reads (radial l MovingLoop.phiHat) (potential (s.base.1, rev 0 (s.pos l))) :=
  (t.reads_radial s MovingLoop.symbol_phiHat).of_eq (by rw [MovingLoop.phiHat, s.offY]; rfl)

omit [BankJump] [EngineLaw] [Layout] [Skyline] [Mallet] [ChargingGeometry.Selected]
  [ChargingGeometry.Ray] [Finale] [BankGood] [SkylineLaw] [ProtocolLaw] [PlayPrice] [MalletLaw] in
lemma d_phi (v : PlainPt) (h : (point v).1 = 0) :
    s.Reads (pd v (radial l MovingLoop.phiHat))
      (Meridian.dot (s.imposed l) (s.displacement l v)) := by
  have time : HasRegularDerivAlongAt s.x v (fun x => (point x).1) 0 :=
    HasRegularDerivAlongAt.id.fst.fst.fst.of_eq h
  have pos := Cavity.cd_rev (HasRegularDerivAlongAt.const 0) (t.position_cd s v)
  rw [mul_zero, zero_smul, add_zero] at pos
  have pot := (time.prod pos).after potential
    (MovingLoop.Room.regular_potential.regAt Filter.univ_mem)
  refine s.reads_pd ?_ (pot.of_eq (dirDerivWithin_phi _ _ _))
  exact fun x hx => t.reads_phi (s.here x hx)

omit [ProtocolLaw] in
/-- The meridian velocity one-form decomposes as
d(primitive) + (momentum) dx. -/
lemma horiz : (V l).r * dx (r l) + (V l).z * dx (z l) = dx (primitive l) + momentum l := by
  rw [primitive, cl_add, add_assoc,
      ← ds_g (ink _ + _), ds_add, ← t.cov_eq,
      show SingleStress.momentum l = ink metric * shear l from rfl, ← mul_add]
  refine Test.ext fun s => ((t.velocity s).dot (t.d_position s _)).same
    ((t.d_phi s _ rfl).add (s.metric.mul (t.induced_line s))) ?_
  rw [dot_add_left, t.displacement_x, dot_smul_right (s.induced l)]

omit [ProtocolLaw] in
lemma vertical : (V l).r * dq (r l) + (V l).z * dq (z l) = dq (primitive l) := by
  rw [primitive, cl_add, cl_add, dq_ink, zero_add, t.dq_psi]
  refine Test.ext fun s => ((t.velocity s).dot (t.d_position s _)).same
    ((t.d_phi s _ rfl).add ((t.reads_d s rec_area _).mul (t.induced_vert s))) ?_
  rw [dot_add_left, displacement_q, dot_smul_right (s.induced l)]

end Take
end HarmonicTransfer.SingleStress

end

end OAI.MathematicalPhysics.NavierStokes
