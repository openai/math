module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FieldAndPacketColumns
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.EmissionCurve.Surface
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TrigExtract
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.EmissionCurve.Chart.Tangent
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.GapPlatform
import OAI.Analysis.AsymptoticField.VectorOps
import OAI.Analysis.AsymptoticField.Periodic

/-!
# From harmonic fields along the rail to vacuum columns

Paper II A14 uses both physical and algebraic versions of vacuum.
This file allows importing gradient and divergence identities from
the physical harmonic construction into the column calculus. A chart
slice in the hypotheses need only give the germs.

`columnF`: Read complex fields by evaluation. Can either match a real
field (e.g. incident) or read in real and imaginary parts separately
(e.g. layer potentials).
`columnP`: Read angular packets by physical evaluation; or read arbitrary
packets mode-by-mode with angular carrier, again in real and imaginary parts.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace HarmonicTransfer.EmissionCurve

open Analysis.AsymptoticField FiberEquations Set Filter Topology
open scoped Matrix FastPack FastCol

variable [Scale]

@[expose] public section
variable [EmissionCurve]

/-- A slice is a potential and velocity in cylindrical components, as
functions of (meridian, angle, height). This predicate says the slice
comes from a harmonic germ at the point. -/
def FromReal (u : AsymptoticVector3 → Air 𝓡) (y : AsymptoticVector3) : Prop :=
  ∃ φ v, LayerPotential.HarmonicAt chart φ v y ∧
    ∀ᶠ z in 𝓝 y, u z = Air.cyl (z 1) (φ z) (v z)

/-- Complex slice matching a real harmonic germ. -/
def RealGerm (u : AsymptoticVector3 → Air 𝓒) (y : AsymptoticVector3) : Prop :=
  ∃ φ v, LayerPotential.HarmonicAt chart φ v y ∧
    ∀ᶠ z in 𝓝 y, u z = (Air.cyl (z 1) (φ z) (v z)).via (↑)

/-- Complex slice harmonic in both parts. -/
def SplitGerm (u : AsymptoticVector3 → Air 𝓒) (y : AsymptoticVector3) : Prop :=
  FromReal (fun z => (u z).via cre) y ∧ FromReal (fun z => (u z).via cim) y

abbrev fldSlice {b : Tile ((𝓡 × 𝓡) × 𝓡)} (u : Air (TrigonometricField b.sky))
    (t : 𝓡) (y : AsymptoticVector3) : Air 𝓒 :=
  u.via (fun f => f (((t, y 0), y 1), y 2))

abbrev pktSlice {b : Tile (𝓡 × 𝓡)} (u : Air (Packet b.sky)) (t : 𝓡) (y : AsymptoticVector3) : Air 𝓒 :=
  u.via (Packet.eval ((t, y 0), y 2) (y 1))

abbrev modeSlice {b : Tile (𝓡 × 𝓡)} (u : Air (Packet b.sky)) (i : Label) (t : 𝓡)
    (y : AsymptoticVector3) : Air 𝓒 :=
  u.via (fun f => wave (Label.m i * y 1) * f i ((t, y 0), y 2))

end

/-!
## Vacuum equations from harmonic readings

Read a column along meridian-angle-height coordinates into reals in a
way intertwining derivatives and reading geometry correctly. Linearity
rather than multiplicativity suffices: geometry must act by the
corresponding real scalars. This enables mode-by-mode readings.

If a potential/velocity reading matches a harmonic germ along the
chart, the vacuum equations hold on that reading. In particular we
derive flux conservation from the cyclic identity, cancelling mixed
derivatives of the chart.
-/

theorem conserve {P : AsymptoticVector3 → AsymptoticVector3}
    {y : AsymptoticVector3} (hp : RegularAt P y)
    {φ v} (h : LayerPotential.HarmonicAt P φ v y) (hv : RegularAt v y) (a b c : AsymptoticVector3) :
    dirDerivWithin univ a (fun z => v z ⬝ᵥ dirDerivWithin univ b P z ⨯₃ dirDerivWithin univ c P z) y +
    dirDerivWithin univ c (fun z => v z ⬝ᵥ dirDerivWithin univ a P z ⨯₃ dirDerivWithin univ b P z) y +
    dirDerivWithin univ b
      (fun z => v z ⬝ᵥ dirDerivWithin univ c P z ⨯₃ dirDerivWithin univ a P z) y = 0 := by
  let m (a b c : AsymptoticVector3) :=
    v y ⬝ᵥ dirDerivWithin univ a (dirDerivWithin univ b P) y ⨯₃ dirDerivWithin univ c P y
  have step (a b c : AsymptoticVector3) :
      dirDerivWithin univ a
        (fun z => v z ⬝ᵥ dirDerivWithin univ b P z ⨯₃ dirDerivWithin univ c P z) y =
        dirDerivWithin univ a v y ⬝ᵥ dirDerivWithin univ b P y ⨯₃ dirDerivWithin univ c P y +
          (m a b c - m c a b) := by
    rw [hv.cdr.dirDerivWithin_dot ((hp.cd b).cross (hp.cd c)).cdr,
        (hp.cd b).cdr.dirDerivWithin_cross (hp.cd c).cdr, dotProduct_add,
        hp.dirDerivWithin_comm a c, ← cross_anticomm
          (dirDerivWithin univ c (dirDerivWithin univ a P) y),
        dotProduct_neg]
    rfl
  rw [step, step, step]
  refine Eq.trans ?_ (h.cyclic a b c)
  abel

namespace Reading

variable {X B C E : Type} [NormedCommRing B] [NormedAlgebra 𝓒 B]
  [NormedCommRing C] [NormedAlgebra 𝓒 C] [NormedCommRing E]
  (c : Column X B C E) (w : Wall B)

inductive Clause
  | gh | gx | ga | div

def err (u : Air C) : Clause → C
  | .gh => c.dh u.φ - (c.wall w).normal u.v
  | .gx => c.dx u.φ -
      ((c.wall w).er c.dx c.H * u.v.r + (c.wall w).ez c.dx c.H * u.v.z)
  | .ga => c.da u.φ - (c.wall w).r c.H * u.v.a
  | .div => c.dh (c.fluxH w u.v) + c.dx (c.fluxX w u.v) + c.da (c.fluxA w u.v)

theorem vacuum {s} {u}
    (h : ∀ i, ∀ x ∈ s, ∀ a : 𝓡, ‖a‖ < Column.reach → c.ev x a (err c w u i) = 0) :
    c.Vacuum s w u where
  gh x hx a ha := sub_eq_zero.mp ((map_sub _ _ _).symm.trans (h .gh x hx a ha))
  gx x hx a ha := sub_eq_zero.mp ((map_sub _ _ _).symm.trans (h .gx x hx a ha))
  ga x hx a ha := sub_eq_zero.mp ((map_sub _ _ _).symm.trans (h .ga x hx a ha))
  div x hx a ha := (h .div x hx a ha).trans (map_zero _).symm

/-- Multiplication by a geometric field reads as multiplication by a
real scalar. -/
def Acts (L : C →+ 𝓡) (f : C) (a : 𝓡) : Prop :=
  ∀ g, L (f * g) = a * L g

section

omit [NormedAlgebra 𝓒 C]

theorem Acts.mul {L : C →+ 𝓡} {f g a b} (h : Acts L f a) (i : Acts L g b) :
    Acts L (f * g) (a * b) :=
  fun _ => by rw [mul_assoc, h, i, mul_assoc]

theorem Acts.add {L : C →+ 𝓡} {f g a b} (h : Acts L f a) (i : Acts L g b) :
    Acts L (f + g) (a + b) :=
  fun _ => by rw [add_mul, map_add, h, i, add_mul]

theorem Acts.sub {L : C →+ 𝓡} {f g a b} (h : Acts L f a) (i : Acts L g b) :
    Acts L (f - g) (a - b) :=
  fun _ => by rw [sub_mul, map_sub, h, i, sub_mul]

end

variable [EmissionCurve]

structure Shape (y : AsymptoticVector3) (L : C →+ 𝓡) : Prop where
  R : Acts L ((c.wall w).r c.H) (Chart.R y)
  er : Acts L ((c.wall w).er c.dx c.H) (Chart.er y)
  ez : Acts L ((c.wall w).ez c.dx c.H) (Chart.ez y)
  nr : Acts L (c.wall w).nr (nr (y 0))
  nz : Acts L (c.wall w).nz (nz (y 0))

/-- Compatibility of a real-valued reading. -/
structure Smooth (L : AsymptoticVector3 → C →+ 𝓡) (y : AsymptoticVector3) : Prop where
  shape : ∀ᶠ z in 𝓝 y, Shape c w z (L z)
  x (f) : HasRegularDerivAlongAt y Chart.ex (fun z => L z f) (L y (c.dx f))
  a (f) : HasRegularDerivAlongAt y Chart.ea (fun z => L z f) (L y (c.da f))
  h (f) : HasRegularDerivAlongAt y Chart.eh (fun z => L z f) (L y (c.dh f))

variable {c w} {y : AsymptoticVector3}

namespace Shape

variable [Params] [Props] {L : C →+ 𝓡} {v : Trip C} {p : AsymptoticVector3}
  (r : Shape c w y L) (e : v.via L = Trip.cyl (y 1) p)
include r e

theorem gh :
    L ((c.wall w).normal v) = p ⬝ᵥ dirDerivWithin univ Chart.eh chart y := by
  rw [Wall.normal, map_add, r.nr, r.nz, Chart.dotH, ← e]

theorem gx :
    L ((c.wall w).er c.dx c.H * v.r + (c.wall w).ez c.dx c.H * v.z) =
      p ⬝ᵥ dirDerivWithin univ Chart.ex chart y := by
  rw [map_add, r.er, r.ez, Chart.dotX, ← e]

theorem ga :
    L ((c.wall w).r c.H * v.a) = p ⬝ᵥ dirDerivWithin univ Chart.ea chart y := by
  rw [r.R, Chart.dotA, ← e]

theorem fluxX :
    L (c.fluxX w v) = p ⬝ᵥ dirDerivWithin univ Chart.eh
      chart y ⨯₃ dirDerivWithin univ Chart.ea chart y := by
  rw [Column.fluxX, Wall.fluxX, r.R, map_sub, r.nr, r.nz, Chart.crossX, ← e]

theorem fluxH :
    L (c.fluxH w v) = p ⬝ᵥ dirDerivWithin univ Chart.ea
      chart y ⨯₃ dirDerivWithin univ Chart.ex chart y := by
  rw [Column.fluxH, Wall.fluxH, r.R, map_sub, r.ez, r.er, Chart.crossH, ← e]

theorem fluxA :
    L (c.fluxA w v) = p ⬝ᵥ dirDerivWithin univ Chart.ex
      chart y ⨯₃ dirDerivWithin univ Chart.eh chart y := by
  have g : Acts L ((c.wall w).g c.dx c.H) (Chart.g y) :=
    (r.nr.mul r.ez).sub (r.nz.mul r.er)
  rw [Column.fluxA, Wall.fluxA, g, Chart.crossA, ← e]

end Shape

namespace Smooth

variable {L : AsymptoticVector3 → C →+ 𝓡} (r : Smooth c w L y)
include r

theorem regVelocity {v : Trip C} {p : AsymptoticVector3 → AsymptoticVector3}
    (h : ∀ᶠ z in 𝓝 y, v.via (L z) = Trip.cyl (z 1) (p z)) :
    RegularAt p y := by
  let f z := Trip.cart (z 1) (v.via (L z))
  have hr : RegularAt f y := by
    have ha : RegularAt (fun z : AsymptoticVector3 => z 1) y := RegularAt.id.apply 1
    have hs := ha.csin
    have hc := ha.ccos
    have hr := (r.x v.r).reg
    have ht := (r.x v.a).reg
    exact RegularAt.vec3 ((hc.mul hr).sub (hs.mul ht))
      ((hs.mul hr).add (hc.mul ht)) (r.x v.z).reg
  exact hr.congr (h.mono fun z hz => by dsimp [f]; rw [hz, Trip.cart_cyl])

omit r [EmissionCurve] in
theorem dirDerivWithin_near {a b : AsymptoticVector3 → 𝓡} {d p}
    (h : HasRegularDerivAlongAt y d a p) (e : a =ᶠ[𝓝 y] b) : p = dirDerivWithin univ d b y :=
  h.eqn.symm.trans (cds_congr_nhds e [d])

variable [Params] [Props]

theorem vanish {u : Air C} (h : FromReal (fun z => u.via (L z)) y) (i : Clause) :
    L y (err c w u i) = 0 := by
  obtain ⟨φ, v, hv, he⟩ := h
  have eφ : (fun z => L z u.φ) =ᶠ[𝓝 y] φ :=
    he.mono fun _ e => congrArg Prod.fst e
  have ev : ∀ᶠ z in 𝓝 y, u.v.via (L z) = Trip.cyl (z 1) (v z) :=
    he.mono fun _ e => congrArg Prod.snd e
  have hs := r.shape.self_of_nhds
  have ey := ev.self_of_nhds
  cases i with
  | gh => rw [err, map_sub, dirDerivWithin_near (r.h _) eφ, hv.grad, hs.gh ey, sub_self]
  | gx => rw [err, map_sub, dirDerivWithin_near (r.x _) eφ, hv.grad, hs.gx ey, sub_self]
  | ga => rw [err, map_sub, dirDerivWithin_near (r.a _) eφ, hv.grad, hs.ga ey, sub_self]
  | div =>
    rw [err, map_add, map_add]
    refine Eq.trans ?_ (conserve Track.reg.atPoint hv (r.regVelocity ev)
      Chart.eh Chart.ea Chart.ex)
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·)
      (dirDerivWithin_near (r.h _) ?_) (dirDerivWithin_near (r.x _) ?_))
        (dirDerivWithin_near (r.a _) ?_)
    · exact (r.shape.and ev).mono fun _ ⟨s, e⟩ => s.fluxH e
    · exact (r.shape.and ev).mono fun _ ⟨s, e⟩ => s.fluxX e
    · exact (r.shape.and ev).mono fun _ ⟨s, e⟩ => s.fluxA e

end Smooth

/-- Compose a complex reading with a real functional. -/
abbrev part (L : C →+ 𝓒) (P : 𝓒 →L[𝓡] 𝓡) : C →+ 𝓡 :=
  P.toLinearMap.toAddMonoidHom.comp L

theorem vanish [Params] [Props] (L : AsymptoticVector3 → C →+ 𝓒)
    (r : ∀ P, Smooth c w (fun z => part (L z) P) y)
    {u : Air C} (h : SplitGerm (fun z => u.via (L z)) y) (i : Clause) :
    L y (err c w u i) = 0 :=
  cext (((r cre).vanish h.1 i).trans (map_zero cre).symm)
    (((r cim).vanish h.2 i).trans (map_zero cim).symm)

end Reading

section
variable [EmissionCurve] {y : AsymptoticVector3}

theorem harmonic_zero :
    LayerPotential.HarmonicAt chart (fun _ => 0) (fun _ => 0) y where
  grad _ := by rw [dirDerivWithin_const, zero_dotProduct]
  symm _ _ := by rw [dirDerivWithin_const, dirDerivWithin_const, zero_dotProduct, zero_dotProduct]
  cyclic _ _ _ := by simp [dirDerivWithin_const]

theorem RealGerm.split {u} (h : RealGerm u y) : SplitGerm u y := by
  obtain ⟨φ, v, hv, he⟩ := h
  refine ⟨⟨φ, v, hv, he.mono fun z e => ?_⟩, ⟨_, _, harmonic_zero, he.mono fun z e => ?_⟩⟩
  · dsimp only
    rw [e]
    exact Air.Key.ext fun k => by rw [k.via, k.via, cre_ofReal]
  · dsimp only
    rw [e]
    have zc : Air.cyl (z 1) 0 0 = 0 := by
      simp [Air.cyl, Trip.cyl]
    rw [zc]
    exact Air.Key.ext fun k => by rw [k.via, k.via, cim_ofReal, k.zero]

end

/-!
## Reading the concrete columns

Three smooth readings: field evaluation, packet evaluation, mode
evaluation. Their projections to reals satisfy `Reading.Smooth`.
-/

namespace Reading

section

variable {X : Type} {X₀ : ℕ → Type} [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X]
  {b : Tile X} {y : AsymptoticVector3}

variable [Frame X] [Params] [EmissionCurve] [Props] [Fits b]
variable {B C E : Type} [NormedCommRing B] [NormedAlgebra 𝓒 B]
  [NormedCommRing C] [NormedAlgebra 𝓒 C] [NormedCommRing E]

/-- Check geometry on fields embedded as pure zero modes. -/
theorem shape (c : Column X B C E) (L : C →+ 𝓡) (x : X)
    (hx : x ∈ b.dom) (hz : Frame.z x = y 0) (hh : ‖y 2‖ < Column.reach)
    (i : TrigonometricField b → B) (j : TrigonometricField b.sky → C)
    (hl : ∀ f, c.lift (i f) = j (TrigonometricField.fst f))
    (hd : ∀ f, c.dx (j f) = j (TrigonometricField.dz f))
    (hH : c.H = j (Column.fld b Frame.et Frame.ez 0).H)
    (acts : ∀ (f : TrigonometricField b.sky) (a : 𝓡), f (x, y 2) = a → Acts L (j f) a) :
    Shape c ((surface b).via i) y L := by
  have hy : (x, y 2) ∈ b.sky.dom := ⟨hx, hh⟩
  have eq {f : TrigonometricField b} {r A} (s : Stamp f r A) : f x = r (y 0) := by rw [s.apply hx, hz]
  have lift {f : TrigonometricField b} {r A} (s : Stamp f r A) : Acts L (c.lift (i f)) (r (y 0)) := by
    rw [hl]
    exact acts _ _ ((TrigonometricField.fst_apply _ hy).trans (eq s))
  have dx {f r A} (s : Stamp f r A) :
      Acts L (c.dx (c.lift (i f))) (dirDerivWithin univ 1 r (y 0)) := by
    rw [hl, hd]
    refine acts _ _ ?_
    change TrigonometricField.pd (Frame.ez, 0) (TrigonometricField.fst f) _ = _
    rw [TrigonometricField.pd_fst, TrigonometricField.fst_apply _ hy]
    exact eq s.dz
  have ht : Acts L c.H (y 2) := by
    rw [hH]
    exact acts _ _ (Column.fld_H _ _ _ hy)
  have nr := lift (stamp_nr b)
  have nz := lift (stamp_nz b)
  exact ⟨(lift (stamp_R b)).add (ht.mul nr),
    (dx (stamp_R b)).add (ht.mul (dx (stamp_nr b))),
    (dx (stamp_Z b)).add (ht.mul (dx (stamp_nz b))), nr, nz⟩

end

theorem real_mul (P : 𝓒 →L[𝓡] 𝓡) (a : 𝓡) (x : 𝓒) :
    P (a * x) = a * P x := by
  rw [← Algebra.smul_def, map_smul, smul_eq_mul]

section Field

variable {b : Tile ((𝓡 × 𝓡) × 𝓡)} (t : 𝓡) (y : AsymptoticVector3)

def pointF := (((t, y 0), y 1), y 2)

def fld : TrigonometricField b.sky →+ 𝓒 := (TrigonometricField.ev (pointF t y)).toAddMonoidHom

variable [Params] [EmissionCurve] [Props] [Fits b] {t y}

theorem fld_shape (hx : ((t, y 0), y 1) ∈ b.dom) (hh : ‖y 2‖ < Column.reach)
    (P : 𝓒 →L[𝓡] 𝓡) :
    Shape (columnF b) (surface b) y (part (fld t y) P) := by
  refine shape (columnF b) _ _ hx rfl hh id id (fun _ => rfl) (fun _ => rfl) rfl ?_
  intro f a e g
  exact (congrArg (fun x => P (x * g (pointF t y))) e).trans (real_mul ..)

theorem fld_smooth (hx : ((t, y 0), y 1) ∈ b.dom) (hh : ‖y 2‖ < Column.reach)
    (P : 𝓒 →L[𝓡] 𝓡) :
    Smooth (columnF b) (surface b) (fun z => part (fld t z) P) y := by
  have hy : pointF t y ∈ b.sky.dom := ⟨hx, hh⟩
  have step (v) (f : TrigonometricField b.sky) : HasRegularDerivAlongAt y v
      (fun z => P (f (pointF t z))) (P (TrigonometricField.pd (pointF 0 v) f (pointF t y))) := by
    have h : HasRegularDerivAlongAt y v (fun z => z) v := .id
    have d : HasRegularDerivAlongAt y v (pointF t) (pointF 0 v) :=
      (((HasRegularDerivAlongAt.const t).prod (h.apply 0)).prod (h.apply 1)).prod (h.apply 2)
    rw [TrigonometricField.pd_apply _ _ hy]
    exact (d.after f (f.reg.regAt (b.sky.isOpen.mem_nhds hy))).clm P
  refine ⟨?_, step _, step _, step _⟩
  have h : Continuous (pointF t) := by unfold pointF; fun_prop
  exact ((b.sky.isOpen.preimage h).eventually_mem hy).mono fun _ hz => fld_shape hz.1 hz.2 P

end Field

section Packet

variable {b : Tile (𝓡 × 𝓡)} (t : 𝓡) (y : AsymptoticVector3)

def pointP := ((t, y 0), y 2)

def full := (pointP t y, y 1)

theorem full_cd (v : AsymptoticVector3) : HasRegularDerivAlongAt y v (full t) (full 0 v) := by
  have h : HasRegularDerivAlongAt y v (fun z => z) v := .id
  exact (((HasRegularDerivAlongAt.const t).prod (h.apply 0)).prod (h.apply 2)).prod (h.apply 1)

theorem near {t y} (hy : pointP t y ∈ b.sky.dom) :
    ∀ᶠ z in 𝓝 y, pointP t z ∈ b.sky.dom :=
  (b.sky.isOpen.preimage (show Continuous (pointP t) by unfold pointP; fun_prop)).eventually_mem hy

def pkt : Packet b.sky →+ 𝓒 :=
  (Packet.eval (pointP t y) (y 1)).toAddMonoidHom

def mode (i : Label) : Packet b.sky →+ 𝓒 where
  toFun f := wave (Label.m i * y 1) * f i (pointP t y)
  map_zero' := mul_zero _
  map_add' _ _ := mul_add _ _ _

theorem pktCD {t y} (hy : pointP t y ∈ b.sky.dom) (P : 𝓒 →L[𝓡] 𝓡)
    (v) (f : Packet b.sky) :
    HasRegularDerivAlongAt y v (fun z => part (pkt t z) P f)
      (part (pkt t y) P (Packet.pd (pointP 0 v) f + (v 1 : 𝓒) • Packet.da f)) := by
  exact ((Packet.diff_eval (x := full t y) f hy (full 0 v)).comp (full_cd t y v)).clm P

theorem pktHor {t y} (hy : pointP t y ∈ b.sky.dom) (P : 𝓒 →L[𝓡] 𝓡)
    (v : AsymptoticVector3) (hv : v 1 = 0) (f : Packet b.sky) :
    HasRegularDerivAlongAt y v (fun z => part (pkt t z) P f)
      (part (pkt t y) P (Packet.pd (pointP 0 v) f)) :=
  (pktCD hy P v f).of_eq (by rw [hv, map_zero, zero_smul, add_zero])

theorem pktAng {t y} (hy : pointP t y ∈ b.sky.dom) (P : 𝓒 →L[𝓡] 𝓡)
    (f : Packet b.sky) :
    HasRegularDerivAlongAt y Chart.ea (fun z => part (pkt t z) P f)
      (part (pkt t y) P (Packet.da f)) := by
  have e : Packet.pd (pointP 0 Chart.ea) f = 0 := Packet.pd_zero_dir f
  exact (pktCD hy P Chart.ea f).of_eq
    (by rw [e, show Chart.ea 1 = 1 from rfl, map_one, one_smul, zero_add])

variable [Params] [EmissionCurve] [Props] [Fits b] {t y}

theorem shape_p (hy : pointP t y ∈ b.sky.dom) {L : Packet b.sky →+ 𝓡}
    (acts : ∀ (f : TrigonometricField b.sky)
      (a : 𝓡), f (pointP t y) = a → Acts L (Pack.single 0 f) a) :
    Shape (columnP b) (wall b) y L :=
  shape _ _ (t, y 0) hy.1 rfl hy.2 (Pack.single 0) (Pack.single 0)
    (fun _ => Pack.map_single ..) (fun _ => Packet.pd_single ..) rfl acts

theorem pkt_shape (hy : pointP t y ∈ b.sky.dom) (P : 𝓒 →L[𝓡] 𝓡) :
    Shape (columnP b) (wall b) y (part (pkt t y) P) := by
  apply shape_p hy
  intro f a e g
  change P (Packet.eval (pointP t y) (y 1) _) = _
  rw [map_mul, Packet.eval_single, e]
  simp only [map_zero, Int.cast_zero, zero_mul, wave_zero, one_mul]
  exact real_mul ..

theorem mode_shape (hy : pointP t y ∈ b.sky.dom) (i : Label) (P : 𝓒 →L[𝓡] 𝓡) :
    Shape (columnP b) (wall b) y (part (mode t y i) P) := by
  apply shape_p hy
  intro f a e g
  change P (wave _ * (Pack.single (0 : Label) f * g) i (pointP t y)) = _
  rw [Pack.single_mul_apply, sub_zero, TrigonometricField.mul_apply, e, mul_left_comm]
  exact real_mul ..

theorem pkt_smooth (hx : (t, y 0) ∈ b.dom) (hh : ‖y 2‖ < Column.reach)
    (P : 𝓒 →L[𝓡] 𝓡) :
    Smooth (columnP b) (wall b) (fun z => part (pkt t z) P) y := by
  have hy : pointP t y ∈ b.sky.dom := ⟨hx, hh⟩
  exact ⟨(near hy).mono (fun _ hz => pkt_shape hz P),
    pktHor hy P Chart.ex rfl, pktAng hy P, pktHor hy P Chart.eh rfl⟩

theorem mode_smooth (hx : (t, y 0) ∈ b.dom) (hh : ‖y 2‖ < Column.reach)
    (i : Label) (P : 𝓒 →L[𝓡] 𝓡) :
    Smooth (columnP b) (wall b) (fun z => part (mode t z i) P) y := by
  have hy : pointP t y ∈ b.sky.dom := ⟨hx, hh⟩
  have r := pkt_smooth hx hh P
  have e (z) (f : Packet b.sky) :
      part (mode t z i) P f = part (pkt t z) P (Pack.single i (f i)) :=
    congrArg P (Packet.eval_single ..).symm
  have transfer {d} {D : Packet b.sky →L[𝓒] Packet b.sky}
      (h : ∀ f, HasRegularDerivAlongAt y d (fun z => part (pkt t z) P f) (part (pkt t y) P (D f)))
      (hD : ∀ f, D (Pack.single i (f i)) = Pack.single i (D f i))
      (f : Packet b.sky) :
      HasRegularDerivAlongAt y d (fun z => part (mode t z i) P f) (part (mode t y i) P (D f)) := by
    simp only [e, ← hD]
    exact h _
  exact ⟨(near hy).mono (fun _ hz => mode_shape hz i P),
    transfer r.x (fun _ => Packet.pd_single ..),
    transfer r.a (fun _ => Packet.da_single ..),
    transfer r.h (fun _ => Packet.pd_single ..)⟩

end Packet

/-!
## Vacuum from harmonic readings along the rail chart
-/

/-- The vacuum residual preserves componentwise predicates. -/
theorem invariant {X B C E : Type} [NormedCommRing B] [NormedAlgebra 𝓒 B]
    [NormedCommRing C] [NormedAlgebra 𝓒 C] [NormedCommRing E]
    (c : Column X B C E) (w : Wall B) {P : C → Prop} {u : Air C} (hu : u.All P)
    (add : ∀ ⦃f g⦄, P f → P g → P (f + g))
    (sub : ∀ ⦃f g⦄, P f → P g → P (f - g))
    (mul : ∀ ⦃f g⦄, P f → P g → P (f * g))
    (dx : ∀ ⦃f⦄, P f → P (c.dx f))
    (da : ∀ ⦃f⦄, P f → P (c.da f))
    (dh : ∀ ⦃f⦄, P f → P (c.dh f))
    (R : P (c.wall w).R) (Z : P (c.wall w).Z)
    (nr : P (c.wall w).nr) (nz : P (c.wall w).nz) (H : P c.H)
    (i : Clause) : P (err c w u i) := by
  obtain ⟨p, r, z, a⟩ := hu
  have radius := add R (mul H nr)
  have er := add (dx R) (mul H (dx nr))
  have ez := add (dx Z) (mul H (dx nz))
  cases i with
  | gh => exact sub (dh p) (add (mul nr r) (mul nz z))
  | gx => exact sub (dx p) (add (mul er r) (mul ez z))
  | ga => exact sub (da p) (mul radius a)
  | div =>
    exact add (add (dh (mul radius (sub (mul ez r) (mul er z))))
      (dx (mul radius (sub (mul nr z) (mul nz r)))))
      (da (mul (sub (mul nr ez) (mul nz er)) a))

theorem angular [EmissionCurve] {b} {u}
    (hu : Air.All Packet.Angular u) (i : Clause) :
    Packet.Angular (err (columnP b) (wall b) u i) := by
  have lift (f : TrigonometricField b) : Packet.Angular ((columnP b).lift (Pack.single 0 f)) := by
    change Packet.Angular (Pack.map TrigonometricField.fst _)
    rw [Pack.map_single]
    exact Packet.Angular.single 0 _
  exact invariant (columnP b) (wall b) hu
    (fun _ _ => Packet.Angular.add) (fun _ _ => Packet.Angular.sub)
    (fun _ _ => Packet.Angular.mul)
    (fun _ h => h.pd _) (fun _ h => h.da) (fun _ h => h.pd _)
    (lift _) (lift _) (lift _) (lift _) (Packet.Angular.single 0 _) i

end Reading

public section

variable [Params] [EmissionCurve] [Props]

open Reading

theorem Bridge.fld_vacuum_split {b} [Fits b] {s} {u : Air (TrigonometricField b.sky)} (hs : s ⊆ b.dom)
    (h : ∀ t (y : AsymptoticVector3), ((t, y 0), y 1) ∈ s → ‖y 2‖ < Column.reach →
      SplitGerm (fldSlice u t) y) :
    (columnF b).Vacuum s (surface b) u := by
  apply vacuum
  rintro i ⟨⟨t, x⟩, a⟩ hx z hz
  let y : AsymptoticVector3 := ![x, a, z]
  exact vanish (Reading.fld t) (fld_smooth (y := y) (hs hx) hz) (u := u) (h t y hx hz) i

theorem Bridge.pkt_vacuum {b} [Fits b] {s} {u : Air (Packet b.sky)} (hs : s ⊆ b.dom)
    (h : ∀ i t (y : AsymptoticVector3), (t, y 0) ∈ s → ‖y 2‖ < Column.reach →
      SplitGerm (modeSlice u i t) y) :
    (columnP b).Vacuum s (wall b) u := by
  apply vacuum
  rintro i ⟨t, x⟩ hx z hz
  refine Pack.ext fun k => ?_
  let y : AsymptoticVector3 := ![x, 0, z]
  have e := vanish (fun w => mode t w k) (mode_smooth (y := y) (hs hx) hz k) (u := u)
    (h k t y hx hz) i
  change wave ((Label.m k : 𝓡) * 0) * _ = 0 at e
  rw [mul_zero, wave_zero, one_mul] at e
  exact e

theorem Bridge.angular_vacuum {b} [Fits b] {s} {u : Air (Packet b.sky)} (hs : s ⊆ b.dom)
    (hu : u.All Packet.Angular)
    (h : ∀ t (y : AsymptoticVector3), (t, y 0) ∈ s → ‖y 2‖ < Column.reach →
      RealGerm (pktSlice u t) y) :
    (columnP b).Vacuum s (wall b) u := by
  apply vacuum
  rintro i ⟨t, x⟩ hx z hz
  have zero : Packet.Angular (0 : Packet b.sky) := fun _ _ => rfl
  refine Pack.ext ((angular hu i).eval_inj zero (x := ((t, x), z)) ⟨hs hx, hz⟩ ?_)
  intro a
  rw [map_zero]
  let y : AsymptoticVector3 := ![x, a, z]
  exact vanish (Reading.pkt t) (pkt_smooth (y := y) (hs hx) hz) (u := u) (h t y hx hz).split i

theorem Bridge.fld_vacuum {b} [Fits b] {s} {u : Air (TrigonometricField b.sky)} : s ⊆ b.dom →
    (∀ t (y : AsymptoticVector3), ((t, y 0), y 1) ∈ s →
      ‖y 2‖ < Column.reach → RealGerm (fldSlice u t) y) →
    (columnF b).Vacuum s (surface b) u :=
  fun hs h => Bridge.fld_vacuum_split hs fun t y hx hy => (h t y hx hy).split

theorem Bridge.fld_N {b} [Fits b] (L : 𝓒 →L[𝓡] 𝓡)
    (v : Trip (TrigonometricField b.sky)) {t x a : 𝓡} (w : AsymptoticVector3) :
    ((t, x), a) ∈ b.dom →
    v.via (fun f => L (f (((t, x), a), 0))) = Trip.cyl a w →
    L ((columnF b).N (surface b) v ((t, x), a)) =
      w ⬝ᵥ dirDerivWithin univ Chart.ea chart ![x, a,
        0] ⨯₃ dirDerivWithin univ Chart.ex chart ![x, a, 0] := by
  intro hx hv
  rw [Column.N, columnF, Column.fld_tr _ _ _ _ hx]
  exact (fld_smooth (y := ![x, a, 0]) hx Column.height_zero L).shape.self_of_nhds.fluxH hv

theorem Bridge.pkt_N {b} [Fits b] (L : 𝓒 →L[𝓡] 𝓡) (v : Trip (Packet b.sky)) (i : Label)
    (a : 𝓡) {t x : 𝓡} (w : AsymptoticVector3) : (t, x) ∈ b.dom →
    v.via (fun f => L (wave (Label.m i * a) * f i ((t, x), 0))) = Trip.cyl a w →
    L (wave (Label.m i * a) * (columnP b).N (wall b) v i (t, x)) =
      w ⬝ᵥ dirDerivWithin univ Chart.ea chart ![x, a,
        0] ⨯₃ dirDerivWithin univ Chart.ex chart ![x, a, 0] := by
  intro hx hv
  rw [Column.N, columnP, Column.pkt_tr _ _ _ _ hx]
  exact (mode_smooth (y := ![x, a, 0]) hx Column.height_zero i L).shape.self_of_nhds.fluxH hv

end
end HarmonicTransfer.EmissionCurve

end

end OAI.MathematicalPhysics.NavierStokes
