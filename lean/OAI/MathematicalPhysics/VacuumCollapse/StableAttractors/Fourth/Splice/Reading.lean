module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Splice.Beam
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPD
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.WKB.Algebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Tensor
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.MacroWeatherAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstPi
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthPowerSym
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Axial.Reduction
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Axial.Relay
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.PolyEst

/-!
# Identifying the encodings

Complete the section maps: `Stage.port_lit`. We owe *unscaled*
properties of the encoder near the spot: diagonal accuracy and
no feedback, for the columns indexed by slots of blocks.

The cases:

* Auxiliary: encoder just reads.
* Constraint: the same physical operator.
* Gauge: pure gauge, so encoder yields shear zero and recovers
  the vector (up to negligible errors).
* Shear: compare in adjusted screens; gauge correction drops
  out to leading order.

We work in the selected copy of the system, as an earlier copy has
nothing to read. There is no extra vacuum hypothesis here.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Splice

set_option autoImplicit false

noncomputable section
open scoped ER.PolyEst
open Run Axial ER Torus
open Ep (K)
open Filter Topology
open scoped Accelerate

variable [Epoch] {R : Region}
variable {x : ℋ (X 4)}

section Any
variable {k : Shape} {s : Stage R k} {L : ℋ (Leg R)} {i : ℋ R.Tile}

/-! ## Encoding on a single copy -/

lemma Shot.cis_cap (h : Shot s L i) (hx : Frame L i x) :
    Cap (s.host.y x) s.m 0 (cis ∘ s.Φ L i) :=
  ((h.Φ_swing (h.frame_optical hx).core).kpay (by fees s) (by fees s)).kcis

lemma Beam.c2 {b : ℝ} {f : ℋ Signal} (h : Beam s L i b f) (hx : Frame L i x) :
    Ev (CAt 2 f (s.host.y x)) := by
  have hh : Cap (s.host.y x) s.m (0+b) f := by
    refine ((h.cis_cap hx).kmul ((h.amp _).kcost (by fees s))).congr ?_
    evt []
    exact .of_forall (fun _ => (cis_dechirp ..).symm)
  exact hh.uc 2 le_top

/-- Near the spot these extensions represent the originals in host coordinates. -/
lemma rel_beams {ι : Type} [Fintype ι] {b : ℝ} {u : ℋ (X 4 → ι → ℂ)}
    (hu : ∀ j, Beam s L i b (fun p => u p j))
    (hx : K.Bd (-R.mesh) (x - (L.spot i).x)) :
    Ev (Axial.Rel s.host x u (fun j => s.send L i (fun p => u p j))) := by
  have fr := broaden hx
  have hc : Ev (∀ j, CAt 2 (fun p => u p j) (s.host.y x)) :=
    eventually_all.mpr fun j => (hu j).c2 fr
  have e : Ev (∀ j, s.send L i (fun p => u p j) =ᶠ[𝓝 x] fun y => u (s.host.y y) j) := by
    refine eventually_all.mpr fun j => ?_
    evt [(hu j).germ_small (fun p => u p j) hx,
      s.off_y ((hu j).frame_local fr) ((hu j).frame_off fr)] with h hy
    exact h.trans (hy.fun_comp (fun p => u p j))
  evt [hc, e]
  exact ⟨CAt.pi_iff.mpr hc, e⟩

abbrev Stage.O (s : Stage R k) [Cur] := s.win.medium.ops
abbrev Stage.encSingle (s : Stage R k) [Cur] := (design k).enc s.O

lemma Stage.on (s : Stage R k) : Ev (s.O.On s.host s.hostRegion) := by
  evt [s.scene.agrees_host] with g; exact g.on

lemma Stage.send_zero (s : Stage R k) [Cur] (L : Leg R) (i : R.Tile) : s.send L i 0 = 0 := by
  ext
  simp [send, roll]

/-- One column: leg and tile, book, choice of copy and slot. -/
structure Case (s : Stage R k) (b : k.Block) where
  L : ℋ (Leg R)
  i : ℋ R.Tile
  B : ℋ (LitBook R k)
  shot : Shot s L i
  lit : s.Lit B
  c : Bool
  j : Fin (k.dim b)

namespace Case
variable {b : k.Block} (w : Case s b)

/-! In this copy:

* `wave`: column (cylinder)
* `push`: its extension (optical torus)
* `enc`: encoding of `push` (single copy; hence also this copy of
  `Stage.enc` on the corresponding column)
* `read`: physical reading with adjusted screens

We compare at `x` in optics; `Fine` means within mesh of
the spot; `Goal` is honesty here.
-/

abbrev block := k.pair w.c b
abbrev col : Fiber k := .inr ⟨w.block, w.j⟩
abbrev leaf [Cur] := w.B.leaf w.L.seam w.i w.block
abbrev wave [Cur] := Twin.row w.c (w.leaf.wave w.j)
abbrev push [Cur] := physicalCopy (s.launch w.B w.L w.i w.col) w.c
abbrev enc [Cur] := s.encSingle w.push
abbrev read [Cur] (x : X 4) : Fin (k.dim b) → ℂ := s.read w.B w.L w.i w.block w.j x
abbrev Fine (x : ℋ (X 4)) := K.Bd (-R.mesh) (x - (w.L.spot w.i).x)
abbrev Goal (x : ℋ (X 4)) := s.Honest w.B w.L w.i x w.block w.j

lemma light : Leaf.Lit s.c.d s.m w.B.palette w.leaf := w.shot.leaf w.lit w.block

lemma band (l) : s.scene.strip.Band (w.push l) := w.shot.band_launch w.lit _ _

lemma beam (l) : Beam s w.L w.i (100*s.m) (fun p => w.wave p l) :=
  w.shot.beam w.lit w.col (w.c, l)

lemma rel (hx : w.Fine x) : Ev (Axial.Rel s.host x w.wave w.push) :=
  rel_beams w.beam hx

lemma zero (hc : w.c = true) (a : k.Block) :
    Ev (s.enc w.B w.L w.i w.col (k.pair false a) = 0) := by
  evt [w.light.zero hc] with e
  have hz : physicalCopy (s.launch w.B w.L w.i w.col) false = 0 := by
    funext l
    change s.send w.L w.i (fun p => Twin.row false (w.leaf.wave w.j) p l) = 0
    erw [e]
    exact s.send_zero ..
  change s.encSingle (physicalCopy _ false) a = 0
  rw [hz]
  exact congrFun (s.win.medium.linear.enc (design k)).zero a

/-- Enough to verify honesty within this copy. -/
lemma prove
    (diag : ∀ l, K.Bd (-s.m) (w.enc b l x - w.read x l))
    (earlier : ∀ a, a < b → ∀ l, K.Negl (w.enc a l x)) :
    w.Goal x := by
  refine ⟨diag, ?_⟩
  rintro ⟨c, a⟩ h
  change k.pair c a < w.block at h
  rcases Prod.Lex.lt_iff.mp h with h|⟨h, g⟩
  · have : c = false ∧ w.c = true := Bool.lt_iff.mp h
    obtain ⟨rfl, hc⟩ := this
    intro l
    refine Scale.Negl.zero.congr ?_
    evt [w.zero hc a] with e
    exact (congrFun (congrFun e l) x).symm
  · change c = w.c at h
    subst c
    exact earlier a g

end Case

lemma Case.bottom (w : Case s 0) (e : ∀ l, Ev (w.enc 0 l x = w.read x l)) : w.Goal x :=
  w.prove (fun l => same (e l)) fun _ h => (Nat.not_lt_zero _ h).elim

end Any

/-! ## Auxiliary cases -/

lemma Case.aux_c {s : Stage R .c} (w : Case s 0) (hx : w.Fine x) : w.Goal x :=
  w.bottom fun l => by
    evt [w.rel hx] with h
    exact (congrFun (congrFun (reduction.aux_c _ _) l) x).trans (h.eq l).self_of_nhds

lemma Case.aux_x {s : Stage R .x} (w : Case s 0) (hx : w.Fine x) : w.Goal x :=
  w.bottom fun l => by
    evt [w.rel hx] with h
    exact (congrFun (congrFun (reduction.aux_x _ _) l) x).trans (h.eq l).self_of_nhds

/-! ## Reduced system: start with constraint and gauge -/

variable {s : Stage R .red}

lemma Stage.same_frozen (s : Stage R .red) :
    Ev (s.host.frozen = R.frozen ∧ s.host.g = R.host) := by
  evt [s.valid.stage.host] with g
  refine ⟨?_, g.1⟩
  unfold Box.frozen Stage.host
  rw [g.2.1]
  rfl

namespace Case
section
variable {b : Shape.red.Block} (w : Case s b)

lemma patch (hx : w.Fine x) : Ev (x ∈ s.hostRegion) :=
  s.host_region (w.shot.frame_local (broaden hx)) (w.shot.frame_off (broaden hx))

lemma span (hx : w.Fine x) : Ev (s.host.y x ∈ w.leaf.span s.c.d) := by
  evt [w.shot.good.span (s.middle_belt (s.gap (w.shot.frame_inner (broaden hx))))] with h
  exact h.le

lemma fault (hx : w.Fine x) {ι : Type} {f : ℋ (ι → Signal)}
    (hf : ∀ j, s.scene.strip.Band (f j)) {z : Circuit ι}
    (hz : Fault ∅ ∅ z) : K.Negl (s.O.eval f z x) :=
  s.scene.ok.fault s.scene.agrees_host (fun _ hy => w.patch (via (s.zone_bd hy) hx)) hf hz

/-! ### Constraint reading on each slot column -/

lemma constraint (hx : w.Fine x) (l) :
    Ev (w.enc 0 l x = R.frozen.linCℂ R.host w.wave (s.host.y x) l) := by
  evt [s.on, w.patch hx, w.rel hx, s.same_frozen] with h p g e
  rw [← e.1, ← e.2]
  exact reduction.c_eq h p g l

lemma constrained (hx : w.Fine x) (hc : Leaf.constrained s.c.d w.leaf) (l) :
    K.Negl (w.enc 0 l x) := by
  intro a
  have h : K.Bd a (R.frozen.linCℂ R.host w.wave (s.host.y x)) :=
    ((hc w.j).bd a).of_val _ (w.span hx)
  exact (h.coord l).congr (by evt [w.constraint hx l] with g; exact g.symm)

end

lemma constraint_column (w : Case s 0) (hx : w.Fine x) : w.Goal x :=
  w.bottom (w.constraint hx)

end Case

/-! ### Gauge column -/

/-- On band inputs, encoding is zone-local up to negligible error. -/
lemma Stage.enc_congr (s : Stage R .red) {f g : ℋ (Physical .red Signal)}
    (hf : ∀ l, s.scene.strip.Band (f l)) (hg : ∀ l, s.scene.strip.Band (g l))
    (he : ∀ (y : ℋ (X 4)), s.zone x y → ∀ l, Ev (f l y = g l y))
    (a l) : K.Negl (s.encSingle f a l x - s.encSingle g a l x) := by
  let d : ℋ (Physical2 .red Signal) := fun j => f j.2 - g j.2
  have hd : ∀ j, s.scene.strip.Band (d j) :=
    fun _ => s.scene.ok.closed.sub (hf _) (hg _)
  intro b
  have hz : ∀ j, Axial.Local s.scene.strip cost x (b-s.loss) (d j) :=
    fun j y hy => same (he y hy j.2)
  have hb : K.Bd (b-s.loss+s.loss) (s.encSingle (f-g) a l x) :=
    (s.scene.ok.prices.enc hd hz (Shape.red.pair false a) l).center
  rw [sub_add_cancel] at hb
  refine hb.congr ?_
  evt []
  have e : s.encSingle (f-g) = s.encSingle f - s.encSingle g :=
    (s.win.medium.linear.enc _).sub ..
  rw [e]; rfl

namespace Case
open scoped Price
section
variable (w : Case s 2)

lemma specialGauge : Leaf.Gauge s.c.d s.m w.c w.leaf := w.light.special

/-! For gauge column the wave is J applied to the book's
`vector` on our region. Extend this vector too (`z`). So locally
`push` can be replaced by `lie` (axial Lie circuit applied to
`z`, giving the same J on this region).
-/

abbrev vector [Cur] := w.leaf.vector w.j

def z [Cur] : Fin 4 → Signal :=
  fun j => s.send w.L w.i fun p => w.vector p j

def lie [Cur] : Physical .red Signal :=
  fun j => s.O.eval w.z (reduction.lieOp j)

lemma vector_beam (j) : Beam s w.L w.i (-s.m/2) (fun p => w.vector p j) :=
  w.shot.beam_wave (w.specialGauge.localized w.j) j

lemma zBand (j) : s.scene.strip.Band (w.z j) := (w.vector_beam j).band

lemma zRel (hx : w.Fine x) : Ev (Axial.Rel s.host x w.vector w.z) := rel_beams w.vector_beam hx

lemma lie_eq (hx : w.Fine x) (j) : Ev (w.push j x = w.lie j x) := by
  evt [w.rel hx, w.specialGauge.pure, w.span hx, s.on,
    w.patch hx, w.zRel hx, s.same_frozen] with hp e hx h hu hz g
  refine (hp.eq j).self_of_nhds.trans ?_
  refine (congrFun (e w.j hx) j).trans ?_
  rw [← g.1, ← g.2]
  exact (reduction.lie_eq h hu hz j).symm

lemma gauge_change (hx : w.Fine x) (a l) : K.Negl (w.enc a l x - s.encSingle w.lie a l x) :=
  s.enc_congr w.band (fun _ => s.scene.ok.closed.eval w.zBand _)
    (fun _ hy => w.lie_eq (via (s.zone_bd hy) hx)) a l

lemma gauge_diag (hx : w.Fine x) (l) : K.Bd (-s.m) (w.enc 2 l x - w.read x l) := by
  refine via (w.gauge_change hx 2 l _) ?_
  refine (w.fault hx w.zBand (reduction.pure_z l) _).congr ?_
  evt [w.zRel hx] with hz
  rw [Ops.eval_sub, Ops.eval_enc, Ops.eval_var, Pi.sub_apply, (hz.eq l).self_of_nhds]
  rfl

lemma gauge_shear (hx : w.Fine x) (l) : K.Negl (w.enc 1 l x) := by
  intro a
  refine follow (w.gauge_change hx 1 l _) ?_
  refine (w.fault hx w.zBand (reduction.pure_q l) _).congr ?_
  evt []
  rw [Ops.eval_enc]
  rfl

lemma gauge (hx : w.Fine x) : w.Goal x := by
  apply w.prove (w.gauge_diag hx)
  intro a ha
  have : a = 0 ∨ a = 1 := (show ∀ a : Fin 3, a < 2 → a = 0 ∨ a = 1 by decide) a ha
  rcases this with rfl|rfl
  · exact w.constrained hx w.specialGauge.constraint
  · exact w.gauge_shear hx

end

/-! ## Reduced system: shear column

### The gauge correction is a lower-order packet

Encoding still yields a gauge component. We need this correction
as a **physical** wave locally (`v`). Give it a WKB form by
remodulating in physical coordinates.
-/

variable (w : Case s 1)

lemma specialShear : Leaf.Shear s.c.d s.m w.c w.leaf := w.light.special

lemma shearBeam (l) : Beam s w.L w.i (-s.m/2) (fun p => w.wave p l) := by
  refine ⟨w.shot, (w.beam l).track, ?_⟩
  intro p
  refine ((w.specialShear.tame w.j p).sym.apply l).congr ?_
  evt []
  exact .of_forall (s.dechirp_wave _ _ (w.leaf.amp w.j) (w.c, l))

def shift [Cur] (l : Fin 4) : Signal := dechirp (s.phase w.L w.i) (w.enc 2 l)

lemma shift_packet (hx : Frame w.L w.i x) (l) :
    Cap x R.mesh (-1.5*s.m) (w.shift l) := by
  have h := Ordered.packet s.scene.ok (w.shot.calm hx)
    (s.quiet (w.shot.frame_local hx) (w.shot.frame_off hx))
    (reduction.z_order l) w.band (fun j => (w.shearBeam j).packet hx)
  have h' : Cap x R.mesh (-s.m/2 + ((-1 : ℤ) : ℝ)*s.m) (w.shift l) := h
  exact h'.kmono (by push_cast; price only)

/-- The amplitude of the gauge correction in physical coordinates. -/
def amplitude [Cur] (p : X 4) : Four ℂ := fun l => w.shift l (s.host.inv p)

def v [Cur] (p : X 4) : Four ℂ := cis (s.Φ w.L w.i p) • w.amplitude p

lemma amplitude_packet (hx : Frame w.L w.i x) :
    Cap (s.host.y x) R.mesh (-1.5*s.m) w.amplitude := by
  apply Gauge.Sym.pi
  intro l
  have hl := w.shot.frame_local hx
  have hf : Frame w.L w.i (s.host.inv (s.host.y x)) := via (same (s.host_left hl)) hx
  exact (s.swing_host_inv (s.host_close hl) (by fees s)).kthen (w.shift_packet hf l)

lemma vRel (hx : Frame w.L w.i x) : Ev (Axial.Rel s.host x w.v (w.enc 2)) := by
  have hc : Cap (s.host.y x) s.m (0 + -1.5*s.m) w.v :=
    (w.shot.cis_cap hx).ksmul ((w.amplitude_packet hx).kcost (by fees s))
  evt [hc.uc 2 le_top, s.valid.stage.valid,
    s.hostDom (w.shot.frame_local hx)] with hc g hd
  refine ⟨hc, fun l => ?_⟩
  filter_upwards [g.host.open_dom.mem_nhds hd] with y hy
  simp only [v, amplitude, Pi.smul_apply, g.host.inv_y hy]
  exact (cis_dechirp (w.enc 2 l) (s.phase w.L w.i) y).symm

end Case

/-! ### Comparing the readings

We test bilinearly on pairs of screen vectors. Compare

* the axial reading of `H − J v` on deck screens,
* the reading for the lamp law: `H` itself on adjusted screens.

(`H` = column wave at the point of evaluation.)
First some algebra and elementary estimates.
-/

section Algebra
open scoped ER.Tensor
omit [Epoch]
open ER.Raw

lemma change_bil (h j : Ten ℂ) (d e f : Four ℂ) (a b : ℂ) :
    bil (h-j) e f - bil h (e-a•d) (f-b•d) =
      b * bil (h-j) d e + a * bil (h-j) d f - a*b * bil (h-j) d d -
      bil j (e-a•d) (f-b•d) := by
  ein_tensor [bil]

lemma shield (g : Ten ℂ) (p : Four (Ten ℂ)) (z ξ a e f : Four ℂ)
    (da : Four (Four ℂ)) (r k : ℂ) (he : ξ ⬝ᵥ e = 0) (hf : ξ ⬝ᵥ f = 0) :
    bil (J g p z (r • a) (fun i => r • (da i + (k*ξ i) • a))) e f =
      r * bil (J g p z a da) e f := by
  ein_tensor [bil, J, mv, dotProduct] with [he, hf]

def cast {ι : Type} (f : ι → ℝ) : ι → ℂ := fun i => f i

lemma cast_arr {ι : Type} [Fintype ι] {b : ℝ} {f : ℋ (ι → ℝ)}
    (h : K.Bd b f) : K.Bd b (cast f) :=
  .pi (fun j => cast_scalar (h.coord j))

lemma cast_dot {u v : Four ℝ} (h : u ⬝ᵥ v = 0) : cast u ⬝ᵥ cast v = 0 := by
  simp only [dotProduct, cast, ← Complex.ofReal_mul, ← Complex.ofReal_sum]
  exact congrArg Complex.ofReal h

/-- On adjusted screens, components differentiating the carrier
do not contribute in J. -/
lemma shield_wave (s : Frozen) (g : TenF) {φ : X 4 → ℝ} {a : X 4 → Four ℂ}
    (M : ℝ) {y : X 4} {e f : Four ℝ}
    (hφ : CAt 1 φ y) (ha : CAt 1 a y)
    (he : WKB.cov φ y ⬝ᵥ e = 0) (hf : WKB.cov φ y ⬝ᵥ f = 0) :
    bil (s.Jℂ g (WKB.wave φ M a) y) (cast e) (cast f) =
      WKB.carrier φ M y * bil (s.Jℂ g a y) (cast e) (cast f) := by
  unfold Frozen.Jℂ grad4
  simp only [WKB.pd_wave M hφ ha]
  exact shield _ _ _ _ _ _ _ (grad4 a y) _ _ (cast_dot he) (cast_dot hf)

end Algebra

lemma mild_J {y : ℋ (X 4)} {S : Scale} (h : Weather R S y)
    {b : ℝ} {a : ℋ (X 4 → Four ℂ)}
    (ha : K.Bd b (a y)) (hd : K.Bd b (grad4 a y)) :
    K.Bd b (R.frozen.Jℂ R.host a y) := by
  let g : ℋ (Ten ℂ) := cast (R.host y)
  let p : ℋ (Four (Ten ℂ)) := fun i => cast (grad4 R.host y i)
  let z : ℋ (Four ℂ) := fun i => R.aux y (.z i)
  have hg : K.Bd 0 g := cast_arr h.host.tame.sym.kval
  have hp : K.Bd 0 p := .pi (fun i => cast_arr (h.host.high [i] (by simp)).sym.kval)
  have hz : K.Bd 0 z := .pi (fun i => cast_scalar (h.aux.tame.sym.kval.coord (.z i)))
  change K.Bd b (Raw.J g p z (a y) (grad4 a y))
  polyest [hg, hp, hz, ha, hd]

omit [Epoch] in
lemma mild_bil {e f : ℋ (Four ℂ)} {b : ℝ} {j : ℋ (Ten ℂ)}
    (he : K.Bd 0 e) (hf : K.Bd 0 f) (hj : K.Bd b j) :
    K.Bd b (Raw.bil j e f) := by polyest [he, hf, hj]

namespace Case
variable (w : Case s 1)
open ER.Raw

def scr [Cur] (x : X 4) : Basis2 ℂ := fun i => cast (s.screenRep w.L w.i x i)

def error [Cur] (x : X 4) : Ten ℂ := R.frozen.Jℂ R.host w.v (s.host.y x)

/-- Applying J to the correction costs little in adjusted screens. -/
lemma error_small (hx : Frame w.L w.i x) (i j) :
    K.Bd (-s.m) (bil (w.error x) (w.scr x i) (w.scr x j)) := by
  have safe : Ev (R.safeAt (0.25*s.c.δ) (s.host.y x)) := by
    evt [s.valid.stage.safe, s.hostDom (w.shot.frame_local hx)] with g h
    exact g _ (Or.inl ⟨_, h, rfl⟩)
  have ha := w.amplitude_packet hx
  have hm : K.Bd (-s.m) (R.frozen.Jℂ R.host w.amplitude (s.host.y x)) :=
    mild_J (s.valid.clock.scope.weather safe)
      (ha.kval.mono (by fees s)) (.pi (fun k => (ha.kpd k).kval.mono (by fees s)))
  have he (i) : K.Bd 0 (w.scr x i) := cast_arr ((w.shot.screenRep hx).kval.coord i)
  have h := (w.shot.cis_cap hx).kval.mul (mild_bil (he i) (he j) hm)
  rw [zero_add] at h
  refine h.congr ?_
  evt [w.shot.isScreen hx, ha.uc.ev_one le_top,
    w.shot.φ_smooth (w.shot.frame_optical hx).core] with h ha hφ
  have c := s.cis_Φ w.L w.i
  have hv : w.v = WKB.wave (s.token w.L w.i).φ (s.token w.L w.i).M w.amplitude :=
    funext (fun p => congrArg (· • w.amplitude p) (c p))
  rw [Function.comp_apply, c, error, hv]
  exact (shield_wave _ _ _ (hφ.lower le_top) ha (h.ker i) (h.ker j)).symm

local notation "E" => (basis s.host x)
local notation "H" => (w.wave (s.host.y x))
local notation "R₀" => (H - w.error x)

lemma axial (hx : w.Fine x) :
    Ev ((∀ a, s.O.eval w.push (reduction.row a) x = bil R₀ (E 0) (E a)) ∧
      (∀ i, w.enc 1 i x = readTT (E ∘ screen) R₀ i)) := by
  evt [w.rel hx, w.vRel (broaden hx), s.on, w.patch hx,
    s.same_frozen, s.host_chart.depth, s.hostDom (w.shot.frame_local (broaden hx))]
    with h hz ho hu e dep hd
  have g := reduction.axial ho hu h hz
  rw [e.1, e.2] at g
  exact ⟨g.1, fun i => (g.2 i).trans (by rw [dep _ hd, Complex.ofReal_one, div_one]; rfl)⟩

lemma row_negl (hx : w.Fine x) (a) : K.Negl (bil R₀ (E 0) (E a)) :=
  (w.fault hx w.band (reduction.row_zero a)).congr (by evt [w.axial hx] with g; exact g.1 a)

/-- So the two readings agree to desired order: changing
screens on axial side costs negligible by `row_negl`. -/
lemma adjust_bil (hx : w.Fine x) (i j) :
    K.Bd (-s.m) (bil R₀ (E (screen i)) (E (screen j)) -
      bil H (w.scr x i) (w.scr x j)) := by
  let a : ℋ (Fin 2 → ℂ) := fun i => s.adjust w.L w.i i x
  have ha (i) : K.Modt (a i) :=
    (cast_scalar (w.shot.adjust (broaden hx) i).kval).modt
  have h := (((ha j).mul_negl (w.row_negl hx (screen i))).add
    ((ha i).mul_negl (w.row_negl hx (screen j)))).sub
      (((ha i).mul (ha j)).mul_negl (w.row_negl hx 0))
  refine ((h _).sub (w.error_small (broaden hx) i j)).congr ?_
  evt []
  have e (l) : w.scr x l = E (screen l) - a l • E 0 := by
    funext k
    simp only [scr, cast, Stage.screenRep, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      Complex.ofReal_sub, Complex.ofReal_mul]
    rfl
  rw [e, e]
  exact (change_bil ..).symm

lemma shear_diag (hx : w.Fine x) (l : Fin 2) :
    K.Bd (-s.m) (w.enc 1 l x - w.read x l) := by
  refine via (same (show Ev (w.enc 1 l x = readTT (E ∘ screen) R₀ l) by
    evt [w.axial hx] with g; exact g.2 l)) ?_
  change K.Bd (-s.m) (_ - readTT (w.scr x) H l)
  fin_cases l
  · have h := (K.const_bd (half : ℂ)).mul
      ((w.adjust_bil hx 0 0).sub (w.adjust_bil hx 1 1))
    rw [zero_add] at h
    refine h.congr ?_
    evt []
    rw [sub_sub_sub_comm, mul_sub]
    rfl
  · exact w.adjust_bil hx 0 1

lemma shear (hx : w.Fine x) : w.Goal x := by
  apply w.prove (w.shear_diag hx)
  intro a ha
  have : a = 0 := (show ∀ a : Fin 3, a < 1 → a = 0 by decide) a ha
  subst a
  exact w.constrained hx w.specialShear.constraint

end Case

/-! ## Conclude -/

lemma honest (k : Shape) (b : k.Block) :
    ∀ (t : Stage R k) (w : Case t b), w.Fine x → w.Goal x :=
  Shape.visit (fun _ => Case.aux_c) (fun _ => Case.aux_x) (fun _ => Case.constraint_column)
    (fun _ => Case.shear) (fun _ => Case.gauge) k b

/-- Our section port is lit. -/
public theorem Stage.port_lit {k : Shape} (s : Stage R k) {B : ℋ (LitBook R k)} {L : ℋ (Leg R)}
    (hs : s.Rich) (hb : s.Lit B) (g : Leg.Good s L) :
    Port.Lit s (s.color B) L (s.port B L) := by
  apply Stage.port_of_honest hs hb g
  rintro i x h hx ⟨c, b⟩ j
  exact honest k b s ⟨L, i, B, h, hb, c, j⟩ hx

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Splice
