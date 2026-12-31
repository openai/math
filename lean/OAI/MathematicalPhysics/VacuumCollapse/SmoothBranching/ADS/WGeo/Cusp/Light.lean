module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyKmanAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APIOptic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APITube
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APISpin
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.PrimaryWeather
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Spread
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WavePackAPITubeAlgebra
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice

/-! # Rotation width for optical readings

ADS hgeo. Symmetries and arc-analyticity for needle readings. Sharp angular
width via small rotations: on a primary ray tube each packet has more
analyticity in this motion after removing a global carrier (the action of
the rotation at the central ray is independent of the point on the orbit).
This removal is free in diagonal readings.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Cusp

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped Ext KArith

namespace Light

open Pack KSpin ZoomCalc

open scoped Matrix ComplexConjugate

variable [Zoom]

abbrev Sky := Fin 3 → K

/-! ## Needle calculus -/

structure Point (n : KS2) (z : Sp) : Prop where
  one : erg z = 1
  dir : Pack.dir z = n

variable {n : KS2} {z : Sp}

def apex (n : KS2) : Sp := (2 : K) • momUnit n

def quill (z : Sp) (y : Sky) : Zond := (z, spBoost y z)

theorem needle_eq (n : KS2) (y : Sky) : needle n y = quill (apex n) y := by
  rw [needle, twAim, zero_smul, zero_add]
  rfl

theorem needle_zero (n : KS2) : needle n 0 = (apex n, 0) := by
  rw [needle_eq, quill, free_spBoost.zero_left]

theorem point_two (v : KS3) : Point (Pack.dir v.1) ((2 : K) • v.1) where
  one := by rw [erg, smul_dotProduct, dotProduct_smul, v.2, smul_eq_mul, smul_eq_mul]; karith
  dir := Pack.dir_smul (by karith) _

theorem point (n : KS2) : Point n (apex n) := by
  simpa only [apex, Subtype.coe_mk, (momUnit_spec n).1] using point_two ⟨_, (momUnit_spec n).2⟩

theorem Point.exact (h : Point n z) : ExactPrice 0 z :=
  ⟨price_erg.mp (by rw [h.one]; zprice []), low_erg.mp (by rw [h.one]; zprice [])⟩

theorem Point.phase (h : Point n z) (y : Sky) :
    ∃ t, twPhase t (quill z y) = needle n y := by
  obtain ⟨t, ht⟩ := exists_sp_phase (h.one.trans (point n).one.symm)
    (h.dir.trans (point n).dir.symm)
  refine ⟨t, ?_⟩
  rw [needle_eq, ← ht, phase_eq_spC, quill, quill, spBoost, spBoost, spSigma_spC, ← spC_smul]
  rfl

theorem Point.spin (h : Point n z) (r : KS3) :
    Point (KS2.rotate r n) (Pack.spin r z) :=
  ⟨(erg_spin ..).trans h.one, (dir_spin r h.exact.ne_zero).trans (congrArg _ h.dir)⟩

theorem Point.antip (h : Point n z) : Point (-n) (Pack.antip z) :=
  ⟨(erg_antip ..).trans h.one, (dir_antip h.exact.ne_zero).trans (congrArg _ h.dir)⟩

theorem twSpin_quill (r : KS3) (z : Sp) (y : Sky) :
    twSpin r (quill z y) = quill (spin r z) (r.rotate *ᵥ y) := by
  change (_, spin r (spBoost y z)) = _
  rw [quill, spBoost, (kOrth_spin r).free.smul, spin_spSigma]; rfl

theorem antip_spSigma (y : Sky) (z : Sp) :
    antip (spSigma y z) = spSigma (-y) (antip z) := by
  have d : psigma y 1 1 = -(psigma y 0 0) := by
    simp [psigma, Fin.sum_univ_three, pauli, mat2]
  have c (i j) : conj (psigma y i j) = psigma y j i :=
    congrArg (fun A : CMat 2 => A j i) (psigma_conjTranspose y)
  rw [neg_spSigma]
  apply asSpin_injective
  simp only [spSigma_eq, asSpin_spMat, asSpin_antip, asSpin_neg]
  funext i
  rcases show i = 0 ∨ i = 1 from by omega with rfl|rfl <;>
    simp only [Fin.isValue, Pi.neg_apply, arr2_0, arr2_1, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, map_add, map_mul, c] <;> rw [d] <;> karith

theorem antip_quill (z : Sp) (y : Sky) :
    (antip (quill z y).1, antip (quill z y).2) = quill (antip z) (-y) := by
  simp only [quill, spBoost, ← ofK_spC, antip_spC, KC.conj_ofK, antip_spSigma]

/-! ## Single-packet flat reading -/

def ray (x : Rad) (n : KS2) (y : Sky) : K := (afOpt 0 x x (needle n y)).re

section

variable [OpticTheory] {x : Rad} {p : ℝ}

theorem Point.ray (h : Point n z) (hx : SoftZ x) (y : Sky) :
    ray x n y = (afOpt 0 x x (quill z y)).re := by
  obtain ⟨t, ht⟩ := h.phase y
  rw [Light.ray, ← ht, afOpt_twPhase hx hx]

theorem ray_flip [TubeTheory] (hx : SoftZ x) (n : KS2) (y : Sky) :
    ray (rflip x) (-n) (-y) = ray x n y := by
  rw [(point n).antip.ray (rflip_laws.soft hx), (point n).ray hx,
    ← antip_quill, afOpt_rflip hx hx]

theorem ray_spin [TubeTheory] (hx : SoftZ x) (n : KS2) (y : Sky) (r : KS3) :
    ray (rspin r x) (KS2.rotate r n) (r.rotate *ᵥ y) = ray x n y := by
  rw [((point n).spin r).ray ((rspin_laws r).soft hx), (point n).ray hx,
    ← twSpin_quill, afOpt_rspin hx hx]

theorem af_phase (hx : SoftZ x) (z : Zond) (θ : K) :
    afOpt 0 (KC.phase θ • x) (KC.phase θ • x) z = afOpt 0 x x z := by
  have h : SoftZ (KC.phase θ • x) := hx.const_smul (KC.phase θ)
  rw [(afOpt_lin h _ _).smul hx, (afOpt_anti hx _ _).smul hx,
    smul_smul, KC.mul_conj, KC.normSq_phase, KC.ofK_one, one_smul]

theorem ray_phase (hx : SoftZ x) (n : KS2) (y : Sky) (θ : K) :
    ray (KC.phase θ • x) n y = ray x n y :=
  congrArg KC.re (af_phase hx _ _)

theorem ray_zero (n : KS2) (y : Sky) : ray 0 n y = 0 := by
  rw [ray, (afOpt_lin (y:=0) .zero _ _).zero, KC.zero_re]

theorem lifts_ray {A R : Type} [Reps A R] {s : Set A} {x : A → Rad}
    (hx : ∀ a ∈ s, Band p (x a)) (lx : LiftPacket x s)
    {n : A → KS2} (ln : LiftsOn n s) {y : A → Sky} (ly : LiftsOn y s) :
    LiftsOn (fun a => ray (x a) (n a) (y a)) s := by
  apply liftsOn_descend_dir ln
  let u : Set (A × KS3) := {a | a.1 ∈ s ∧ Pack.dir a.2.1 = n a.1}
  have l : LiftPacket (fun a => x a.1) u :=
    lx.comp (.pair LiftsOn.id.fst.fst LiftsOn.id.snd) (fun _ h => h.1)
  have b : ∀ a ∈ u, Band p (x a.1) := fun _ h => hx _ h.1
  have lz : LiftsOn (fun a => (2:K) • a.2.1) u := .smul (.const _) LiftsOn.id.snd.ksph_val
  have lq : LiftsOn (fun a => quill ((2:K) • a.2.1) (y a.1)) u :=
    lz.pair (free_spBoost.lifts (ly.comp LiftsOn.id.fst (fun _ h => h.1)) lz)
  refine (lifts_afOpt b b l l (.const 0) lq).re.congr fun a h => ?_
  rw [← h.2, (point_two a.2).ray (b a h).softZ]

omit [OpticTheory] in
theorem Point.price_quill (h : Point n z) {y : Sky} (hy : Price 0 y) :
    Price 0 (quill z y) :=
  h.exact.price.pair (by simpa only [add_zero] using free_spBoost.price hy h.exact.price)

theorem price_ray (hp : 0 < p) (hx : Band p x) {q : ℝ} (px : Price q x)
    (n : KS2) {y : Sky} (hy : Price 0 y) :
    Price (q+q - 10^4*p) (ray x n y) := by
  rw [ray, needle_eq]
  exact (price_afOpt hp hx hx px px .zero
    (((point n).price_quill hy).mono (neg_nonpos.mpr hp.le))).re

/-- Probing at one momentum, with a varying packet. -/
theorem arc_ray (hp : 0 < p) {x : K → Rad}
    (hx : ∀ t ∈ delta, Band p (x t)) (ax : Arc x)
    (n : KS2) {y : K → Sky} (ay : Arc y) (hy : ∀ t ∈ delta, High (100*p) (y t)) :
    Arc (fun t => ray (x t) n (y t)) := by
  simp only [ray, needle_eq]
  have pp := (point n).exact
  refine (arc_afOpt_probe hp hx hx ax ax (.const _) ?_ ?_ ?_ ?_).re
  · exact .pair (.const _) (free_spBoost.arc ay (.const _))
  · exact ((point n).price_quill ((hy 0 zero_mem_delta).price.mono (by karith [hp]))).mono (by karith [hp])
  · exact pp.low.mono hp.le
  · intro t ht
    refine High.pair (by change High _ (apex n - apex n); rw [sub_self]; exact .zero) ?_
    obtain ⟨q,hq,h⟩ := (hy t ht).sub (hy 0 zero_mem_delta)
    simp only [quill, ← free_spBoost.sub_left]
    exact ⟨q+0, by simpa, free_spBoost.price h pp.price⟩

end

variable {x : Rad} {p : ℝ}

/-! ## Sharp angular width -/

theorem orth_rotate (r : KS3) : KOrth (fun y => r.rotate *ᵥ y) := by
  intro x y
  simp only [pairZ_pi, pairZ_k]
  exact r.rotate_dot x y

theorem arc_rotate [KGeom] {r : K → KS3} {y : K → Sky} (ar : Arc r) (ay : Arc y) :
    Arc (fun t => (r t).rotate *ᵥ y t) :=
  fun i => Arc.sum (s:=Finset.univ) fun j _ =>
    (((tightZ_ks3_rotate.arc ar).apply i).apply j).mul (ay.apply j)

theorem transport [ArcTheory] [KGeom] (hp : 0 ≤ p)
    {n : K → KS2} (an : Arc n) (hn : ∀ t ∈ delta, High p ((n t).1 - (n 0).1)) :
    ∃ r : K → KS3, Arc r ∧ r 0 = 1 ∧
      (∀ t ∈ delta, High p ((r t).1 - (1 : KS3).1)) ∧
      ∀ t ∈ delta, KS2.rotate (r t)⁻¹ (n t) = n 0 := by
  obtain ⟨z, az, dz, hz⟩ := lift_arc_dir an
  let q t := spFrame (z t)
  have aq : Arc q := kOrth_qFrame.free.arc (x := fun t => (z t).val) az
  let r t := q t * (q 0)⁻¹
  have er : r 0 = 1 := mul_inv_cancel _
  refine ⟨r, tightZ_ks3_mul.arc (a := fun t => (q t,(q 0)⁻¹)) (aq.pair (.const (q 0)⁻¹)), er, ?_, ?_⟩
  · intro t ht
    rw [← er]
    have m := tightZ_ks3_mul.mapsTo hp (q 0, (q 0)⁻¹) (Set.mem_univ _)
    refine @m (q t, (q 0)⁻¹) ?_
    obtain ⟨s,hs,h⟩ := hz p hp t (hn t ht)
    refine ⟨s, hs, ?_, ?_⟩
    · change Price s (qFrame (z t).1 - qFrame (z 0).1)
      rw [← kOrth_qFrame.free.sub]
      exact kOrth_qFrame.free.price h
    · change Price s ((q 0)⁻¹.1 - _)
      rw [sub_self]; exact .zero
  · intro t ht
    rw [← dz t ht, ← dz 0 zero_mem_delta, ← dir_spin _ (KSph.val_ne_zero _),
      ← spin_spFrame (z t), ← spin_mul]
    change Pack.dir (spin ((q t * (q 0)⁻¹)⁻¹ * q t) _) = _
    rw [mul_inv_rev, inv_inv, inv_mul_cancel_right]
    exact congrArg _ (spin_spFrame (z 0))

theorem spin_dot (p q : KS3) {v : Sp} (hv : v ⬝ᵥ v = 1) :
    spin p v ⬝ᵥ spin q v = p.1 ⬝ᵥ q.1 := by
  let s := spFrame ⟨v,hv⟩
  have ev : spin s spNorth = v := spin_spFrame ⟨v,hv⟩
  have d (x y : Sp) : x ⬝ᵥ y = pairZ x y := by rw [pairZ_spIP, spIP_re]
  rw [← ev, ← spin_mul, ← spin_mul, spin_spNorth, spin_spNorth, d, kOrth_qCol, ← d]
  have h : ∀ a b c : Sp, kmulQ a c ⬝ᵥ kmulQ b c = a ⬝ᵥ b * c ⬝ᵥ c := fun a b c =>
    let ha := Reads.rep a
    let hb := Reads.rep b
    let hc := Reads.rep c
    ((ha.mulQ hc).kdot (hb.mulQ hc)).eq ((ha.kdot hb).mul (hc.kdot hc))
      (.of_forall (dot_mulQ_right ..))
  rw [KS3.val_mul, KS3.val_mul, h, s.2, mul_one]

/-- A local momentum cover whose central carrier rotations all have
a common phase bill. -/
structure Quick (p b : ℝ) (x : Rad) (fee : KS3 → K) : Prop where
  lo : b ≤ p
  hi : p ≤ 2*b
  cover (y : Sp) : x y ≠ 0 →
    ∃ z ζ : Sp, Price (-b) z ∧ Price (-b) ζ ∧ Price (b-p) (y-z) ∧
      (∀ r : KS3, ζ ⬝ᵥ spin r z = fee r) ∧
      Hol (fun w => KC.phase (-(ζ ⬝ᵥ w)) • x w) (disc (p-b) y)

namespace Quick

variable {b : ℝ} {fee : KS3 → K}

theorem arc_packet [ElemTheory] (h : Quick p b x fee)
    {r : K → KS3} (ar : Arc r) (r0 : r 0 = 1)
    (hr : ∀ t ∈ delta, High p ((r t).1 - (1 : KS3).1)) :
    Arc (fun t => KC.phase (-fee (r t)) • rspin (r t)⁻¹ x) := by
  intro y
  change Arc (fun t => KC.phase (-fee (r t)) • x (spin (r t)⁻¹⁻¹ y))
  simp only [inv_inv]
  by_cases e : ∀ t ∈ delta, x (spin (r t) y) = 0
  · exact (Arc.const 0).congr fun t ht => by rw [e t ht, smul_zero]
  push Not at e
  obtain ⟨a,ha,hy⟩ := e
  obtain ⟨z,ζ,pz,pζ,py,bill,hol⟩ := h.cover _ hy
  have pa := (py.mono (show -b ≤ b-p by karith [h.hi])).add pz
  rw [sub_add_cancel] at pa
  have p0 := (kOrth_spin (r a)⁻¹).free.price pa
  rw [spin_inv_spin] at p0
  have h0 (t) (ht : t ∈ delta) : High (p-b) (spin (r t) y - y) := by
    obtain ⟨s,hs,h⟩ := hr t ht
    have g := price_sub_spin (z' := y) h p0 (by rw [sub_self]; exact .zero)
    rw [Pack.spin_one] at g
    exact ⟨_, by karith [hs], g⟩
  have ax := hol.arc (arc_spin ar (.const y)) fun t ht => by
    have e := (h0 t ht).sub (h0 a ha)
    rw [sub_sub_sub_cancel_right] at e
    exact e
  have d := py.sub ((h0 a ha).price.mono (by karith [h.lo]))
  rw [sub_sub_sub_cancel_left] at d
  have ap : Arc (fun t => KC.phase (ζ ⬝ᵥ spin (r t) (y-z))) := by
    refine (free_dot_sp.arc (.const ζ) (arc_spin ar (.const (y-z)))).phase fun t ht => ?_
    rw [← dotProduct_sub, r0]
    exact (free_dot_sp.price pζ (price_sub_spin (hr t ht).price d (by
      rw [sub_self]; exact .zero))).mono (by karith)
  refine (ap.smul' ax).congr fun t ht => ?_
  dsimp only
  rw [(kOrth_spin (r t)).free.sub, dotProduct_sub, bill, smul_smul, ← KC.phase_add,
    sub_add_eq_add_sub, add_neg_cancel, zero_sub]

/-- Sharp angular width of small-shift readings. -/
theorem width [ArcTheory] [ElemTheory] [KGeom] [OpticTheory] [TubeTheory]
    (h : Quick p b x fee) (hp : 0 < p) (hx : Band p x)
    {n : K → KS2} (an : Arc n) (hn : ∀ t ∈ delta, High p ((n t).1 - (n 0).1))
    {y : K → Sky} (ay : Arc y) (hy : ∀ t ∈ delta, High (100*p) (y t)) :
    Arc (fun t => ray x (n t) (y t)) := by
  obtain ⟨r,ar,r0,hr,er⟩ := transport hp.le an hn
  have mx (t) := (rspin_laws (r t)⁻¹).band hp.le hx
  refine (arc_ray hp ?_ (h.arc_packet ar r0 hr) (n 0)
    (arc_rotate (tightZ_ks3_inv.arc ar) ay) ?_).congr ?_
  · exact fun t _ => (mx t).const_smul (KC.phase (-fee (r t)))
  · intro t ht
    obtain ⟨q,hq,h⟩ := hy t ht
    exact ⟨q,hq,(orth_rotate (r t)⁻¹).free.price h⟩
  · intro t ht
    dsimp only
    rw [← er t ht, ray_phase (mx t).softZ, ray_spin hx.softZ]

/-- Primary tubes. The two quaternion axes giving momentum at a
unit orbit point are the identity and the vertical half-turn. Thus
the carrier bill really is independent of the orbit point. -/
theorem primary [TubeTheory] [PolarTheory]
    (lo : b ≤ p) (hi : p ≤ 2*b) {s : RayRow} (g : RowGood p s)
    (hf : ExactPrice (-2*b) (s.F 0))
    (r1 : s.r = 1)
    (cf : ∀ t, s.F t = s.F 0) (cg : ∀ t, s.G t = s.G 0)
    (hx : Tube p s x) :
    ∃ fee, Quick p b x fee := by
  let R := K.sqrt (s.F 0)
  let B := s.G 0 / s.F 0 * R
  let j := KS3.az K.pi
  refine ⟨fun q => s.τ/2 * (2*R * (2*R * ((1 : KS3).1 ⬝ᵥ q.1))) +
      B * (2*R * (j.1 ⬝ᵥ q.1)), lo, hi, ?_⟩
  intro y hy
  obtain ⟨φ,ψ,h⟩ := g.tubeRules.local_momentum hf hx hy
  simp only [cf φ, cg φ, r1, Pack.spin_one] at h
  let v := KSpin.phase ψ (lonSp φ 0)
  rw [← spin_az_lonSp, ← spin_phase] at h
  have hv : v ⬝ᵥ v = 1 := by
    have e := erg_phase ψ (lonSp φ 0)
    change erg v = _ at e
    rw [erg, erg, dot_lonSp] at e
    karith [e]
  have pv : Price 0 v := price_erg.mp (by rw [erg, hv]; zprice [])
  have pr : Price (-b) R := (hf.sqrt (g.positive 0).le).price.mono (by karith)
  have pb : Price (-b) B := ((g.sizeG 0).mul pr).mono (by karith)
  have pz : Price (-b) ((2*R) • v) := by zprice [pr,pv]
  refine ⟨_, (s.τ/2) • (2*R) • v + B • spin j v, pz, ?_, h.1, ?_,
    h.2 y (by rw [sub_self]; exact .zero)⟩
  · zprice [pz,pb,(kOrth_spin j).free.price pv,g.time]
  · intro q
    rw [(kOrth_spin q).free.smul, ← spin_dot 1 q hv, ← spin_dot j q hv, Pack.spin_one]
    simp only [add_dotProduct, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    karith

end Quick

end Light

/-! ## Summing readings in the primary test space -/

open Wave Light Pack ZoomCalc
open scoped Matrix

variable [Request] [Design] [Block] [Book] [Loom]
  {P : Pose} {p : ℝ} {X : Sheaf}

abbrev Lit := Primary.Test

namespace Lit

theorem tier (h : Lit P p X) : Tier p :=
  ⟨(show 0.9 ≤ 1-a₀ from by eprice []).trans h.width.1,
    h.width.2.trans (by eprice [])⟩

theorem pos (h : Lit P p X) : 0 < p :=
  (show (0 : ℝ) < 0.9 from by karith).trans_le h.tier.1

variable [PoseTheory]

theorem row (h : Lit P p X) {w} (hw : X w ≠ 0) :
    RowGood p (P.can.row false w) ∧ Tube p (P.can.row false w) (X w) := by
  have g := (PoseTheory.valid h.valid).mono h.width.1
  refine ⟨g.basic.rowGood h.tier g.fits (h.fits.shot hw) false, ?_⟩
  obtain ⟨a,b,ha,hb,e⟩ := h.fits.tube w p le_rfl (.inr g.fits)
  rw [e]
  exact ha.add hb

variable [TubeTheory]

theorem band (h : Lit P p X) (w) : Band p (X w) := by
  by_cases hw : X w = 0
  · rw [hw]; exact PhaseBand.zero
  obtain ⟨g,x⟩ := h.row hw
  exact (x.rad g).band

theorem quick [PolarTheory] (h : Lit P p X) {w} (hw : X w ≠ 0) :
    ∃ b fee, Quick p b (X w) fee := by
  obtain ⟨g,x⟩ := h.row hw
  obtain ⟨r,hr⟩ := exists_exact (g.positive 0).ne'
  have a := g.upper.le hr.low
  have b := g.lower.price.le hr.inv.low
  refine ⟨-r/2, Quick.primary (by karith [a]) (by karith [b]) g ?_ rfl (fun _ => rfl)
    (fun _ => rfl) x⟩
  rwa [show -2 * (-r/2) = r by karith]

theorem soft (h : Lit P p X) (w) : SoftZ (X w) := (h.band w).softZ

variable [OpticTheory]

theorem flip (h : Lit P p X) (n : KS2) (y : Sky) :
    afRead X (-n) (-y) = afRead X n y := by
  refine integralZ_congr fun w _ => ?_
  exact (h.fits.flip w ▸ ray_flip (h.soft w) n y :)

theorem phase (h : Lit P p X) (α : Word) : afRead (X.act 1 α) = afRead X := by
  funext n y
  refine integralZ_congr fun w _ => ?_
  change ray (X.act 1 α w) n y = ray (X w) n y
  rw [Sheaf.act, rspin_one, ray_phase (h.soft w)]

theorem rot (h : Lit P p X) (a : Sheaf.Axial Pose.wind X) (θ : K) (n : KS2) (y : Sky) :
    afRead X (KS2.rotate (KS3.az θ) n) ((KS3.az θ).rotate *ᵥ y) = afRead X n y := by
  refine integralZ_congr fun w _ => ?_
  change ray (X w) _ _ = ray _ _ _
  nth_rw 1 [← a θ]
  rw [Sheaf.turn, Sheaf.act, ray_phase ((rspin_laws _).soft (h.soft w)), ray_spin (h.soft w)]

omit [PoseTheory] [TubeTheory] in
theorem short (h : Lit P p X) (n : KS2) (y : Sky) (w) (hw : ray (X w) n y ≠ 0) :
    Short w :=
  (h.fits.shot (fun e => hw (by rw [e, ray_zero]))).1.1

theorem lifts (h : Lit P p X) (n : KS2) (y : Sky) :
    LiftsOn (fun w => ray (X w) n y) gridZ.set := by
  apply lifts_ray (fun w _ => h.band w) _ (.const _) (.const _)
  exact h.fits.lifts.mono fun _ hw i => cartInt_k.mp (cartInt_pi.mp hw i)

variable [IntegrationTheory]

theorem integrable (h : Lit P p X) (n : KS2) (y : Sky) :
    IntegrableZ (fun w => ray (X w) n y) gridZ :=
  (h.lifts n y).integrable_gridZ ⟨0,fun w _ hw => (h.short n y w hw).price⟩

theorem cost (h : Lit P p X) {q : ℝ} (hx : Price q X)
    (n : KS2) {y : Sky} (hy : Price 0 y) :
    Price (q+q - 10^4*p) (afRead X n y) :=
  (price_gridZ (h.lifts n y)
    (fun w _ => price_ray h.pos (h.band w) (hx w) _ hy)
    (fun w _ hw => (h.short n y w hw).price)).mono (by rw [min_self, mul_zero, add_zero])

theorem arc {X : K → Sheaf} (h : ∀ t ∈ delta, Lit P p (X t)) (ax : Arc X)
    (n : KS2) {y : K → Sky} (ay : Arc y) (hy : ∀ t ∈ delta, High (100*p) (y t)) :
    Arc (fun t => afRead (X t) n (y t)) :=
  arc_integralZ
    (fun w _ => arc_ray (h 0 zero_mem_delta).pos
      (fun t ht => (h t ht).band w) (ax w) _ ay hy)
    (fun t ht => (h t ht).integrable _ _)

theorem hol (h : Lit P p X) (n : KS2) :
    Hol (afRead X n) (disc (100*p) 0) :=
  fun _ ay m => arc (fun _ _ => h) (.const _) n ay fun _ ht => by
    simpa only [disc, Set.mem_ofPred_eq, sub_zero] using m ht

variable [ArcTheory]

theorem arc_angle [ElemTheory] [KGeom] [PolarTheory] (h : Lit P p X)
    {n : K → KS2} (an : Arc n) (hn : ∀ t ∈ delta, High p ((n t).1 - (n 0).1))
    {y : K → Sky} (ay : Arc y) (hy : ∀ t ∈ delta, High (100*p) (y t)) :
    Arc (fun t => afRead X (n t) (y t)) := by
  suffices f : ∀ w, Arc (fun t => ray (X w) (n t) (y t)) from
    arc_integralZ (fun w _ => f w) (fun _ _ => h.integrable _ _)
  intro w
  by_cases hw : X w = 0
  · simp only [hw, ray_zero]
    exact .const _
  obtain ⟨_,_,q⟩ := h.quick hw
  exact q.width h.pos (h.band w) an hn ay hy

/-! ## Velocity via differentiation in the shift -/

omit [ArcTheory] in
theorem here (h : Lit P p X) (n : KS2) : HolAt (afRead X n) 0 := ⟨_, h.hol n⟩

theorem gradient (h : Lit P p X) (n : KS2) (y : Sky) :
    afWind X n ⬝ᵥ y = -difZ (afRead X n) 0 y := by
  rw [← Finset.univ_sum_single y, (h.here n).difZ_dir_sum, dotProduct_sum,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e : (Pi.single i (y i) : Sky) = y i • Pi.single i (1 : K) := by
    funext j; by_cases e : j = i <;> simp [e]
  rw [e, dotProduct_smul, dotProduct_single_one, (h.here n).difZ_dir_smul, afWind, smul_neg]

theorem cov (h : Lit P p X) {M : Sky → Sky} (hM : KOrth M)
    {m n : KS2} (e : ∀ y, afRead X m (M y) = afRead X n y) :
    afWind X m = M (afWind X n) := by
  funext i
  rw [← dotProduct_single_one (afWind X m), ← dotProduct_single_one (M _)]
  obtain ⟨y,hy⟩ := hM.bijective.2 (Pi.single i 1)
  have g : M (afWind X n) ⬝ᵥ M y = afWind X n ⬝ᵥ y := by
    simpa only [pairZ_pi, pairZ_k, dotProduct] using hM (afWind X n) y
  rw [← hy, g, h.gradient, h.gradient, ← difZ_line, ← difZ_line (v:=y)]
  simp only [zero_add, ← hM.free.smul, e]

end Lit

omit [Book] [Loom] in
private def spike (p : ℝ) (i : Fin 3) : Sky :=
  mon (100*p) • Pi.single i (1 : K)

omit [Book] [Loom] in
private theorem spike_line (p : ℝ) (i : Fin 3) (t : K) (ht : t ∈ delta) :
    High (100*p) (0 + t • spike p i) := by
  rw [zero_add]
  have e : Price 0 (Pi.single i (1 : K) : Sky) := fun j => by
    rw [Pi.single_apply]; split <;> zprice []
  change High 0 t at ht
  unfold spike
  zprice [ht, Price.mon (100*p), e]

namespace Lit

variable [PoseTheory] [TubeTheory] [OpticTheory] [IntegrationTheory] [ArcTheory]

private theorem wind_eq (h : Lit P p X) (n : KS2) (i : Fin 3) :
    afWind X n i =
      -((mon (100*p))⁻¹ • difZ (afRead X n) 0 (spike p i)) := by
  rw [spike, (h.here n).difZ_dir_smul, inv_smul_smul₀ (mon_pos _).ne']
  rfl

omit [ArcTheory] in
private theorem spike_arc (h : Lit P p X) (n : KS2) (i : Fin 3) :
    Arc (fun t : K => afRead X n (0 + t • spike p i)) :=
  arc (fun _ _ => h) (.const _) n (.line ..) (spike_line p i)

theorem arc_wind_aux {Q : K → Pose} {X : K → Sheaf} {n : K → KS2}
    (h : ∀ t ∈ delta, Lit (Q t) p (X t))
    (a : ∀ y : Sky, High (100*p) y → Arc (fun t => afRead (X t) (n t) y)) :
    Arc (fun t => afWind (X t) (n t)) := by
  intro i
  have d : Arc (fun t => difZ (afRead (X t) (n t)) 0 (spike p i)) :=
    arc_difZ (fun t ht => (h t ht).spike_arc (n t) i)
      (fun _ hu => a _ (spike_line _ _ _ hu))
  exact ((Arc.const (mon (100*p))⁻¹).smul d).neg.congr fun t ht =>
    ((h t ht).wind_eq ..).symm

theorem cost_wind (h : Lit P p X) {q : ℝ} (hx : Price q X) (n : KS2) :
    Price (-(100*p) + (q+q-10^4*p)) (afWind X n) := by
  intro i
  rw [h.wind_eq]
  exact ((ExactPrice.mon _).inv.price.smul (price_difZ_of_arc (h.spike_arc n i)
    (fun _ ht => h.cost hx _ ((spike_line p i _ ht).price.mono (by karith [h.pos]))))).neg

theorem lifts_wind_aux {A R : Type} [Reps A R] {s : Set A}
    {Q : A → Pose} {X : A → Sheaf} {n : A → KS2}
    (h : ∀ t ∈ s, Lit (Q t) p (X t))
    (l : ∀ y : Sky, LiftsOn (fun t => afRead (X t) (n t) y) s)
    (b : ∀ y : Sky, High (100*p) y → ∃ q, ∀ t ∈ s, Price q (afRead (X t) (n t) y)) :
    LiftsOn (fun t => afWind (X t) (n t)) s := by
  refine .pi fun i => ?_
  have d : LiftsOn (fun t => difZ (afRead (X t) (n t)) 0 (spike p i)) s := by
    refine .limit fun r => ?_
    obtain ⟨m,u,c,_,_,e⟩ := arc_interp_coeffZ
      (fun t : s => (h _ t.2).spike_arc (n t) i)
      (fun _ ht =>
        let ⟨q,hq⟩ := b _ (spike_line p i _ ht)
        ⟨q,fun t => hq _ t.2⟩) one_pos r 1
    simp only [coeffZ_one, difZ_line] at e
    exact ⟨_, .sum (fun _ _ => .smul (.const _) (l _)), fun t ht => (e ⟨t,ht⟩).sub_symm⟩
  exact ((LiftsOn.const (mon (100*p))⁻¹).smul d).neg.congr fun t ht =>
    ((h t ht).wind_eq ..).symm

variable [GenericTheory]

omit [ArcTheory] in
theorem lifts_read {A R : Type} [Reps A R] {s : Set A}
    {Q : A → Pose} {X : A → Sheaf} {n : A → KS2} {y : A → Sky}
    (h : ∀ t ∈ s, Lit (Q t) p (X t)) (lx : Sheaf.Joint X s)
    (ln : LiftsOn n s) (ly : LiftsOn y s) :
    LiftsOn (fun t => afRead (X t) (n t) (y t)) s := by
  change LiftsOn (fun t => ∫ᶻ w, ray (X t w) (n t) (y t) ∂gridZ) s
  apply LiftsOn.integralZ
  · have lf : LiftsOn Prod.fst (s ×ˢ (gridZ : MeasureZ Word).set) := LiftsOn.id.fst
    refine lifts_ray (fun _ ht => (h _ ht.1).band _) ?_
      (ln.comp lf (fun _ ht => ht.1)) (ly.comp lf (fun _ ht => ht.1))
    exact lx.comp (.pair LiftsOn.id.fst.fst (.pair LiftsOn.id.fst.snd LiftsOn.id.snd))
      (fun _ ht => ⟨ht.1,fun i => cartInt_k.mp (cartInt_pi.mp ht.2 i)⟩)
  · let b : Word := fun _ => Loom.L
    refine ⟨_, (gridBoxZ (-b) b).compact_set, fun _ ht => (mem_gridBoxZ_set.mp ht).1, ?_⟩
    intro t ht w _ hw
    have sh := (h t ht).short _ _ _ hw
    exact mem_gridBoxZ_set_pi.mpr fun i =>
      mem_gridBoxZ_set_k.mpr ⟨sh.int i, abs_le.mp (sh.lt i).le⟩

omit [ArcTheory] in
theorem lifts_ang (h : Lit P p X) (y : Sky) :
    Lifts (fun n => afRead X n y) :=
  lifts_read (fun _ _ => h)
    (h.fits.lifts.comp LiftsOn.id.snd (fun _ ht => ht.2)) .id (.const _)

theorem lifts_wind (h : Lit P p X) : Lifts (afWind X) :=
  lifts_wind_aux (fun _ _ => h) h.lifts_ang
    (fun y _ => (compactZ_ksph _).exists_price_image (h.lifts_ang y))

end Lit

omit [Book] in
theorem air_eq (X : Sheaf) : air X = fun n => afRead X n 0 := by
  unfold air afRead
  simp only [needle_zero, apex]

/-! ## Closure properties -/

namespace Lit

variable [PoseTheory] [TubeTheory] [OpticTheory]

theorem axial (h : Lit P p X) (a : Sheaf.Axial Pose.wind X) : KS2.Axial (air X) := by
  intro θ n
  simpa only [air_eq, Matrix.mulVec_zero] using h.rot a θ n 0

theorem phase_both (h : Lit P p X) (α : Word) :
    air (X.act 1 α) = air X ∧ afWind (X.act 1 α) = afWind X := by
  unfold afWind
  rw [air_eq, air_eq, h.phase]
  exact ⟨rfl,rfl⟩

variable [IntegrationTheory] [ArcTheory]

theorem odd (h : Lit P p X) (n : KS2) : afWind X (-n) = -afWind X n :=
  h.cov (M:=Neg.neg) (by intro x y; simp) (h.flip n)

theorem spin (h : Lit P p X) (a : Sheaf.Axial Pose.wind X) (θ : K) (n : KS2) :
    afWind X (KS2.rotate (KS3.az θ) n) = (KS3.az θ).rotate *ᵥ afWind X n :=
  h.cov (orth_rotate _) (h.rot a θ n)

theorem cost_both (h : Lit P p X) {q : ℝ} (hx : Price q X) :
    Price (2*q-c 29) (air X) ∧ Price (2*q-c 29) (afWind X) := by
  rw [air_eq]
  have hc : (20000 : ℝ) ≤ c 29 := by eprice []
  exact ⟨fun n => (h.cost hx n .zero).mono (by karith [hc,h.tier.2]),
    fun n => (h.cost_wind hx n).mono (by karith [hc,h.tier.2])⟩

theorem arc_both {X : K → Sheaf} (h : ∀ t ∈ delta, Lit P p (X t)) (ax : Arc X) :
    Arc (fun t => air (X t)) ∧ Arc (fun t => afWind (X t)) := by
  simp only [air_eq]
  exact ⟨fun n => arc h ax n (.const 0) (fun _ _ => .zero),
    fun n => arc_wind_aux h (fun _ hy => arc h ax n (.const _) (fun _ _ => hy))⟩

variable [GenericTheory]

theorem lifts_both {A R : Type} [Reps A R] {s : Set A}
    {Q : A → Pose} {X : A → Sheaf} {q : ℝ}
    (h : ∀ t ∈ s, Lit (Q t) p (X t)) (px : ∀ t ∈ s, Price q (X t))
    (lx : Sheaf.Joint X s) :
    LiftsOn (fun a : A × KS2 => air (X a.1) a.2) {a | a.1 ∈ s} ∧
    LiftsOn (fun a : A × KS2 => afWind (X a.1) a.2) {a | a.1 ∈ s} := by
  have f (y : Sky) : LiftsOn (fun a : A × KS2 => afRead (X a.1) a.2 y) {a | a.1 ∈ s} :=
    lifts_read (fun _ ht => h _ ht)
      (lx.comp (.pair LiftsOn.id.fst.fst LiftsOn.id.snd) (fun _ g => ⟨g.1,g.2⟩))
      LiftsOn.id.snd (.const _)
  simp only [air_eq]
  refine ⟨f 0, lifts_wind_aux (fun _ ht => h _ ht) f fun y hy =>
    ⟨_, fun a ha => (h _ ha).cost (px _ ha) _ (hy.price.mono ?_)⟩⟩
  exact mul_nonneg (by karith) (h a.1 ha).pos.le

variable [ElemTheory] [KGeom] [PolarTheory]

theorem even (h : Lit P p X) : EvenZ p (air X) := by
  rw [air_eq]
  refine ⟨fun n => by simpa only [neg_zero] using h.flip n 0,
    (h.lifts_ang 0).restrict _, fun _ _ _ an m =>
    h.arc_angle an (fun _ ht => kBall_trans (m ht) (kBall_symm (m zero_mem_delta)))
      (.const 0) (fun _ _ => .zero)⟩

theorem reg (h : Lit P p X) : RegularZ p (afWind X) Set.univ :=
  ⟨h.lifts_wind.restrict _, fun _ _ _ an m =>
    arc_wind_aux (fun _ _ => h) (fun _ hy =>
      h.arc_angle an (fun _ ht => kBall_trans (m ht) (kBall_symm (m zero_mem_delta)))
        (.const _) (fun _ _ => hy))⟩

end Lit

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Cusp
