module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APIWall
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APIWallAlgebra
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APIWallMotion
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APIInstall
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WavePackAPITubeAlgebra
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WavePackKCoreAnalysis
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.TT.KAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectCommonEmptyKmanBridge
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMatrix
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationGenericComplex
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Diamond.ZoomProof
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APISpin
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.WaveTrig
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveLongitude

/-!
# Wall markings and retarded fronts

ADS qpackwall. Sections:

* Installation algebra and polarizations.
* Markings in retarded coordinates.
* Coarse front estimates and pairing.

# First consequences of installation; trace polarizations

ADS qpackwall. Infrastructure for `WallTheory`. Global algebra in
a cell, independently of tube directions or small propagation errors:

* Linearity, time and space symmetries of marking.
* On small-band packets, uniqueness of positive/negative decomposition.
* From drive-response flux to identification of the mark adjoint in a cell.
* Marking preserves families (forward direction).
* Basic wall norm facts.
* Polarization frame and projections at a direction.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.Wall

set_option autoImplicit false

-- Internal lemmas for WallTheory. Often used together with these deps available.

set_option linter.unusedSectionVars false

@[expose] public section
noncomputable section

section

open Matrix Set Filter KSpin ZoomCalc
open scoped ComplexConjugate

variable [Zoom]

section
variable {p U a : ℝ} {q u : K} {x y z : Rad} {f g : WallFn}

theorem bar_zero : wconj 0 = 0 := by
  funext x i j; simp [wconj]

theorem bar_bar (f : WallFn) : wconj (wconj f) = f := by
  funext x i j; simp [wconj]

theorem bar_smul (c : KC) (f : WallFn) : wconj (c • f) = conj c • wconj f := by
  funext x i j; simp [wconj]

theorem bar_sub (f g : WallFn) : wconj (f-g) = wconj f - wconj g := by
  funext x i j; simp [wconj]

variable [TT.KTheory] [InstallTheory] [WallMotionTheory]

theorem wall_lin : CLinOn SoftZ Grav.kWall where
  zero := TT.KTheory.wall_zero
  combo hx hy c d := by
    rw [← TT.KTheory.wall_smul c hx, ← TT.KTheory.wall_smul d hy]
    exact TT.KTheory.wall_add (hx.const_smul c) (hy.const_smul d)

theorem mark_lin (q : K) (hu : 0 < u) : CLinOn SoftZ (mark q u) where
  zero := by rw [mark, (install q hu).lin.zero, wall_lin.zero]
  combo hx hy c d := by
    unfold mark
    rw [(install q hu).lin.combo hx hy]
    exact wall_lin.combo ((install q hu).soft hx) ((install q hu).soft hy) ..

theorem winst_zero (q u : K) : winst q u 0 = 0 := by
  have J (M) : kJump M 0 = 0 := by funext z; simp [kJump]
  rw [winst, show wsqueeze u 0 = 0 by funext z; simp [wsqueeze], wtime, J, smul_zero, J]

theorem mark_0 (q u : K) : mark q u 0 = 0 := by
  change Grav.kWall (winst q u 0 + wflip (winst q u 0)) = _
  rw [winst_zero, zero_add, show wflip 0 = 0 from rfl, wall_lin.zero]

theorem mark_scaled (q : K) (hu : 0 < u) (hx : SoftZ x) :
    mark q u (rEnergy u x) = u • KC.I • wdt (mark q u x) := by
  have bx := (install q hu).soft hx
  rw [mark, (install q hu).inst_rEnergy hx, wall_lin.smulK (osc_laws.energy.soft bx),
    kWall_wEnergy bx]
  rfl

theorem wdt_mark (q : K) (hu : 0 < u) (hx : SoftZ x) :
    wdt (mark q u x) = (-KC.I / u : KC) • mark q u (rEnergy u x) := by
  rw [mark_scaled q hu hx, ← IsScalarTower.algebraMap_smul KC u,
    show algebraMap K KC u = KC.ofK u from rfl,
    ← mul_smul, div_mul_cancel₀ _ (by simpa using hu.ne' : (u:KC) ≠ 0), ← mul_smul, neg_mul,
    KC.I_mul_I, neg_neg, one_smul]

theorem mark_rflip (q : K) (hu : 0 < u) (hx : ess x) (t : K) (v : KS2) :
    mark q u (rflip x) (t,v) = mark q u x (t,-v) := by
  rw [mark, (install q hu).inst_rflip hx, kWall_winvert ((install q hu).soft hx.1)]
  rfl

theorem mark_rspin (q : K) (hu : 0 < u) (hx : SoftZ x) (r : KS3) (t : K) (v : KS2) :
    mark q u (rspin r x) (t,v) =
      let R := r.rotate.map KC.ofK
      R * mark q u x (t, KS2.rotate r⁻¹ v) * Rᵀ := by
  rw [mark, (install q hu).inst_rspin hx, kWall_wspin ((install q hu).soft hx)]
  rfl

theorem mark_translate (q : K) (hu : 0 < u) (hx : SoftZ x) (t : K) (v : KS2) :
    mark q u x (t+q,v) = mark 0 u x (t,v) := by
  have e := (install 0 hu).wtime_inst hx q
  rw [zero_add] at e
  rw [mark, ←e, kWall_wtime ((install 0 hu).soft hx), add_sub_cancel_right]
  rfl

/-! ## Chart injectivity and drive match

There is very little analytic content here once we use TT real-wall
injectivity and the installer isometry.
-/

/-- Cell/price assumptions, used throughout. -/
structure Cell (p U : ℝ) (u : K) : Prop extends Narrow (10^20*p) U u where
  hp : 0 < p

namespace Cell
variable (c : Cell p U u)
include c

theorem nonzero : u ≠ 0 := c.pos.ne'
theorem big : 10^20*p ≤ U := c.width
theorem uprice : Price U u := c.exactPrice.price

theorem iso (q : K) (hx : RadBand p x) (hy : RadBand p y) :
    kip2 (inst q u x) (inst q u y) = kip2 x y :=
  kip2_inst c.hp hy.band hx (c.mono (by linarith only [c.hp])) q

theorem small (hx : RadBand p x) : ChartSized u x :=
  ⟨_,_,c.hp,c.mono (by linarith only [c.hp]),hx⟩

end Cell

variable [IntegrationTheory] [KIPTheory]

private theorem small_sub (hx : ChartSized u x) (hy : ChartSized u y) :
    ChartSized u (x-y) := by
  obtain ⟨p,_,hp,wp,bp⟩ := hx
  obtain ⟨r,_,hr,wr,br⟩ := hy
  rcases le_total p r with h|h
  · exact ⟨_,_,hr,wr,(bp.mono h).sub br⟩
  · exact ⟨_,_,hp,wp,bp.sub (br.mono h)⟩

private theorem small_soft (hx : ChartSized u x) : SoftZ x :=
  let ⟨_,_,_,_,b⟩ := hx; b.ess.softZ

private theorem small_pos (q : K) (hx : ChartSized u x) : Pos (inst q u x) :=
  let ⟨_,_,_,w,b⟩ := hx; (install q w.pos).pos b.ess

private theorem inj_inst (hx : ChartSized u x) (hy : ChartSized u y)
    (e : inst q u x = inst q u y) : x = y := by
  obtain ⟨_,_,hp,w,b⟩ := small_sub hx hy
  apply sub_eq_zero.mp
  apply b.band.integrableZ.kip2_self_eq_zero.mp
  rw [← kip2_inst hp b.band b (w.mono (by linarith only [hp])) q,
    (install q w.pos).lin.sub (small_soft hx) (small_soft hy), e, sub_self, kip2_zero_left]

private theorem inj_mark (hx : ChartSized u x) (hy : ChartSized u y)
    (e : mark q u x = mark q u y) : x = y :=
  inj_inst hx hy (TT.KTheory.wall_inj (small_pos q hx) (small_pos q hy) e)

private theorem real_inj {x y : WallOsc} (hx : Pos x) (hy : Pos y)
    (e : Grav.kWall x = wconj (Grav.kWall y)) : x = y :=
  TT.KTheory.wallReal_inj hx hy (by
    funext v i j; simp [Grav.kWallReal, e, wconj])

/-- Positive traces and their conjugates have trivial intersection. -/
private theorem apart {x y : WallOsc} (hx : Pos x) (hy : Pos y)
    (e : Grav.kWall x = wconj (Grav.kWall y)) : x = 0 := by
  have bad := real_inj (hx.smul KC.I) (hy.smul (-KC.I)) (by
    rw [wall_lin.smul hx.1, wall_lin.smul hy.1, e, bar_smul, map_neg, KC.conj_I, neg_neg])
  rw [← real_inj hx hy e, ← sub_eq_zero, ← sub_smul, sub_neg_eq_add, ← two_mul] at bad
  exact (smul_eq_zero.mp bad).resolve_left (mul_ne_zero two_ne_zero KC.I_ne_zero)

private theorem apart_add {x y z w : WallOsc}
    (hx : Pos x) (hy : Pos y) (hz : Pos z) (hw : Pos w)
    (e : Grav.kWall x + wconj (Grav.kWall y) =
      Grav.kWall z + wconj (Grav.kWall w)) : x = z :=
  sub_eq_zero.mp (apart (hx.sub hz) (hw.sub hy) (by
    rw [wall_lin.sub hx.1 hz.1, wall_lin.sub hw.1 hy.1, bar_sub]
    rw [← add_sub_cancel_right (Grav.kWall x) (wconj (Grav.kWall y)), e]
    abel))

namespace Cell
variable (c : Cell p U u)
include c

private theorem inverse_read (hx : RadBand p x) (hy : RadBand p y)
    (e : mark q u x + wconj (mark q u y) = f) : markInv q u f = x := by
  have key : ChartSized u (markInv q u f) ∧ ∃ z,
      ChartSized u z ∧ mark q u (markInv q u f) + wconj (mark q u z) = f :=
    Classical.epsilon_spec (p := fun x => ChartSized u x ∧ ∃ z,
      ChartSized u z ∧ mark q u x + wconj (mark q u z) = f)
       ⟨x,c.small hx,y,c.small hy,e⟩
  obtain ⟨hi,z,hz,ei⟩ := key
  exact inj_inst hi (c.small hx) (apart_add (small_pos q hi) (small_pos q hz)
    (small_pos q (c.small hx)) (small_pos q (c.small hy)) (ei.trans e.symm))

theorem inverse_mark (q : K) (hx : RadBand p x) :
    markInv q u (mark q u x) = x :=
  c.inverse_read hx .zero (by rw [mark_0, bar_zero, add_zero])

theorem inverse_zero (q : K) : markInv q u 0 = 0 := by
  simpa only [mark_0] using c.inverse_mark q .zero

theorem inverse_bar (q : K) (hx : RadBand p x) :
    markInv q u (wconj (mark q u x)) = 0 :=
  c.inverse_read .zero hx (by rw [mark_0, zero_add])

theorem even [TubeTheory] {s s' : RayRow} (rr : RowPair p s s') (q : K)
    (hx : BlendTube p s s' x) : wEven (mark q u x) ↔ rflip x = x := by
  have b := hx.rad rr
  have b' : RadBand p (rflip x) := by
    obtain ⟨_,_,ha,hb,rfl⟩ := hx
    exact ((ha.rflip rr.fst).rad rr.fst).add ((hb.rflip rr.snd).rad rr.snd)
  constructor
  · intro h
    exact inj_mark (c.small b') (c.small b) (by
      funext ⟨t,v⟩
      exact (mark_rflip q c.pos b.ess t v).trans (h t v))
  · intro h t v
    rw [← mark_rflip q c.pos b.ess, h]

theorem adj_read (hx : RadBand p x)
    (h : ∀ y, Pos y → kip2 y (inst q u x) = wwip (Grav.kWall y) f) :
    markAdj q u f = x := by
  have key : ChartSized u (markAdj q u f) ∧ ∀ y, Pos y →
      kip2 y (inst q u (markAdj q u f)) = wwip (Grav.kWall y) f :=
    Classical.epsilon_spec (p := fun x => ChartSized u x ∧ ∀ y, Pos y →
      kip2 y (inst q u x) = wwip (Grav.kWall y) f) ⟨x,c.small hx,h⟩
  have d := (small_pos q key.1).sub (small_pos q (c.small hx))
  exact inj_inst key.1 (c.small hx) (sub_eq_zero.mp
    (d.1.integrableZ.kip2_self_eq_zero.mp (by
      rw [kip2_sub_right, key.2 _ d, h _ d, sub_self])))

theorem adj_zero (q : K) : markAdj q u 0 = 0 :=
  c.adj_read .zero (fun _ _ => by simp [(install q c.pos).lin.zero])

end Cell

private theorem flux {c : ℝ} (hc : c ≠ 0) {w : WallOsc} (hw : Pos w)
    (hd : DriveMatch c f (Grav.kWall w)) (y : WallOsc) (hy : Pos y) :
    kip2 y w = 2 * KC.I * (K.real c : KC) * wwip (Grav.kWall y) f ∧
      wwip (Grav.kWall y) (wconj f) = 0 := by
  have e := hd 1 (.inl rfl) w hw (one_smul ..).symm y hy
  have e' := hd KC.I (.inr rfl) _ (hw.smul _) (wall_lin.smul hw.1 _) y hy
  rw [one_smul, wwip_add_right] at e
  rw [kip2_smul_right, bar_smul, wwip_add_right, KC.conj_I, wwip_smul_right,
    wwip_smul_right, e, mul_left_comm] at e'
  have hn : (K.real c : KC) ≠ 0 := by simpa using hc
  rw [mul_right_inj' (mul_ne_zero (mul_ne_zero two_ne_zero KC.I_ne_zero) hn),
    mul_add, add_right_inj, ← sub_eq_zero, ← sub_mul, sub_neg_eq_add, ← two_mul] at e'
  have z := (mul_eq_zero.mp e').resolve_left (mul_ne_zero two_ne_zero KC.I_ne_zero)
  exact ⟨by rw [e, z, add_zero], z⟩

/-- Put the response statement together after supplying the error estimate.
Its hypothesis is given the exact positive packet response pairing. -/
theorem Cell.response (C : Cell p U u) {c : ℝ} (hc : c ≠ 0) (hz : RadBand p z)
    (hd : DriveMatch c f (mark q u z))
    (err : (∀ w, RadBand p w → kip2 w z = 2 * KC.I * (K.real c : KC) *
        wwip (mark q u w) f) →
      ∀ b, Price b (wwnorm (wdt (wdt (wdt f)))) →
        Price (b+U) (wwnorm
          (mark q u z - K.real (responseCoeff c) • wdt (wdt (wdt f))))) :
    PacketResponse q u U c f (mark q u z) := by
  have hi := install q C.pos
  have h := flux hc (hi.pos hz.ess) hd
  have hn : (K.real c : KC) ≠ 0 := by simpa using hc
  have t : (-KC.I / (2 * K.real c : KC)) * (2 * KC.I * K.real c) = 1 := by
    rw [div_mul_eq_mul_div, div_eq_one_iff_eq (mul_ne_zero two_ne_zero hn)]
    rw [← mul_assoc, mul_left_comm (-KC.I), neg_mul, KC.I_mul_I, neg_neg, mul_one]
  have k (y) (hy : Pos y) : kip2 y
      (inst q u ((-KC.I / (2 * K.real c : KC)) • z)) = wwip (Grav.kWall y) f := by
    rw [hi.lin.smul hz.ess.softZ, kip2_smul_right, (h y hy).1, ←mul_assoc, t, one_mul]
  have e := C.adj_read (hz.smul _) k
  exact {
    adj_eq := by rw [e, C.inverse_mark q hz]
    adj_conj := C.adj_read .zero fun y hy => by rw [hi.lin.zero, kip2_zero_right, (h y hy).2]
    pairing := fun hy => by rw [e]; exact k _ hy
    opposite := fun hy => (h _ hy).2
    leading := err (fun w hw => (C.iso q hw hz).symm.trans (h _ (hi.pos hw.ess)).1) _
  }

/-! ## The trace and packet families -/

abbrev Ten := CMat 3

/-- Linear projection giving the trace at a point (including normalization). -/
def traceL (v : KS2) : Ten →ₗ[KC] Ten where
  toFun A := (2/3 : KC) • atf v.1 A
  map_add' _ _ := by rw [atf_add, smul_add]
  map_smul' _ _ := by rw [atf_smul, smul_comm]; rfl

variable {X R : Type} [Reps X R] {s : Set X}

private theorem lifts_trace {v : X → KS2} {A : X → Ten}
    (hv : LiftsOn v s) (ha : LiftsOn A s) :
    LiftsOn (fun t => traceL (v t) (A t)) s := by
  let P (t : X) := ATF.tang (KC.ofK ∘ (v t).1)
  have hp : LiftsOn P s :=
    (LiftsOn.const 1).sub (.matrix fun i j =>
      (hv.ksph_val.apply i).ofK.mul (hv.ksph_val.apply j).ofK)
  let B (t : X) := P t * ((2 : KC)⁻¹ • (A t + (A t)ᵀ)) * P t
  have hb : LiftsOn B s := (hp.matMul ((LiftsOn.const (2 : KC)⁻¹).smul
    (ha.add (.matrix fun i j => ha.entry j i)))).matMul hp
  have ht : LiftsOn (fun t => (B t).trace / 2) s := by
    simp only [div_eq_mul_inv]
    exact (LiftsOn.sum (fun i _ => hb.entry i i)).mul (.const _)
  exact (LiftsOn.const (2/3 : KC)).smul (hb.sub (ht.smul hp))

private theorem lifts_kTrace {F : X → KESU → Ten}
    (lg : LiftsOn (Function.uncurry F) (s ×ˢ univ)) :
    LiftPacket (fun t => TT.kTrace (F t)) s := by
  have eqr : Lifts KS3.equator := ⟨S3.equator, fun _ _ _ h => h.equator⟩
  change LiftsOn (fun y : X × KCyl => traceL y.2.2 (F y.1 (y.2.1,KS3.equator y.2.2))) _
  apply lifts_trace LiftsOn.id.snd.snd
  exact lg.comp
    (LiftsOn.id.fst.pair (LiftsOn.id.snd.fst.pair (LiftsOn.id.snd.snd.post eqr)))
    (fun _ h => ⟨h,trivial⟩)

theorem mark_lifts {q u : X → K} {x : X → Rad}
    (hu : ∀ t ∈ s, 0 < u t ∧ Price (-U) (u t) ∧ Price (-U) (u t)⁻¹)
    (hx : ∀ t ∈ s, RadBand p (x t))
    (lq : LiftsOn q s) (lu : LiftsOn u s) (lx : LiftPacket x s) :
    LiftPacket (fun t => mark (q t) (u t) (x t)) s := by
  have lb := lifts_inst hu (fun t h => (hx t h).band) lq lu lx
  have bb (t) (h : t ∈ s) : Band (max p 0 + U/2) (inst (q t) (u t) (x t)) := by
    obtain ⟨pos,h₁,h₂⟩ := hu t h
    obtain ⟨a,ha⟩ := exists_exact pos.ne'
    have le := abs_le.mpr ⟨h₁.le ha.low, neg_le_neg_iff.mp (h₂.le ha.inv.low)⟩
    have w := add_le_add (le_refl (max p 0)) (div_le_div_of_nonneg_right le (by norm_num : (0:ℝ) ≤ 2))
    exact ((install _ pos).band (le_max_right p 0) ha
      ((hx t h).mono (le_max_left _ _)).band).mono w w
  exact lifts_kTrace (F := fun t => kGraviton (inst (q t) (u t) (x t)))
    (TT.KTheory.liftsOn bb (lb.mono fun _ h => h.1))

theorem mark_arc {q u : K → K} {x : K → Rad} (hp : 0 < p)
    (hu : ∀ t ∈ delta, 0 < u t ∧ High (2*p) (u t / u 0 - 1))
    (hx : ∀ t ∈ delta, RadBand p (x t)) (au : Arc u) (ax : Arc x) :
    Arc (fun t (y : KCyl) => mark (q t) (u t) (x t) (y.1 + q t, y.2)) := by
  have pu := (hu 0 zero_mem_delta).1
  obtain ⟨a,ha⟩ := exists_exact pu.ne'
  have ai := arc_inst hp.le pu ha (fun t h => (hu t h).2) (by simp)
    (fun t h => (hx t h).band) (Arc.const 0) au ax
  have b (t) (h : t ∈ delta) : Band (p+|a|/2) (inst 0 (u t) (x t)) := by
    apply (install 0 (hu t h).1).band hp.le _ (hx t h).band
    have e := (dilation_unit ((hu t h).2.mono (by linarith only [hp]))).2
    simpa [div_mul_cancel₀ _ pu.ne'] using e.mul ha
  have ag := TT.KTheory.arc ai b
  intro y
  have aw : Arc (fun t => mark 0 (u t) (x t) y) :=
    (ag.apply (y.1,KS3.equator y.2)).linear ((traceL y.2).restrictScalars K)
  exact aw.congr fun t h => (mark_translate _ (hu t h).1 (hx t h).ess.softZ _ _).symm

/-! ## Wall norm -/

variable [GenericTheory] [KAreaRender]

theorem norm_sq (hf : Lifts f) : wwnorm f ^ 2 = (wwip f f).re := by
  have : (boxZ 0 (2*K.pi)).Pos :=
    pos_of_mass_nonneg (by rw [boxZ_mass_k, sub_zero]; exact mul_nonneg (by norm_num) K.pi_pos.le)
  apply K.sq_sqrt
  simp only [wwip, re_integralZ, kip_re]
  have l := hf.pairZ hf
  apply integralZ_nonneg (LiftsOn.integrableZ (.integralZ_finite (l.mono (subset_univ _))))
  intro t _
  exact integralZ_nonneg (LiftsOn.integrableZ (((LiftsOn.const t).pair LiftsOn.id).post l))
    (fun _ _ => pairZ_self_nonneg _)

theorem norm_price (hf : Lifts f) (pf : Price a f) : Price a (wwnorm f) := by
  have pw : Price (0 + (0 + (a+a))) (wwip f f) := by
    have l := hf.kip hf
    unfold wwip
    apply price_integralZ_finite _ (.integralZ_finite (l.mono (subset_univ _)))
    · intro t _
      exact price_integralZ_finite (exactPrice_mass_kArea 2).price
        (((LiftsOn.const t).pair LiftsOn.id).post l) (fun v _ =>
          (pf.apply (t,v)).kip (pf.apply (t,v)))
    · rw [boxZ_mass_k, sub_zero]
      exact ((Price.ofNat 2).mul (Price.real Real.pi)).mono (by norm_num)
  exact pw.re.sqrt.mono (by linarith only)

theorem norm_smul (b : K) (f : WallFn) : wwnorm (b • f) = |b| * wwnorm f := by
  simp only [wwnorm, wwip_real_left, wwip_real_right, KC.smul_re]
  rw [←mul_assoc, ←sq, K.sqrt_mul (sq_nonneg b), K.sqrt_sq_eq_abs]

end

/-! ## Polarization frame

For a unit spinor v, `P v` takes the two helicity coefficients
of a tensor, in a basis of the transverse tracefree space at `dir v`;
`synth v` reassembles. Polynomial in v, so regularity costs nothing.
-/

abbrev Doublet := Fin 2 → KC

def arms (v : Sp) : Fin 2 → Sp := arr2 v (antip v)

def Q (v : Sp) (i : Fin 2) : Ten := pol (asSpin (arms v i))

def P (v : Sp) : Ten →ₗ[KC] Doublet where
  toFun A i := kip (Q v i) A / 4
  map_add' A B := funext fun _ => by rw [kip_add_right, add_div]; rfl
  map_smul' c A := funext fun _ => by rw [kip_smul_right, mul_div_assoc]; rfl

theorem P_apply (v : Sp) (A : Ten) (i : Fin 2) : P v A i = kip (Q v i) A / 4 := rfl

def synth (v : Sp) (a : Doublet) : Ten := a 0 • Q v 0 + a 1 • Q v 1

variable {v : Sp} {n : KS2} {A B : Ten}

theorem locus_atf (n : KS2) : CLocus (IsATF n.1 : Ten → Prop) where
  zero := ⟨.zero, by simp⟩
  add ha hb := ⟨ha.1.add hb.1, by rw [add_mulVec, ha.2, hb.2, add_zero]⟩
  smul ha c := ⟨ha.1.smul c, by rw [smul_mulVec, ha.2, smul_zero]⟩

theorem wall_atf (w : WallOsc) (x : KCyl) : IsATF x.2.1 (Grav.kWall w x) :=
  (locus_atf _).smul (isATF_atf x.2.2 _) _

theorem kip_trace (A B : Ten) : kip A B = (Aᴴ * B).trace := by
  rw [kip_matrix, Finset.sum_comm]
  simp only [trace, diag_apply, mul_apply, conjTranspose_apply, KC.star_def, kip_kc]

theorem P_pol (v : Sp) (z : CVec 2) (i : Fin 2) :
    P v (pol z) i = (star (asSpin (arms v i)) ⬝ᵥ z)^4 := by
  rw [P_apply, kip_trace, Q, trace_pol_pol, mul_div_cancel_left₀ _ (by norm_num)]

abbrev unitSpin (v : Sp) := v ⬝ᵥ v = 1

theorem unit_ne (hv : unitSpin v) : v ≠ 0 :=
  fun h => by simp [unitSpin, h] at hv

theorem unit_antip (hv : unitSpin v) : unitSpin (antip v) := by
  rw [unitSpin, ← spIP_re, spIP_antip, spIP_re, hv]

theorem P_Q (hv : unitSpin v) (i j : Fin 2) :
    P v (Q v i) j = if j = i then 1 else 0 := by
  rw [Q, P_pol]
  change (spIP _ _)^4 = _
  have e : spIP v (antip v) = 0 := by rw [←conj_spIP, spIP_antip_self, map_zero]
  fin_cases i <;> fin_cases j <;>
    simp [arms, unit_antip hv, spIP_self, hv, spIP_antip_self, e]

theorem P_synth (hv : unitSpin v) (a : Doublet) : P v (synth v a) = a := by
  rw [synth, map_add, map_smul, map_smul]
  funext i; fin_cases i <;> simp [P_Q hv]

theorem Q_rev (v : Sp) (i : Fin 2) : Q v i.rev = (Q v i).map conj := by
  fin_cases i
  · exact Matrix.ext (pol_antip v)
  · refine Matrix.ext fun j k => ?_
    change _ = conj (pol (asSpin (antip v)) j k)
    rw [pol_antip, starRingEnd_self_apply]
    rfl

theorem Q_antip (v : Sp) (i : Fin 2) : Q (antip v) i = Q v i.rev := by
  fin_cases i
  · rfl
  · rw [Q_rev]
    exact Matrix.ext (pol_antip (antip v))

private theorem ATF_pol (v : Sp) : IsATF (dir v).1 (pol (asSpin v)) := by
  let s := spinOne (asSpin v)
  change IsATF _ (vecMulVec s s)
  refine ⟨⟨transpose_vecMulVec .., (trace_vecMulVec ..).trans (spinOne_null _)⟩, ?_⟩
  rw [vecMulVec_mulVec, dotProduct_comm]
  have e : (algebraMap K KC ∘ (dir v).1) ⬝ᵥ s = 0 := spinOne_dir v
  rw [e, MulOpposite.op_zero, zero_smul]

theorem ATF_Q (hne : v ≠ 0) (i : Fin 2) : IsATF (dir v).1 (Q v i) := by
  fin_cases i
  · exact ATF_pol v
  · have h := ATF_pol (antip v)
    rw [dir_antip hne] at h
    refine ⟨h.1, ?_⟩
    have e := h.2
    rw [show algebraMap K KC ∘ (-dir v).1 = -(algebraMap K KC ∘ (dir v).1) from
      funext (fun i => map_neg _ ((dir v).1 i)), mulVec_neg, neg_eq_zero] at e
    exact e

theorem P_atf (hne : v ≠ 0) (A : Ten) : P v (atf (dir v).1 A) = P v A := by
  funext i
  have e : (Q v i)ᴴ = Q v i.rev := by
    change ((Q v i).map conj)ᵀ = _
    rw [← Q_rev, (ATF_Q hne i.rev).1.transpose]
  rw [P_apply, P_apply, kip_trace, kip_trace, e, (ATF_Q hne i.rev).trace_mul_atf]

theorem P_trace (hne : v ≠ 0) (A : Ten) :
    P v (traceL (dir v) A) = (2/3 : KC) • P v A := by
  change P v ((2/3:KC) • atf (dir v).1 A) = _
  rw [map_smul, P_atf hne]

theorem P_conj (v : Sp) (A : Ten) (i : Fin 2) :
    P v (A.map conj) i = conj (P v A i.rev) := by
  rw [P_apply, P_apply, Q_rev, kip_matrix, kip_matrix]
  simp only [kip_kc, map_div₀, map_sum, map_mul, map_apply, starRingEnd_self_apply, map_ofNat]

theorem P_antip (v : Sp) (A : Ten) (i : Fin 2) : P (antip v) A i = P v A i.rev := by
  rw [P_apply, Q_antip, P_apply]

private theorem phase_four (θ : K) : KC.phase (4*θ) = KC.phase θ ^ 4 := by
  rw [show 4*θ = θ+θ+θ+θ by ring, KC.phase_add, KC.phase_add, KC.phase_add]
  ring

theorem Q_phase (θ : K) (v : Sp) (i : Fin 2) :
    Q (phase θ v) i = KC.phase (-(winding i * θ)) • Q v i := by
  fin_cases i
  · change pol (asSpin (phase θ v)) = KC.phase (-(-4 * θ)) • pol (asSpin v)
    rw [phase_eq_spC, asSpin_spC, pol_smul, neg_mul, neg_neg, phase_four]
  · change pol (asSpin (antip (phase θ v))) =
      KC.phase (-(4 * θ)) • pol (asSpin (antip v))
    rw [antip_phase, phase_eq_spC, asSpin_spC, pol_smul, ← mul_neg, phase_four]

theorem P_phase (θ : K) (v : Sp) (A : Ten) (i : Fin 2) :
    P (phase θ v) A i = KC.phase (winding i * θ) * P v A i := by
  rw [P_apply, Q_phase, kip_smul_left, KC.conj_phase, neg_neg, mul_div_assoc, P_apply]

/-! ### Rotation -/

def rot (r : KS3) : Ten := r.rotate.map KC.ofK

theorem Q_spin (r : KS3) (v : Sp) (i : Fin 2) :
    Q (spin r v) i = rot r * Q v i * (rot r)ᵀ := by
  have e : arms (spin r v) i = spin r (arms v i) := by
    fin_cases i; rfl; exact (spin_antip ..).symm
  rw [Q, e, spin_eq, asSpin_spMat, pol_qmat]
  rfl

theorem P_pull (r : KS3) (v : Sp) (A : Ten) :
    P v ((rot r)ᵀ * A * rot r) = P (spin r v) A := by
  have h : (rot r)ᴴ = (rot r)ᵀ :=
    Matrix.ext fun i j => KC.conj_ofK _
  funext i
  rw [P_apply, P_apply, kip_trace, kip_trace, Q_spin, conjTranspose_mul, conjTranspose_mul,
    ← h, conjTranspose_conjTranspose, ←Matrix.mul_assoc, trace_mul_comm _ (rot r)]
  simp only [Matrix.mul_assoc]

private theorem rot_orth (r : KS3) : (rot r)ᵀ * rot r = 1 := by
  have h : r.rotateᵀ * r.rotate = 1 := by
    refine Matrix.ext fun i j => ?_
    have e := r.rotate_dot (Pi.single i 1) (Pi.single j 1)
    simpa [Matrix.mul_apply, one_apply, mulVec_single_one, Pi.single_apply, dotProduct, eq_comm] using e
  let m := (algebraMap K KC).mapMatrix (m := Fin 3)
  change m (r.rotateᵀ) * m r.rotate = _
  rw [← map_mul, h, map_one]

theorem P_spin (r : KS3) (v : Sp) (A : Ten) :
    P (spin r v) (rot r * A * (rot r)ᵀ) = P v A := by
  rw [← P_pull]
  simp only [←Matrix.mul_assoc, rot_orth, Matrix.one_mul]
  rw [Matrix.mul_assoc, rot_orth, Matrix.mul_one]

private theorem atf_pull (r : KS3) (h : IsATF (KS2.rotate r n).1 A) :
    IsATF n.1 ((rot r)ᵀ * A * rot r) := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · rw [transpose_mul, transpose_mul, transpose_transpose, h.1.transpose, Matrix.mul_assoc]
  · rw [trace_mul_cycle, mul_eq_one_comm.mp (rot_orth _), Matrix.one_mul, h.1.trace]
  · have e : algebraMap K KC ∘ (KS2.rotate r n).1 =
        rot r *ᵥ (algebraMap K KC ∘ n.1) :=
      funext ((algebraMap K KC).map_mulVec r.rotate n.1)
    rw [←mulVec_mulVec, ←e, ←mulVec_mulVec, h.2, mulVec_zero]

/-! ### Completeness

Check the kernel of P is trivial by rotating back to the first axis.
-/

theorem north_ne : spNorth ≠ 0 := unit_ne dot_spNorth

theorem north_spinor : asSpin spNorth = arr2 1 0 := by
  funext i; fin_cases i <;>  ext <;> simp [spNorth,asSpin]

theorem north_dir : (dir spNorth).1 = Pi.single 0 1 := by
  let n : KS2 := ⟨Pi.single 0 1, by simp⟩
  suffices h : n = dir spNorth by rw [←h]
  apply eq_dir_of_spSigma north_ne
  rw [spSigma_eq]
  apply asSpin_injective
  rw [asSpin_spMat, north_spinor]
  simp [n, psigma, Fin.sum_univ_succ]
  funext i; fin_cases i <;>
    simp [pauli, mulVec, dotProduct, Fin.sum_univ_succ] <;> rfl

private theorem axis_ker (ha : IsATF (dir spNorth).1 A) (hp : P spNorth A = 0) :
    A = 0 := by
  have e : Q spNorth 0 =
      let w := arr3 0 1 KC.I
      Matrix.of fun i j => w i * w j := by
    change pol (asSpin spNorth) = _
    rw [north_spinor]
    simp [pol, spinOne_eq]
  have em : Q spNorth 1 = (Q spNorth 0).map conj := Q_rev _ 0
  have l := congrFun hp 0
  have r := congrFun hp 1
  rw [P_apply, em] at r
  simp [P_apply, e, kip_matrix, Fin.sum_univ_succ, kip_kc] at l r
  have symm (i j) : A i j = A j i := congrFun (congrFun ha.1.transpose j) i
  have col := ha.2
  rw [north_dir, show algebraMap K KC ∘ Pi.single (0:Fin 3) 1 =
    Pi.single 0 1 from funext fun i => by fin_cases i <;> simp,
    mulVec_single_one] at col
  have c (i) : A i 0 = 0 := congrFun col i
  have d (i) : A 0 i = 0 := (symm ..).trans (c i)
  rw [symm 2 1] at l r
  have tr := ha.1.trace
  simp [trace, Fin.sum_univ_succ, c] at tr
  have a : A 1 1 = 0 := by linear_combination l/4+r/4+tr/2
  rw [a, zero_add] at tr
  have b : KC.I * A 1 2 = 0 := by linear_combination r/4-l/4
  have b' := (mul_eq_zero.mp b).resolve_left KC.I_ne_zero
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp [a, b', tr, symm 2 1, c, d]

private theorem ker (hv : unitSpin v) (ha : IsATF (dir v).1 A) (hp : P v A = 0) :
    A = 0 := by
  obtain ⟨r,rfl⟩ : ∃ r, spin r spNorth = v := ⟨_, spin_spFrame ⟨v,hv⟩⟩
  rw [dir_spin r north_ne] at ha
  rw [← P_pull] at hp
  have e := axis_ker (atf_pull r ha) hp
  have e' := mul_eq_one_comm.mp (rot_orth r)
  calc
    A = rot r * ((rot r)ᵀ * A * rot r) * (rot r)ᵀ := by
      rw [←Matrix.mul_assoc (rot r), ←Matrix.mul_assoc (rot r), e',
        Matrix.one_mul, Matrix.mul_assoc, e', Matrix.mul_one]
    _ = 0 := by rw [e, mul_zero, zero_mul]

theorem synth_P (hv : unitSpin v) (ha : IsATF (dir v).1 A) :
    synth v (P v A) = A := by
  have h := locus_atf (dir v)
  have t := ATF_Q (unit_ne hv)
  apply sub_eq_zero.mp
  exact ker hv (h.sub (h.add (h.smul (t 0) _) (h.smul (t 1) _)) ha)
    (by rw [map_sub, P_synth hv, sub_self])

theorem kip_P (hv : unitSpin v) (ha : IsATF (dir v).1 A) (B : Ten) :
    kip A B = 4 * kip (P v A) (P v B) := by
  conv_lhs => rw [← synth_P hv ha, synth, kip_add_left, kip_smul_left, kip_smul_left]
  simp only [kip_pi, Fin.sum_univ_two, kip_kc, P_apply]
  ring

/-! ### Estimates and regularity -/

theorem price_unit (hv : unitSpin v) : Price 0 v := by
  rw [←price_pairZ_self, zero_add, pairZ_spIP, spIP_re, hv]
  exact .one

theorem price_Q (hv : unitSpin v) (i : Fin 2) : Price 0 (Q v i) := by
  have h : Price 0 (arms v i) := by
    fin_cases i
    · exact price_unit hv
    · exact price_unit (unit_antip hv)
  exact (Diamond.price_pol (free_asSpin.price h)).mono (by norm_num)

theorem four_cost : ExactPrice 0 (4 : K) := by
  simpa only [map_ofNat] using ExactPrice.real (by norm_num : (4:ℝ) ≠ 0)

theorem price_P (hv : unitSpin v) {p : ℝ} (ha : Price p A) : Price p (P v A) := by
  intro i
  rw [P_apply]
  have t : Low 0 (4 : KC) := by simpa using four_cost.ofK.low
  exact (((price_Q hv i).kip ha).div t).mono (by simp)

theorem price_of_P (hv : unitSpin v) (ha : IsATF (dir v).1 A)
    {p : ℝ} (h : Price p (P v A)) : Price p A := by
  rw [←synth_P hv ha]
  exact (((h.apply 0).smul (price_Q hv 0)).add
    ((h.apply 1).smul (price_Q hv 1))).mono (by simp)

variable {X R : Type} [Reps X R] {s : Set X}

theorem lifts_Q {v : X → Sp} (hv : LiftsOn v s) (i : Fin 2) :
    LiftsOn (fun t => Q (v t) i) s := by
  apply Diamond.lifts_pol
  apply free_asSpin.lifts
  fin_cases i
  · exact hv
  · exact hv.post lifts_antip

theorem lifts_P {v : X → Sp} {A : X → Ten} (hv : LiftsOn v s) (ha : LiftsOn A s) :
    LiftsOn (fun t => P (v t) (A t)) s := by
  apply LiftsOn.pi
  intro i
  simp only [P_apply, div_eq_mul_inv]
  exact ((lifts_Q hv i).kip ha).mul (.const _)

theorem arc_Q {v : K → Sp} (hv : Arc v) (i : Fin 2) :
    Arc (fun t => Q (v t) i) := by
  apply Diamond.arc_pol
  apply free_asSpin.arc
  fin_cases i
  · exact hv
  · exact kOrth_antip.free.arc hv

theorem arc_P {v : K → Sp} {A : K → Ten} (hv : Arc v) (ha : Arc A) :
    Arc (fun t => P (v t) (A t)) := by
  intro i
  change Arc (fun t => P (v t) (A t) i)
  simp only [P_apply, div_eq_mul_inv]
  exact ((arc_Q hv i).bilinear ha kipLinear).mul (.const _)

theorem arc_synth {v : K → Sp} {a : K → Doublet} (hv : Arc v) (ha : Arc a) :
    Arc (fun t => synth (v t) (a t)) :=
  ((ha.apply 0).smul' (arc_Q hv 0)).add ((ha.apply 1).smul' (arc_Q hv 1))

end

/-!
# Markings in retarded coordinates

`photo` records one projective copy in retarded time σ and longitude gauge.
In each squeezed cell:

* preserves information;
* maps MarkTube to (a blend of) ScreenTube;
* detects MarkTube on a single row.

Here and in the sequel the term front means the coarse time-support strip
of a marking; a tube is much narrower, both in time and angle, and with
prescribed carrier.
-/

section

open Matrix Set Filter KSpin ZoomCalc
open scoped ComplexConjugate

variable [Zoom]

variable {p U a : ℝ} {q u σ τ φ z : K} {r : KS3} {s s' : RayRow} {f g : WallFn}

/-! ## The photograph -/

def base (q : K) := q + K.pi/2

def clock (q u σ : K) := base q + u*σ

abbrev day (u σ : K) := |u*σ| ≤ K.pi/2

abbrev target (p : ℝ) (σ : K) := Price (-4*p) σ

structure Front (q u : K) (p : ℝ) (f : WallFn) : Prop where
  lifts : Lifts f
  periodic (t v) {k} : IntK k → f (t+2*K.pi*k,v) = f (t,v)
  parity (t v) : f (t+K.pi,-v) = -f (t,v)
  atf (x) : IsATF x.2.1 (f x)
  support {σ : K} {n} : day u σ → f (clock q u σ,n) ≠ 0 → target p σ

def shutter (u σ : K) : K := min 1 (max 0 (2 - (4/K.pi) * |u*σ|))

def weight (u σ : K) := shutter u σ * u^2

def photo (r : KS3) (q u : K) : WallFn →ₗ[KC] Film where
  toFun f y :=
    weight u y.1 • P (polarUnit r y.2.1 y.2.2) (f (clock q u y.1, lon r y.2.1 y.2.2))
  map_add' _ _ := funext fun y => by rw [Pi.add_apply, map_add, smul_add]; rfl
  map_smul' _ _ := funext fun y => by rw [Pi.smul_apply, map_smul, smul_comm]; rfl

theorem photo_apply (r : KS3) (q u : K) (f : WallFn) (σ φ z : K) :
    photo r q u f (σ,φ,z) = weight u σ • P (polarUnit r φ z) (f (clock q u σ, lon r φ z)) :=
  rfl

private theorem shutter_price (u σ : K) : Price 0 (shutter u σ) :=
  Price.one.of_abs_le (by
    rw [abs_one]
    exact abs_le.mpr
      ⟨(neg_nonpos.mpr zero_le_one).trans (le_min zero_le_one (le_max_left ..)), min_le_left ..⟩)

theorem day_of_weight (h : weight u σ ≠ 0) : day u σ := by
  by_contra hw
  have hn := (mul_ne_zero_iff.mp h).1
  apply hn
  have e : 2 - (4/K.pi)*|u*σ| ≤ 0 := by
    rw [div_mul_eq_mul_div, sub_nonpos, le_div_iff₀ K.pi_pos]
    linarith only [lt_of_not_ge hw]
  rw [shutter, max_eq_left e, min_eq_right zero_le_one]

theorem small_pi {x : K} (h : High 0 x) : |x| ≤ K.pi/4 := by
  have g : ExactPrice 0 (K.pi/4) := by
    simpa only [map_div₀, map_ofNat] using! ExactPrice.real
      (div_ne_zero Real.pi_ne_zero (by norm_num : (4:ℝ) ≠ 0))
  exact (h.abs_lt g.low).le.trans (abs_of_pos (div_pos K.pi_pos (by norm_num))).le

variable [PolarTheory]

theorem photo_ne (h : photo r q u f (σ,φ,z) ≠ 0) :
    day u σ ∧ f (clock q u σ, lon r φ z) ≠ 0 := by
  rw [photo_apply] at h
  exact ⟨day_of_weight fun e => h (by rw [e, zero_smul]), fun e => h (by rw [e, map_zero, smul_zero])⟩

theorem Front.photo_support (hf : Front q u p f) (h : photo r q u f (σ,φ,z) ≠ 0) :
    target p σ :=
  hf.support (photo_ne h).1 (photo_ne h).2

theorem lifts_weight {X R : Type} [Reps X R] {S : Set X} {u σ : X → K}
    (hu : LiftsOn u S) (h : LiftsOn σ S) : LiftsOn (fun t => weight (u t) (σ t)) S :=
  ((LiftsOn.const 1).min ((LiftsOn.const 0).max
    ((LiftsOn.const 2).sub ((LiftsOn.const _).mul (hu.mul h).abs)))).mul (hu.pow 2)

theorem lifts_lon (r : KS3) : Lifts (Function.uncurry (lon r)) :=
  ((LiftsOn.const r).pair (show Lifts (Function.uncurry KS2.longitude)
    from ⟨Function.uncurry S2.longitude, fun _ _ _ h => h.fst.longitude h.snd⟩)).post
    (show Lifts (Function.uncurry KS2.rotate) from ⟨Function.uncurry S2.rotate, fun _ _ _ h => h.fst.ks2_rotate h.snd⟩)

theorem lifts_photo (r : KS3) (q u : K) (hf : Lifts f) : Lifts (photo r q u f) := by
  apply LiftsOn.smul (lifts_weight (.const u) LiftsOn.id.fst)
  exact lifts_P (((LiftsOn.const r).pair (LiftsOn.id.snd.post lifts_lonSp)).post lifts_spin)
    ((((LiftsOn.const (base q)).add ((LiftsOn.const u).mul LiftsOn.id.fst)).pair
      (LiftsOn.id.snd.post (lifts_lon r))).post hf)

theorem periodic_photo (r : KS3) (q u : K) (f : WallFn) (σ φ z : K)
    {k : K} (hk : IntK k) : photo r q u f (σ,φ+2*K.pi*k,z) = photo r q u f (σ,φ,z) := by
  rw [photo_apply, photo_apply]
  have e : lon r (φ+2*K.pi*k) z = lon r φ z := by
    rw [lon, lon, mul_comm _ k, KS2.longitude_int _ _ hk]
  rw [e, polarUnit, lonSp_period _ _ hk, spin_phase, ← polarUnit]
  congr 1
  funext i
  rw [P_phase]
  have w : IntK ((winding i / 2)*k) := by
    apply IntK.mul _ hk
    have h := IntK.add (.one) (.one)
    fin_cases i
    · change IntK (-4/2)
      rw [show (-4/2:K) = -(1+1) by norm_num]; exact h.neg
    · change IntK (4/2)
      rw [show (4/2:K) = 1+1 by norm_num]; exact h
  rw [show winding i * (K.pi*k) = ((winding i / 2)*k) * (2*K.pi) by ring,
    KC.phase_int_mul_two_pi w, one_mul]

theorem lon_surj (r : KS3) (n : KS2) : ∃ φ z, lon r φ z = n := by
  obtain ⟨d,h⟩ := momUnit_spec n
  obtain ⟨pos,-,e⟩ := polarWitness_spec r (unit_ne h)
  rw [e, dir_phase] at d
  exact ⟨_,_, (dir_polarPt r pos _ _).symm.trans d⟩

variable [TT.KTheory] [InstallTheory] [WallMotionTheory]

namespace Cell

variable (c : Cell p U u)
include c

theorem to_day (h : target p σ) : day u σ :=
  (small_pi ((c.uprice.mul h).high (by linarith only [c.hp,c.big]))).trans
    (by linarith only [K.pi_pos])

theorem weight_eq (h : target p σ) : weight u σ = u^2 := by
  suffices e : shutter u σ = 1 by rw [weight,e,one_mul]
  apply min_eq_left
  apply le_trans _ (le_max_right _ _)
  rw [le_sub_comm, div_mul_eq_mul_div, div_le_iff₀ K.pi_pos]
  have t := small_pi ((c.uprice.mul h).high (by linarith only [c.hp,c.big]))
  linarith only [t]

theorem photo_day (hf : Front q u p f) (hd : day u σ) (r : KS3) (φ z : K) :
    photo r q u f (σ,φ,z) = u^2 • P (polarUnit r φ z) (f (clock q u σ,lon r φ z)) := by
  rw [photo_apply]
  by_cases h : f (clock q u σ,lon r φ z) = 0
  · rw [h, map_zero, smul_zero, smul_zero]
  rw [c.weight_eq (hf.support hd h)]

theorem read (hf : Front q u p f) (hd : day u σ) (r : KS3) (φ z : K) :
    synth (polarUnit r φ z) ((u^2)⁻¹ • photo r q u f (σ,φ,z)) =
      f (clock q u σ,lon r φ z) := by
  rw [c.photo_day hf hd, inv_smul_smul₀ (pow_ne_zero 2 c.nonzero)]
  apply synth_P (dot_polarUnit ..)
  rw [dir_polarUnit]; exact hf.atf _

theorem to_photo_ne (hf : Front q u p f) (hd : day u σ)
    (hn : f (clock q u σ,lon r φ z) ≠ 0) :
    photo r q u f (σ,φ,z) ≠ 0 := by
  intro h
  apply hn
  rw [← c.read hf hd, h]; simp [synth]

theorem photo_price (q : K) (r : KS3) (pf : Price a f) :
    Price (a+2*U) (photo r q u f) := by
  rintro ⟨σ,φ,z⟩
  rw [photo_apply, weight]
  exact (((shutter_price u σ).mul (c.uprice.pow 2)).smul
    (price_P (dot_polarUnit r φ z) (pf.apply _))).mono (by push_cast; linarith only)

end Cell

/-! ## Projective shifts -/

structure Fold (δ α b : K) : Prop where
  sin : K.sin δ = 0
  sign : b = 1 ∨ b = -1
  angle : α = 0 ∨ α = K.pi
  apply {p : ℝ} {q u : K} {f : WallFn} (hf : Front q u p f) (r : KS3) (t φ z : K) :
    f (t,lon r φ z) = b • f (t - δ, lon r (φ+α) (b*z))

private theorem fold_even {k : K} (h : IntK k) : Fold (2*K.pi*k) 0 1 where
  sin := by rw [mul_comm]; exact K.sin_int_mul_two_pi h
  sign := .inl rfl
  angle := .inl rfl
  apply hf r t φ z := by rw [one_smul,one_mul,add_zero, ← hf.periodic (t-_) _ h, sub_add_cancel]

private theorem fold_odd {k : K} (h : IntK k) : Fold (2*K.pi*k+K.pi) K.pi (-1) where
  sin := by rw [K.sin_add_pi, mul_comm _ k, K.sin_int_mul_two_pi h, neg_zero]
  sign := .inr rfl
  angle := .inr rfl
  apply hf r t φ z := by
    have e : lon r (φ+K.pi) (-z) = -lon r φ z := by
      rw [lon, KS2.longitude_neg]
      exact Subtype.ext (mulVec_neg (KS2.longitude φ z).1 r.rotate)
    rw [neg_one_smul, neg_one_mul, e, ← hf.parity, show - -lon r φ z = _ from Subtype.ext (neg_neg (lon r φ z).1),
      ←hf.periodic (_ + K.pi) _ h, ← sub_sub, sub_add_cancel,sub_add_cancel]

theorem fold_exists (x : K) : ∃ δ α b, Fold δ α b ∧ |x - δ| ≤ K.pi/2 := by
  obtain ⟨k,h,e⟩ := K.exists_reduce_two_pi (x-K.pi/2)
  rw [mul_comm k, abs_le] at e
  rcases le_total (x - 2*K.pi*k) (K.pi/2) with l|g
  · exact ⟨_,_,_,fold_even h,abs_le.mpr ⟨by linarith only [e.1],l⟩⟩
  · exact ⟨_,_,_,fold_odd h,abs_le.mpr ⟨by linarith only [g], by linarith only [e.2]⟩⟩

theorem Cell.fold (c : Cell p U u) (q t : K) :
    ∃ δ α b σ, Fold δ α b ∧ day u σ ∧ t - δ = clock q u σ := by
  obtain ⟨δ,α,b,h,w⟩ := fold_exists (t-base q)
  refine ⟨δ,α,b,(t-base q-δ)/u,h,?_,?_⟩ <;>
    simp only [day, clock, mul_div_cancel₀ _ c.nonzero]
  · exact w
  · ring

theorem Cell.photo_inj (c : Cell p U u) (hf : Front q u p f) (hg : Front q u p g)
    (h : photo r q u f = photo r q u g) :
    f = g := by
  funext ⟨t,n⟩
  obtain ⟨φ,z,rfl⟩ := lon_surj r n
  obtain ⟨δ,α,b,σ,F,d,e⟩ := c.fold q t
  rw [F.apply hf r t, F.apply hg r t, e, ←c.read hf d, ←c.read hg d, h]

/-! ## Support transfer -/

def strip (p : ℝ) (s : RayRow) (σ z : K) : Prop :=
  Price (-p) (s.F 0 * (σ - s.τ)) ∧ Price (-p) (s.F 0 * z)

theorem unangle (hs : RowGood p s) (h : Price (-p) (s.F 0 * z)) : High 0 z := by
  simpa [inv_mul_cancel_left₀ (hs.positive 0).ne'] using hs.lower.mul_price h

theorem strip.time (h : strip p s σ z) (hs : RowGood p s) : Price 0 σ := by
  simpa using (unangle hs h.1).price.add hs.time

theorem strip.target (h : strip p s σ z) (hs : RowGood p s) (hp : 0 < p) : target p σ :=
  (h.time hs).mono (by linarith only [hp])

def wallStrip (q u : K) (p : ℝ) (s : RayRow) (t z : K) : Prop :=
  Price (-p) (s.F 0 * K.sin (t - q - u*s.τ - K.pi/2) / u) ∧ Price (-p) (s.F 0 * z)

namespace Cell
variable (c : Cell p U u)
include c

/-- On our half interval the physical sine support forces the retarded strip.
First, the low price loss / high valuation of the center shift ensures
we are effectively in a smaller half interval. -/
theorem to_strip (hs : RowGood p s) (hd : day u σ)
    (h : wallStrip q u p s (clock q u σ) z) :
    strip p s σ z := by
  obtain ⟨m,b⟩ := h
  refine ⟨?_,b⟩
  rw [show clock q u σ - q - u*s.τ - K.pi/2 = u*σ-u*s.τ by unfold clock base; ring,
    mul_div_assoc] at m
  have Upos : 0 < U := by linarith only [c.big,c.hp]
  have t : Price U (u*s.τ) := by simpa using c.uprice.mul hs.time
  have mid : Price U (u*σ) := by
    apply Price.of_sin hd
    have d : Price U (K.sin (u*σ-u*s.τ)) := by
      simpa [mul_div_cancel₀ _ c.nonzero] using c.uprice.mul (unangle hs m).price
    simpa using d.sin_add t.sin_of
  have small : |u*σ-u*s.τ| ≤ K.pi/2 :=
    (small_pi ((mid.sub t).high Upos)).trans (by linarith only [K.pi_pos])
  obtain ⟨a,ha⟩ := exists_exact (hs.positive 0).ne'
  have m' := m.div ha.low
  rw [mul_div_cancel_left₀ _ (hs.positive 0).ne'] at m'
  have t' := c.uprice.mul m'
  rw [mul_div_cancel₀ _ c.nonzero] at t'
  have d' := (Price.of_sin small t').div c.exactPrice.low
  rw [←mul_sub,mul_div_cancel_left₀ _ c.nonzero] at d'
  exact (ha.price.mul d').mono (by linarith only)

theorem of_strip {δ α b t : K} (hs : RowGood p s) (F : Fold δ α b) (e : t-δ = clock q u σ)
    (h : strip p s σ (b*z)) :
    wallStrip q u p s t z := by
  obtain ⟨d,hz⟩ := h
  constructor
  · obtain ⟨a,ha⟩ := exists_exact (hs.positive 0).ne'
    have d' := d.div ha.low
    rw [mul_div_cancel_left₀ _ (hs.positive 0).ne'] at d'
    rw [sub_eq_iff_eq_add.mp e, show clock q u σ + δ - q - u*s.τ - K.pi/2 =
      u*(σ-s.τ)+δ by unfold clock base; ring]
    exact ((ha.price.mul ((c.uprice.mul d').sin_of.sin_add (by rw [F.sin]; exact .zero))).div
      c.exactPrice.low).mono (by linarith only)
  · rcases F.sign with rfl|rfl
    · rwa [one_mul] at hz
    · simpa using hz.neg

end Cell

/-! ## Hol transfer -/

def wave (s : RayRow) (φ : K) (y : Polar) :=
  KC.phase (s.F φ * y.1 - s.G φ * y.2.1)

def wallWave (s : RayRow) (u φ : K) (y : Polar) :=
  KC.phase ((s.F φ / u) * y.1 - s.G φ * y.2.1)

def box (p : ℝ) (u : K) (x : Polar) : Set Polar :=
  {y | High p ((y.1 - x.1) / u) ∧ High p (y.2 - x.2)}

variable {x y w : Polar}

private theorem lat_rel (hy : y ∈ box p 1 x) (hw : w ∈ box p 1 x) : High p (y.2-w.2) := by
  simpa using hy.2.sub hw.2

private theorem target_rel (hp : 0 < p) (hy : y ∈ box p 1 x)
    (hw : w ∈ box p 1 x) (t : target p w.1) :
    target p y.1 := by
  simpa [target] using ((hy.1.sub hw.1).price.mono (by linarith only [hp])).add t

theorem arc_polarUnit (hp : 0 < p) (r : KS3) {v : K → Polar} (av : Arc v)
    (mv : MapsTo v delta (box p 1 x)) (hw : w ∈ box p 1 x) (h : High 0 w.2.2) :
    Arc (fun t => polarUnit r (v t).2.1 (v t).2.2) := by
  have ht (t) (d : t ∈ delta) : High 0 (v t).2.2 := by
    have e : High p ((v t).2.2-w.2.2) := (lat_rel (mv d) hw).snd
    simpa using (e.mono hp.le).add h
  apply arc_spin (.const _)
  exact arc_lonSp av.snd.fst av.snd.snd
    (fun _ d => (lat_rel (mv d) (mv zero_mem_delta)).fst.mono hp.le)
    (fun _ d => KS2.equator_abs_lt_one (ht _ d)) (fun _ d => KS2.exact_round_inner (ht _ d))

/-- Wall tube tests on all tensor components. -/
def grid (q u : K) (p : ℝ) (s : RayRow) (f : WallFn) : Prop :=
  ∀ i j, WallTube q u p s (fun t n => f (t,n) i j)

def sector (r : KS3) (f : WallFn) (y : Polar) := f (y.1,lon r y.2.1 y.2.2)

theorem grid.lifts (hf : grid q u p s f) : Lifts f :=
  .matrix fun i j => (hf i j).lifts

theorem grid.hol (hf : grid q u p s f) (x : Polar) :
    Hol (fun y => wallWave s u x.2.1 y • sector s.r f y) (box p u x) :=
  fun _ av mv i j => (hf i j).hol x av mv

theorem open_grid (hf : MarkTube q u p s s' f) :
    Blend (grid q u p s) (grid q u p s') f := by
  choose g h hg hh e using hf.tube
  exact ⟨fun x => Matrix.of (fun i j => g i j x.1 x.2),
    fun x => Matrix.of (fun i j => h i j x.1 x.2),
    hg, hh, funext fun x => Matrix.ext fun i j => congrFun (congrFun (e i j) x.1) x.2⟩

abbrev Screen (p : ℝ) (s s' : RayRow) :=
  Blend (ScreenTube p s) (ScreenTube p s')

namespace Cell

variable (c : Cell p U u)
include c

theorem grid_strip (hs : RowGood p s) (hf : grid q u p s f)
    (hd : day u σ) (hn : f (clock q u σ, lon s.r φ z) ≠ 0) : strip p s σ z := by
  apply c.to_strip (q := q) hs hd
  by_contra hw
  apply hn
  exact Matrix.ext fun i j => of_not_not fun t => hw ((hf i j).support _ _ _ t)

theorem front_markTube (rr : RowPair p s s') (hf : MarkTube q u p s s' f) :
    Front q u p f := by
  obtain ⟨g,h,hg,hh,rfl⟩ := open_grid hf
  refine ⟨hg.lifts.add hh.lifts, hf.periodic, hf.parity, hf.atf, ?_⟩
  intro σ n hd hn
  obtain ⟨φ,z,rfl⟩ := lon_surj s.r n
  by_cases t : g (clock q u σ,lon s.r φ z) = 0
  · rw [Pi.add_apply, t, zero_add, rr.frame] at hn
    exact (c.grid_strip rr.snd hh hd hn).target rr.snd c.hp
  exact (c.grid_strip rr.fst hg hd t).target rr.fst c.hp

theorem photo_grid (hs : RowGood p s) (hf : grid q u p s f) :
    ScreenTube p s (photo s.r q u f) := by
  have supp (y : Polar) (hn : photo s.r q u f y ≠ 0) : strip p s y.1 y.2.2 :=
    c.grid_strip hs hf (photo_ne hn).1 (photo_ne hn).2
  refine ⟨lifts_photo _ _ _ hf.lifts, periodic_photo _ _ _ _, fun _ _ _ => supp _, ?_⟩
  intro x
  change Hol (fun y => wave s x.2.1 y • photo s.r q u f y) (box p 1 x)
  intro v av mv
  by_cases h : ∀ y ∈ box p 1 x, photo s.r q u f y = 0
  · exact (Arc.const 0).congr (fun _ d => by simp only [h _ (mv d),smul_zero])
  push Not at h
  obtain ⟨w,hw,hn⟩ := h
  have sw := supp w hn
  let m (y : Polar) : Polar := (clock q u y.1, y.2)
  have am : Arc (fun t => m (v t)) :=
    ((Arc.const _).add ((Arc.const u).mul av.fst)).pair av.snd
  have maps : MapsTo m (box p 1 x) (box p u (m x)) := by
    intro y hy
    refine ⟨?_,hy.2⟩
    change High _ ((clock q u _ - clock q u _)/u)
    rw [clock,clock,add_sub_add_left_eq_sub,←mul_sub,mul_div_cancel_left₀ _ c.nonzero]
    simpa using hy.1
  let a := KC.phase (-(s.F x.2.1/u * base q))
  have pre (y : Polar) : wave s x.2.1 y = a * wallWave s u (m x).2.1 (m y) := by
    simp only [wave,m,a,clock,wallWave, ← KC.phase_add]
    rw [mul_add, ←mul_assoc _ u, div_mul_cancel₀ _ c.nonzero]
    congr 1
    ring
  have b := arc_P (arc_polarUnit c.hp s.r av mv hw (unangle hs sw.2))
    (hf.hol (m x) am (maps.comp mv))
  apply ((Arc.const (u^2)).smul ((Arc.const a).smul' b)).congr
  intro t d
  dsimp only
  rw [show photo s.r q u f (v t) = _ from photo_apply _ _ _ _ (v t).1 (v t).2.1 (v t).2.2,
    c.weight_eq (target_rel c.hp (mv d) hw (sw.target hs c.hp)), map_smul, ← mul_smul a,
    pre, smul_comm]
  rfl

theorem photo_screen (rr : RowPair p s s') (hf : MarkTube q u p s s' f) :
    Screen p s s' (photo s.r q u f) := by
  obtain ⟨g,h,hg,hh,rfl⟩ := open_grid hf
  exact ⟨_,_,c.photo_grid rr.fst hg,c.photo_grid rr.snd hh, by rw [map_add,rr.frame]⟩

end Cell

/-! ### Converse, single row -/

def back (q u δ α b : K) (y : Polar) : Polar :=
  ((y.1-δ-base q)/u,y.2.1+α,b*y.2.2)

variable {δ α b : K}

private theorem back_clock (hu : u ≠ 0) :
    y.1 - δ = clock q u (back q u δ α b y).1 := by
  simp [clock,back,mul_div_cancel₀ _ hu]

private theorem back_box (F : Fold δ α b) :
    MapsTo (back q u δ α b) (box p u x) (box p 1 (back q u δ α b x)) := by
  intro y hy
  simp only [box, back, mem_ofPred_eq, div_one, ←sub_div, sub_sub_sub_cancel_right,
    Prod.mk_sub_mk, add_sub_add_right_eq_sub, ←mul_sub]
  refine ⟨hy.1, ?_⟩
  have hz : High p (y.2.2 - x.2.2) := hy.2.snd
  apply High.pair hy.2.fst
  rcases F.sign with rfl|rfl
  · rwa [one_mul]
  rw [neg_one_mul]
  exact hz.neg

private theorem back_wave (F : Fold δ α b) (hs : RowGood p s) (φ : K) (q u : K) :
    ∃ a, ∀ y, wallWave s u φ y =
      a * wave s (φ+α) (back q u δ α b y) := by
  have e : s.F (φ+α) = s.F φ ∧ s.G (φ+α) = s.G φ := by
    rcases F.angle with rfl|rfl
    · simp
    · rw [← mul_one K.pi, hs.periodF φ .one, hs.periodG φ .one]; exact ⟨rfl,rfl⟩
  refine ⟨KC.phase (s.F φ / u * (δ+base q) + s.G φ * α), fun y => ?_⟩
  simp only [wallWave,wave,back,e.1,e.2,←KC.phase_add]
  congr 1; ring

theorem synth_smul (v : Sp) (c : KC) (a : Doublet) :
    synth v (c • a) = c • synth v a := by
  simp only [synth, Pi.smul_apply, smul_eq_mul, mul_smul, smul_add]

namespace Cell

variable (c : Cell p U u)
include c

private theorem glimpse (hf : Front q u p f) (hs : ScreenTube p s (photo s.r q u f))
    (hn : sector s.r f y ≠ 0) :
    ∃ δ α b, Fold δ α b ∧
      strip p s (back q u δ α b y).1 (back q u δ α b y).2.2 := by
  obtain ⟨δ,α,b,σ,F,d,e⟩ := c.fold q y.1
  refine ⟨δ,α,b,F,?_⟩
  have v : (back q u δ α b y).1 = σ := by simp [back,e,clock,mul_div_cancel_left₀ _ c.nonzero]
  rw [v]
  rw [sector,F.apply hf,e] at hn
  exact hs.support σ (y.2.1+α) (b*y.2.2) (c.to_photo_ne hf d (fun h => hn (by rw [h, smul_zero])))

private theorem imprint (hf : Front q u p f) (F : Fold δ α b) (r : KS3)
    (hy : target p (back q u δ α b y).1) :
    sector r f y = b •
      synth (polarUnit r (back q u δ α b y).2.1 (back q u δ α b y).2.2)
        ((u^2)⁻¹ • photo r q u f (back q u δ α b y)) := by
  have e : y.1 - δ = clock q u (back q u δ α b y).1 := back_clock c.nonzero
  rw [sector,F.apply hf,e, ←c.read hf (c.to_day hy)]
  rfl

private theorem imprint_hol (hs : RowGood p s) (hf : Front q u p f)
    (h : ScreenTube p s (photo s.r q u f)) (x : Polar) :
    Hol (fun y => wallWave s u x.2.1 y • sector s.r f y) (box p u x) := by
  intro v av mv
  by_cases hh : ∀ y ∈ box p u x, sector s.r f y = 0
  · exact (Arc.const 0).congr (fun _ d => by simp only [hh _ (mv d), smul_zero])
  push Not at hh
  obtain ⟨w,hw,hn⟩ := hh
  obtain ⟨δ,α,b,F,g⟩ := c.glimpse hf h hn
  let m := back q u δ α b
  obtain ⟨a,e⟩ : ∃ a, ∀ y, wallWave s u x.2.1 y = a * wave s (m x).2.1 (m y) :=
    back_wave F hs _ _ _
  have am : Arc (fun t => m (v t)) :=
    (show Arc (fun t => ((v t).1-δ-base q)/u) from by
      simp only [div_eq_mul_inv]
      exact ((av.fst.sub (.const _)).sub (.const _)).mul (.const _)).pair
        ((av.snd.fst.add (.const _)).pair ((Arc.const b).mul av.snd.snd))
  have maps : MapsTo m (box p u x) (box p 1 (m x)) := back_box F
  have ah : Arc (fun t => wave s (m x).2.1 (m (v t)) • photo s.r q u f (m (v t))) :=
    h.hol (m x) am (maps.comp mv)
  have ap := arc_polarUnit c.hp s.r am (maps.comp mv) (maps hw) (unangle hs g.2)
  apply ((Arc.const b).smul (arc_synth ap ((Arc.const (u^2)⁻¹).smul
    ((Arc.const a).smul' ah)))).congr
  intro t d
  have tp := target_rel c.hp (maps (mv d)) (maps hw) (g.target hs c.hp)
  dsimp only
  rw [c.imprint hf F s.r tp, ← mul_smul a, ← e, smul_comm (u^2)⁻¹, synth_smul, smul_comm]

theorem grid_photo (hs : RowGood p s) (hf : Front q u p f)
    (h : ScreenTube p s (photo s.r q u f)) :
    grid q u p s f := by
  intro i j
  refine ⟨hf.lifts.entry i j, ?_, ?_⟩
  · intro t φ z hn
    have n : sector s.r f (t,φ,z) ≠ 0 := fun e => hn (congrArg (fun A : Ten => A i j) e)
    obtain ⟨δ,α,b,F,g⟩ := c.glimpse hf h n
    exact c.of_strip hs F (back_clock (y := (t,φ,z)) c.nonzero) g
  · intro x _ av mv
    exact (c.imprint_hol hs hf h x av mv).entry i j

end Cell
end

/-!
# Marking: rough front estimates and pairing

Direct and reflected squeeze give a coarse front bound, just from
the packet annulus and bandwidth, without ray-strip localization.
On this front the wall pairing is exactly the film pairing.
-/

open Matrix Set Filter KSpin ZoomCalc
open scoped ComplexConjugate

variable [Zoom]

variable {p U a : ℝ} {q u σ : K} {x : Rad} {f g : WallFn}

section

def plus (x : Rad) : WallOsc := fun z => x z 0

private theorem fan (hp : 0 < p) (nu : Narrow (100*p) U u) (hx : RadBand p x) :
    Diamond.Fan p U u (plus x) :=
  ⟨hp,nu.width,nu.pos,nu.exactPrice,hx.band.apply 0,fun z hn =>
    hx.annular z (fun hz => hn (congrFun hz 0))⟩

private theorem equator_neg (n : KS2) : -KS3.equator n = KS3.equator (-n) := by
  refine Subtype.ext (funext fun i => ?_)
  fin_cases i
  · rfl
  · rfl
  · rfl
  · exact neg_zero

variable [Diamond.ZoomAPI]

theorem mark_two (hu : 0 < u) (hx : ess x) (q t : K) (n : KS2) :
    mark q u x (t,n) = traceL n
      (Diamond.ray u (plus x) (t-q) (KS3.equator n) +
       Diamond.ray u (plus (rflip x)) (t-q) (KS3.equator (-n))) := by
  change traceL n (kGraviton (inst q u x) _) = _
  rw [Diamond.kGraviton_inst hu hx,equator_neg]
  rfl

private theorem ray_support (hp : 0 < p) (nu : Narrow (100*p) U u)
    (hx : RadBand p x) {n : KS2} (hd : day u σ)
    (hne : Diamond.ray u (plus x) (clock q u σ-q) (KS3.equator n) ≠ 0) :
    target p σ := by
  rw [←KS3.polar_pi_div_two] at hne
  have d := (fan hp nu hx).support hne
  have double {z : K} (h : Price (U-4*p) (K.sin (z/2))) : Price (U-4*p) (K.sin z) := by
    simpa only [add_halves] using h.sin_add h
  have s : Price (U-4*p) (K.sin (u*σ)) := by
    rcases d with d|d
    · rw [show u*σ = clock q u σ-q-K.pi/2 by unfold clock base; ring]
      exact double d
    · rw [show clock q u σ-q+K.pi/2 = u*σ+K.pi by unfold clock base; ring] at d
      simpa only [K.sin_add_pi,neg_neg] using (double d).neg
  have t := (Price.of_sin hd s).div nu.exactPrice.low
  rw [mul_div_cancel_left₀ _ nu.pos.ne'] at t
  exact t.mono (by linarith only)

private theorem ray_price (hp : 0 < p) (nu : Narrow (100*p) U u)
    (hx : RadBand p x) (px : Price a x) (t : K) (n : KS2) :
    Price (a-2*U-100*p) (Diamond.ray u (plus x) t (KS3.equator n)) := by
  have pp : Price a (plus x) := fun z => (px.apply z).apply 0
  have t' := (fan hp nu hx).price pp t (K.pi/2) n
  rw [KS3.polar_pi_div_two,K.sin_pi_div_two,abs_one] at t'
  have h : Low 0 (u+1) := ExactPrice.one.low.of_abs_le (by
    rw [abs_one]; exact (le_add_of_nonneg_left nu.pos.le).trans (le_abs_self _))
  have l := (nu.exactPrice.pow 2).low.mul h
  have v := l.inv.smul t'
  rw [inv_smul_smul₀ l.ne_zero] at v
  exact v.mono (by push_cast; linarith only)

variable [TubeTheory]

theorem mark_price (hp : 0 < p) (nu : Narrow (100*p) U u)
    (hx : RadBand p x) (px : Price a x) (q : K) :
    Price (a-2*U-100*p) (mark q u x) := by
  rintro ⟨t,n⟩
  obtain ⟨v,hv,rfl⟩ : ∃ v, unitSpin v ∧ dir v = n :=
    ⟨_,(momUnit_spec n).2,(momUnit_spec n).1⟩
  apply price_of_P hv (wall_atf ..)
  rw [mark_two nu.pos hx.ess, P_trace (unit_ne hv)]
  have k : Price 0 (2/3 : KC) := by
    simpa [map_ofNat] using (Price.real (2/3)).ofK
  exact (k.smul (price_P hv
    ((ray_price hp nu hx px _ _).add (ray_price hp nu (rflip_laws.rad hp.le hx)
      (rflip_laws.price px) _ _)))).mono (by simp)

variable [TT.KTheory] [InstallTheory] [WallMotionTheory]

theorem mark_smooth (hu : 0 < u) (hx : RadBand p x) (q : K) :
    SmoothZ (mark q u x) univ := by
  obtain ⟨r,h⟩ := exists_exact hu.ne'
  have b := (install q hu).band (le_max_right p 0) h ((hx.mono (le_max_left ..)).band)
  exact (TT.KTheory.regular_wall (by positivity) b).smoothZ

namespace Cell
variable (c : Cell p U u)
include c

theorem front_mark (hx : RadBand p x) (q : K) : Front q u p (mark q u x) := by
  have h := (install q c.pos).soft hx.ess.1
  refine {
    lifts := (mark_smooth c.pos hx q).liftsOn
    periodic := fun t n _ hk => TT.KTheory.periodic_wall h _ hk (t,n)
    parity := fun t n => TT.KTheory.projective_wall h (t,n)
    atf := wall_atf _
    support := ?_
  }
  have nu : Narrow (100*p) U u := c.mono (by linarith only [c.hp])
  intro σ n hd hn
  by_contra t
  have e (y : Rad) (hy : RadBand p y) (s : KS2) :
      Diamond.ray u (plus y) (clock q u σ-q) (KS3.equator s) = 0 :=
    of_not_not fun w => t (ray_support c.hp nu hy hd w)
  apply hn
  rw [mark_two c.pos hx.ess,e _ hx,e _ (rflip_laws.rad c.hp.le hx),add_zero,map_zero]

theorem mark_bound (hx : RadBand p x) (px : Price a x) (q : K) :
    Price (a-2*U-100*p) (mark q u x) :=
  mark_price c.hp (c.mono (by linarith only [c.hp])) hx px q

end Cell
end

/-! ## Pairing -/

variable [GenericTheory] [IntegrationTheory] [KAreaSym] [KAreaPolar]

def radius (u : K) := K.pi/2 / u
abbrev session (u : K) := boxZ (-(radius u)) (radius u)

private theorem ordered (hu : 0 < u) : -(radius u) ≤ radius u :=
  neg_le_self (div_nonneg (div_nonneg K.pi_pos.le zero_le_two) hu.le)

private theorem day_iff (hu : 0 < u) : day u σ ↔ σ ∈ (session u).set := by
  rw [day,session,boxZ_set_k,uIcc_of_le (ordered hu), mem_Icc, ←abs_le,
    radius,le_div_iff₀ hu,abs_mul,abs_of_pos hu,mul_comm]

private theorem on_day (hu : 0 < u) {w : K → KC} (l : Lifts w)
    (period : PeriodicAngle w) (short : ∀ t, w (t+K.pi) = w t) (q : K) :
    (∫ᶻ t in 0..2*K.pi, w t) = (2*u) • ∫ᶻ σ, w (clock q u σ) ∂session u := by
  have t := (boxZ_turn 0 period l).trans (boxZ_turn q period l).symm
  rw [zero_add] at t
  have r := boxZ_translate (a := q) (b := q+K.pi) (t := K.pi) (l.mono (subset_univ _))
  simp only [short] at r
  rw [t,two_mul,←add_assoc,←boxZ_add_k (b := q+K.pi) (l.mono (subset_univ _)), ←r]
  let v (x : K) := w (x+base q)
  have lv : Lifts v := (LiftsOn.id.add (.const _)).post l
  have m := boxZ_scale (c := u) (a := -(radius u)) (b := radius u) (lv.mono (subset_univ _))
  have b : u * radius u = K.pi/2 := mul_div_cancel₀ _ hu.ne'
  simp [b,v] at m
  have n := boxZ_translate (t := base q) (a := -(K.pi/2)) (b := K.pi/2) (l.mono (subset_univ _))
  rw [show -(K.pi/2)+base q = q by unfold base; ring,
    show K.pi/2+base q = q+K.pi by unfold base; ring] at n
  rw [←n,←m,mul_smul,two_smul]
  simp only [clock,session, add_comm (base q)]
  rw [show Nat.card (Cart.Index K) = 1 by change Nat.card Unit = _; simp,pow_one]

variable [PolarTheory]

private theorem on_lon {w : KS2 → KC} (l : Lifts w) (r : KS3) :
    (∫ᶻ n, w n ∂kArea2) =
      ∫ᶻ φ in 0..2*K.pi, ∫ᶻ z in -1..1, w (lon r φ z) := by
  have lr : Lifts (KS2.rotate r) := by
    obtain ⟨v,h⟩ := show Lifts (fun _ : KS2 => r) from .const r
    exact ⟨fun n => S2.rotate (v n) n, fun _ e _ d => (h e d).ks2_rotate d⟩
  rw [←kArea2_rotate r l,kArea2_longitude (lr.post l)]
  symm
  exact integralZ_swap_finite (((lifts_lon r).post l).mono (subset_univ _))

variable [TT.KTheory] [InstallTheory] [WallMotionTheory]

theorem Cell.pair [KAreaRender] (c : Cell p U u) (hf : Front q u p f) (hg : Front q u p g) (r : KS3) :
    u^3 • wwip f g = (8 : K) • filmIP (photo r q u f) (photo r q u g) := by
  let h (t : K) (n : KS2) := kip (f (t,n)) (g (t,n))
  let w (t : K) := ∫ᶻ n, h t n ∂kArea2
  have lh : Lifts (Function.uncurry h) := hf.lifts.kip hg.lifts
  have lw : Lifts w := .integralZ_finite (lh.mono (subset_univ _))
  have period : PeriodicAngle w := by
    intro t k hk
    apply integralZ_congr
    intro n _
    simp only [h,hf.periodic _ _ hk,hg.periodic _ _ hk]
  have short (t) : w (t+K.pi) = w t := by
    have ls : Lifts (h (t+K.pi)) := ((LiftsOn.const _).pair .id).post lh
    unfold w; rw [←kArea_neg ls]
    apply integralZ_congr
    intro n _
    simp [h,hf.parity,hg.parity]
  let v (t : K) (n : KS2) := h (clock q u t) n
  have lv : Lifts (Function.uncurry v) :=
    (((LiftsOn.const _).add ((LiftsOn.const u).mul LiftsOn.id.fst)).pair LiftsOn.id.snd).post lh
  have swap : (∫ᶻ t, w (clock q u t) ∂session u) =
      ∫ᶻ n, (∫ᶻ t, v t n ∂session u) ∂kArea2 :=
    integralZ_swap_finite (lv.mono (subset_univ _))
  have ls : Lifts (fun n => ∫ᶻ t, v t n ∂session u) :=
    .integralZ_finite ((LiftsOn.id.snd.pair LiftsOn.id.fst).post lv)
  change u^3 • integralZ _ w = _
  rw [on_day c.pos lw period short q,swap,on_lon ls r,←mul_smul,filmIP,
    ←integralZ_smul, ←integralZ_smul]
  apply integralZ_congr
  intro φ _
  dsimp only
  rw [←integralZ_smul, ←integralZ_smul]
  apply integralZ_congr
  intro z _
  let F (t : K) := kip (photo r q u f (t,φ,z)) (photo r q u g (t,φ,z))
  have cut : integralZ volumeZ F = integralZ (session u) F := by
    apply volumeZ_eq_boxZ
    · exact (LiftsOn.id.pair (.const _)).post ((lifts_photo r q u hf.lifts).kip
        (lifts_photo r q u hg.lifts))
    · exact fun _ => ordered c.pos
    · intro t hn
      have nn : photo r q u f (t,φ,z) ≠ 0 := fun e => hn (by simp [F,e])
      exact (day_iff c.pos).mp (photo_ne nn).1
  change _ = (8:K) • integralZ volumeZ F
  dsimp only
  rw [cut,←integralZ_smul,←integralZ_smul]
  apply integralZ_congr
  intro t d
  have hd := (day_iff c.pos).mpr d
  have atf : IsATF (dir (polarUnit r φ z)).1 (f (clock q u t,lon r φ z)) := by
    rw [dir_polarUnit]; exact hf.atf _
  dsimp only [v,h,F]
  rw [c.photo_day hf hd,c.photo_day hg hd, kip_real_left,kip_real_right,
    kip_P (dot_polarUnit ..) atf, show ∀ a : KC, 4*a = (4:K) • a from
      fun _ => by rw [Algebra.smul_def,map_ofNat], ←mul_smul,←mul_smul,←mul_smul]
  congr 1
  ring

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.Wall
