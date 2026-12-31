module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Edge.Scroll
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.AFEdgeThroughBox
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WavePackKCorePhaseSpace

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ZMove

/-!
# Shutter on a dyad

Dyad analysis for the determinant terms: through and diagonal.
For these terms we can use a shutter of squared norm one: the phases
drop out, the shutter square averages to one (with the proper normalized
measure), and the two waves are concentrated in the blown up coordinates.
We use this trick also for total determinant mass. In particular
we obtain leg profiles with radial mass matching tile mass to working
precision.

* `Dyad.cell` and `Dyad.Good.shutter`: change of variables inserting
  the shutter in a product. `Chord.Good.shutter`: the corresponding
  formula for any phase-invariant multiplier of two spinors.
* `Dyad.Good.mass_match`: leading normalization.
* Motion, switching and angle changes.
* `Slot` geometry. A singular locus will be the zero of
  determinant or inner product. `Chord.drift` places the profile into
  local coordinates for that locus; see `Chord.Good.unfold_form`.
  Also bounds under motion of post data.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Edge

set_option autoImplicit false

noncomputable section
@[expose] public section

open scoped ZoomCalc.ZMove RealArith

open ZoomCalc Pack Set
open scoped ComplexConjugate

variable [Zoom]

variable {r m n q : ℝ} {ℓ s : K} {d : Dyad} {c : Chord}

/-- Dispatch linear inequalities of costs based on an EdgePitch. -/
scoped macro "epay " h:term:max : tactic =>
  `(tactic| rarith [EdgePitch.apart $h, EdgePitch.room $h, Pitch.nonneg (EdgePitch.toPitch $h)])

namespace EdgePitch

variable (h : EdgePitch r m n ℓ s)
include h

theorem mn : m ≤ n := by epay h
theorem n_pos : 0 < n := by epay h
theorem nn : 0 ≤ n := h.n_pos.le
theorem warpPitch : WarpPitch r n ℓ :=
  ⟨h.toPitch.move h.nn (by epay h), by epay h⟩
theorem warp [WarpTheory] : WarpLaw r n ℓ := h.warpPitch.law

theorem rad [DispatchTheory] {p : Post} (hp : p.Mild m) {u : Tile} (hu : Band n u)
    (i : Fin 2) : RadNice (p.vector ℓ i u) :=
  ⟨_, (DispatchTheory.postLaws h.warpPitch.toPitch (by epay h)).band
    (a := ⟨p, i, u⟩) ⟨hp.mono h.mn, hu⟩⟩

end EdgePitch

namespace Dyad

/-- Centered mass density for the shuttered pulse. Since it is
helicity independent we just use helicity zero. -/
def cell (d : Dyad) (ℓ : K) (x : Sp) : KC :=
  kip (d.p.blowup ℓ 0 kVac d.v x) (d.p.blowup ℓ 0 kVac d.u x)

def hit (d : Dyad) (ℓ : K) (x : Sp) : KC :=
  kip (d.bra ℓ x) (d.ket ℓ x)

theorem hit_miss (he : d.i ≠ d.j) (ℓ : K) (x : Sp) :
    d.hit ℓ x = 0 := by
  rw [hit, bra, ket, kip_pi]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases ki : k = d.i
  · simp [Post.vector, ki, he]
  · simp [Post.vector, ki]

def snap (d : Dyad) (ℓ θ : K) (x : Sp) : KC :=
  kip (d.p.shot ℓ 0 θ kVac d.v x) (d.p.shot ℓ 0 θ kVac d.u x)

def land (d : Dyad) (ℓ : K) (x : Sp) : Sp := ℓ⁻¹ • d.p.Z + x

lemma kip_phase (a b : KC) (θ : K) :
    kip (KC.phase θ * a) (KC.phase θ * b) = kip a b := by
  rw [kip_kc, kip_kc, map_mul, mul_mul_mul_comm]
  simp [← KC.phase_add]

theorem cell_eq (d : Dyad) (ℓ : K) (x : Sp) :
    d.cell ℓ x = (2*K.pi/ℓ^2)^2 • d.snap ℓ 0 (d.land ℓ x) := by
  rw [cell, Post.blowup, Post.blowup, kip_real_left, kip_real_right,
    kip_phase, smul_smul, ← sq]; rfl

namespace Good

variable (hd : d.Good m n) (h : EdgePitch r m n ℓ s)
include hd h

theorem ket [DispatchTheory] : RadNice (d.ket ℓ) :=
  h.rad hd.mild hd.band_u _

theorem bra [DispatchTheory] : RadNice (d.bra ℓ) :=
  h.rad hd.mild hd.band_v _

theorem hit_ok [WarpTheory] (he : d.i = d.j) (x : Sp) :
    d.hit ℓ x = kip (d.p.ray ℓ 0 d.v x) (d.p.ray ℓ 0 d.u x) := by
  simp only [hit, Dyad.bra, Dyad.ket, Post.vector, he, kip_pi]
  rw [Finset.sum_eq_single d.j, Pi.single_eq_same, Pi.single_eq_same]
  · rw [(h.warp.ray (hd.mild.mono h.mn) d.j hd.band_u).helicity 0,
      (h.warp.ray (hd.mild.mono h.mn) d.j hd.band_v).helicity 0, kip_phase]
  · intro i _ hi; simp [hi]
  · simp

variable [RotateTheory] [WarpTheory]

lemma shot_u : d.p.ShotLaw r n ℓ 0 kVac d.u :=
  h.warp.shot (hd.mild.mono h.mn) _ (band_kVac.mono h.nn h.nn) hd.band_u

lemma shot_v : d.p.ShotLaw r n ℓ 0 kVac d.v :=
  h.warp.shot (hd.mild.mono h.mn) _ (band_kVac.mono h.nn h.nn) hd.band_v

theorem cell : Band (10000*n) (d.cell ℓ) := by
  unfold Dyad.cell
  simp only [kip_kc]
  exact (hd.shot_v h).band_blowup.conj.mul (hd.shot_u h).band_blowup

theorem snap_phase (θ : K) (x : Sp) :
    d.snap ℓ θ (KSpin.phase θ x) = d.snap ℓ 0 x := by
  have u := (hd.shot_u h).phase θ 0 x
  have v := (hd.shot_v h).phase θ 0 x
  rw [zero_add] at u v
  unfold snap
  rw [u,v,kip_phase]

theorem snap_avg (he : d.i = d.j) (x : Sp) :
    (∫ᶻ θ, d.snap ℓ θ x ∂circleZ) = (ℓ/(2*K.pi)) • d.hit ℓ x := by
  let v : Taper := fun z => kip (kVac z) (kVac z)
  have hb : Band n v := by
    simp only [v, kip_kc]
    exact (band_kVac.conj.mul band_kVac).mono h.nn h.nn
  have hv : integralZ volumeZ v = 1 := kip2_kVac
  have e (θ : K) : d.snap ℓ θ x = kip (d.p.ray ℓ 0 d.v x) (d.p.shot ℓ 0 θ v d.u x) := by
    simp only [snap, Post.shot, Pi.mul_apply, Post.shutter, v, kip_kc, map_mul]
    ring
  simp_rw [e]
  rw [← kip_integralZ_right, (h.warp.shot (hd.mild.mono h.mn) _ hb hd.band_u).avg,
    hv, one_mul, kip_real_right, hd.hit_ok h he]

omit hd in
lemma lifts_screen {p : K → Post} (hp : Lifts p) (hp' : ∀ t, (p t).Mild m)
    {θ : K → K} (ht : Lifts θ) {u : Tile} (hu : Band n u) :
    Lifts (fun z : K × Sp => (p z.1).shot ℓ 0 (θ z.1) kVac u z.2) := by
  have g := h.warp.lifts_shot hp (fun t _ => (hp' t).mono h.mn) 0 ht
    (v := fun _ => kVac)
    (LiftsOn.id.snd.post (band_kVac (A := K)).lifts : LiftsOn (fun z : K × K => kVac z.2) _)
    (fun _ _ => band_kVac.mono h.nn h.nn)
    (u := fun _ => u)
    (LiftsOn.id.snd.post hu.lifts : LiftsOn (fun z : K × PatchDom => u z.2) _) (fun _ _ => hu)
  rwa [univ_prod_univ] at g

theorem lifts_snap : Lifts (Function.uncurry (d.snap ℓ)) :=
  (lifts_screen h (.const _) (fun _ => hd.mild) .id hd.band_v).kip
    (lifts_screen h (.const _) (fun _ => hd.mild) .id hd.band_u)

theorem tight_snap (θ : K) : Tight (r+10000*n) (d.snap ℓ θ) := by
  unfold snap; simp only [kip_kc]
  exact (Tight.band ((hd.shot_u h).band θ)).mul ((hd.shot_v h).band θ).lifts.conj

variable [GenericTheory] [IntegrationTheory]

theorem shutter [LinChangeTheory] (he : d.i = d.j)
    {f : Sp → KC} (hf : Lifts f) (hp : ∀ θ x, f (KSpin.phase θ x) = f x) :
    (∫ᶻ x, f x * d.hit ℓ x) =
      (ℓ^3/(2*K.pi)) • (∫ᶻ x, f (d.land ℓ x) * d.cell ℓ x) := by
  have int θ := ((hd.tight_snap h θ).mul hf).integrable
  have phase θ :
      (∫ᶻ x, f x * d.snap ℓ θ x) = ∫ᶻ x, f x * d.snap ℓ 0 x := by
    rw [← (kOrth_phase θ).integralZ_comp (int θ)]
    simp_rw [hp, hd.snap_phase h]
  have avg :
      (ℓ/(2*K.pi)) • (∫ᶻ x, f x * d.hit ℓ x) = ∫ᶻ x, f x * d.snap ℓ 0 x := by
    simp_rw [← integralZ_smul, ← mul_smul_comm, ← hd.snap_avg h he,
      ← integralZ_const_mul_c]
    rw [← swap_vol]
    · simp_rw [phase]
      exact circleZ_const _
    · exact ((LiftsOn.id.snd.post hf).mul (hd.lifts_snap h)).restrict _
    · exact fun θ _ => ((hd.tight_snap h θ).mul hf).support
  simp_rw [d.cell_eq, mul_smul_comm, integralZ_smul, land, add_comm (ℓ⁻¹ • d.p.Z)]
  rw [volumeZ_translate _ (int 0), ← avg, smul_smul, smul_smul]
  convert (one_smul K _).symm using 2
  field_simp [h.pos.ne', K.pi_ne_zero]

end Good
end Dyad

namespace Chord

def cells (c : Chord) (ℓ : K) (z : Duo) : KC :=
  c.x.cell ℓ z.1 * c.y.cell ℓ z.2

def land (c : Chord) (ℓ : K) (z : Duo) : Duo :=
  (c.x.land ℓ z.1, c.y.land ℓ z.2)

theorem lifts_land (c : Chord) (ℓ : K) : Lifts (c.land ℓ) :=
  ((LiftsOn.const _).add LiftsOn.id.fst).pair ((LiftsOn.const _).add LiftsOn.id.snd)

theorem miss (he : ¬ c.Matched) (a : Duo → K) (ℓ : K) :
    c.box (duoBox a) ℓ = 0 := by
  rw [box, duoBox_eq]
  change (2*K.pi/ℓ)^2 • (∫ᶻ z, a z • (c.x.hit ℓ z.1 * c.y.hit ℓ z.2)) = 0
  by_cases hx : c.x.i = c.x.j
  · have hy : c.y.i ≠ c.y.j := fun e => he ⟨hx,e⟩
    simp [Dyad.hit_miss hy]
  · simp [Dyad.hit_miss hx]

namespace Good

variable (hc : c.Good m n) (h : EdgePitch r m n ℓ s) [RotateTheory] [WarpTheory]
include hc h

theorem cells : Band (10000*n) (c.cells ℓ) := by
  have x := hc.x.cell h
  have y := hc.y.cell h
  exact x.tensor y (LinearMap.mul K KC)

variable [DispatchTheory] [GenericTheory] [IntegrationTheory] [LinChangeTheory]

theorem shutter (he : c.Matched) {a : Duo → K} (ha : Lifts a)
    (hp : ∀ θ θ' x y, a (KSpin.phase θ x, KSpin.phase θ' y) = a (x,y)) :
    c.box (duoBox a) ℓ = ∫ᶻ z, (ℓ^4 * a (c.land ℓ z)) • c.cells ℓ z := by
  let F x := ∫ᶻ y, (a (x, c.y.land ℓ y) : KC) * c.y.cell ℓ y
  have l : Lifts F := by
    refine lifts_vol ?_ fun x _ y hy => (hc.y.cell h).support y (right_ne_zero_of_mul hy)
    have l := (((LiftsOn.id.fst.pair ((LiftsOn.const (ℓ⁻¹ • c.y.p.Z)).add LiftsOn.id.snd)).post
      ha).ofK : Lifts (fun z : Duo => (a (z.1, c.y.land ℓ z.2) : KC)))
    exact (l.mul (LiftsOn.id.snd.post (hc.y.cell h).lifts)).restrict _
  have p θ x : F (KSpin.phase θ x) = F x := by
    have e y := hp θ 0 x y
    simp only [KSpin.phase_zero] at e
    simp only [F, e]
  have ey x : (∫ᶻ y, (a (x,y) : KC) * c.y.hit ℓ y) = (ℓ^3/(2*K.pi)) • F x := by
    apply hc.y.shutter h he.2 (((LiftsOn.const x).pair .id).post ha).ofK
    intro θ y; simp [show a (x,KSpin.phase θ y) = a (x,y) by simpa using hp 0 θ x y]
  have e x y :
      DuoBox.data a (c.x.ket ℓ) (c.y.ket ℓ) (c.x.bra ℓ) (c.y.bra ℓ) (x,y) =
        (a (x,y) : KC) * c.y.hit ℓ y * c.x.hit ℓ x := by
    simp only [DuoBox.data, KC.smul_def, Dyad.hit]
    rw [mul_assoc, mul_comm (kip _ _)]
  rw [box, DuoBox.dup ha (hc.x.ket h) (hc.y.ket h) (hc.x.bra h) (hc.y.bra h)]
  simp_rw [e, integralZ_mul_const_c, ey, smul_mul_assoc, integralZ_smul]
  rw [hc.x.shutter h he.1 l p, smul_smul, smul_smul,
    show (2*K.pi/ℓ)^2 * (ℓ^3/(2*K.pi)) * (ℓ^3/(2*K.pi)) = ℓ^4 by
      field_simp [h.pos.ne', K.pi_ne_zero]]
  simp_rw [mul_smul, integralZ_smul]
  rw [volumeZ_prod ((Tight.band (hc.cells h)).smul ((c.lifts_land ℓ).post ha)).integrable]
  simp_rw [F, ← integralZ_mul_const_c, mul_assoc, mul_comm (c.y.cell ℓ _) (c.x.cell ℓ _)]
  simp only [KC.smul_def]; rfl

end Good
end Chord

/-! ## Cell normalization -/

lemma emit_mass [IntegrationTheory] [PhaseTheory]
    {p : Post} (hp : p.LA m)
    {v : Taper} (hv : SoftZ v) {u w : Tile} (hu : SoftZ u) (hw : SoftZ w)
    (he : SoftZ (p.emit v u)) (hf : SoftZ (p.emit v w)) :
    kip2 (p.emit v w) (p.emit v u) = kip2 v v * kip2 w u := by
  let V (a : Tile) (z : PatchPos) := v z.1 * a z.2
  have U : SoftZ (V u) := hv.tensor hu (LinearMap.mul K KC)
  have W : SoftZ (V w) := hv.tensor hw (LinearMap.mul K KC)
  have e (a b c d : KC) : kip (a*b) (c*d) = kip a c * kip b d := by
    simp only [kip_kc, map_mul]; rw [mul_mul_mul_comm]
  trans kip2 (V w) (V u)
  · rw [← he.integralZ_kwig hf, ← U.integralZ_kwig W,
      ← hp.integral (he.kwig hf).integrableZ]
    simp_rw [hp.kwig_emit hv hv hu hw, ← hv.kwig_tensor hv hu hw (· * ·) e]
    rfl
  unfold kip2
  rw [volumeZ_prod]
  · simp_rw [V, e, integralZ_const_mul_c, integralZ_mul_const_c]
  · simp only [kip_kc]
    exact (W.conj.mul U).integrableZ

theorem Tight.priceSp [IntegrationTheory] {f : Sp → KC} (hf : Tight m f)
    (hp : ∀ x, Price (-m) x → Price q (f x)) :
    Price (q-4*m) (∫ᶻ x, f x) := by
  have e : Nat.card (Cart.Index Sp) = 4 := by
    change Nat.card ((_ : Fin 4) × Unit) = 4; simp [Nat.card_eq_fintype_card]
  simpa only [e, Nat.cast_ofNat] using hf.price hp

theorem Tight.priceDuo [IntegrationTheory] {f : Duo → KC} (hf : Tight m f)
    (hp : ∀ x, Price (-m) x → Price q (f x)) :
    Price (q-8*m) (∫ᶻ x, f x) := by
  have e : Nat.card (Cart.Index Duo) = 8 := by
    change Nat.card (((_ : Fin 4) × Unit) ⊕ ((_ : Fin 4) × Unit)) = 8
    simp [Nat.card_eq_fintype_card]
  simpa only [e, Nat.cast_ofNat] using hf.price hp

lemma price_blowup [RotateTheory] (h : EdgePitch r m n ℓ s) {p : Post} {u : Tile}
    (hu : p.ShotLaw r n ℓ 0 kVac u) (hp : Price (-n) u) :
    Price (-11000*n) (p.blowup ℓ 0 kVac u) := by
  rw [← sub_add_cancel (p.blowup ℓ 0 kVac u) (p.emit kVac u)]
  exact ((hu.approx price_kVac hp).mono (by epay h)).add
    ((hu.price_emit price_kVac hp).mono (by rarith [h.nn]))

namespace Dyad.Good

variable [RotateTheory] [WarpTheory] (hd : d.Good m n) (h : EdgePitch r m n ℓ s)
include hd h

theorem cell_cost (x : Sp) : Price (-22000*n) (d.cell ℓ x) :=
  (((price_blowup h (hd.shot_v h) hd.price_v).apply x).kip
    ((price_blowup h (hd.shot_u h) hd.price_u).apply x)).mono (by rarith)

variable [IntegrationTheory]

theorem radial : Price (-62000*n) (∫ᶻ x, d.cell ℓ x) :=
  ((Tight.band (hd.cell h)).priceSp (fun _ _ => hd.cell_cost h _)).mono (by rarith)

theorem mass_match [PhaseTheory] :
    Price (r-10^5*n) ((∫ᶻ x, d.cell ℓ x) - d.mass) := by
  have hu := hd.shot_u h
  have hv := hd.shot_v h
  have e := emit_mass (WarpTheory.la h.nonneg hd.mild) band_kVac.softZ hd.band_u.softZ
    hd.band_v.softZ hu.band_emit.softZ hv.band_emit.softZ
  rw [kip2_kVac, one_mul] at e
  rw [Dyad.mass, ← e, kip2, ← integralZ_sub]
  simp only [kip_kc]
  refine (((Tight.band (hd.cell h)).sub
    (Tight.band (hv.band_emit.conj.mul hu.band_emit))).priceSp (q := r-22000*n) ?_).mono
    (by rarith [h.nn])
  intro x _
  simp only [Pi.sub_apply, Dyad.cell, kip_kc]
  refine Price.sub_trans (b := conj (d.p.blowup ℓ 0 kVac d.v x) * d.p.emit kVac d.u x) ?_ ?_
  · rw [← mul_sub]
    exact ((((price_blowup h hv hd.price_v).apply x).conj).mul
      ((hu.approx price_kVac hd.price_u).apply x)).mono (by rarith [h.nn])
  · rw [← sub_mul, ← map_sub]
    exact ((((hv.approx price_kVac hd.price_v).apply x).conj).mul
      ((hu.price_emit price_kVac hd.price_u).apply x)).mono (by rarith [h.nn])

theorem mass_cost [PhaseTheory] : Price (-62000*n) d.mass := by
  rw [← sub_sub_self (∫ᶻ x, d.cell ℓ x) d.mass]
  exact (hd.radial h).sub ((hd.mass_match h).mono (by epay h))

theorem radial_small [PhaseTheory] (hs : Price (r-n) d.mass) :
    Price (r-10^5*n) (∫ᶻ x, d.cell ℓ x) := by
  rw [← sub_add_cancel (∫ᶻ x, d.cell ℓ x) d.mass]
  exact (hd.mass_match h).add (hs.mono (by rarith [h.nn]))

end Dyad.Good

/-! ## Post motion -/

/-- Motion: a budget and an extra gain on increments along an arc. -/
structure Stir {X : Type} [Sub X] [Arcs X] [Prices X]
    (q r : ℝ) (a : K → X) : Prop where
  arc : Arc a
  price : ∀ t ∈ delta, Price r (a t)
  step : ∀ t ∈ delta, Price (q+r) (a t - a 0)

namespace Stir

theorem mono {X : Type} [Sub X] [Arcs X] [Prices X] {a : K → X}
    (ha : Stir q r a) (h : n ≤ r) : Stir q n a :=
  ⟨ha.arc, fun t ht => (ha.price t ht).mono h,
    fun t ht => (ha.step t ht).mono (by gcongr)⟩

variable {X A B : Type}
  [AddCommGroup X] [Module K X] [Prices X] [Arcs X] [Cart X]
  [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]

theorem const {x : X} (hx : Price r x) : Stir q r (fun _ : K => x) :=
  ⟨.const _, fun _ _ => hx, fun _ _ => by rw [sub_self]; exact .zero⟩

theorem add {a b : K → X} (ha : Stir q r a) (hb : Stir q r b) :
    Stir q r (fun t => a t + b t) :=
  ⟨ha.arc.add hb.arc, fun t ht => (ha.price t ht).add (hb.price t ht),
    fun t ht => by rw [add_sub_add_comm]; exact (ha.step t ht).add (hb.step t ht)⟩

theorem twin {a : K → A} {b : K → B} {f : A → B → X}
    (ha : Stir q r a) (hb : Stir q n b) (hf : FreeBil f) :
    Stir q (r+n) (fun t => f (a t) (b t)) :=
  ⟨hf.arc ha.arc hb.arc, fun t ht => hf.price (ha.price t ht) (hb.price t ht),
    fun t ht => hf.price_sub (ha.price _ zero_mem_delta) (hb.price _ ht) (ha.step _ ht)
      (hb.step _ ht) (by rw [add_assoc]) (by rarith)⟩

theorem smul {a : K → K} {b : K → X}
    (ha : Stir q r a) (hb : Stir q n b) : Stir q (r+n) (fun t => a t • b t) :=
  ha.twin hb (f := (· • ·)) ⟨add_smul, smul_add, fun _ _ _ => mul_smul ..,
    fun _ _ _ => smul_comm .., fun hx hy => hx.smul hy⟩

theorem mul {a b : K → K} (ha : Stir q r a) (hb : Stir q n b) :
    Stir q (r+n) (fun t => a t * b t) := ha.smul hb

theorem inverse [ArcTheory] {a : K → K} (ha : Stir q r a)
    (hl : ∀ t ∈ delta, Low n (a t))
    (hq : n ≤ q+r) (h₁ : m ≤ -n) (h₂ : m ≤ r-2*n) :
    Stir q m (fun t => (a t)⁻¹) := by
  refine ⟨ha.arc.inv_of_price_sub (fun t ht => (ha.step t ht).mono hq) (hl _ zero_mem_delta),
    fun t ht => (hl t ht).inv.mono h₁, ?_⟩
  intro t ht
  rw [inv_sub_inv (hl t ht).ne_zero (hl 0 zero_mem_delta).ne_zero]
  exact ((ha.step t ht).sub_symm.div ((hl t ht).mul (hl 0 zero_mem_delta))).mono
    (by rarith [h₂])

end Stir

theorem lon_equator (α : K) :
    lonSp α 0 = arr4 (K.cos (α/2)) (K.sin (α/2)) 0 0 := by
  norm_num [lonSp]

theorem price_lon (α : K) : Price 0 (lonSp α 0) := by
  rw [lon_equator]; intro i; fin_cases i
  exact Price.cos _
  exact Price.sin _
  exact Price.zero
  exact Price.zero

theorem lifts_lon : Lifts (fun t => lonSp t 0) := by
  simp_rw [lon_equator]
  have l : Lifts (fun t : K => t/2) := by zmove
  apply LiftsOn.pi; intro i; fin_cases i
  exact l.cos
  exact l.sin
  exact .const _
  exact .const _

theorem stir_V [ElemTheory] {p : K → Post} (hp : Post.Move p q) (hq : 0 ≤ q) :
    Stir q 0 (fun t => (p t).V) := by
  have d t (ht : t ∈ delta) : Price q ((p t).α/2 - (p 0).α/2) := by
    rw [← sub_div]
    exact ((hp.angle t ht).price.div lowTwo).mono (by simp)
  have b t ht := (d t ht).mono hq
  have al : Arc (fun t => lonSp (p t).α 0) := by
    simp_rw [lon_equator]
    have l : Arc (fun t => (p t).α/2) := by zmove [hp.arc.2.1]
    intro i; fin_cases i
    exact l.cos b
    exact l.sin b
    exact .const _
    exact .const _
  refine ⟨arc_spin hp.arc.1.1 al, fun t _ => (kOrth_spin _).price_iff.mpr (price_lon _),
    fun t ht => price_sub_spin ((hp.frm t ht).price) (price_lon _) ?_⟩
  rw [add_zero, lon_equator, lon_equator]
  intro i; fin_cases i
  exact (d t ht).cos_sub
  exact (d t ht).sin_sub
  all_goals change Price q ((0 : K)-0); rw [sub_zero]; exact .zero

theorem stir_freq [ElemTheory] {p : K → Post} (hp : Post.Move p q)
    (hf : ∀ t ∈ delta, (p t).Mild m) (hq : m ≤ q) :
    Stir q (-m/2) (fun t => K.sqrt (p t).f) := by
  have f := (hf 0 zero_mem_delta).freq
  refine ⟨hp.arc.2.2.sqrt f.low (fun t ht => (hp.freq t ht).price.mono hq),
    fun t ht => (hf t ht).freq.price.sqrt, ?_⟩
  intro t ht
  have g := (hf t ht).freq
  have l : Low (m/2) (K.sqrt (p t).f + K.sqrt (p 0).f) := by
    intro hi
    refine (f.low.sqrt f.pos.le) (hi.of_abs_le ?_)
    rw [abs_of_nonneg (K.sqrt_nonneg _)]
    exact le_trans (le_add_of_nonneg_left (K.sqrt_nonneg _)) (le_abs_self _)
  have eq : K.sqrt (p t).f - K.sqrt (p 0).f =
      ((p t).f - (p 0).f) / (K.sqrt (p t).f + K.sqrt (p 0).f) := by
    rw [eq_div_iff l.ne_zero, mul_comm, ← sq_sub_sq, K.sq_sqrt g.pos.le, K.sq_sqrt f.pos.le]
  rw [eq]
  exact ((hp.freq t ht).price.div l).mono (by rarith)

theorem stir_Z [ElemTheory] {p : K → Post} (hp : Post.Move p q)
    (hf : ∀ t ∈ delta, (p t).Mild m) (hq : m ≤ q) (hm : 0 ≤ m) :
    Stir q (-m) (fun t => (p t).Z) :=
  (((Stir.const (Price.ofNat 2)).mul (stir_freq hp hf hq)).smul
    (stir_V hp (hm.trans hq))).mono (by rarith [hm])
theorem price_Z (hm : 0 ≤ m) {p : Post} (hp : p.Mild m) : Price (-m) p.Z :=
  (((Price.ofNat 2).mul hp.freq.price.sqrt).smul
    ((kOrth_spin _).price_iff.mpr (price_lon _))).mono (by rarith [hm])

theorem move_mono {p : K → Post} (hp : Post.Move p n) (h : q ≤ n) : Post.Move p q :=
  ⟨hp.arc, fun t ht => (hp.frm t ht).mono h, fun t ht => (hp.time t ht).mono h,
    fun t ht => (hp.radius t ht).mono h, fun t ht => (hp.angle t ht).mono h,
    fun t ht => (hp.freq t ht).mono h⟩

theorem Dyad.Motion.decrease {e : K → Dyad} (he : Dyad.Motion e n) (h : q ≤ n) :
    Dyad.Motion e q := { he with move := move_mono he.move h }

theorem Chord.Motion.decrease {e : K → Chord} (he : Chord.Motion e n) (h : q ≤ n) :
    Chord.Motion e q := ⟨he.x.decrease h, he.y.decrease h⟩

theorem Dyad.Motion.arc_cell [RotateTheory] [WarpTheory]
    {e : K → Dyad} (he : Dyad.Motion e (10000*n))
    (hg : ∀ t ∈ delta, (e t).Good m n) (h : EdgePitch r m n ℓ s) (x : Sp) :
    Arc (fun t => (e t).cell ℓ x) := by
  simp only [Dyad.cell, kip_kc]
  have v : Band n (kVac : Taper) := band_kVac.mono h.nn h.nn
  have f t ht := (hg t ht).mild.mono h.mn
  have a := (h.warp.arc_blowup he.move f 0 (.const _) (fun _ _ => v) he.arc_v
    (fun t ht => (hg t ht).band_v)).apply x
  have b := (h.warp.arc_blowup he.move f 0 (.const _) (fun _ _ => v) he.arc_u
    (fun t ht => (hg t ht).band_u)).apply x
  exact Arc.mul ⟨by simpa using a.1, by simpa using a.2.neg⟩ b

/-! ## Changing angle and switching -/

namespace Chord

theorem Good.on_set (hc : c.Good m n) (t : K) : (c.set t).Good m n :=
  ⟨⟨⟨hc.x.mild.valid, hc.x.mild.freq⟩, hc.x.band_u, hc.x.band_v, hc.x.price_u, hc.x.price_v⟩,
    hc.y, hc.frame⟩

theorem Good.on_switch (hc : c.Good m n) (i j : Fin 2) : (c.switch i j).Good m n :=
  ⟨⟨hc.x.mild, hc.x.band_u, hc.x.band_v, hc.x.price_u, hc.x.price_v⟩,
    ⟨hc.y.mild, hc.y.band_u, hc.y.band_v, hc.y.price_u, hc.y.price_v⟩, hc.frame⟩

@[simp] theorem angle_set (c : Chord) (t : K) : (c.set t).θ = t := add_sub_cancel_right _ _

theorem Matched.on_set (hc : c.Matched) (t : K) : (c.set t).Matched := hc

theorem matched_switch (c : Chord) (i j : Fin 2) : (c.switch i j).Matched := ⟨rfl,rfl⟩

theorem motion_set (c : Chord) {a : K → K} (ha : Arc a)
    (hs : ∀ t ∈ delta, High q (a t - a 0)) : Motion (fun t => c.set (a t)) q := by
  have z {B : Type} [AddCommGroup B] [Prices B] [PriceGroup B] (b : B) :
      High q (b-b) := by rw [sub_self]; exact .zero
  constructor
  · refine ⟨?_, fun _ _ => rfl, fun _ _ => rfl, .const _, .const _⟩
    refine ⟨⟨.const _,ha.add (.const _),.const _⟩, ?_, ?_, ?_, ?_, ?_⟩
    all_goals intro t ht; try exact z _
    simpa [set] using hs t ht
  · change Dyad.Motion (fun _ => c.y) q
    refine ⟨?_, fun _ _ => rfl, fun _ _ => rfl, .const _, .const _⟩
    refine ⟨.const _, ?_, ?_, ?_, ?_, ?_⟩ <;> exact fun t _ => z _

theorem lifts_Zx (c : Chord) : Lifts (fun t => (c.set t).x.p.Z) := by
  have l : Lifts (fun t : K => lonSp (t+c.y.p.α) 0) :=
    (LiftsOn.id.add (.const _)).post lifts_lon
  exact (LiftsOn.const (2*K.sqrt c.x.p.f)).smul ((kOrth_spin c.x.p.L.frm).free.lifts l)

theorem Good.lifts_cells (hc : c.Good m n) (h : EdgePitch r m n ℓ s)
    [RotateTheory] [WarpTheory] :
    Lifts (fun z : K × Duo => (c.set z.1).cells ℓ z.2) := by
  have p : Lifts (fun t => (c.set t).x.p) := liftsOn_post_iff.mpr
    ⟨.const _,.add .id (.const _),.const _⟩
  have mp t := (hc.on_set t).x.mild
  have l : Lifts (fun z : K × Duo => (z.1,(c.set z.1).x.land ℓ z.2.1)) :=
    LiftsOn.id.fst.pair (((LiftsOn.const _).smul (LiftsOn.id.fst.post c.lifts_Zx)).add
      LiftsOn.id.snd.fst)
  refine LiftsOn.mul ?_ (LiftsOn.id.snd.snd.post (hc.y.cell h).lifts)
  simp_rw [Dyad.cell_eq]
  exact (LiftsOn.const _).smul
    ((l.post (Dyad.Good.lifts_screen h p mp (.const 0) hc.x.band_v)).kip
      (l.post (Dyad.Good.lifts_screen h p mp (.const 0) hc.x.band_u)))

/-- A deck shift of the longitude leaves the actual vector unchanged. -/
theorem periodic_vector (c : Chord) (ℓ : K) (j : Fin 2) (u : Tile) :
    PeriodicAngle (fun t => (c.set t).x.p.vector ℓ j u) := by
  intro t k hk
  have e ψ : (c.set (t+2*K.pi*k)).x.p.tick ℓ ψ = (c.set t).x.p.tick ℓ ψ := by
    simp only [Post.tick, set]
    rw [add_right_comm, ← sub_sub, periodicAngle_wrapAngle.sub_period _ hk]
  unfold Post.vector Post.ray Post.wave
  simp_rw [e]
  rfl

theorem periodic_box (c : Chord) (F : Rad → Rad → Rad → Rad → KC) (ℓ : K) :
    PeriodicAngle (fun t => (c.set t).box F ℓ) := by
  intro t k hk
  exact congrArg₂
    (fun v w => (2*K.pi/ℓ)^2 • F v (c.y.ket ℓ) w (c.y.bra ℓ))
    (c.periodic_vector ℓ c.x.i c.x.u t hk)
    (c.periodic_vector ℓ c.x.j c.x.v t hk)

end Chord

/-! ## The two spinor forms -/

inductive Slot where
  | det  -- determinant
  | graze -- inner product (grazing at antipodes)

namespace Slot

def form : Slot → Sp → Sp → KC
  | det => fun x y => spdet y x
  | graze => fun x y => spIP y x

def focus : Slot → K → K
  | det => fun θ => 2*K.sin (θ/2)
  | graze => fun θ => 2*K.cos (θ/2)

theorem focus_price (i : Slot) (θ : K) : Price 0 (i.focus θ) := by
  cases i
  · simpa [focus] using (Price.ofNat 2).mul (Price.sin (θ/2))
  · simpa [focus] using (Price.ofNat 2).mul (Price.cos (θ/2))

theorem free : ∀ i, FreeBil (form i)
  | det => free_spdet.symm
  | graze => free_spIP.symm

theorem lon_spin (i : Slot) (α β : K) (r : KS3) :
    i.form (spin r (lonSp α 0)) (spin r (lonSp β 0)) = KC.ofK (i.focus (α-β)/2) := by
  have e t : KSpin.asSpin (lonSp t 0) =
      ![KC.ofK (K.cos (t/2)), KC.ofK (K.sin (t/2))] := by
    rw [lon_equator]
    ext j <;> fin_cases j <;> simp [KSpin.asSpin]
  cases i
  · simp only [form, focus]
    rw [spdet_spin, spdet, e, e, sub_div, K.sin_sub]
    simp; ring
  · simp only [form, focus]
    rw [spIP_spin, spIP, e, e, sub_div, K.cos_sub]
    simp [dotProduct, Fin.sum_univ_two]; ring

lemma ip_energy (z : Sp) : spIP z z = KC.ofK (4*erg z) := by
  rw [spIP_self, erg_eq, show 4 * (pairZ z z / 4) = pairZ z z by ring]
  simp [pairZ_pi, dotProduct]

theorem erg_Z {p : Post} (hp : p.Mild m) : erg p.Z = p.f := by
  have v := graze.lon_spin p.α p.α p.L.frm
  have e : graze.form p.V p.V = 1 := by simpa [Post.V, focus] using v
  have f : graze.form p.Z p.Z = KC.ofK (4 * erg p.Z) := ip_energy _
  conv_lhs at f =>
    rw [Post.Z, graze.free.smul_left, graze.free.smul_right, e, smul_smul, ← sq,
      mul_pow, K.sq_sqrt hp.freq.pos.le, KC.smul_def, mul_one]
  have t := congrArg KC.re f
  simp only [KC.ofK_re] at t
  linear_combination -t/4

theorem spread (i : Slot) (w : Sp) :
    ∃ x : Sp, (∀ p, Price p w → Price p x) ∧
      ∀ a : KC, i.form (spC a x) w = (4*erg w) • a := by
  cases i
  · refine ⟨-(antip w), ?_, fun a => ?_⟩
    · exact fun _ hw => (kOrth_antip.free.price hw).neg
    · simp only [form]
      rw [spdet_spC_right, spdet_eq, free_spIP.neg_right, neg_neg, ip_energy, erg_antip,
        KC.smul_def, mul_comm]
  · refine ⟨w, fun _ h => h, fun a => ?_⟩
    simp only [form]
    rw [spIP_spC_right, ip_energy, KC.smul_def, mul_comm]

end Slot

namespace Chord

def mark (c : Chord) := 2*K.sqrt c.ff

def coreX (c : Chord) := c.x.p.Z
def coreY (c : Chord) := c.y.p.Z
def siteX (c : Chord) (ℓ : K) (x : Sp) := c.coreX + ℓ • x
def siteY (c : Chord) (ℓ : K) (x : Sp) := c.coreY + ℓ • x

def site (c : Chord) (ℓ : K) (z : Duo) := (c.siteX ℓ z.1, c.siteY ℓ z.2)

/-- First-order coordinate with the cross term retained. -/
def drift (c : Chord) (ℓ : K) (i : Slot) (z : Duo) : Y :=
  c.mark⁻¹ • xy (i.form z.1 (c.siteY ℓ z.2) + i.form c.coreX z.2)

def tip (c : Chord) (ℓ : K) (z : Duo) : K := detSq (c.site ℓ z)/2

def gauze (c : Chord) (ℓ : K) (z : Duo) : KC := c.tip ℓ z • c.cells ℓ z

def formAt (c : Chord) (ℓ : K) (i : Slot) (z : Duo) :=
  i.form (c.siteX ℓ z.1) (c.siteY ℓ z.2)

theorem site_land (c : Chord) (h : ℓ ≠ 0) (z : Duo) :
    c.site ℓ z = ℓ • c.land ℓ z := by
  simp [site,siteX,siteY,coreX,coreY,land,Dyad.land,smul_add,h]

namespace Good

variable (hc : c.Good m n)
include hc

theorem fx : Freq m c.x.p.f := hc.x.mild.freq
theorem fy : Freq m c.y.p.f := hc.y.mild.freq

theorem ff_freq : Freq (2*m) c.ff :=
  ⟨mul_pos hc.fx.pos hc.fy.pos,
    (hc.fx.price.mul hc.fy.price).mono (by rarith),
    (hc.fx.low.mul hc.fy.low).mono (by rarith)⟩

theorem mark_freq : Freq m c.mark :=
  ⟨mul_pos (by norm_num) (K.sqrt_pos.mpr hc.ff_freq.pos),
    ((Price.ofNat 2).mul hc.ff_freq.price.sqrt).mono (by rarith),
    (lowTwo.mul (hc.ff_freq.low.sqrt hc.ff_freq.pos.le)).mono (by rarith)⟩

theorem mark_sq : c.mark^2 = 4*c.ff := by
  rw [mark, mul_pow, K.sq_sqrt hc.ff_freq.pos.le]; norm_num

theorem mark_mul :
    c.mark = 2 * (K.sqrt c.x.p.f * K.sqrt c.y.p.f) := by
  rw [mark, ff, K.sqrt_mul hc.fx.pos.le]

theorem wt_price : Price (-(2*m)) c.wt :=
  (hc.ff_freq.price.mul (Price.one.sub (Price.cos _))).mono (by rarith)

theorem form (i : Slot) :
    i.form c.coreX c.coreY = c.mark • KC.ofK (i.focus c.θ) := by
  rw [coreX, coreY, Post.Z, Post.Z, i.free.smul_left, i.free.smul_right,
    Post.V, Post.V, hc.frame, i.lon_spin, hc.mark_mul, θ]
  simp [KC.smul_def]; ring

theorem unfold_form (ℓ : K) (i : Slot) (z : Duo) :
    c.formAt ℓ i z = c.mark • xc (pole (i.focus c.θ) + ℓ • c.drift ℓ i z) := by
  rw [map_add, xc_pole, smul_add, ← hc.form, drift, map_smul, map_smul, xc_xy,
    smul_comm c.mark ℓ, smul_inv_smul₀ hc.mark_freq.pos.ne', smul_add,
    ← i.free.smul_right ℓ c.coreX, ← i.free.smul_left, formAt,
    siteX, i.free.add_left, add_comm (i.form (ℓ • z.1) _), ← add_assoc,
    ← i.free.add_right]
  rfl

end Good

open Edge.Slot

theorem tip_eq (c : Chord) (ℓ : K) (z : Duo) :
    c.tip ℓ z = (c.formAt ℓ det z).normSq / 8 := by
  simp only [tip, detSq, site, formAt, form]
  rw [spdet_swap, KC.normSq_neg]
  ring

theorem Good.tip_zero (hc : c.Good m n) (ℓ : K) :
    c.tip ℓ 0 = c.wt := by
  rw [tip_eq, formAt]
  simp only [Prod.fst_zero, Prod.snd_zero, siteX, siteY, smul_zero, add_zero, hc.form]
  have cos : K.cos c.θ = 1 - 2 * K.sin (c.θ/2)^2 := by
    have e := K.cos_two_mul (c.θ/2)
    rw [show 2*(c.θ/2) = c.θ by ring] at e
    linear_combination e + K.sin_sq_add_cos_sq (c.θ/2)
  simp only [KC.smul_def, ← KC.ofK_mul, KC.normSq_ofK, focus, mul_pow, wt, cos, hc.mark_sq]
  ring

/-! ## Bounds under motion -/

lemma xy_free : FreeLin xy where
  add := map_add xy
  smul := map_smul xy
  price hx := by
    intro i; fin_cases i
    exact hx.re
    exact hx.im

namespace Motion
open scoped ZoomCalc.ZMove.Side

variable [ElemTheory] {e : K → Chord} (he : Motion e q)
  (hg : ∀ t ∈ delta, (e t).Good m n)
include he hg

theorem stir_mark (hq : m ≤ q) : Stir q (-m) (fun t => (e t).mark) := by
  have x := stir_freq he.x.move (fun t ht => (hg t ht).x.mild) hq
  have y := stir_freq he.y.move (fun t ht => (hg t ht).y.mild) hq
  have w := ((Stir.const (Price.ofNat 2)).mul (x.mul y)).mono (show -m ≤ _ by rarith)
  refine ⟨w.arc.congr (fun t ht => (hg t ht).mark_mul.symm), fun t ht =>
    (hg t ht).mark_freq.price, ?_⟩
  intro t ht
  rw [(hg t ht).mark_mul, (hg _ zero_mem_delta).mark_mul]
  exact w.step t ht

theorem coreY_stir (hq : m ≤ q) (hm : 0 ≤ m) : Stir q (-m) (fun t => (e t).coreY) :=
  stir_Z he.y.move (fun t ht => (hg t ht).y.mild) hq hm

theorem coreX_stir (hq : m ≤ q) (hm : 0 ≤ m) : Stir q (-m) (fun t => (e t).coreX) :=
  stir_Z he.x.move (fun t ht => (hg t ht).x.mild) hq hm

theorem arc_tip (hq : m ≤ q) (hm : 0 ≤ m) (ℓ : K) (z : Duo) :
    Arc (fun t => (e t).tip ℓ z) := by
  have x := (he.coreX_stir hg hq hm).arc
  have y := (he.coreY_stir hg hq hm).arc
  unfold tip site siteX siteY
  zmove [x,y,hol_detSq]
  zside

theorem stir_drift [ArcTheory] (h : EdgePitch r m n ℓ s) (hq : 2*m ≤ q)
    (i : Slot) {z : Duo} (hz : Price (-(10000*n)) z) :
    Stir q (-11000*n) (fun t => (e t).drift ℓ i z) := by
  have a : m ≤ q := by rarith [hq,h.nonneg]
  have v := (he.stir_mark hg a).inverse (fun t ht => (hg t ht).mark_freq.low)
    (by rarith [hq]) (m := -3*m) (by rarith [h.nonneg]) (by rarith)
  have w : Stir q (-m) (fun t => (e t).siteY ℓ z.2) :=
    (he.coreY_stir hg a h.nonneg).add (Stir.const ((h.price.price.smul hz.snd).mono (by epay h)))
  have x := (Stir.const hz.fst).twin w (i.free.post xy_free)
  have y := (he.coreX_stir hg a h.nonneg).twin (.const hz.snd) (i.free.post xy_free)
  unfold drift
  simp_rw [map_add xy]
  exact (v.smul (x.add (y.mono (by rarith)))).mono (by epay h)

end Motion

namespace Good

variable (hc : c.Good m n) (h : EdgePitch r m n ℓ s)
include hc h

theorem siteX_price {x : Sp} (hx : Price (-(10000*n)) x) : Price (-m) (c.siteX ℓ x) :=
  (price_Z h.nonneg hc.x.mild).add ((h.price.price.smul hx).mono (by epay h))

theorem siteY_price {x : Sp} (hx : Price (-(10000*n)) x) : Price (-m) (c.siteY ℓ x) :=
  (price_Z h.nonneg hc.y.mild).add ((h.price.price.smul hx).mono (by epay h))

theorem drift_price (i : Slot) {z : Duo} (hz : Price (-(10000*n)) z) :
    Price (-11000*n) (c.drift ℓ i z) := by
  have x := i.free.price hz.fst (hc.siteY_price h hz.snd)
  have y := i.free.price (price_Z h.nonneg hc.x.mild) hz.snd
  exact (hc.mark_freq.low.inv.smul (xy_free.price (x.add (y.mono (by rarith))))).mono
    (by epay h)

theorem tip_price {z : Duo} (hz : Price (-(10000*n)) z) : Price (-(4*m)) (c.tip ℓ z) :=
  ((price_detSq (v := c.site ℓ z) ⟨hc.siteX_price h hz.fst, hc.siteY_price h hz.snd⟩).div
    lowTwo).mono (by rarith)

end Good

end Chord

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Edge
