module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.RawVac.Stroke
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Soft.Log

/-!
# Integral calculus

The volume functional on waveforms (meridional integral of the zero
mode) is intended for thinly supported inputs. For convenience
we extend linearly to all waveforms via a cutoff around the ring,
with support at a very slightly coarser price. For charges on the ring
we also have a potential (log field), returned in the same ring
of waveforms.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.RawVac.R

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped Band

open ZoomCalc
open scoped Matrix ComplexConjugate
open Filter

variable [Request] [Design] [Block]

section
open scoped Tempo

abbrev echoTime : ℝ := 1.999*τVal

/-- Cutoff factor. -/
def curtain (Z : KV 2) : K :=
  min 1 (max 0 (2 - |mon (-echoTime) * Luma.gap Z|))

variable {Z : KV 2}

lemma curtain_price (Z) : Price 0 (curtain Z) := by
  refine Price.of_abs_le (.one (A := K)) ?_
  simpa using abs_le.mpr (show -1 ≤ curtain Z ∧ curtain Z ≤ 1 from
    ⟨le_min (by norm_num) (le_max_of_le_left (by norm_num)), min_le_left ..⟩)

lemma curtain_in (h : Luma.Ring Z) : curtain Z = 1 := by
  have d : |mon (-echoTime) * Luma.gap Z| < 1 := by
    simpa using (((Price.mon _).mul (Zone.ring.mp h)).high
      (show (0 : ℝ) < -echoTime + 2*τVal by tune_time)).abs_lt ExactPrice.one.low
  exact min_eq_left (le_max_of_le_right (by linarith only [d]))

lemma curtain_out (h : curtain Z ≠ 0) : Price echoTime (Luma.gap Z) := by
  have d : |mon (-echoTime) * Luma.gap Z| ≤ |2| := by
    norm_num
    by_contra! b
    exact h (by simp [curtain, max_eq_left (sub_nonpos.mpr b.le)])
  have p := (Price.mon echoTime).mul (Price.of_abs_le (.ofNat 2) d)
  rwa [add_zero, ← mul_assoc, ← mon_add, add_neg_cancel, mon_zero, one_mul] at p

lemma lifts_gap : Lifts Luma.gap :=
  (LiftsOn.sum (fun i _ => (.mul (LiftsOn.id.apply i) (LiftsOn.id.apply i)))).sub (.const _)

lemma lifts_curtain : Lifts curtain :=
  (LiftsOn.const _).min ((LiftsOn.const _).max ((LiftsOn.const _).sub
    ((LiftsOn.const _).mul lifts_gap).abs))

variable [Radii.Spec]
variable {x y : R} {p : ℝ}

/-- Read with spectator phase frozen (at zero). -/
def leaf (x : R) (Z) := x Z 0

lemma Thin.ring (h : Thin x) (ne : leaf x Z ≠ 0) : Luma.Ring Z :=
  by_contra fun hz => ne (congrFun (h hz) _)

lemma Thin.bound (h : Thin x) : BoundSupportZ x.leaf :=
  ⟨0,fun _ n => Zone.price (Zone.ring_in (h.ring n))⟩

lemma Thin.lifts_leaf (h : Thin x) : Lifts x.leaf :=
  h.lifts.comp (LiftsOn.id.pair (.const _)) fun _ _ => trivial

lemma Thin.integrable [IntegrationTheory] (h : Thin x) :
    IntegrableZ x.leaf volumeZ :=
  integrableZ_volumeZ.mpr ⟨h.lifts_leaf, h.bound⟩

lemma Thin.gain [IntegrationTheory] [Soft.LogTheory] (h : Thin x) (hp : Price p x) :
    Soft.Pot.Gain x.leaf (p+2*τVal) (p+2*τVal) :=
  (Soft.pot_laws h.integrable).ring (fun _ => hp _ _) (by tune_time)
    fun _ ne => Zone.ring.mp (h.ring ne)

variable [Arts]

def read : R →ₗ[KC] (KV 2 → KC) where
  toFun := leaf
  map_add' _ _ := rfl
  map_smul' _ _ := funext fun _ => smul_apply ..

lemma read_mul (x y : R) : read (x*y) = read x * read y := rfl

variable [FourierTheory]

/-- Stationary component, cut off near the boundary of the collar. -/
def entry : R →ₗ[KC] (KV 2 → KC) :=
  (LinearMap.mul KC _ (fun Z => KC.ofK (curtain Z))).comp (read.comp (note 0))

lemma entry_apply (x : R) (Z) :
    entry x Z = KC.ofK (curtain Z) * note 0 x Z 0 := rfl

lemma entry_support (ne : entry x Z ≠ 0) : Price echoTime (Luma.gap Z) :=
  curtain_out fun h => ne (by simp [entry_apply,h])

lemma entry_eq (h : Thin (note 0 x)) : entry x = (note 0 x).leaf := by
  funext Z
  by_cases hz : Luma.Ring Z
  · simp [entry_apply,curtain_in hz,leaf]
  · simp [entry_apply,leaf,h hz]

lemma lifts_entry (x : R) : Lifts (entry x) := by
  refine LiftsOn.glue₂ (DetectOn.high lifts_gap τVal) (DetectOn.not_price lifts_gap echoTime)
    (fun _ _ => or_iff_not_imp_left.mpr fun h hp => h (hp.high (by tune_time))) ?_ ?_
  · exact (lifts_curtain.ofK.mono (Set.subset_univ _)).mul
      ((note 0 x).form.lifts.comp (LiftsOn.id.pair (.const _))
        (fun _ hz => ⟨hz.2.price,trivial⟩))
  · exact (LiftsOn.const _).congr fun _ hz => (by_contra (fun n => hz.2 (entry_support n))).symm

lemma integrable_entry [IntegrationTheory] (x : R) : IntegrableZ (entry x) volumeZ :=
  integrableZ_volumeZ.mpr ⟨lifts_entry x,
    ⟨0, fun _ n => Zone.price ((entry_support n).mono (by tune_time))⟩⟩

private def massCore : R →ₗ[KC] KC where
  toFun x := ∫ᶻ Z, entry x Z
  map_add' x y := by rw [map_add]; exact integralZ_add ..
  map_smul' a x := by
    rw [map_smul]
    exact (map_integralZ volumeZ (entry x) (a • (LinearMap.id : KC →ₗ[K] KC))).symm

private opaque massPack : {M // M = massCore} := ⟨massCore,rfl⟩

/-- Mean in phases, integral in meridian, intended on thin inputs. -/
@[no_expose] def mass : R →ₗ[KC] KC := massPack.val

lemma mass_apply (x : R) : mass x = ∫ᶻ Z, entry x Z := by
  rw [mass,massPack.property]; rfl

lemma mass_thin (h : Thin x) :
    mass x = ∫ᶻ Z, leaf (note 0 x) Z := by rw [mass_apply, entry_eq (h.note 0)]

lemma mass_leaf (h : Thin x) (g : Chord 0 x) :
    mass x = ∫ᶻ Z, leaf x Z := by rw [mass_thin h, g.self]

@[simp] lemma mass_average (x : R) : mass (note 0 x) = mass x := by
  simp only [mass_apply, entry_apply, (chord_note _ _).self]

lemma mass_note {k} (h : Chord k x) : mass (x * note (-k) y) = mass (x * y) := by
  rw [← mass_average (x * y), h.mul_note]
  simp

lemma mass_chord {k} (h : Chord k x) (ne : k ≠ 0) : mass x = 0 := by
  rw [← mass_average x, h.other ne.symm, map_zero]

lemma mass_c_mul (a : KC) (x : R) : mass (c a * x) = a * mass x :=
  mass.map_smul a x

private def mirror : KC →ₗ[K] KC where
  toFun := conj
  map_add' := map_add _
  map_smul' a b := by simp [KC.smul_def]

@[simp] lemma mass_cj (x : R) : mass (conj x) = conj (mass x) := by
  rw [mass_apply, mass_apply]
  refine Eq.trans ?_ (map_integralZ volumeZ (entry x) mirror).symm
  exact congrArg _ (funext fun Z =>
    show entry (conj x) Z = conj (entry x Z) from by simp [entry_apply,note_cj])

variable [IntegrationTheory]

@[tune_rule] lemma arc_mass {f : K → R} (h : Arc f) : Arc (fun t => mass (f t)) := by
  simp only [mass_apply]
  refine arc_integralZ (fun Z _ => ?_) (fun _ _ => integrable_entry _)
  simp only [entry_apply]
  exact (Arc.const _).mul (arc_note h 0 Z 0)

section
variable [Soft.LogTheory]

@[tune_rule] lemma price_mass (h : Price p x) : Price (p+echoTime) (mass x) := by
  rw [mass_apply]
  refine ((Soft.pot_laws (integrable_entry x)).ring (fun Z => ?_)
    (by tune_time) (fun _ => entry_support)).mass
  rw [entry_apply]
  simpa using (curtain_price Z).ofK.mul (price_note h 0 Z 0)

lemma Thin.price_mass (h : Thin x) (g : Price p x) : Price (p+2*τVal) (mass x) := by
  rw [mass_thin h]
  exact ((h.note 0).gain (price_note g 0)).mass

@[tune_rule +contrast] lemma contrast_mass (h : Price p (x-y)) :
    Price (p+echoTime) (mass x - mass y) := by rw [← map_sub]; exact price_mass h

end

variable [ElemTheory] [ArcTheory]

omit [IntegrationTheory] in
lemma Chord.has_leaf (h : Chord 0 x) (a v : KV 2 × KV 2) :
    HasDifZ x.raw a v (difZ x.leaf a.1 v.1) := by
  rw [show x.raw = fun b => x.leaf b.1 from funext fun _ => stationary.mp h _ _]
  exact HasDifZ.id.fst.comp (x.at_sheet _ _)

lemma Chord.leaf_stroke (h : Chord 0 x) (v) (Z) :
    leaf (R.stroke v x) Z = difZ x.leaf Z v.1 := by
  rw [leaf, stroke_apply]
  exact (h.has_leaf (Z,0) v).difZ

lemma mass_stroke (h : Thin x) (v) : mass (stroke v x) = 0 := by
  rw [mass_thin (h.stroke v), note_stroke]
  refine volumeZ_dif (v := v.1) (h.note 0).integrable
    ((h.note 0).stroke v).integrable fun Z => ?_
  rw [(chord_note _ _).leaf_stroke]
  exact ((note 0 x).at_sheet Z 0).hasDifZ _

lemma mass_dz (h : Thin x) (a) : mass (dz a x) = 0 := mass_stroke h _

lemma mass_ipp (h : Thin (x*y)) (a) :
    mass (x * dz a y) = -mass (dz a x * y) := by
  have e := mass_dz h a
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_comm y, map_add] at e
  exact eq_neg_of_add_eq_zero_left e

lemma mass_beat (x : R) (u) : mass (stroke (beat u) x) = 0 := by
  rw [← mass_average, note_stroke, (chord_note _ _).calm, map_zero]

end

section
open Soft

def face (v : Bool) : KV 2 →ₗ[K] KV 2 where
  toFun := turnM v
  map_add' _ _ := funext fun _ => by simp [turnM_apply, mul_add]
  map_smul' _ _ := funext fun _ => by simp [turnM_apply, mul_left_comm]

lemma face_length (v) (Z) : face v Z ⬝ᵥ face v Z = Z ⬝ᵥ Z :=
  sub_left_inj.mp (turn_gap v Z)

variable [LogTheory]

lemma pot_echo {v b : Bool} {f : KV 2 → KC} (hi : IntegrableZ f volumeZ)
    (h : ∀ Z, f (face v Z) = tone b * conj (f Z)) (Z) :
    pot f (face v Z) = tone b * conj (pot f Z) := by
  rw [← (pot_laws hi).orthogonal _ (face_length v), funext h]
  exact pot_map f ((tone b : KC) • mirror) _

variable [IntegrationTheory]

lemma flag_integral {v b : Bool} {f : KV 2 → KC} (hi : IntegrableZ f volumeZ)
    (h : ∀ Z, f (face v Z) = tone b * conj (f Z)) :
    Flag b (∫ᶻ Z, f Z) := by
  -- A quick way of seeing the orthogonal covariance of mass:
  -- mass is detectable as the defect under scaling of the potential.
  let t := K.real (Real.exp 1)
  have tn : t ≠ 0 := by simp [t]
  have it : IntegrableZ (fun Z => f (t • Z)) volumeZ := by
    obtain ⟨hl,p,hp⟩ := integrableZ_volumeZ.mp hi
    obtain ⟨q,hq⟩ := exists_price t⁻¹
    exact integrableZ_volumeZ.mpr ⟨hl.comp ((LiftsOn.const _).smul .id) (fun _ _ => trivial),
      q+p,fun Z ne => by simpa [tn] using hq.smul (hp _ ne)⟩
  have mt : Flag b (pot (fun Z => f (t • Z)) 0) := by
    simpa [Flag] using pot_echo (v := v) (b := b) it (fun Z => by rw [← map_smul, h]) 0
  have m : Flag b (pot f 0) := by simpa [Flag] using pot_echo hi h 0
  have g := (m.sub (mt.smul (t^2))).smul (2*K.pi)
  rw [(pot_laws hi).scale tn, smul_zero, sub_sub_cancel, show t.log = 1 by simp [t],
    one_div, smul_smul, mul_inv_cancel₀ (by zprice []), one_smul] at g
  exact g

variable [Radii.Spec] [Arts] [FourierTheory] {x : R} {v b : Bool}

omit [LogTheory] [IntegrationTheory] [Arts] [FourierTheory] in
lemma Echo.leaf (h : Echo v b x) (Z) :
    leaf x (face v Z) = tone b * conj (leaf x Z) := by
  have g := h Z 0
  rwa [show turnP v 0 = 0 by simp [turnP]] at g

lemma Echo.mass (h : Echo v b x) : Flag b (mass x) := by
  rw [mass_apply]
  refine flag_integral (v := v) (integrable_entry _) (fun Z => ?_)
  have e := h.average.leaf Z
  unfold R.leaf at e
  rw [entry_apply, entry_apply,e]
  change KC.ofK (curtain (turnM v Z)) * _ = _
  simp [curtain, mul_left_comm]

end

section
open Soft
/-! ## Preservation of sharp regularity under Newton potential -/

namespace Spiral
open Luma hiding angle

private def rotate (b : K) : KV 2 →ₗ[K] KV 2 where
  toFun Z := vec2 (b.cos * Z 0 - b.sin * Z 1) (b.sin * Z 0 + b.cos * Z 1)
  map_add' _ _ := by ext i; fin_cases i <;> simp <;> ring
  map_smul' _ _ := by ext i; fin_cases i <;> simp <;> ring

private lemma polar_eq (r θ b) : rotate b (polar r θ) = polar r (θ+b) := by
  ext i
  fin_cases i <;> simp [rotate, polar, K.sin_add, K.cos_add] <;> ring

private lemma size (b) (Z : KV 2) : rotate b Z ⬝ᵥ rotate b Z = Z ⬝ᵥ Z := by
  rw [← polar_angle Z, polar_eq, ← sq_radius, sq_radius_polar,
    ← sq_radius (polar _ _), sq_radius_polar]

private lemma lock (b) (Z : KV 2) : Ring (rotate b Z) ↔ Ring Z := by
  rw [Luma.Ring,gap,size]; rfl

variable [Radii.Spec] [Arts]
variable {x : R}

omit [Arts] in
private lemma regular (h : Thin x) (c : Chord 0 x) :
    RegularZ (2*τVal) x.leaf Set.univ where
  lifts := h.lifts_leaf.mono (Set.subset_univ _)
  hol Z _ := by
    change Hol _ (disc (2*τVal) Z)
    by_cases z : Ring Z
    · exact fun _ a m => (stationary.mp c).core 0 (Zone.curve (Zone.ring_in z) a m).1
    · refine (Hol.const 0).congr fun Y d => ?_
      exact (congrFun (h (fun y => z (Zone.ring_thick y (mem_disc.mp d).price.sub_symm))) 0).symm

omit [Arts]
variable [LogTheory] [IntegrationTheory]

private lemma radius_disc (h : Thin x) (c : Chord 0 x) {Z} (p : Price 0 Z) :
    Hol (pot x.leaf) (disc (breadth Z) Z) := by
  by_cases z : Ring Z
  · rw [ring_breadth.mp z]
    exact ((pot_laws h.integrable).regular (regular h c)).hol _ trivial
  · exact (pot_laws h.integrable).hol_off fun _ ne d =>
      z ((Friend.of_high p d.sub_symm).ring_iff.mp (h.ring ne))

variable [ElemTheory]

private lemma angular (h : Thin x) (c : Chord 0 x) (r θ : K) :
    Hol (fun b => pot x.leaf (polar r b)) (disc 0 θ) := by
  intro b ha m
  let f t Y := x.leaf (rotate (b t - θ) Y)
  refine (arc_pot (f := f) ?_ ?_ (polar r θ)).congr (fun t _ => ?_)
  · unfold f
    intro Z
    by_cases z : Ring Z
    · refine (stationary.mp c).core 0 ?_
      have p := polar_angle Z
      rw [← p]
      simp only [polar_eq]
      apply polar_curve (p.symm ▸ z.core) (.const _) (fun _ _ => mem_disc_self)
        ((Arc.const _).add (ha.sub (.const θ)))
      intro t ht
      exact mem_disc.mpr (by simpa using mem_disc.mp (m ht))
    · exact (Arc.const 0).congr fun _ _ => (congrFun (h (mt (lock _ Z).mp z)) _).symm
  · exact fun _ _ => integrableZ_volumeZ.mpr
      ⟨h.lifts_leaf.comp (LiftsOn.id.linear _) (fun _ _ => trivial),
        0,fun _ ne => ((lock _ _).mp (h.ring ne)).price⟩
  · unfold f
    beta_reduce
    rw [(pot_laws h.integrable).orthogonal _ (size _), polar_eq, add_sub_cancel]

lemma sharp [ArcTheory] (h : Thin x) (c : Chord 0 x) {z}
    (hz : Curve z) (m : Set.MapsTo z delta collar) :
    Arc (fun t => pot x.leaf (z t)) := by
  have r := radius_exact (m zero_mem_delta)
  refine ((hol_polar r (polar_angle _)).mpr ?_) hz.arc (fun _ ht => hz.friend ht)
  intro a ha ma
  refine arc_diag (fun t s => pot x.leaf (polar (a t).1 (a s).2))
    (fun t _ => angular h c _ _ ha.snd (fun _ e => (ma e).2)) ?_
  intro s hs
  let b := (a s).2
  have friend : Friend (z 0) (polar (radius (z 0)) b) := by
    nth_rw 1 [← polar_angle (z 0)]
    exact polar_friend r.price (by simp) (ma hs).2
  refine radius_disc h c (Z := polar (radius (z 0)) b)
    (price_radius.mp (by rw [radius_polar_abs]; exact r.price.abs))
    (arc_polar ha.fst (.const b) (fun _ _ => mem_disc_self)) (fun t e => ?_)
  rw [friend.breadth_eq,mem_disc]
  have g := mem_disc.mp (ma e).1
  refine high_pi_iff.mpr (fun i => ?_)
  fin_cases i <;> simp [polar,b, ← sub_mul]
  · simpa using g.mul_price (Price.cos b)
  · simpa using g.mul_price (Price.sin b)

end Spiral

variable [Radii.Spec] [Arts] [FourierTheory]
variable {x y : R} {p : ℝ}

open Classical in
/-- Log field of the stationary component. Intended on thin input. -/
def fog (x : R) : R :=
  if Thin x then
    (2*K.pi) • recut (pot (note 0 x).leaf)
  else 0

variable [LogTheory] [ArcTheory] [ElemTheory] [IntegrationTheory]

omit [FourierTheory] [Arts] in
private lemma fog_cut (h : Thin x) (c : Chord 0 x) : Cut (pot x.leaf) where
  lifts := (pot_laws h.integrable).lifts.mono (Set.subset_univ _)
  curve hz m := Spiral.sharp h c hz m
  bounded :=
    let ⟨_,hp⟩ := exists_price x
    ⟨_,fun Z _ => (h.gain hp).value Z⟩

lemma fog_apply (h : Thin x) {Z} (hz : Z ∈ collar) (ψ) :
    fog x Z ψ = (2*K.pi) • pot (note 0 x).leaf Z := by
  rw [fog, ite_eq_left h, smulK_apply, (fog_cut (h.note _) (chord_note _ _)).recut_eq hz]

@[tune_rule] lemma chord_fog (x : R) : Chord 0 (fog x) := by
  rw [fog]
  split
  · exact (stationary.mpr (fog_cut ((‹Thin x›).note _) (chord_note _ _)).recut_still).smulK _
  · exact .zero

@[tune_rule] lemma price_fog (h : Price p x) : Price (p+2*τVal) (fog x) := by
  by_cases g : Thin x
  · refine price_of fun Z hz ψ => ?_
    rw [fog_apply g hz]
    simpa using (show Price 0 (2*K.pi) by zprice []).smul (((g.note _).gain (price_note h 0)).value Z)
  · simp [fog,g]

@[tune_rule] lemma Echo.fog {v b : Bool} (h : Echo v b x) : Echo v b (fog x) := by
  by_cases g : Thin x
  · refine Echo.of fun Z hz ψ => ?_
    rw [fog_apply g hz, fog_apply g ((turn_collar _ _).mpr hz)]
    have e := pot_echo (g.note 0).integrable h.average.leaf Z
    change _ • pot _ (face v Z) = _
    simp [e, KC.smul_def, map_ofNat, mul_left_comm]
  · rw [R.fog, ite_eq_right g]; exact .zero

@[tune_rule] lemma arc_fog {f : K → R} (h : Arc f) (g : ∀ t ∈ delta, Thin (f t)) :
    Arc (fun t => fog (f t)) :=
  arc_of fun Z hz _ =>
    ((Arc.const _).smul (arc_pot (f := fun t => (note 0 (f t)).leaf)
      (fun _ => arc_note h 0 _ _) (fun t ht => ((g t ht).note _).integrable) Z)).congr
        fun t ht => (fog_apply (g t ht) hz _).symm

lemma fog_add (h : Thin x) (g : Thin y) :
    fog (x+y) = fog x + fog y := by
  refine ext fun Z hz ψ => ?_
  rw [add_apply, fog_apply (h.add g) hz, fog_apply h hz, fog_apply g hz,
    ← smul_add, ← pot_add, map_add]
  rfl

lemma fog_sub (h : Thin x) (g : Thin y) :
    fog (x-y) = fog x - fog y := by
  rw [eq_sub_iff_add_eq, ← fog_add (h.sub g) g, sub_add_cancel]

@[tune_rule +contrast] lemma contrast_fog (h : Thin x) (g : Thin y) (d : Price p (x-y)) :
    Price (p+2*τVal) (fog x - fog y) := by rw [← fog_sub h g]; exact price_fog d

lemma fog_smul (h : Thin x) (z : KC) : fog (z • x) = z • fog x := by
  refine ext fun Z hz ψ => ?_
  rw [smul_apply, fog_apply (h.smul _) hz, fog_apply h hz, map_smul]
  rw [show leaf (z • note 0 x) = fun Y => (z • (LinearMap.id : KC →ₗ[K] KC)) (leaf (note 0 x) Y)
    from funext fun _ => smul_apply ..,pot_map]
  exact smul_comm _ z _

lemma fog_smulK (h : Thin x) (z : K) : fog (z • x) = z • fog x := fog_smul h (KC.ofK z)

lemma dz_fog_apply (h : Thin x) {Z} (hz : Z ∈ collar) (a ψ) :
    dz a (fog x) Z ψ = (2*K.pi) • difZ (pot (note 0 x).leaf) Z (tip a) := by
  have hol : HolAt (pot (note 0 x).leaf) Z :=
    ⟨_, Spiral.radius_disc (h.note 0) (chord_note _ _) (Zone.price hz)⟩
  rw [dz_apply]
  refine HasDifZ.difZ (((hol.hasDifZ _).const_smul _).congr ?_)
  filter_upwards [disc_mem_nhdsZ (3*τVal)] with Y d
  exact (fog_apply h (zone_stable hz d) _).symm

lemma dz_fog (h : Thin x) (a) : dz a (fog x) = fog (dz a x) := by
  have c := chord_note 0 x
  refine ext fun Z hz ψ => ?_
  rw [dz_fog_apply h hz, (pot_laws (h.note 0).integrable).dif
      ⟨_,Spiral.regular (h.note 0) c⟩, fog_apply (h.dz a) hz,
      note_dz, show leaf (dz a (note 0 x)) = fun Y => difZ (leaf (note 0 x)) Y (tip a) from
        funext fun Y => dz_apply ..]

@[tune_rule 1100] lemma price_dz_fog (h : Price p x) (a) :
    Price (p+2*τVal) (dz a (fog x)) := by
  by_cases g : Thin x
  · refine price_of fun Z hz ψ => ?_
    rw [dz_fog_apply g hz]
    have d := ((g.note 0).gain (price_note h 0)).slope
      ⟨_,Spiral.regular (g.note 0) (chord_note _ _)⟩ Z (price_tip a)
    tune_price [d]; price []
  · simp [fog,g]

@[tune_rule 1100 +contrast] lemma contrast_dz_fog
    (h : Thin x) (g : Thin y) (d : Price p (x-y)) (a) :
    Price (p+2*τVal) (dz a (fog x) - dz a (fog y)) := by
  rw [← map_sub, ← fog_sub h g]; exact price_dz_fog d _

private lemma mass_fog (h : Thin x) (g : Thin y) :
    mass (fog x * y) = (2*K.pi) • ∫ᶻ Z, pot (note 0 x).leaf Z * (note 0 y).leaf Z := by
  rw [mass_thin (g.mul_left _), (chord_fog x).zero_mul_note, ← integralZ_smul]
  refine congrArg (integralZ volumeZ) (funext fun Z => ?_)
  unfold leaf
  rw [mul_apply]
  by_cases hz : Z ∈ collar
  · rw [fog_apply h hz, smul_mul_assoc]; rfl
  · simp [off _ hz]

omit [Radii.Spec] [Arts] [FourierTheory] [ElemTheory] [ArcTheory] [IntegrationTheory] in
private lemma reciprocal {f g : KV 2 → KC}
    (hf : IntegrableZ f volumeZ) (hg : IntegrableZ g volumeZ) :
    (∫ᶻ Z, pot f Z * g Z) = ∫ᶻ Z, pot g Z * f Z := by
  let L : KC →ₗ[K] KC := KC.I • LinearMap.id
  have split (a b : KC) : a * b =
      KC.reₗ a • b + L (KC.imₗ a • b) := by
    change _ = a.re • b + KC.I * (a.im • b)
    rw [KC.smul_def, KC.smul_def, mul_left_comm, ← mul_assoc, ← add_mul, KC.re_add_im]
  have law (M : KC →ₗ[K] K) :
      (∫ᶻ Z, M (g Z) • pot f Z) = ∫ᶻ Z, M (pot g Z) • f Z := by
    simpa only [pot_map] using (pot_laws hf).reciprocity
      (hg.comp (LiftsOn.id.linear M) (map_zero M))
  simp only [mul_comm (pot f _) (g _), split, integralZ_add, ← map_integralZ _ _ L, law]

lemma fog_reciprocal (h : Thin x) (g : Thin y) :
    mass (fog x * y) = mass (fog y * x) := by
  rw [mass_fog h g, mass_fog g h,
     reciprocal (h.note 0).integrable (g.note 0).integrable]

lemma fog_exchange (h : Thin x) (g : Thin y) (a) :
    mass (dz a (fog x) * y) = -mass (dz a (fog y) * x) := by
  rw [dz_fog h, fog_reciprocal (h.dz a) g]
  exact mass_ipp (h.mul_left _) _

end

/-! ## Scalar identities -/

variable [Radii.Spec] [Arts] {x y : R} {k : Note} {a b v : Bool} {p q : ℝ}

/-- Hermitian square. -/
def grain (x : R) := conj x * x

/-- Polarization (real bilinear, half suppressed). -/
def weave (x y : R) := conj x * y + conj y * x

lemma grain_add (x y : R) : grain (x+y) = grain x + weave x y + grain y := by
  simp only [grain,weave,map_add]; ring

@[simp] lemma grain_mul (x y : R) : grain (x*y) = grain x * grain y := by
  simp only [grain,map_mul]; ring

lemma weave_comm (x y : R) : weave x y = weave y x := add_comm _ _

@[simp] lemma cj_grain (x : R) : conj (grain x) = grain x := by simp [grain,mul_comm]
@[simp] lemma cj_weave (x y : R) : conj (weave x y) = weave x y := by
  simp [weave,mul_comm,add_comm]

@[tune_rule] lemma Chord.grain (h : Chord k x) : Chord 0 (grain x) := by
  unfold R.grain; tune_play [h]

@[tune_rule] lemma Chord.weave (h : Chord k x) (g : Chord k y) : Chord 0 (weave x y) := by
  unfold R.weave; tune_play [h,g]

@[tune_rule] lemma Thin.grain (h : Thin x) : Thin (grain x) := h.mul_left _

@[tune_rule] lemma Thin.weave (h : Thin x) (y) : Thin (weave x y) :=
  (h.cj.mul_right _).add (h.mul_left _)

@[tune_rule 1050] lemma real_grain (x : R) : Echo false false (grain x) :=
  Echo.real_iff.mpr (cj_grain _)

@[tune_rule 1050] lemma real_weave (x y : R) : Echo false false (weave x y) :=
  Echo.real_iff.mpr (cj_weave ..)

@[tune_rule] lemma Echo.grain (h : Echo v a x) : Echo v false (grain x) := by
  unfold R.grain; tune_play [h]

@[tune_rule] lemma Echo.weave (h : Echo v a x) (g : Echo v b y) :
    Echo v (a ^^ b) (weave x y) := by unfold R.weave; tune_play [h,g]

@[tune_rule] lemma price_grain (h : Price p x) : Price (p+p) (grain x) :=
  (price_conj h).mul h

@[tune_rule] lemma price_weave (h : Price p x) (g : Price q y) : Price (p+q) (weave x y) := by
  unfold weave; tune_price [h,g]; price []

@[tune_rule +contrast] lemma contrast_grain {s : ℝ}
    (d : Price s (x-y)) (h : Band.Plain (Price p x)) (g : Band.Plain (Price q y)) :
    Price (s + min p q) (grain x - grain y) := by
  unfold Band.Plain at h g
  unfold grain; tune_price +contrast [d,h,g]; price []

variable [ArcTheory]

@[tune_rule] lemma arc_grain {f : K → R} (h : Arc f) : Arc (fun t => grain (f t)) := by
  unfold grain; tune_play [h]

@[tune_rule] lemma arc_weave {f g : K → R} (hf : Arc f) (hg : Arc g) :
    Arc (fun t => weave (f t) (g t)) := by unfold weave; tune_play [hf,hg]

variable [FourierTheory] [ElemTheory] [IntegrationTheory]

lemma dz_grain (i) (x : R) : dz i (grain x) = weave x (dz i x) := by
  simp [grain, weave, Derivation.leibniz,dz_cj,mul_comm,add_comm]

def lap : R →ₗ[KC] R :=
  ∑ i : Fin 2, (dz i).toLinearMap.comp (dz i).toLinearMap

lemma lap_eq (x) : lap x = ∑ i, dz i (dz i x) := by rw [lap,LinearMap.sum_apply]; rfl

@[tune_rule] lemma price_lap (h : Price p x) : Price (p-6*τVal) (lap x) := by
  rw [lap_eq]; tune_price [h]; linarith

@[tune_rule +contrast] lemma contrast_lap (h : Price p (x-y)) :
    Price (p-6*τVal) (lap x - lap y) := by rw [← map_sub]; exact price_lap h

@[tune_rule] lemma Chord.lap (h : Chord k x) : Chord k (lap x) := by rw [lap_eq]; tune_play [h]
@[tune_rule] lemma Echo.lap (h : Echo v a x) : Echo v a (lap x) := by rw [lap_eq]; tune_play [h]
@[tune_rule] lemma Thin.lap (h : Thin x) : Thin (lap x) := by rw [lap_eq]; tune_play [h]

@[tune_rule] lemma arc_lap {f : K → R} (h : Arc f) : Arc (fun t => lap (f t)) := by
  simp only [lap_eq]; tune_play [h]

lemma lap_cj (x : R) : lap (conj x) = conj (lap x) := by simp [lap_eq,dz_cj]

lemma dz_lap (i) (x : R) : dz i (lap x) = lap (dz i x) := by
  rw [lap_eq, map_sum, lap_eq]
  exact Finset.sum_congr rfl fun j _ => by rw [dz_comm i j, dz_comm i j]

lemma lap_leaf (x : R) : (lap x).leaf = Soft.lap2 x.leaf := by
  funext Z
  rw [lap_eq]
  simp only [leaf, Soft.lap2, sum_apply, dz_apply, tip]
  rfl

lemma lap_coord_mul (i) (x : R) :
    lap (coord i * x) = coord i * lap x + 2 * dz i x := by
  classical
  have e j :
      dz j (dz j (coord i * x)) = coord i * dz j (dz j x) +
        if i = j then 2 * dz i x else 0 := by
    by_cases h : i = j
    · subst j; simp [Derivation.leibniz, dz_coord]; ring
    · simp [Derivation.leibniz,dz_coord,h]
  simp only [lap_eq,e,Finset.sum_add_distrib,Finset.mul_sum,Finset.sum_ite_eq,
    Finset.mem_univ,ite_true]

lemma lap_adj (h : Thin x) :
    mass (x * lap y) = mass (lap x * y) := by
  rw [lap_eq,lap_eq,Finset.sum_mul, Finset.mul_sum,map_sum,map_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [mass_ipp (h.mul_right _), mass_ipp ((h.dz i).mul_right _), neg_neg]

/-- Schrödinger expression. -/
def sch (d : K) (V : R) : R →ₗ[KC] R :=
  r (-(2*d^2)⁻¹) • lap + LinearMap.mul KC R V

variable {V : R}

lemma sch_eq (d V x) : sch d V x = r (-(2*d^2)⁻¹) * lap x + V*x := rfl

lemma sch_cj (d V x) : conj (sch d V x) = sch d (conj V) (conj x) := by
  simp [sch_eq,lap_cj]

lemma dz_sch (i d V x) :
    dz i (sch d V x) = sch d V (dz i x) + dz i V * x := by
  simp [sch_eq,dz_lap]; ring

lemma sch_adj (d V) (h : Thin x) :
    mass (x * sch d V y) = mass (sch d V x * y) := by
  rw [sch_eq,sch_eq,mul_add,add_mul,map_add,map_add,
    mul_left_comm x (r _),mul_assoc,
    mul_left_comm x V,mul_assoc V]
  rw [show r = c.comp (algebraMap K KC) from rfl,
    RingHom.comp_apply, mass_c_mul, mass_c_mul, lap_adj h]

@[tune_rule] lemma Chord.sch (hV : Chord 0 V) (h : Chord k x) (d) :
    Chord k (sch d V x) := by rw [sch_eq]; tune_play [hV,h]
@[tune_rule] lemma Echo.sch (hV : Echo v false V) (h : Echo v a x) (d) :
    Echo v a (sch d V x) := by rw [sch_eq]; tune_play [hV,h]
@[tune_rule] lemma Thin.sch (h : Thin x) (d V) :
    Thin (sch d V x) := by
  rw [sch_eq]
  exact (h.lap.mul_left _).add (h.mul_left _)

attribute [tune_rule] ExactPrice.pow

lemma price_sch {d} (hd : ExactPrice ℓVal d) (hV : Price 0 V) (h : Price p x) :
    Price p (sch d V x) := by
  rw [sch_eq]; tune_price [hV,h,hd]; price []

@[tune_rule] lemma arc_sch (d) {V x : K → R} (hV : Arc V) (h : Arc x) :
    Arc (fun t => sch d (V t) (x t)) := by simp only [sch_eq]; tune_play [hV,h]

lemma force (h : Thin x) (hV : conj V = V) (i d) :
    mass (weave (sch d V x) (dz i x)) = -mass (dz i V * grain x) := by
  rw [weave, grain, sch_cj,hV, ← dz_cj,map_add,
    ← sch_adj _ _ h.cj, ← neg_neg (mass (dz i (conj x) * sch d V x)),
    ← mass_ipp (h.cj.mul_right _) i, dz_sch,mul_add,map_add,
    mul_left_comm (conj x) (dz i V)]
  abel

lemma sch_coord (d V i x) :
    sch d V (coord i * x) = coord i * sch d V x - r (d⁻¹ ^2) * dz i x := by
  have e : r (-(2*d^2)⁻¹) * 2 = -(r (d⁻¹^2)) := by
    rw [← map_ofNat r, ← map_mul, ← map_neg]
    congr 1
    rw [mul_inv, ← inv_pow]
    ring
  rw [sch_eq,sch_eq,lap_coord_mul]
  linear_combination dz i x * e

lemma virial {d} (h : Thin x) (hV : conj V = V) (g : sch d V x = 0) (i) :
    mass (coord i * dz i V * grain x) =
      mass (grain (r d⁻¹ * dz i x)) := by
  have g' : sch d V (conj x) = 0 := by
    nth_rw 1 [← hV]
    rw [← sch_cj,g,map_zero]
  have t := dz_sch i d V x
  rw [g,map_zero] at t
  have j : sch d V (dz i x) = -(dz i V * x) := eq_neg_of_add_eq_zero_left t.symm
  have e := sch_adj (y := coord i * dz i x) d V h.cj
  rw [g',zero_mul,map_zero,sch_coord,j] at e
  let w := r (d⁻¹^2) * conj x
  have e' := mass_ipp (x := w) (y := dz i x) ((h.cj.mul_left _).mul_right _) i
  rw [← map_neg, ← sub_eq_zero, ← map_sub] at e'
  rw [← sub_eq_zero, ← map_sub]
  have u := (congrArg₂ (fun a b : KC => -a-b) e e')
  rw [← map_neg, ← map_sub, neg_zero, sub_zero] at u
  refine Eq.trans (congrArg mass ?_) u
  simp only [grain,w,Derivation.leibniz, smul_eq_mul, dz_cj,dz_r,
    map_mul,conj_r,pow_two]
  ring

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.RawVac.R
