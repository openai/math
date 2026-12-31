module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Print
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Axial
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Desk.Tag
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Tiny
import OAI.ArithmeticGeometry.Langlands.IntegerMap
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.TestBasics

/-!
# Wind and walls

Axial band integrals. And geometric shielding for the
kites we attach: literal wall sites suffice to force all
charges into a slightly widened cone.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy

variable {lens : Unit} [Observer lens]

namespace Desk

open Filter MeasureTheory
open scoped Topology ENNReal RealInnerProductSpace
open Real (log)

set_option autoImplicit false


open Set

/-- Enlarged sector; integrated aperture. -/
structure FieldOfView where
  S : Set ℝ
  arch : ℝ
  meas : MeasurableSet S
  clears : Clears (slopeMeasure S) arch

def wideOpen : FieldOfView :=
  ⟨_,_,MeasurableSet.univ,clears_univ⟩

def broadView (C : Cone) : FieldOfView :=
  ⟨_,_,measurableSet_Ioo,C.clears⟩

namespace Band
variable (B : Band)

lemma hb : 0 < B.b := B.ha.trans B.lt

def breadth := 1 / B.a - 1 / B.b
def toll := log (B.b/B.a)

lemma breadth_pos : 0 < B.breadth :=
  sub_pos.mpr (one_div_lt_one_div_of_lt B.ha B.lt)

lemma toll_pos : 0 < B.toll := Real.log_pos ((one_lt_div B.ha).mpr B.lt)

@[fun_prop] lemma continuous_tent (o) : Continuous (B.tent o) := by
  unfold tent; fun_prop

variable (o : Pole) (F : FieldOfView)

def patch : Set Plane := o.wedge F.S ∩ (o.v ⁻¹' Ioo B.a B.b)
def tall : Set Plane := o.wedge F.S ∩ (o.v ⁻¹' Ioi B.a)

lemma patch_meas : MeasurableSet (B.patch o F) :=
  (o.measurable_wedge F.meas).inter (measurableSet_Ioo.preimage o.continuous_v.measurable)


lemma patch_mass :
    Clears (Λ Plane (B.patch o F)) (F.arch * B.breadth) := by
  rw [patch,o.measure_axial F.meas measurableSet_Ioo (fun _ h => B.ha.trans h.1)]
  exact F.clears.mul (mass_axialBand B.ha B.lt.le)

lemma tall_mass :
    Clears (Λ Plane (B.tall o F)) (F.arch * (1/B.a)) := by
  rw [tall,o.measure_axial F.meas measurableSet_Ioi (Ioi_subset_Ioi B.ha.le), Λ_Ioi B.ha]
  exact F.clears.mul (Clears.ofReal (one_div_nonneg.mpr B.ha.le))

lemma tent_pos (q : Plane) :
    0 < B.tent o q ↔ o.v q ∈ Ioo B.a B.b := by simp [tent]

lemma mem_patch {q : Plane} (h : 0 < B.tent o q) :
    q ∈ B.patch o wideOpen :=
  let h' := (B.tent_pos ..).mp h
  ⟨⟨B.ha.trans h'.1,trivial⟩,h'⟩

def tollage (D r : ℝ) :=
  ∫⁻ q in B.patch o F, ENNReal.ofReal (D * o.v q - r) ∂Λ Plane

lemma tollage_clears {D r} (hd : 0 ≤ D) (hr : 0 ≤ r) (hr' : r ≤ D*B.a) :
    Clears (B.tollage o F D r) (F.arch * (D*B.toll - r*B.breadth)) := by
  rw [tollage,patch, o.lintegral_axial F.meas measurableSet_Ioo
    (fun _ h => B.ha.trans h.1) (f := fun v => ENNReal.ofReal (D*v-r)) (by fun_prop)]
  exact F.clears.mul (cost_shiftBand B.ha B.lt.le hd hr hr')


lemma tollage_zero {D r} (hd : 0 ≤ D) (hr : D*B.b ≤ r) :
    Clears (B.tollage o F D r) 0 := by
  refine ⟨le_rfl,?_⟩
  rw [tollage,ENNReal.ofReal_zero,← lintegral_zero (μ := (Λ Plane).restrict (B.patch o F))]
  refine setLIntegral_congr_fun (B.patch_meas ..) fun q hq => ?_
  exact ENNReal.ofReal_of_nonpos (sub_nonpos.mpr
    ((mul_le_mul_of_nonneg_left hq.2.2.le hd).trans hr))

end Band

/-- Cone or wider. A modest excess over the record walls still
forces the slope into the enlarged window. -/
def Shield (o : Pole) (w : Finset Plane) (H : ℝ) (F : FieldOfView) : Prop :=
  ∀ q, 0 < o.v q → (∀ z ∈ w, ⟪z, q⟫ ≤ H * o.v q) → q ∈ o.wedge F.S

lemma shield_wideOpen (o w H) : Shield o w H wideOpen :=
  fun _ h _ => ⟨h,trivial⟩

end Desk

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy

/-!
# Kites: groups of axial sensors sharing a head

Geometry and representation: all on ordinary kites using
one side per sensor, centered at a post, carrying the conjugate
of the palette color chosen for tagging (we write the
readings in the original palette coordinates).

-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy

variable {lens : Unit} [Observer lens]

namespace Desk

open Filter MeasureTheory
open scoped Topology ENNReal RealInnerProductSpace
open Real (log)

set_option autoImplicit false

open Thin NumberField PF

structure Kite (I X : Type) where
  pole : Pole
  band : I → Band
  root : I
  P : Palette
  y : I → X → 𝓞 P.F

namespace Kite

open ArithmeticGeometry.Langlands

variable {I X : Type} (k : Kite I X)

def form (t : ℝ) (s : I → ℝ) (i : I) (q : Plane) :=
  t⁺ * (k.band i).tent k.pole q + s i

@[fun_prop] lemma continuous_form (t s i) : Continuous (k.form t s i) := by
  unfold form
  fun_prop

lemma depth (t s i) : IsDepth (k.form t s i) := .of_continuous (by fun_prop)

lemma positive {t s i q} (hs : s ≤ 0) (hq : 0 < k.form t s i q) :
    0 < (k.band i).tent k.pole q := by
  by_contra! bad
  exact hq.not_ge (add_nonpos
    (mul_nonpos_of_nonneg_of_nonpos (posPart_nonneg t) bad) (hs i))



lemma cheap (t) {s} (hs : s ≤ 0) (i) : Cheap (k.form t s i) := by
  let b := k.band i
  refine ⟨k.depth _ _ _,?_⟩
  have c := cheap_tile b.ha k.pole b.b (t⁺ * b.b)
  apply c.cheap.mono_nonneg (by fun_prop)
    (.of_forall fun _ => posPart_nonneg _)
  refine .of_forall fun q => ?_
  rcases le_or_gt (k.form t s i q) 0 with h|h
  · exact (posPart_eq_zero.mpr h).trans_le (posPart_nonneg _)
  · have hq := (b.tent_pos ..).mp (k.positive hs h)
    have hb : b.tent k.pole q ≤ b.b :=
      (min_le_left ..).trans (by linarith [b.ha,hq.2])
    rw [tile_on ⟨b.ha.trans hq.1,hq.1,hq.2⟩]
    refine sup_le_sup ?_ le_rfl
    exact (add_le_of_nonpos_right (hs i)).trans
      (mul_le_mul_of_nonneg_left hb (posPart_nonneg _))

def receiver (w : Finset Plane) (t : ℝ) (s : I → ℝ) : Receiver I Unit where
  w := w
  point := t⁺ • k.pole.axis
  root := k.root
  h i := -t⁺ * (k.band i).a + s i
  side i _ := (-(t⁺ • k.pole.axis), t⁺ * (k.band i).b + s i)

lemma head (w t s i q) : (k.receiver w t s).head i q =
    t⁺ * (k.pole.v q - (k.band i).a) + s i := by
  simp only [Receiver.head,receiver,real_inner_smul_left,Pole.inner_axis]
  ring


lemma profile (w t s i) : (k.receiver w t s).f i = k.form t s i := by
  funext q
  simp only [Receiver.f,Receiver.head,Receiver.clause,receiver,inner_neg_left,real_inner_smul_left,
    Pole.inner_axis,ciInf_const,form,Band.tent]
  rw [mul_min_of_nonneg _ _ (posPart_nonneg _), ← min_add_add_right]
  ring_nf

lemma valid {w t s} (hw : 0 ∈ w) (ht : 0 < t) (hs : s ≤ 0) :
    (k.receiver w t s).Valid where
  zero_mem := hw
  h_neg i := add_neg_of_neg_of_nonpos (mul_neg_of_neg_of_pos
    (by simp [posPart_eq_self.mpr ht.le,ht]) (k.band i).ha) (hs i)
  excess_lt i := by
    simp only [profile]
    apply lt_of_le_of_lt (lintegral_mono _) (k.cheap t hs i).cheap.2
    intro q
    have hg : 0 ≤ (k.receiver w t s).g q := by
      simpa [Receiver.g,receiver] using inner_le_roof hw q
    dsimp only
    rw [Real.enorm_of_nonneg (posPart_nonneg _)]
    exact ENNReal.ofReal_le_ofReal ((sub_le_self _ hg).trans (le_posPart _))


section
variable {w : Finset Plane} {t : ℝ} {F : FieldOfView}
  (hw : 0 ∈ w) (ht : 0 < t) (hf : Shield k.pole w t F)
include hw ht hf

private lemma head_tall {i q} (hne : k.pole.v q ≠ (k.band i).a)
    (hq : q ∈ (k.receiver w t 0).headSet i) :
    q ∈ (k.band i).tall k.pole F := by
  change roof w q ≤ (k.receiver w t 0).head i q at hq
  rw [k.head,posPart_eq_self.mpr ht.le,Pi.zero_apply,add_zero] at hq
  have ha : (k.band i).a < k.pole.v q :=
    lt_of_le_of_ne (sub_nonneg.mp ((mul_nonneg_iff_of_pos_left ht).mp
      (le_trans (by simpa using inner_le_roof hw q) hq))) (Ne.symm hne)
  exact ⟨hf _ ((k.band i).ha.trans ha) (fun z hz => (inner_le_roof hz q).trans
    (hq.trans (mul_le_mul_of_nonneg_left (sub_le_self _ (k.band i).ha.le) ht.le))),ha⟩

lemma aperture (i) :
    (k.receiver w t 0).aperture i ≤ F.arch * (1/(k.band i).a) := by
  let h := (k.band i).tall_mass k.pole F
  rw [← h.toReal]
  apply ENNReal.toReal_mono h.ne
  exact measure_mono_ae ((avoid_v _ _).mono fun _ => k.head_tall hw ht hf)


lemma exposure (i) :
    (k.receiver w t 0).exposure i ≤ F.arch * (k.band i).breadth := by
  let h := (k.band i).patch_mass k.pole F
  rw [← h.toReal]
  apply ENNReal.toReal_mono h.ne
  apply measure_mono_ae
  filter_upwards [avoid_v k.pole (k.band i).a, avoid_v k.pole (k.band i).b] with q ha hb hq
  change roof w q ≤ (k.receiver w t 0).f i q at hq
  have h' := k.head_tall hw ht hf ha (hq.trans (min_le_left ..))
  refine ⟨h'.1,h'.2, lt_of_le_of_ne ?_ hb⟩
  have := (le_trans (by simpa using inner_le_roof hw q : (0:ℝ) ≤ _) hq)
  rw [profile,form,posPart_eq_self.mpr ht.le,Pi.zero_apply,add_zero,
    mul_nonneg_iff_of_pos_left ht,Band.tent,le_min_iff] at this
  exact sub_nonneg.mp this.2
end

def ink (i : I) (x : X) : k.P.F :=
  k.P.color (k.y i x : k.P.F)

def text := includeY k.P.F k.ink

lemma integral (i x) : IsIntegral ℤ (k.ink i x) :=
  (k.y i x).property.map (k.P.color.restrictScalars ℤ)


variable [VerticalSystem] {V : Venue} [Finite X] {L : Type} [Finite L] (x : L → X)

/-- Payload carrying the tests. -/
def mast (s : I → ℝ) (t : ℝ) : Pad V L :=
  ⨆ i, chisel k.P 1 x (k.y i) (k.form t s i) 0

lemma axial (s t) : axis (info x) 0 ≤ k.mast (V := V) x s t :=
  le_iSup_of_le k.root (by
    rw [axis,record_info]
    exact fun _ _ => LocalScene.record_le_test_pull ..)

variable [SaveAPI]

private lemma reading (i p j) :
    Reading.arith (k.P.emb V.B p j) 1 (k.y i) =
      Reading.physical (letter ∘ (fun l => V.B.emb p j (k.text i l))) := by
  apply Reading.branch_one
  intro l
  have h := norm_le_one_of_isIntegral ((k.integral i l).map
    ((V.B.emb p j).comp k.P.F.emb).toIntAlgHom)
  dsimp [Function.comp_apply]
  rw [AinfOrder.eval_right,val_letter (by exact h)]
  rfl


omit [SaveAPI] in
private lemma sup_apply (a b : Pad V L) (p j) : (a ⊔ b) p j = a p j ⊔ b p j := rfl

omit [SaveAPI] in
private lemma table_apply {ι : Type} (a : ι → Pad V L) (p j) :
    (⨆ i, a i) p j = ⨆ i, a i p j := by erw [iSup_apply,iSup_apply]

set_option backward.isDefEq.respectTransparency.types false in
lemma sensor {w t s d e t' s'}
    (h : ∀ i q, d * k.form t s i q + e i = k.form t' s' i q) :
    V.B.pull x (V.B.sensor V.ap k.text (k.receiver w t s) d e) =
      ((⨆ z : w, record (V.ap.site (d • (z : Plane))) (info x)) ⊔
        k.mast x s' t').pack := by
  funext p j
  simp only [Samples.pull,Samples.sensor, ← State.val_pull,Pad.pack]
  apply congrArg State.val
  simp only [sense, profile,h, State.pull_sup,State.pull_iSup,Scene.pull_record,
    mast,record_info,sup_apply,table_apply,chisel,
    show k.P.emb V.cross p (j,j,0) = k.P.emb V.B p j from rfl, reading]

  rfl

def rig (w : Finset Plane) (t : ℝ) (s : I → ℝ) : Pad V L :=
  (⨆ z : w, record (V.ap.site z) (info x)) ⊔ k.mast x s t

lemma sensor_rig (w t s) :
    V.B.pull x (V.B.sensor V.ap k.text (k.receiver w t 0) 1 s) =
      (k.rig x w t s).pack := by
  rw [sensor (t' := t) (s' := s) _ _ (by simp [form])]
  simp [rig]

omit [SaveAPI] in
lemma rig_min (t s) : k.rig (V := V) x {0} t s = k.mast x s t := by
  refine sup_eq_right.mpr (iSup_le ?_)
  rintro ⟨z,hz⟩
  simp at hz
  subst z
  simpa [axis_eq] using k.axial x s t

lemma sensor_scale {t s d} (hd : 0 ≤ d) :
    V.B.pull x (V.B.sensor V.ap k.text (k.receiver {0} t s) d 0) =
      (k.mast x (d • s) (d*t)).pack := by
  rw [sensor (t' := d*t) (s' := d • s)]
  · refine congrArg _ (sup_eq_right.mpr (iSup_le ?_))
    rintro ⟨z,hz⟩
    simp at hz; subst z
    simpa [axis_eq] using k.axial x (d • s) (d*t)
  · intro i q
    simp only [form,Pi.zero_apply,add_zero,Pi.smul_apply,smul_eq_mul]
    rw [show (d*t)⁺ = d*t⁺ by
      change max _ 0 = d * max _ 0; rw [mul_max_of_nonneg _ _ hd,mul_zero]]
    ring

end Kite

end Desk

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
