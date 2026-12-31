module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Bridge.Pose
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Kin.BridgeTheory
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcRender
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFair
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice

/-!
# Inner regularity

Here we read off inner-scale controls from the mantle, and analytic
continuation through the face. Then apply this to the metric as
seen in body coordinates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Bridge

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

-- Internal sequence of lemmas sharing theory assumptions.

set_option linter.unusedSectionVars false

@[expose] public section
noncomputable section
open scoped RealArith
open ZoomCalc AxK Ext Wave Wave.Lab Echo
open scoped Matrix

/-! ## Continuation through the screen -/

section
variable [Zoom] [ArcTheory] [AxK.Theory] [AFTheory]
variable {w p : ℝ} {x : KV 4} {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A]
  [Cart A] {f g : KV 4 → A}

lemma clip (hw : 0 ≤ w) (hx : x ∈ extAF w) (hf : Hol f (discAF w x))
    (h : ∀ y ∈ discAF w x, 3 ≤ srad y → Price p (f y)) :
    Price p (f x) := by
  obtain ⟨d, _, hd⟩ := exists_cost hw hx
  have hlow := srad_low hw hx
  rcases hx with hx'|hx'
  · exact h x (by rw [discAF_eq hd]; exact mem_disc_self) hx'
  let r (z : K) := mon w * z^2
  let y z := ktx (x 0) ((1 + r z) • ksp x)
  have ay : Arc y :=
    .ktx (.const _) (.smul (.add (.const _) (.mul (.const _) (.pow .id 2))) (.const _))
  have my : Set.MapsTo y delta (discAF w x) := by
    intro z hz
    rw [discAF_eq hd, mem_disc]
    unfold y
    conv => rhs; rhs; rw [← ktx_ksp x]
    rw [← ktx_sub, sub_self, add_smul, one_smul, add_sub_cancel_left]
    refine High.zero.ktx (High.smul_price ?_ (price_srad_iff.mp hd.price))
    unfold r
    zprice [mem_delta.mp hz]
  obtain ⟨q, hq, hq'⟩ := hx'.sub_symm
  obtain ⟨z, ez, test⟩ := arc_exists_test (fun _ : Unit => hf ay my)
    (show 0 < (q-w)/3 by rarith [hq])
  have hz : z ∈ delta := ez.price.high (by rarith [hq])
  have rz : Low (w+2*((q-w)/3)) (r z * srad x) := by
    unfold r
    zprice [ez, hlow]
  have pos : 0 ≤ r z := mul_nonneg (mon_pos w).le (sq_nonneg _)
  have good : 3 ≤ srad (y z) := by
    rw [srad_krad, show ksp (y z) = _ from ksp_ktx _ _, krad_smul, ← srad_krad,
      abs_of_nonneg (add_nonneg zero_le_one pos), add_mul, one_mul]
    apply sub_le_iff_le_add'.mp
    have a := (abs_lt.mp ((hq'.high (by rarith [hq])).abs_lt rz)).2.le
    rwa [abs_of_nonneg (mul_nonneg pos (srad_nonneg _))] at a
  simpa only [y, r, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero, one_smul, ktx_ksp] using
    test () p (h _ (my hz) good) 0 .zero

lemma clip_eq (hw : 0 ≤ w) (hx : x ∈ extAF w)
    (hf : Hol f (discAF w x)) (hg : Hol g (discAF w x))
    (h : ∀ y ∈ discAF w x, 3 ≤ srad y → f y = g y) :
    f x = g x := by
  by_contra s
  obtain ⟨q,hq⟩ := exists_exact (sub_ne_zero.mpr s)
  have e : Price (q+1) (f x - g x) := clip hw hx (hf.sub hg) (by
    intro y hy ge; rw [h _ hy ge, sub_self]; exact .zero)
  exact (not_lt_of_ge (e.le hq.low)) (by rarith)

end

section
variable [Zoom] [ArcTheory] {x : KV 4} {U : Set (KV 4)}

lemma z_small (h : High 0 (srad x)) : High 0 (srad x ^ 2) := by zprice [h]

lemma z_den (h : High 0 (srad x)) :
    ExactPrice 0 (1 + space x ⬝ᵥ space x) :=
  ExactPrice.one.add (by rw [← krad_sq]; exact srad_krad x ▸ z_small h)

lemma z_err (h : High 0 (srad x)) : High 0 (kZ x - 1) := by
  have d := z_den h
  have e : kZ x - 1 = -(2 / (1 + space x ⬝ᵥ space x) * srad x ^ 2) := by
    rw [srad_krad, krad_sq, kZ, KSph.factor]
    change _ = -(_ * (space x ⬝ᵥ space x))
    field_simp [d.ne_zero]
    ring
  rw [e]; zprice [h, d]

lemma z_ex (h : High 0 (srad x)) : ExactPrice 0 (kZ x) := exact_one (z_err h)

lemma kZ_eq (x : KV 4) : kZ x = 2 / (1 + srad x ^ 2) - 1 := by
  rw [srad_krad, krad_sq]; rfl

lemma z_hol (h : ∀ x ∈ U, High 0 (srad x)) : Hol kZ U :=
  Hol.sub ((Hol.const _).div (.add (.const _) (fun _ ax _ =>
    Arc.sum fun i _ => (ax.ksp.apply i).mul (ax.ksp.apply i)))
    (fun x hx => z_den (h x hx))) (.const _)

lemma z_lifts (h : ∀ x ∈ U, High 0 (srad x)) : LiftsOn kZ U :=
  LiftsOn.sub ((LiftsOn.const _).div (.add (.const _) (.sum (fun i _ =>
    ((lifts_space .id).apply i).mul ((lifts_space .id).apply i))))
    (fun x hx => (z_den (h x hx)).ne_zero)) (.const _)
end

section
variable [Request] [Design] [Block] [Loom]

/-- Inner annulus high enough above the local lab resolution threshold,
i.e., small enough in outer variables for the centered description.
`d` indexes the annulus by the price `-d` of its radius. -/
structure Roof (R : Range) (j d : ℝ) (x : KV 4) : Prop where
  valid : R.Valid j
  ext : x ∈ extAF R.w
  rad : ExactPrice (-d) (srad x)
  height : 2*R.k ≤ life-d

namespace Roof
variable [ArcTheory] [AxK.Theory] [AFTheory] [Kin.BridgeTheory]
variable (R : Range)

abbrev lab := Kin.toLab ftn R.Q
abbrev back := Kin.toCabin ftn R.Q
abbrev cabin := Kin.inner ftn R.Q

def room (d : ℝ) (x : KV 4) : Set (KV 4) :=
  {y | High (2*R.k - life) (y 0 - x 0) ∧ High (R.w-d) (ksp y - ksp x)}

lemma lab_lifts : Lifts (lab R) := (LiftsOn.const _).smul ((LiftsOn.const _).mulVec .id)

lemma lab_hol {U} : Hol (lab R) U :=
  fun _ ax _ => (Arc.const _).smul (arc_vec (.const _) ax)

lemma back_hol {U} : Hol (back R) U :=
  fun _ ax _ => (Arc.const _).smul (arc_vec (.const _) ax)

variable {R} {j d : ℝ} {x y : KV 4}

lemma mem_room : x ∈ room R d x :=
  ⟨by rw [sub_self]; exact .zero, by rw [sub_self]; exact .zero⟩

lemma seat (V : R.Valid j) : Kin.Seating ftn R.Q := ⟨mon_pos _, V.axes⟩

variable (H : Roof R j d x)
include H

lemma size : 0 ≤ R.w ∧ 100 ≤ R.k ∧ j ≤ 15 ∧ R.P.p ≤ 2 := by
  exact ⟨by price [H.valid.width_lo], by price [H.valid.plan.lower], H.valid.heat.2,
    H.valid.plan.tier.2.trans (by norm_num)⟩

lemma w : 0 ≤ R.w := H.size.1

lemma transfer : Kin.Transfer ftn R.Q := Kin.transfer (seat H.valid)

lemma same (h : srad y = srad x) : Roof R j d y :=
  ⟨H.valid, by simpa only [extAF, Set.mem_ofPred_eq, h] using H.ext, h.symm ▸ H.rad, H.height⟩

lemma space_move (h : High (R.w-d) (ksp y - ksp x)) : Roof R j d y := by
  have e : ktx (x 0) (ksp y) ∈ discAF R.w x := by
    rw [discAF_eq H.rad, mem_disc]
    conv => rhs; rhs; rw [← ktx_ksp x]
    rw [← ktx_sub, sub_self]
    exact High.zero.ktx h
  have hx : Roof R j d (ktx (x 0) (ksp y)) :=
    ⟨H.valid, discAF_subset H.w H.ext e, cost_discAF H.rad H.w e, H.height⟩
  exact hx.same (by simp only [srad, ksp_ktx])

lemma move (h : y ∈ room R d x) : Roof R j d y := H.space_move h.2

lemma rotated (β : K) : Roof R j d (rot β x) :=
  H.same (by rw [srad_krad, srad_krad, ksp_rot, krad_orth (turn_orth β)])

lemma disc_room : discAF R.w x ⊆ room R d x := by
  rw [discAF_eq H.rad]; exact fun _ h =>
    ⟨(High.apply h 0).mono (by rarith [H.w,H.height]), High.ksp h⟩

lemma radius : rhoDisk (lab R x) = ftn * srad x := by
  change 2 * krad (ksp _) = _
  rw [← srad_krad, H.transfer.lab_srad]
  ring

lemma tiny : High 0 (srad (lab R x)) := by
  rw [H.transfer.lab_srad]
  exact ((pdivl (Price.mon life) two.low).mul H.rad.price).high
    (by rarith [H.size,H.height])

lemma z : ExactPrice 0 (kZ (lab R x)) := z_ex H.tiny

lemma ex : ExactPrice (life-d) (rhoDisk (lab R x)) :=
  H.radius.symm ▸ (ExactPrice.mon life).mul H.rad

lemma pos : 0 < rhoDisk (lab R x) :=
  H.radius.symm ▸ mul_pos (mon_pos _) (srad_pos H.w H.ext)

lemma tube : lab R x ∈ kTube := by
  have h := (abs_lt.mp ((z_small H.tiny).abs_lt ExactPrice.one.low)).2.le
  rw [srad_krad, krad_sq, abs_one] at h
  exact h

lemma shell (h : 3 ≤ srad x) : lab R x ∈ shell gate 1 := by
  change krad (ksp _) ∈ Set.Icc _ _
  rw [← srad_krad]
  constructor
  · rw [H.transfer.lab_srad, gate]
    have : 0 < ftn := mon_pos _
    linear_combination (ftn/2) * h
  · simpa only [abs_one] using (abs_lt.mp (H.tiny.abs_lt ExactPrice.one.low)).2.le

lemma spot : lab R x ∈ R.spot ftn j := by
  refine ⟨⟨H.pos,?_⟩, ?_⟩
  · rw [H.radius, mul_comm 3]
    rcases H.ext with h|h
    · exact Or.inl (mul_le_mul_of_nonneg_left h (mon_pos _).le)
    right
    rw [← mul_sub, mul_div_mul_left _ _ (mon_pos _).ne']
    zprice [h, srad_low H.w H.ext]
  · rw [Hear.xRat, Hear.b, div_eq_mul_inv, mul_inv]
    exact (H.ex.price.mul ((ExactPrice.mon j).low.inv.mul
      (H.valid.plan.strip.floor _))).mono (by rarith [H.size, H.height])

lemma lab_time : lab R x 0 = ftn * x 0 := by rw [lab,H.transfer.toLab_eq]; rfl

lemma lab_space : ksp (lab R x) = (ftn/2) • (R.Q *ᵥ ksp x) := by
  rw [lab,H.transfer.toLab_eq, ksp_ktx]

lemma time (h : y ∈ room R d x) :
    lab R y 0 ∈ Hear.timeDisc R.P (lab R x 0) := by
  change High _ (_ / _)
  rw [div_eq_mul_inv, H.lab_time, (H.move h).lab_time, ← mul_sub]
  exact (((Price.mon life).mul_high h.1).mul_price
    (H.valid.plan.strip.floor _)).mono (by rarith [H.size])

lemma space (h : y ∈ room R d x) :
    ksp (lab R y) ∈ Hear.earDisc R.w (lab R x) := by
  change High _ (_ • (_ - ksp _))
  rw [H.lab_space, (H.move h).lab_space, ← smul_sub, ← Matrix.mulVec_sub]
  exact (H.ex.low.inv.smul_high ((pdivl (Price.mon life) two.low).smul_high
    (hvecr H.transfer.axes_price h.2))).mono (by rarith)

omit H in
lemma across (hy : y ∈ room R d x) {z} (hz : z ∈ room R d x) :
    z ∈ room R d y :=
  ⟨hz.1.sub_trans hy.1.sub_symm, hz.2.sub_trans hy.2.sub_symm⟩

lemma rot_room (β : K) (hy : y ∈ room R d x) :
    rot β y ∈ room R d (rot β x) := by
  refine ⟨?_,?_⟩
  · rw [time_rot, time_rot]; exact hy.1
  · rw [ksp_rot, ksp_rot, ← Matrix.mulVec_sub]; exact hvecr (turn_price β) hy.2

lemma yaw (β : K) : lab R (rot β x) =
    ktx (lab R x 0) ((R.Q * turntable β * R.Qᵀ) *ᵥ ksp (lab R x)) := by
  rw [H.lab_time, H.lab_space, lab, H.transfer.toLab_eq, time_rot, ksp_rot,
    Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    mul_assoc _ R.Qᵀ, H.valid.axes.1, mul_one]

variable {g : LabTen} {p : ℝ} (G : R.Full j p g)
include G

lemma sample_hol : Hol (fun y => g 0 (lab R y)) (room R d x) := by
  intro y ay my
  have a := lab_hol R ay my
  apply Arc.congr (arc_diag (fun t u => g 0 (ktx (lab R (y t) 0) (ksp (lab R (y u))))) ?_ ?_)
  · intro t _; beta_reduce; rw [ktx_ksp]
  · intro t ht
    have B := H.move (my ht)
    exact G.mantle.annulus _ B.spot a.ksp (fun _ hu => B.space (across (my ht) (my hu)))
  · intro u hu
    have B := H.move (my hu)
    exact G.mantle.time _ B.spot (a.apply 0) (fun _ ht => B.time (across (my hu) (my ht)))

lemma sample_yaw {β : K → K} (a : Arc β) (m : Set.MapsTo β delta (disc R.P.p 0)) :
    Arc (fun z => g 0 (lab R (rot (β z) x))) := by
  simp only [H.yaw]
  exact G.mantle.yaw _ H.spot a m

lemma hol : Hol (cabin R g) (room R d x) := by
  have hz : Hol (fun y => kZ (lab R y)) (room R d x) :=
    (z_hol (U := {z | High 0 (srad z)}) (fun _ h => h)).comp (lab_hol R)
      (fun _ hy => (H.move hy).tiny)
  exact ((hz.pow 2).inv (p := 0) (fun _ hy => by zprice [(H.move hy).z])).smul
    (((Hol.const _).mul (H.sample_hol G)).mul (.const _))

lemma cost : Price p (cabin R g x) :=
  psmulr (show Price 0 (kZ (lab R x) ^ 2)⁻¹ by zprice [H.z])
    (pmull (pmulr H.transfer.cabin_price.1.transposeZ (G.mantle.price _ H.spot))
      H.transfer.cabin_price.1)

lemma cabin_yaw {β : K → K} (a : Arc β) (m : Set.MapsTo β delta (disc R.P.p 0)) :
    Arc (fun z => cabin R g (rot (β z) x)) := by
  have e (z : K) : kZ (lab R (rot (β z) x)) = kZ (lab R x) := by
    rw [kZ_eq, kZ_eq, H.transfer.lab_srad, H.transfer.lab_srad, srad_rot]
  exact Arc.congr ((Arc.const ((kZ (lab R x) ^ 2)⁻¹)).smul
    (((Arc.const (Kin.cabinMat R.Q)ᵀ).mul (H.sample_yaw G a m)).mul
      (.const (Kin.cabinMat R.Q)))) (fun z _ => by rw [← e z]; rfl)

lemma yaw_room {y : K → KV 4} (ay : Arc y) (my : Set.MapsTo y delta (room R d x))
    {β : K → K} (a : Arc β) (m : Set.MapsTo β delta (disc R.P.p 0)) :
    Arc (fun z => cabin R g (rot (β z) (y z))) :=
  arc_diag (fun u z => cabin R g (rot (β z) (y u)))
    (fun _ hu => (H.move (my hu)).cabin_yaw G a m)
    (fun z _ => (H.rotated _).hol G (hol_rot_const (β z) ay (fun _ _ => Set.mem_univ _))
      (fun _ hu => H.rot_room _ (my hu)))

omit H in
lemma lifts {S : Set (KV 4)} (h : ∀ y ∈ S, ∃ d, Roof R j d y) :
    LiftsOn (cabin R g) S := by
  have l := (lab_lifts R).mono (Set.subset_univ S)
  have lz := (z_lifts (U := {z | High 0 (srad z)}) (fun _ h => h)).comp l
    (fun _ hy => (h _ hy).choose_spec.tiny)
  exact ((lz.pow 2).inv (fun _ hy => pow_ne_zero _ (h _ hy).choose_spec.z.ne_zero)).smul
    (((LiftsOn.const _).mul (G.mantle.lifts.comp l
      (fun _ hy => (h _ hy).choose_spec.spot))).mul (.const _))

variable (sym : ∀ z ∈ Lab.shell gate 1, (g 0 z).IsSymm)
include sym

lemma sample_sym : (g 0 (lab R x)).IsSymm := by
  have l := (H.sample_hol G).mono H.disc_room
  exact clip_eq H.w H.ext l.transposeZ l
    (fun _ hy ge => sym _ ((H.move (H.disc_room hy)).shell ge))

lemma symm : (cabin R g x).IsSymm := by
  change (_ • (_ * g 0 (lab R x) * _))ᵀ = _
  rw [Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_mul,
    (H.sample_sym G sym).eq, Matrix.transpose_transpose, ← mul_assoc]
  rfl

lemma calm (ν : Phase) : Kin.Calm ν (lab R x) g := by
  have b : HolAt (back R) (lab R x) := ⟨0, back_hol R⟩
  have bf : back R (lab R x) = x := H.transfer.cabin_lab x
  have fb y : lab R (back R y) = y := H.transfer.lab_cabin y
  have ev := b.contAtZ.tendsto
  rw [bf] at ev
  constructor
  · refine ((show HolAt (fun y => g 0 (lab R y)) (back R (lab R x)) from bf.symm ▸ ?_).comp b).congr ?_
    · exact (H.sample_hol G).atZ
        (Filter.mem_of_superset (discAF_mem ..) H.disc_room)
    · exact Filter.Eventually.of_forall fun y => congrArg (g 0) (fb y)
  · filter_upwards [ev (discAF_mem x R.w)] with y hy
    simpa only [fb] using (H.move (H.disc_room (show back R y ∈ _ from hy))).sample_sym G sym
  · intro θ
    filter_upwards [ev (discAF_mem x R.w)] with y hy
    have m := (H.move (H.disc_room (show back R y ∈ _ from hy))).spot
    rw [fb] at m
    exact G.mantle.neutral y m _

end Roof
end

section
variable [Zoom]

/-- Conjugation of a metric matrix. -/
def dye (J g : KMat 4 4) := Jᵀ * g * J

lemma dye_dye (J L g) : dye J (dye L g) = dye (L * J) g := by
  simp only [dye, Matrix.transpose_mul, mul_assoc]

lemma dye_one (g) : dye 1 g = g := by rw [dye, Matrix.transpose_one, one_mul, mul_one]

lemma dye_sub (J g h) : dye J (g - h) = dye J g - dye J h := by
  simp only [dye, mul_sub, sub_mul]

lemma dye_smul (J g) (a : K) : dye J (a • g) = a • dye J g := by
  rw [dye, dye, Matrix.mul_smul, Matrix.smul_mul]

lemma dye_price {p : ℝ} {J g : KMat 4 4} (j : Price 0 J) (h : Price p g) :
    Price p (dye J g) := pmull (pmulr j.transposeZ h) j

lemma dye_err {p : ℝ} {J g L h : KMat 4 4}
    (hp : 0 ≤ p) (u : Price 0 L) (w : Price 0 h)
    (j : Price p (J-L)) (b : Price p (g-h)) :
    Price p (dye J g - dye L h) := by
  have r := recover (j.mono hp) u
  have t := recover (b.mono hp) w
  exact pmaterr (pmull r.transposeZ t) u
    (pmaterr r.transposeZ w (by rw [← Matrix.transpose_sub]; exact j.transposeZ) b) j

lemma dye_symm {g : KMat 4 4} (h : g.IsSymm) (J) : (dye J g).IsSymm := by
  rw [Matrix.IsSymm, dye, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, h.eq, mul_assoc]

lemma dye_det (J g) : (dye J g).det = J.det ^ 2 * g.det := by
  rw [dye, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  ring

lemma dye_hol {X : Type} [Arcs X] {J g : X → KMat 4 4} {U}
    (j : Hol J U) (h : Hol g U) : Hol (fun x => dye (J x) (g x)) U :=
  (j.transposeZ.mul h).mul j

lemma dye_lifts {X Y : Type} [Reps X Y] {J g : X → KMat 4 4} {U}
    (j : LiftsOn J U) (h : LiftsOn g U) :
    LiftsOn (fun x => dye (J x) (g x)) U :=
  have t : LiftsOn (fun x => (J x)ᵀ) U := .matrix fun i k => j.entry k i
  (t.mul h).mul j

lemma mir : mirDisk = parityM := by
  unfold mirDisk parityM keta
  rw [Matrix.diagonal_neg]
  congr 1
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp

variable [AxK.Theory]

lemma dye_parity (g) : dye parityM g = mirDisk * g * mirDisk := by
  rw [dye, transpose_parityM, mir]

lemma arc_shift {b : K → K} {x : K → KV 4} (hb : Arc b) (hx : Arc x) :
    Arc (fun z => shiftT (b z) (x z)) :=
  ((hx.apply 0).add hb).ktx hx.ksp

lemma arc_rot {b : K → K} {x : K → KV 4} {t} (hb : Arc b) (hx : Arc x)
    (h : Set.MapsTo b delta (disc 0 t)) :
    Arc (fun z => rot (b z) (x z)) := by
  simpa only [rotM_mulVec] using arc_vec (hol_rotM t hb h) hx

lemma dye_twice (g) : dye parityM (dye parityM g) = g := by
  rw [dye_dye, parityM_mul_self, dye_one]

lemma invt {x} {S : Set (KV 4)}
    -- low-level parity form
    {f : KV 4 → KMat 4 4}
    (h : ∀ t z, ktx t z ∈ S → f (ktx t (-z)) = mirDisk * f (ktx t z) * mirDisk)
    (hx : x ∈ S) : f (parity x) = dye parityM (f x) := by
  rw [parity, h _ _ (by rwa [ktx_ksp]), ktx_ksp, dye_parity]
end

namespace Roof
variable [Request] [Design] [Block] [Loom]
variable [ArcTheory] [AxK.Theory] [AFTheory] [Kin.BridgeTheory]
variable {R : Range} {j d : ℝ} {x y : KV 4} (H : Roof R j d x)
include H

lemma mirror_lab (z : KV 4) : lab R (parity z) = parity (lab R z) := by
  simp only [lab, H.transfer.toLab_eq, parity, ksp_ktx, Matrix.mulVec_neg, smul_neg]
  rfl

lemma mirror_mat : Kin.cabinMat R.Q * parityM = parityM * Kin.cabinMat R.Q := by
  apply Matrix.mulVec_injective
  funext z
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, parityM_mulVec]
  have h := H.mirror_lab z
  rw [← parityM_mulVec (lab R z)] at h
  unfold lab Kin.toLab at h
  rw [Matrix.mulVec_smul] at h
  exact smul_right_injective _ (mon_pos _).ne' h

lemma mirror_room (hy : y ∈ room R d x) : parity y ∈ room R d (parity x) :=
  ⟨hy.1, by rw [parity, parity, ksp_ktx, ksp_ktx, neg_sub_neg]; exact hy.2.sub_symm⟩

lemma cabin_eq (g y) :
    cabin R g y = (kZ (lab R y) ^ 2)⁻¹ • dye (Kin.cabinMat R.Q) (g 0 (lab R y)) :=
  rfl

variable {g : LabTen} {p : ℝ} (G : R.Full j p g)
include G

lemma mirror (h : InvtT g (Lab.shell gate 1)) : cabin R g (parity x) =
    dye parityM (cabin R g x) := by
  refine clip_eq H.w H.ext
    (((H.same (srad_parity _)).hol G).comp (hol_parity.mono (Set.subset_univ _))
      (fun _ hy => H.mirror_room (H.disc_room hy)))
    (dye_hol (.const _) ((H.hol G).mono H.disc_room)) ?_
  intro y hy ge
  have h := invt (h 0) ((H.move (H.disc_room hy)).shell ge)
  rw [H.cabin_eq, H.cabin_eq, H.mirror_lab, kZ_eq, srad_parity, h,
    ← kZ_eq, dye_smul, dye_dye, dye_dye, H.mirror_mat]

lemma period (z : K) (hz : IntK z) :
    cabin R g (shiftT (K.pi*z/ftn) x) = cabin R g x := by
  have e : lab R (shiftT (K.pi*z/ftn) x) = shiftT (K.pi*z) (lab R x) := by
    rw [shiftT, shiftT, H.lab_time, H.lab_space, lab, H.transfer.toLab_eq, ksp_ktx,
      show ktx _ (ksp x) 0 = x 0 + K.pi*z/ftn from rfl, mul_add,
      mul_div_cancel₀ _ (mon_pos _).ne']
  rw [H.cabin_eq, H.cabin_eq, e, kZ_eq, srad_shiftT, ← kZ_eq, shiftT,
    G.mantle.period _ _ (by rw [ktx_ksp]; exact H.spot) z hz, ktx_ksp]
end Roof

/-! ## In body coordinates -/

namespace Shuttle
variable [Request] [Design] [Block] [Loom] [Tidy]
variable [ArcTheory] [ElemTheory] [AxK.Theory] [AFTheory]
variable [BellTheory] [TidyTheory] [Tip.TiltTheory]
variable [GenericTheory] [Cal.ZoomTheory]
variable [TransferTheory] [FilterTheory]
variable [SS.ToolsTheory]
variable [Kin.BridgeTheory]

variable (R : Shuttle)
lemma full : R.range.Full 13 0 R.sound := R.picture.full

lemma roof_exists (x) (hx : x ∈ R.yard) : ∃ d, Roof R.range 13 d x := by
  obtain ⟨d,H⟩ := hoop hx
  exact ⟨d, R.picture.valid, hx.1, H.rad, by
    change 2*R.k ≤ _; rarith [H.small, R.size]⟩

lemma reading_eq (i) (x) : R.reading i x = dye (R.stile i x) (R.cabin (R.pose i x)) := rfl

lemma reading_lifts (i) : LiftsOn (R.reading i) R.yard :=
  dye_lifts (R.stile_lifts i) ((Roof.lifts R.full R.roof_exists).comp (R.pose_lifts i)
    (fun _ hx => (hoop hx).choose_spec.pose_yard hx.1 i))

variable {R} {d : ℝ} {x y : KV 4}

namespace Hoop
variable (H : R.Hoop d x)
include H

lemma roof (hx : x ∈ extAF R.w) : Roof R.range 13 d x :=
  ⟨R.picture.valid, hx, H.rad, by change 2*R.k ≤ _; rarith [H.small,R.size]⟩

lemma pose_roof (hx : x ∈ extAF R.w) (i) : Roof R.range 13 d (R.pose i x) :=
  (H.pose_hoop i).roof (H.pose_yard hx i).1

lemma yaw_mem {β : K} (hb : β ∈ disc 0 0)
    (hy : y ∈ R.box d 0 x) : rot β y ∈ R.box d 0 x := by
  refine ⟨hy.1, High.sub_trans ?_ hy.2⟩
  have h := (turn_hol 0).mapsTo_disc (fun z _ => turn_price z) hb
  rw [turn_zero] at h
  rw [ksp_rot]
  conv => rhs; rhs; rw [← Matrix.one_mulVec (ksp y)]
  rw [← Matrix.sub_mulVec]
  rcases mem_disc.mp h with ⟨_,hq,g⟩
  exact (g.mulVec (H.box_hoop hy).place).high (by rarith [hq])

lemma yaw_pose_mem (i) {β : K} (hb : β ∈ disc 0 0)
    (hy : y ∈ R.box d R.w x) :
    rot (-β) (R.pose i (rot β y)) ∈ Roof.room R.range d (R.pose i x) := by
  have hm := H.yaw_mem hb (box_mono R.wpos.le hy)
  constructor
  · rw [time_rot, pose_first, pose_first, ← sub_div]
    change High (2*R.k - life) _
    zprice [mem_disc.mp (R.now_move i hm),ExactPrice.mon life]
  · change High (R.w-d) _
    have a := H.pose_space_err i hm
    have e : rot (R.phi i x) (rot β y) = rot β (rot (R.phi i x) y) := by
      rw [← rot_add, add_comm, rot_add]
    rw [e] at a
    refine High.sub_trans (b := ksp (rot (R.phi i x) y)) ?_
      (High.sub_trans (b := ksp (rot (R.phi i x) x)) ?_ ?_)
    · conv => rhs; rhs; rw [← rot_neg_rot β (rot _ y), ksp_rot]
      rw [ksp_rot, ← Matrix.mulVec_sub]
      exact hvecr (turn_price _) (a.high (by fare))
    · rw [ksp_rot,ksp_rot,← Matrix.mulVec_sub]; exact hvecr (turn_price _) hy.2
    · exact (H.pose_space_err i mem_box).sub_symm.high (by fare)

lemma reading_yaw (hx : x ∈ extAF R.w) (i)
    {y : K → KV 4} (ay : Arc y) (my : Set.MapsTo y delta (R.box d R.w x))
    {β : K → K} (a : Arc β) (m : Set.MapsTo β delta (disc (2*R.k) 0)) :
    Arc (fun z => R.reading i (rot (β z) (y z))) := by
  have b := m.mono_right (disc_anti (show 0 ≤ 2*R.k by fare))
  have v := arc_rot a ay b
  have mv := fun z (hz : z ∈ delta) => H.yaw_mem (b hz) (box_mono R.wpos.le (my hz))
  have j := H.stile_hol i v (fun z => mv z)
  have r := H.pose_hol i v (fun z => mv z)
  have t : Arc (fun z => rot (-β z) (R.pose i (rot (β z) (y z)))) :=
    arc_rot a.neg r (t := 0) (fun z hz => by
      have e := mem_disc.mp (b hz); simpa only [mem_disc,sub_zero] using e.neg)
  have g := (H.pose_roof hx i).yaw_room R.full t
    (fun _ hz => H.yaw_pose_mem i (b hz) (my hz)) a
    (m.mono_right (disc_anti (by
      change R.P.p ≤ _
      exact (H.roof hx).size.2.2.2.trans (by fare))))
  simp only [rot_rot_neg] at g
  exact (j.transposeZ.mul g).mul j

lemma reading_hol (hx : x ∈ extAF R.w) (i) : Hol (R.reading i) (R.box d R.w x) := by
  intro y ay my
  simpa only [rot_zero] using H.reading_yaw hx i ay my (.const 0) (fun _ _ => mem_disc_self)

lemma reading_disc (hx : x ∈ extAF R.w) (i) : Hol (R.reading i) (discAF R.w x) :=
  (H.reading_hol hx i).mono (H.af_box R.wpos.le)

lemma gap (hd : d ≤ 3*R.rim) (hx : x ∈ extAF R.w) (i) :
    Price (2*life - 4*R.fee) (R.reading i x - R.q.g x) := by
  refine clip R.wpos.le hx ((H.reading_disc hx i).sub (R.pilot_hol hx)) (fun y hy ge => ?_)
  exact (H.box_hoop (H.af_box (le_refl _) (discAF_mono R.wpos.le x hy))).match_pilot hd ge i

lemma cost (hx : x ∈ extAF R.w) (i) : Price 0 (R.reading i x) :=
  dye_price (H.stile_price i) ((H.pose_roof hx i).cost R.full)

lemma symmetric (hx : x ∈ extAF R.w) (i) : (R.reading i x).IsSymm :=
  dye_symm ((H.pose_roof hx i).symm R.full (R.inside.fit.symm 0)) _

end Hoop

/-! ## Track laws -/

lemma yard_same (hx : x ∈ R.yard) (e : srad y = srad x) : y ∈ R.yard := by
  simpa only [yard, extAF, Set.mem_ofPred_eq, chi, e] using hx

lemma reading_analytic (hx : x ∈ R.yard) (i) : Hol (R.reading i) (discAF R.w x) :=
  (hoop hx).choose_spec.reading_disc hx.1 i

lemma pose_mirror (R : Shuttle) (i) (x) : R.pose i (parity x) = parity (R.pose i x) := by
  simp only [pose, mount, tip, scale, rangeR, chi, srad_parity, phi, now]
  simp only [parity, ksp_ktx, Matrix.mulVec_neg]; rfl

lemma reading_mirror (hx : x ∈ R.yard) (i) :
    R.reading i (parity x) = dye parityM (R.reading i x) := by
  obtain ⟨d,H⟩ := hoop hx
  have g y : HolAt parity y := ⟨0, hol_parity.mono (Set.subset_univ _)⟩
  have j : R.stile i (parity x) * parityM = parityM * R.stile i x := by
    have e := jac_comp ((H.same (srad_parity _)).pose_at i) (g x)
    rw [funext (R.pose_mirror i), jac_comp (g _) (H.pose_at i), jac_parity, jac_parity] at e
    exact e.symm
  have t : parityM * R.stile i (parity x) = R.stile i x * parityM := by
    rw [← mul_one (parityM * _), ← parityM_mul_self, mul_assoc, ← mul_assoc (R.stile _ _),
      j, ← mul_assoc, ← mul_assoc, parityM_mul_self, one_mul]
  have e : R.cabin (parity (R.pose i x)) = dye parityM (R.cabin (R.pose i x)) :=
    (H.pose_roof hx.1 i).mirror R.full R.inside.fit.invt
  rw [reading_eq, reading_eq, pose_mirror, e, dye_dye, dye_dye, t]

variable (R)

/-- Change of origins: time advance (in inner units) and turn. -/
def aim (t β : K) (x : KV 4) := rot β (shiftT t x)

lemma time_aim (t β x) : aim t β x 0 = x 0 + t := rfl

lemma space_aim (t β x) : ksp (aim t β x) = turntable β *ᵥ ksp x := by
  rw [aim, ksp_rot, shiftT, ksp_ktx]

lemma rad_aim (t β x) : srad (aim t β x) = srad x := by rw [aim, srad_rot, srad_shiftT]

lemma now_aim (i t β x) : R.now i (aim t β x) = R.now (i + (ftn*t, β)) x := by
  simp only [now, time_aim, Prod.fst_add, mul_add]
  congr 1
  abel

lemma phi_aim (i t β x) :
    R.phi (i + (ftn*t, β)) x = R.phi i (aim t β x) + β := by
  simp only [phi, now_aim, Prod.snd_add]; abel

lemma pose_aim (i t β x) : R.pose (i + (ftn*t, β)) x = R.pose i (aim t β x) := by
  simp only [pose, mount, tip, scale, rangeR, chi, rad_aim, now_aim]
  rw [space_aim, phi_aim, turn_add, Matrix.mulVec_mulVec, Matrix.smul_mul, mul_assoc]

lemma shift_at (t x) : HolAt (shiftT t) x :=
  ⟨0,fun _ ax _ => arc_shift (.const t) ax⟩

lemma rot_point (β x) : HolAt (rot β) x :=
  ⟨0, (hol_rot_const β).mono (Set.subset_univ _)⟩

lemma aim_at (t β x) : HolAt (aim t β) x := (rot_point _ _).comp (shift_at _ _)

lemma aim_jac (t β x) : Cal.Jac (aim t β) x = rotM β := by
  unfold aim
  rw [jac_comp (rot_point _ _) (shift_at _ _), jac_shiftT, jac_rot, mul_one]

lemma reading_aim (hx : x ∈ R.yard) (i t β) :
    R.reading (i + (ftn*t, β)) x = dye (rotM β) (R.reading i (aim t β x)) := by
  obtain ⟨d,H⟩ := hoop hx
  rw [reading_eq, reading_eq, dye_dye, pose_aim]
  unfold stile
  rw [funext (R.pose_aim i t β), jac_comp ((H.same (rad_aim ..)).pose_at i)
    (aim_at ..), aim_jac]

lemma reading_add (hx : x ∈ R.yard) (i j : Mark) :
    R.reading (i+j) x = dye (rotM j.2) (R.reading i (aim (j.1/ftn) j.2 x)) := by
  simpa only [mul_div_cancel₀ _ (mon_pos _).ne', Prod.mk.eta] using
    R.reading_aim hx i (j.1/ftn) j.2

lemma reading_joint :
    LiftsOn (Function.uncurry R.reading) (Set.univ ×ˢ R.yard) := by
  let S := (Set.univ : Set Mark) ×ˢ R.yard
  have l : LiftsOn (fun p => aim (p.1.1/ftn) p.1.2 p.2) S :=
    model_rot.lifts.comp (LiftsOn.id.fst.snd.pair
      (model_shiftT.lifts.comp ((lifts_div LiftsOn.id.fst.fst _).pair LiftsOn.id.snd)
        (fun _ _ => Set.mem_univ _))) (fun _ _ => Set.mem_univ _)
  have g := (R.reading_lifts 0).comp l (fun _ h => yard_same h.2 (rad_aim ..))
  exact (dye_lifts (model_rotM.lifts.comp (show LiftsOn (fun p => p.1.2) S from LiftsOn.id.fst.snd)
    (fun _ _ => Set.mem_univ _)) g).congr (fun p h => by
      simpa only [Function.uncurry, zero_add] using (R.reading_add h.2 0 p.1).symm)

/-- A clock period in track coordinates. -/
def cycle (z : K) : Mark := (R.lam * (K.pi * z), R.yaw * (K.pi * z))

variable {z : K}

lemma now_cycle (hz : IntK z) (i x) :
    R.now (i + R.cycle z) x = R.now i x + K.pi*z := by
  simp only [now, cycle, Prod.fst_add]
  rw [add_right_comm, R.lab_period .one _ _ hz]

lemma phi_cycle (hz : IntK z) (i x) : R.phi (i + R.cycle z) x = R.phi i x := by
  rw [phi, phi, R.now_cycle hz, R.angle_period _ _ _ hz]
  exact add_sub_add_right_eq_sub ..

lemma pose_cycle (hz : IntK z) (i x) :
    R.pose (i + R.cycle z) x = shiftT (K.pi*z/ftn) (R.pose i x) := by
  have p (t) : R.α (t + K.pi*z) = R.α t := R.picture.tilt.period _ _ hz
  simp only [pose, mount, tip, R.now_cycle hz, R.phi_cycle hz, p, add_div, shiftT, ksp_ktx]
  rfl

lemma reading_cycle (hx : x ∈ R.yard) (hz : IntK z) (i) :
    R.reading (i + R.cycle z) x = R.reading i x := by
  obtain ⟨d,H⟩ := hoop hx
  have p : R.cabin (shiftT (K.pi*z/ftn) (R.pose i x)) = R.cabin (R.pose i x) :=
    (H.pose_roof hx.1 i).period R.full z hz
  rw [reading_eq, reading_eq, R.pose_cycle hz, p]
  unfold stile
  rw [funext (R.pose_cycle hz i), jac_comp (shift_at ..) (H.pose_at i), jac_shiftT, one_mul]

lemma reading_motion (hx : x ∈ R.yard) (H : R.Hoop d x) (i : Mark)
    {j : K → Mark} (aj : Arc j) (mj : Set.MapsTo j delta (disc (2*R.k) i))
    {y : K → KV 4} (ay : Arc y) (my : Set.MapsTo y delta (R.box d R.w x)) :
    Arc (fun z => R.reading (j z) (y z)) := by
  let b z := (j z - i).2
  let t z := (j z - i).1 / ftn
  let v z := shiftT (t z) (y z)
  have a := aj.sub (.const i)
  have av : Arc v := arc_shift (arc_div a.fst _) ay
  have mv : Set.MapsTo v delta (R.box d R.w x) := by
    intro z hz
    refine ⟨?_,?_⟩
    · change High _ (y z 0 + t z - _)
      rw [add_sub_right_comm]
      exact (my hz).1.add ((mem_disc.mp (mj hz)).fst.div (ExactPrice.mon _).low)
    · change High _ (ksp (shiftT _ _) - _)
      rw [shiftT,ksp_ktx]
      exact (my hz).2
  have mb : Set.MapsTo b delta (disc (2*R.k) 0) :=
    fun _ hz => by rw [mem_disc,sub_zero]; exact (mem_disc.mp (mj hz)).snd
  have g := H.reading_yaw hx.1 i av mv a.snd mb
  have u := hol_rotM 0 a.snd (mb.mono_right (disc_anti (by fare)))
  refine ((u.transposeZ.mul g).mul u).congr ?_
  intro z hz
  have h := R.reading_add (H.box_yard hx.1 (my hz)) i (j z-i)
  rw [add_sub_cancel] at h
  exact h.symm

end Shuttle

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Bridge
