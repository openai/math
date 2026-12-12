import Mathlib.LinearAlgebra.Complex.Determinant
import OAI.Geometry.DifferentialTopology.Surgery.ComplementFillings
import OAI.Geometry.DifferentialTopology.Surgery.LoopFraming

/-!
Extend normal coframes over an immersed disk and thicken the disk while controlling the framing
along its boundary.
-/

/-! Annuli and radii. -/

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff

noncomputable section

def zeroSection (P : Set ℂ) : Set ComplexPlanePair := P×ˢ {0}

lemma isCompact_zeroSection {P : Set ℂ} (k : IsCompact P) : IsCompact (zeroSection P) :=
 k.prod isCompact_singleton

def unitCircleSet : Set ℂ := sphere 0 1

lemma isCompact_unitCircleSet : IsCompact unitCircleSet := isCompact_sphere _ _

@[simp] lemma mem_unitCircleSet {x} : x ∈ unitCircleSet ↔ ‖x‖ = 1 := mem_sphere_zero_iff_norm

lemma zeroSection_unitCircleSet : zeroSection unitCircleSet = rootCircle := by
  ext; simp [zeroSection, rootCircle_iff]

variable {r s : ℝ} {z : ℂ}

def closedAnnulus (r:ℝ): Set ℂ:={z | r≤‖z‖∧ ‖z‖≤1}

def complexDisk (r : ℝ) : Set ℂ := closedBall 0 r

@[simp] lemma complexDisk_mem : z ∈ complexDisk r ↔ ‖z‖ ≤ r := mem_closedBall_zero_iff

lemma isCompact_complexDisk (r) : IsCompact (complexDisk r) := isCompact_closedBall ..

lemma closedAnnulus_sub (r) : closedAnnulus r ⊆ closedUnitDisk :=
  fun _ w => mem_closedUnitDisk.mpr w.2

lemma isCompact_closedAnnulus (r) : IsCompact (closedAnnulus r) :=
  isCompact_closedUnitDisk.of_isClosed_subset
 ((isClosed_le continuous_const continuous_norm).inter
     (isClosed_le continuous_norm continuous_const))
 (closedAnnulus_sub r)

lemma zeroSection_mono {S T} (h : S ⊆ T) : zeroSection S ⊆ zeroSection T := prod_mono h le_rfl

lemma unitCircleSet_closedAnnulus (h : r ≤ 1) : unitCircleSet ⊆ closedAnnulus r := by
  intro _ s; rw[mem_unitCircleSet] at s;exact ⟨s ▸ h, s.le⟩

lemma closedAnnulus_close
   {P : ℂ→Prop}(h : ∀x ∈ unitCircleSet, ∀ᶠz in 𝓝[closedUnitDisk] x, P z) :
   ∀ᶠr : ℝ in 𝓝 1, ∀z ∈ closedAnnulus r, P z := by
 obtain ⟨a,e,c⟩:= Metric.eventually_nhds_iff.mp <|
    (OAI.Topology.Compactness.eventually_forall_fiber isCompact_closedUnitDisk) continuous_norm.continuousOn
        (fun z _ s => h z (mem_unitCircleSet.mpr s))
 filter_upwards [lt_mem_nhds <| sub_lt_self (1:ℝ) e] with r i z w
 exact c (show dist ‖z‖ 1 < a by rw[Real.dist_eq, abs_lt];constructor <;>linarith [w.1, w.2])
       z (mem_closedUnitDisk.mpr w.2) rfl

lemma zeroSection_close
   {U : Set ComplexPlanePair} (h : U∈𝓝ˢ rootCircle) : ∀ᶠr : ℝ in 𝓝 1,
     zeroSection (closedAnnulus r) ⊆ U := by
   filter_upwards [closedAnnulus_close (P := fun z => (z, 0) ∈ U)
     (fun _ m => (continuousAt_id.prodMk continuousAt_const).continuousWithinAt
        (mem_nhdsSet_iff_forall.mp h _ (rootCircle_iff.mpr ⟨mem_unitCircleSet.mp m, rfl⟩)))]
   rintro _ f ⟨x, _⟩ ⟨i, rfl⟩
   exact f x i

def scaleBase (r : ℝ) : ComplexPlanePair→L[ℝ] ComplexPlanePair := (r • (1 : ℂ→L[ℝ] ℂ)).prodMap 1

lemma scaleBase_eq (u : ComplexPlanePair) : scaleBase r u = (r • u.1, u.2) := rfl

lemma scaleBase_invertible (a : r ≠ 0) : (scaleBase r).IsInvertible := invertible_inj fun _ _ e =>
 let h := congrArg Prod.snd e
 let k := congrArg Prod.fst e
 Prod.ext (smul_right_injective ℂ a k) h

lemma scaleBase_linv (a : r ≠ 0) (u : ComplexPlanePair) : scaleBase r⁻¹ (scaleBase r u) = u :=
  Prod.ext (inv_smul_smul₀ a _) rfl

lemma scaleBase_rinv (a : r ≠ 0) (u : ComplexPlanePair) : scaleBase r (scaleBase r⁻¹ u) = u :=
  Prod.ext (smul_inv_smul₀ a _) rfl

lemma scaleBase_regularAt (a : r ≠ 0) (u : ComplexPlanePair) : RegularAt (scaleBase r) u :=
  RegularAt.of_invertible (by fun_prop)
    (by rw[ContinuousLinearMap.ext (d_lin (scaleBase r) u)];exact scaleBase_invertible a)

def scaledCircle (r : ℝ) : UnitCircle→ComplexPlanePair := scaleBase r ∘ rootParam

@[simp] lemma scaledCircle_one : scaledCircle 1 = rootParam :=
  funext fun _ => Prod.ext (one_smul ℝ _) rfl

lemma scaledCircle_zeroSection {t : ℝ} (m : t ∈ Icc r 1) (a : 0 ≤ t) (x : UnitCircle) :
    scaledCircle t x ∈ zeroSection (closedAnnulus r) := by
 refine ⟨?_, rfl⟩
 have e:‖t•x.val‖=t:=by rw[norm_smul,UnitSphere.unit,mul_one,Real.norm_eq_abs,abs_of_nonneg a]
 exact ⟨m.1.trans e.ge, e.le.trans m.2⟩

open AffineMap in
lemma scaledCircle_homotopic {a b : ℝ} {U : Set ComplexPlanePair} {K : Set ℝ}
  (c : Convex ℝ K)(i : a ∈ K)(j : b ∈ K)(m : ∀t ∈ K, ∀x, scaledCircle t x ∈ U) :
  DifferentialTopology.HomotopicOn (scaledCircle a) (scaledCircle b) univ U := by
 apply HomotopicOn.intro (fun z => scaledCircle (lineMap a b z.1) z.2)
 · unfold scaledCircle
   change ContinuousOn (fun z : ℝ × UnitCircle => (lineMap a b z.1 • z.2.val, (0 : ℂ))) _
   fun_prop
 · exact fun _ w => m _ (c.mapsTo_lineMap i j w.1) _
 · intro _ _; simp
 intro _ _; simp

lemma Untwisted.of_regular_scaled {f : ChartMap} (v : Untwisted f)
   (a : 0 < r)(i : r ≤ 1)(h : ∀x ∈ zeroSection (closedAnnulus r), RegularAt f x) :
   Untwisted (f ∘ scaleBase r) := by
 have s := scaledCircle_homotopic (convex_Icc r (1 : ℝ)) ⟨le_rfl, i⟩ ⟨i, le_rfl⟩
    (fun _ m x => scaledCircle_zeroSection m (a.le.trans m.1) x)
 have t := s.compWith (h := ambientDeriv f)
    (fun x m => (h x m).smoothAt.ambientDeriv.cont.continuousWithinAt)
    (S := invertibles ComplexPlanePair ComplexPlanePair) (fun x m => (h x m).invertible)
 rw[scaledCircle_one] at t
 have e :
     ambientDeriv (f∘scaleBase r) ∘ rootParam = fun x => ambientDeriv f
       (scaledCircle r x) ∘L scaleBase r := by
   funext x
   erw[Function.comp_apply, ambientDeriv_comp (scaleBase_regularAt a.ne' _).smoothAt
      (h _ (s.maps <|mem_univ x)).smoothAt,ContinuousLinearMap.ext (d_lin (scaleBase r) _)]
   rfl
 rw [Untwisted, e]
 exact (t.nullhomotopicOn v).compCLM (NullhomotopicOn.const (scaleBase_invertible a.ne'))

end

end OAI.Geometry.DifferentialTopology.Surgery

/-! Extend a framed disk cap relative to an annular collar. -/

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff

noncomputable section

lemma detSign_conj : detSign Complex.conjCLE.toContinuousLinearMap = -1 := by
 apply detSign_minus
 change Complex.conjAe.toLinearEquiv.toLinearMap.det < 0
 simp

lemma exists_invertible_of_sign (x : ℤˣ) : ∃M : ℂ →L[ℝ] ℂ, M.IsInvertible ∧ detSign M = x := by
 rcases Int.units_eq_one_or x with e|e
 · exact ⟨_, invertible_one _, by rw[detSign_one, e]⟩
 exact ⟨_, ContinuousLinearMap.isInvertible_equiv, e ▸ detSign_conj⟩

variable {f : ChartMap} {V : Set ComplexPlanePair}

structure DiskCap (f : ChartMap) (V : Set ComplexPlanePair) : Prop where
 regular : ∀z ∈ zeroSection closedUnitDisk, RegularAt f z
 interior : ∀z,‖z‖ < 1→coreDisk f z ∈ V

lemma DiskCap.thickeningAt (a : DiskCap f V) {x} (h : x ∈ closedUnitDisk) :
    ThickeningAt f (coreDisk f) x :=
  ⟨a.regular _ ⟨h, rfl⟩, .rfl⟩

lemma DiskCap.untwisted (a : DiskCap f V) : Untwisted f :=
 nullhomotopicOn_ambientDeriv (U := zeroSection closedUnitDisk)
    ((NullhomotopicOn.compWith (p := fun t : ℂ => (t, 0))
      ((NullhomotopicOn.of_homotopic_const closedUnitDisk_homotopicOn.swap (mem_closedUnitDisk.mpr <| by simp)).precomp
         (p := Subtype.val) continuous_subtype_val.continuousOn (J := univ) (fun _ _ => circle_mem_disk _))
      (by fun_prop) (fun _ w=>⟨w,rfl⟩))) a.regular

lemma exists_oriented_thickening {f : ℂ→ComplexPlanePair} (a : ∀x ∈ closedUnitDisk, ImmersionAt f x)
    {p : ℂ} (u : p ∈ closedUnitDisk) (s : ℤˣ) :
 ∃d : ChartMap, (∀x ∈ closedUnitDisk, ThickeningAt d f x) ∧ detSign (ambientDeriv d (p, 0)) =
   s := by
 obtain ⟨d, i⟩ := exists_thickening a
 obtain ⟨m, h, b⟩ := exists_invertible_of_sign (s * detSign (ambientDeriv d (p, 0)))
 let w := reframe d (fun _ => m)
 have z : ∀x ∈ closedUnitDisk, ThickeningAt w f x := fun x e => (i x e).reframe (by fun_prop) h
 refine ⟨_, z, ?_⟩
 have pv :=
   localSign_normalTransition (.std ComplexPlanePair) (.std ComplexPlanePair) (z p u) (i p u)
 erw [localSign_euclideanRetract (z p u).regularAt, localSign_euclideanRetract (i p u).regularAt,
     (i p u).normalTransition_reframe _, b,
     mul_left_comm, Int.units_mul_self, mul_one] at pv
 exact pv

lemma exists_regular_cap (o : IsOpen V)
    (m : InjectiveRegularOn f rootCircle)(q : Untwisted f)
    (p : BoundsIn V (f ∘ rootParam)) :
   ∃g, f=ᶠ[𝓝ˢ rootCircle]g ∧ (∀z ∈ zeroSection closedUnitDisk, RegularAt g z ∧ g z ∈ V) := by
 obtain ⟨d, a⟩ := p.exists_diskFilling
 have dck {x : ℂ}(u : x ∈ unitCircleSet) : (x, (0 : ℂ)) ∈ rootCircle :=
   zeroSection_unitCircleSet ▸ (show _ ∈ zeroSection unitCircleSet from ⟨u, rfl⟩)
 have i : GenericImmersion (coreDisk f) unitCircleSet V :=
   ⟨fun _ x => (show ThickeningAt f (coreDisk f) _ from
        ⟨m.regularAt _ (zeroSection_unitCircleSet ▸ (show _ ∈ zeroSection unitCircleSet from ⟨x, rfl⟩)), .rfl⟩).immersionAt,
    fun x u y v k _ h=>False.elim (k <| Prod.mk.inj (m.inj (dck u) (dck v) h)|>.1)⟩
 have v : EqOn (coreDisk f) d (unitCircleSet∩closedUnitDisk) :=
   fun x w => (congrFun a.boundary_eq ⟨x, w.1⟩).symm
 obtain ⟨j, ⟨b, c⟩, r⟩ :=
   ((frequently_genericImmersion isCompact_closedUnitDisk isCompact_unitCircleSet a.continuousOn
         plane_localDim i v).and_eventually
     (compactOpenNhds_open isCompact_closedUnitDisk (.refl _) o a.mapsTo)).exists
 obtain ⟨t, h, z⟩ :=
   exists_oriented_thickening c.immersion (circle_mem_disk 1)
     (detSign (ambientDeriv f (rootParam 1)))
 have l: DiskCap t V:=⟨fun x w=>by rcases x with ⟨u,v⟩;rcases w with ⟨y,rfl⟩;exact (h _ y).regularAt,
    fun u e=>by rw [coreDisk,(h _ (mem_closedUnitDisk.mpr e.le)).apply_zero];exact r (mem_closedUnitDisk.mpr e.le)⟩

 have g : ∀z ∈ zeroSection closedUnitDisk, t z ∈ V := by
   rintro ⟨x, _⟩ ⟨u, rfl⟩
   exact (h x u).apply_zero ▸ r u
 have n : rootCircle ⊆ zeroSection closedUnitDisk :=
   zeroSection_unitCircleSet ▸ zeroSection_mono (fun _ i => mem_closedUnitDisk.mpr
       (mem_unitCircleSet.mp i).le)
 have s : EqOn f t rootCircle := by
   rintro _ ⟨x, rfl⟩
   exact ((h _ (circle_mem_disk x)).apply_zero.trans (b.eqOn x.prop)).symm
 obtain ⟨e, y, _, w⟩ := (Untwisted.isotopic m (fun _ m => l.regular _ (n m)) q l.untwisted
    (o.mem_nhdsSet.mpr <| Set.mapsTo_iff_image_subset.symm.mpr fun _ m=>s m ▸ g _ (n m))
    s z.symm).swap
 exact ⟨_, w.symm, fun x u => ⟨(l.regular _ u).compWith (y.regularAt _), y.mapsTo (g x u)⟩⟩

variable {r : ℝ}

lemma regular_scaled_near_circle (f : ChartMap) (a : 0 < r) (h : ∀x ∈ zeroSection closedUnitDisk,
      RegularAt f x ∧ f x ∈ V) :
    ∀x ∈ zeroSection (complexDisk r), RegularAt (f ∘ scaleBase r⁻¹) x ∧ (f ∘ scaleBase r⁻¹) x ∈
      V := by
 rintro ⟨x, _⟩ ⟨i, rfl⟩
 have w : r⁻¹ • x ∈ closedUnitDisk := mem_closedUnitDisk.mpr (by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr a)]
    simpa [a.ne'] using mul_le_mul_of_nonneg_left (complexDisk_mem.mp i) (inv_pos.mpr a).le)
 have j : scaleBase r⁻¹ (x, 0) ∈ zeroSection closedUnitDisk := ⟨w, rfl⟩
 exact ⟨(scaleBase_regularAt (inv_ne_zero a.ne') _).compWith (h _ j).1, (h _ j).2⟩

/-- Fill the framed loop while preserving the collar. -/
lemma diskCap_fill
   (o : IsOpen V) (a : 0 < r)(p : r ≤ 1)
   (m : InjectiveRegularOn f (zeroSection (closedAnnulus r))) (q : Untwisted f)
   (w : ∀x ∈ closedAnnulus r,‖x‖ < 1→coreDisk f x ∈ V)
   (t : BoundsIn V (f∘ scaledCircle r)) :
   ∃g, DiskCap g V ∧ f=ᶠ[𝓝ˢ (zeroSection (closedAnnulus r))] g := by
 have h : MapsTo (scaleBase r) rootCircle (zeroSection (closedAnnulus r)) := by
    rintro _ ⟨x, rfl⟩;exact scaledCircle_zeroSection ⟨le_rfl, p⟩ a.le _

 have b : InjectiveRegularOn (scaleBase r) rootCircle :=
   ⟨fun _ _ => scaleBase_regularAt a.ne' _, (scaleBase_invertible a.ne').injective.injOn⟩
 obtain ⟨d, i, s⟩ := exists_regular_cap o (b.compWith m h) (q.of_regular_scaled a p m.regularAt) t
 have j :
    ∀x ∈ zeroSection (closedAnnulus r) ∩ zeroSection (complexDisk r), f=ᶠ[𝓝 x] d ∘ scaleBase r⁻¹ := by
   rintro z ⟨u, v⟩
   have l:scaleBase r⁻¹ z∈rootCircle:=rootCircle_iff.mpr <|
     ⟨(by simp [scaleBase_eq, abs_of_pos a,
          le_antisymm (complexDisk_mem.mp v.1) u.1.1, a.ne']), v.2⟩
   filter_upwards[(scaleBase r⁻¹).continuous.continuousAt.eventually
       (i.filter_mono (nhds_le_nhdsSet l))]
      with x e using by simpa only [Function.comp_apply,scaleBase_rinv a.ne'] using e
 obtain ⟨g, x, y⟩ :=
   glue_germs (isCompact_zeroSection (isCompact_closedAnnulus _)) (isCompact_zeroSection
       (isCompact_complexDisk _)) j
 have z : ∀v ∈ zeroSection closedUnitDisk, RegularAt g v ∧ (‖v.1‖ < 1→g v ∈ V) := by
   rintro ⟨z, _⟩ ⟨u, rfl⟩
   rcases le_total r ‖z‖ with e|e

   · have r1 : z ∈ closedAnnulus r := ⟨e, mem_closedUnitDisk.mp u⟩
     have r2 : (z, 0) ∈ zeroSection (closedAnnulus r) := ⟨r1, rfl⟩
     have g1:=x.filter_mono <|nhds_le_nhdsSet r2
     exact ⟨(m.regularAt _ r2).congr g1, fun v => g1.eq_of_nhds ▸ w z r1 v⟩
   have r1 : (z, 0) ∈ zeroSection (complexDisk r) := ⟨complexDisk_mem.mpr e, rfl⟩
   have g2:=y.filter_mono <|nhds_le_nhdsSet r1
   have r2 := regular_scaled_near_circle d a s _ r1
   exact ⟨r2.1.congr g2, fun _ => g2.eq_of_nhds ▸ r2.2⟩
 exact ⟨g, ⟨fun y w => (z y w).1, fun t u => (z (t, 0) ⟨mem_closedUnitDisk.mpr u.le, rfl⟩).2 u⟩,
     x.symm⟩

end

end OAI.Geometry.DifferentialTopology.Surgery

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff

noncomputable section

lemma plane_det (A : ℂ→L[ℝ] ℂ) : A.det = (A 1).re*(A Complex.I).im-(A Complex.I).re*(A 1).im := by
 change LinearMap.det A.toLinearMap = _
 rw[←LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
 simp [LinearMap.toMatrix_apply]

lemma plane_positive_div {x : ℂ} (v : x ≠ 0) : 0 < (ContinuousLinearMap.mul ℝ ℂ x⁻¹).det := by
 rw[plane_det]
 set y := x⁻¹
 have z : y ≠ 0 := inv_ne_zero v
 have := Complex.normSq_pos.mpr z
 simp [Complex.normSq_apply] at *
 nlinarith

section
variable {a b : ℝ} {A B : ℂ→L[ℝ] ℂ}

lemma det_pos_convexCombination (u : 0 < A.det) (v : 0 < B.det)
   (x : ℂ)(s : A x = 1)(t : B x = 1)(r : 0 ≤ a)(q : 0 ≤ b)(h : a+b = 1) :
   0 < (a•A + b•B).det := by
 have m := invertible_det.mpr u.ne'
 have n := invertible_det.mpr v.ne'
 let d := B ∘L A.inverse
 have p : 0 < d.det := by
   rw[← detSign_eq_one_iff (n.comp m.inverse), detSign_comp n m.inverse, detSign_inv m,
      (detSign_eq_one_iff m).mpr u, (detSign_eq_one_iff n).mpr v, mul_one]
 have i : d 1 = 1 := by
   change B (A.inverse 1) = 1
   rw[←s, m.inverse_apply_self, s, t]
 have j : 0 < ((a • (1 : ℂ→L[ℝ] ℂ)) + b•d).det := by
   rw[plane_det]
   have e:0<(d Complex.I).im:=by simpa [plane_det,i] using p
   simp [i, h]
   by_cases w : b = 0
   · nlinarith
   nlinarith [mul_pos (q.lt_of_ne' w) e]
 have e : a•A+b•B = ((a • (1 : ℂ→L[ℝ] ℂ)) + b•d) ∘L A := ContinuousLinearMap.ext fun _ => by
    simp [d, m.inverse_apply_self]
 have l := invertible_det.mpr j.ne'
 rw[e, ←detSign_eq_one_iff (l.comp m), detSign_comp l m, (detSign_eq_one_iff l).mpr j,
     (detSign_eq_one_iff m).mpr u, mul_one]

end

variable {X : Type}
 [TopologicalSpace X] [SmoothRetract X]

def PositiveThickening (b : Orientation X ℂ) (f : X→ComplexPlanePair) (j : X× ℂ→ComplexPlanePair)
    (x : X) :=
 ThickeningAt j f x ∧ localSign (b.prod (.std _)) (.std _) j (x, 0) = 1

variable {bX : Orientation X ℂ} {f : X→ComplexPlanePair} {j k : X× ℂ→ComplexPlanePair} {x : X}

lemma PositiveThickening.near (h : PositiveThickening bX f j x) :
    ∀ᶠu in 𝓝 x, PositiveThickening bX f j u := by
 filter_upwards [h.1.eventually,
  (continuousAt_id.prodMk continuousAt_const).eventually <| h.1.regularAt.localSign_eventually
    (bX.prod (.std _)) (.std _)] with y i p using ⟨i, p.trans h.2⟩

lemma positiveThickening_exists (bX : Orientation X ℂ) (a : ImmersionAt f x) :
    ∃j, PositiveThickening bX f j x := by
 obtain ⟨j, h⟩ := immersionAt_thickeningAt a ℂ (by simp [bX.hasDimension x])
 obtain ⟨m, r, s⟩ := exists_invertible_of_sign (localSign (bX.prod (.std _)) (.std _) j (x, 0))
 have p := h.reframe (SmoothAt.away x m) r
 refine ⟨_, p, ?_⟩
 erw [localSign_normalTransition _ _ p h, h.normalTransition_reframe, s, Int.units_mul_self]

lemma PositiveThickening.sign_transition (h : PositiveThickening bX f j x)
    (t : PositiveThickening bX f k x) :
    detSign (normalTransition j k x) = 1 := by
 have v := (localSign_normalTransition (bX.prod (.std _)) (.std _) h.1 t.1).symm
 rw[h.2, t.2, one_mul] at v; exact v

abbrev ComplexCoframe := ComplexPlanePair→L[ℝ] ℂ

def positiveCoframes (u : Orientation X ℂ) (f : X→ComplexPlanePair) (x : X) (v : ComplexPlanePair) :
    Set ComplexCoframe :=
  {d| d v=1 ∧ (∀z,d (ambientDeriv f x z)=0) ∧
                ∀j, PositiveThickening u f j x → 0 < (d ∘L verticalDeriv j x).det}

lemma positiveCoframes_agree {v : ComplexPlanePair} {d : ComplexCoframe}
    (a : d ∈ positiveCoframes bX f x v)
   (t : ThickeningAt j f x)(w : ComplexPlanePair) :
     d (verticalDeriv j x (normalComponent j x w)) = d w := by
 obtain ⟨u, z, e⟩ := t.span w
 erw [tangentProj_euclidean_apply (f x) w] at e
 rw[e, map_add, map_add d, t.normalComponent_base, a.2.1 u, t.normalComponent_verticalDeriv,
     zero_add, zero_add]

lemma positiveCoframes_convex {v : ComplexPlanePair} : Convex ℝ (positiveCoframes bX f x v) := by
 intro d m e n α β a w i
 refine ⟨by rw[add_apply,smul_apply,smul_apply,m.1,n.1,←add_smul,i,one_smul],?_,
          fun j t => ?_⟩
 · intro z;rw[add_apply, smul_apply, smul_apply, m.2.1, n.2.1, smul_zero, smul_zero, add_zero]
 exact det_pos_convexCombination (m.2.2 _ t) (n.2.2 _ t) (normalComponent j x v)
       ((positiveCoframes_agree m t.1 v).trans m.1) ((positiveCoframes_agree n t.1 v).trans n.1) a w i

def normalizedCoframe (j : X× ℂ→ComplexPlanePair) (x : X) (v : ComplexPlanePair) : ComplexCoframe :=
   ContinuousLinearMap.mul ℝ ℂ (normalComponent j x v)⁻¹ ∘L normalComponent j x

lemma positiveCoframes_positiveFiber {v : ComplexPlanePair} (a : PositiveThickening bX f j x)
    (m : normalComponent j x v ≠ 0) : normalizedCoframe j x v ∈ positiveCoframes bX f x v := by
 refine ⟨inv_mul_cancel₀ m, ?_, ?_⟩
 · intro z; rw [normalizedCoframe, ContinuousLinearMap.comp_apply, a.1.normalComponent_base, map_zero]
 intro k t
 let p := plane_positive_div m
 let i := invertible_det.mpr p.ne'
 have h := t.1.invert a.1
 change 0 < (((ContinuousLinearMap.mul ℝ ℂ (normalComponent j x v)⁻¹) ∘L normalTransition k j
       x).det)
 erw [←detSign_eq_one_iff (i.comp h), detSign_comp i h, (detSign_eq_one_iff i).mpr p,
     t.sign_transition a, one_mul]

variable (b : Orientation X ℂ) {K : Set ComplexPlanePair}
  {M : X→ComplexPlanePair→L[ℝ] ComplexPlanePair}
    (m : ∀x, NormalProjection (M x) f x)
include m

lemma exists_smooth_coframe (k : IsCompact K)
    {R : ComplexPlanePair→X}{T : ComplexPlanePair→ComplexPlanePair}
    (a : ∀y ∈ K, SmoothAt R y)(s : ∀y ∈ K, SmoothAt T y)
    (u : ∀y ∈ K, M (R y) (T y) ≠ 0) :
    ∃d : ComplexPlanePair→ComplexCoframe, (∀y, SmoothAt d y) ∧ ∀y ∈ K, d y ∈
      positiveCoframes b f (R y) (T y) := by
 refine smooth_selection k (fun _ _ => positiveCoframes_convex) fun y i => ?_
 obtain ⟨j, t⟩ := positiveThickening_exists b (m (R y)).immersionAt
 let v z := normalComponent j (R z) (T z)
 have g := t.1.normalComponent_smoothAt
 have a := a _ i;have s := s _ i
 have h : v y ≠ 0 := by
    obtain ⟨x, z, e⟩ := t.1.span (T y)
    erw[tangentProj_euclidean_apply (f (R y)) (T y)] at e
    unfold v; erw[e, map_add, t.1.normalComponent_base, t.1.normalComponent_verticalDeriv, zero_add]
    intro d
    apply u y i
    erw[e, d, map_zero, add_zero, (m _).kills]
 have l: SmoothAt v y:=by unfold v;fun_prop

 refine ⟨fun z => normalizedCoframe j (R z) (T z), ?_, Eventually.filter_mono nhdsWithin_le_nhds ?_⟩
 · unfold normalizedCoframe; change SmoothAt (fun z => ContinuousLinearMap.mul ℝ ℂ (v z)⁻¹ ∘L normalComponent j (R z)) y; fun_prop
 filter_upwards[a.cont.eventually t.near, l.cont.eventually_ne h] with z i
   j using positiveCoframes_positiveFiber i j

abbrev ComplexFrame := ℂ→L[ℝ] ComplexPlanePair

structure NormalFrame (m : ComplexPlanePair→L[ℝ] ComplexPlanePair) (d : ComplexCoframe)
    (n : ComplexFrame) :
    Prop where
 left_inv : ∀z, d (n z) = z
 right_eq_proj : ∀w, n (d w) = m w

omit m in
lemma normalFrame_convex {p : ComplexPlanePair→L[ℝ] ComplexPlanePair} {d : ComplexCoframe} :
    Convex ℝ {n|NormalFrame p d n}:=by
 intro u i v j l r _ _ h
 exact ⟨fun y => by
   rw [add_apply, smul_apply, smul_apply, map_add, map_smul, map_smul, i.left_inv, j.left_inv,
       ←add_smul, h, one_smul],
        fun y=>by rw [add_apply,smul_apply,smul_apply,i.right_eq_proj,j.right_eq_proj,←add_smul,h,one_smul]⟩

def frameOfCoframe (p : ComplexPlanePair→L[ℝ] ComplexPlanePair) (d : ComplexCoframe)
    (j : X× ℂ→ComplexPlanePair) (x : X) :
    ComplexFrame :=
 p ∘L verticalDeriv j x ∘L (d ∘L verticalDeriv j x).inverse

lemma positiveCoframes_frameOfCoframe {d : ComplexCoframe} {v : ComplexPlanePair}
    (s : d ∈ positiveCoframes b f x v)(t : PositiveThickening b f j x) :
    NormalFrame (M x) d (frameOfCoframe (M x) d j x) := by
 have h := (invertible_det.mpr (s.2.2 _ t).ne')
 refine ⟨?_, ?_⟩
 · intro z
   have e(y : ComplexPlanePair) : d (M x y) = d y := by
     obtain ⟨u, e⟩ := (m x).span y
     erw [tangentProj_euclidean_apply (f x) y] at e
     exact ((congrArg d e).trans ((map_add d ..).trans (by rw [s.2.1, zero_add]))).symm
   rw[frameOfCoframe, ContinuousLinearMap.comp_apply, e]
   exact h.self_apply_inverse _
 intro z
 obtain ⟨u, w, e⟩ := t.1.span z
 erw [tangentProj_euclidean_apply (f x) z] at e
 rw[e, map_add d, s.2.1]
 erw [map_add (M x), (m x).kills, zero_add, zero_add, frameOfCoframe]
 erw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      show d (verticalDeriv j x w) = (d ∘L verticalDeriv j x) w from rfl]
 exact congrArg (fun t => (M x) ((verticalDeriv j x) t)) (h.inverse_apply_self w)

include b in
lemma exists_smooth_normalFrame (k : IsCompact K)
    (e : ∀x, SmoothAt M x)
    {R : ComplexPlanePair→X}{T : ComplexPlanePair→ComplexPlanePair}
    (a : ∀y ∈ K, SmoothAt R y)(s : ∀y ∈ K, SmoothAt T y)
    (u : ∀y ∈ K, M (R y) (T y) ≠ 0) :
    ∃d : ComplexPlanePair→ComplexCoframe, ∃n : ComplexPlanePair→ComplexFrame, (∀y, SmoothAt d y) ∧
      (∀y, SmoothAt n y) ∧
       ∀y ∈ K, NormalFrame (M (R y)) (d y) (n y) := by
 obtain ⟨d, p, q⟩ := exists_smooth_coframe b m k a s u
 suffices h : ∀y ∈ K, ∃g : ComplexPlanePair→ComplexFrame, SmoothAt g y ∧
       ∀ᶠz in 𝓝[K] y, NormalFrame (M (R z)) (d z) (g z) by
   obtain ⟨g, c, a⟩ := smooth_selection k (fun _ _ => normalFrame_convex) h
   exact ⟨d, g, p, c, a⟩
 intro y i
 obtain ⟨j, t⟩ := positiveThickening_exists b (m (R y)).immersionAt
 refine ⟨fun y => frameOfCoframe (M (R y)) (d y) j (R y), ?_, ?_⟩

 · have := smoothAt_inv_invertible (invertible_det.mpr ((q _ i).2.2 _ t).ne')
   have := t.1.smoothAt.verticalDeriv_smoothAt
   have := a _ i
   unfold frameOfCoframe;fun_prop
 filter_upwards [self_mem_nhdsWithin, (a y i).cont.continuousWithinAt.eventually t.near]
    with z k l using positiveCoframes_frameOfCoframe b m (q z k) l

end

end OAI.Geometry.DifferentialTopology.Surgery

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff

noncomputable section

abbrev StabilizedPlanePair := ComplexPlanePair × ℂ

abbrev StabilizedEnd := StabilizedPlanePair →L[ℝ] StabilizedPlanePair

abbrev PlanePairEnd := ComplexPlanePair →L[ℝ] ComplexPlanePair

open ContinuousLinearMap (fst snd inl inr)

def extendLeft (m : PlanePairEnd) : StabilizedEnd := inl .. ∘L m ∘L fst ..

def rightProj : StabilizedEnd := inr .. ∘L snd ..

def rotatedFrame (c s : ℝ) (n : ComplexFrame) : ℂ →L[ℝ] StabilizedPlanePair :=
  c • (inl .. ∘L n) + s • inr ..

def rotatedCoframe (c s : ℝ) (d : ComplexCoframe) : StabilizedPlanePair →L[ℝ] ℂ :=
  c • (d ∘L fst ..) + s • snd ..

def rotatedProj (c s : ℝ) (p : PlanePairEnd) (d : ComplexCoframe) (n : ComplexFrame) :
    StabilizedEnd :=
 rotatedFrame c s n ∘L rotatedCoframe c s d + c • extendLeft (p - n ∘L d)

lemma rotatedProj_one (p : PlanePairEnd) (d : ComplexCoframe) (n : ComplexFrame) :
    rotatedProj 0 1 p d n = rightProj := by
 unfold rotatedProj rotatedFrame rotatedCoframe;erw[zero_smul ℝ (extendLeft _), zero_smul ℝ ((inl ℝ ComplexPlanePair ℂ) ∘L n), zero_smul ℝ (d ∘L fst ℝ ComplexPlanePair ℂ), add_zero, one_smul, one_smul, zero_add, zero_add];rfl

lemma rotatedProj_zero (p : PlanePairEnd) (d : ComplexCoframe) (n : ComplexFrame) :
    rotatedProj 1 0 p d n = extendLeft p := by
 unfold rotatedProj rotatedFrame rotatedCoframe
 erw[one_smul, one_smul, one_smul, zero_smul ℝ (inr ℝ ComplexPlanePair ℂ),
     zero_smul ℝ (snd ℝ ComplexPlanePair ℂ), add_zero, add_zero]
 refine ContinuousLinearMap.ext fun v => ?_
 change (n (d v.1), (0 : ℂ)) + ((p-n ∘L d) v.1, 0) = (p v.1, 0)
 rw[sub_apply]
 exact Prod.ext (add_sub_cancel ..) (zero_add _)

variable {p : PlanePairEnd}

lemma extendLeft_isProjection (a : IsProjection p) : IsProjection (extendLeft p) :=
  fun _ => Prod.ext (a _) rfl

lemma rightProj_isProjection : IsProjection rightProj := fun _ => rfl

lemma rotatedProj_normalFrame {p : PlanePairEnd} {d : ComplexCoframe} {n : ComplexFrame}
    (a : NormalFrame p d n)(c s : ℝ)(e : c*c+s*s = 1) :
    IsProjection (rotatedProj c s p d n) := by
 rw [rotatedProj, show n ∘L d = p from ContinuousLinearMap.ext a.right_eq_proj, sub_self]
 have r(z:ℂ): rotatedFrame c s n z= (c • n z,s • z):=by ext <;>simp [rotatedFrame]
 have t(z : ℂ) : rotatedCoframe c s d (rotatedFrame c s n z) = z := by
   rw [r, rotatedCoframe, add_apply]
   change c•d (c • n z) + s • (s • z) = z
   rw[map_smul, a.left_inv, smul_smul, smul_smul, ←add_smul, e, one_smul]
 have w : extendLeft 0 = 0 := ContinuousLinearMap.ext fun _ => rfl
 erw [w, show c • (0 : StabilizedEnd) = 0 from smul_zero (A := StabilizedEnd) c, add_zero]
 exact fun _ => congrArg (rotatedFrame c s n) (t _)

variable {X : Type}
 [TopologicalSpace X] [SmoothRetract X]

open scoped Real
variable {f : X→ComplexPlanePair} {M : X→PlanePairEnd} {R : ComplexPlanePair→X}

lemma extend_stabilized_projection
   (b : Orientation X ℂ)(e : ∀x, SmoothAt M x)(m : ∀x, NormalProjection (M x) f x)
   {U : Set ComplexPlanePair} {T : ComplexPlanePair→ComplexPlanePair}
   (a : ∀y ∈ U, SmoothAt R y)(s : ∀y ∈ U, SmoothAt T y)
   (u : ∀y ∈ U, y ∉ range f→ M (R y) (T y) ≠ 0)
   [CompactSpace X]
   (r : LeftInverse R f)(o : U∈𝓝ˢ (range f)) :
   ∃P : ComplexPlanePair→StabilizedEnd, Continuous P ∧ (∀y, IsProjection (P y)) ∧
     (∀x, P (f x) = extendLeft (M x)) := by
 have c := isCompact_range (show Continuous f from
   continuous_iff_continuousAt.mpr fun _ => (m _).immersionAt.smoothAt.cont)
 obtain ⟨B, h, z, w⟩ := exists_smoothCutoff c (p := fun y => y ∈ U) (mem_nhdsSet_iff_forall.mp o)

 let Z:={y|B y=1}
 have z' : range f ⊆ interior Z := subset_interior_iff_mem_nhdsSet.mpr z
 let K := tsupport B \ interior Z
 have l : K ⊆ U := fun _ p => w _ p.1
 have k : IsCompact K := h.compactSupport.diff isOpen_interior
 obtain ⟨d, n, d₁, n₁, q⟩ := exists_smooth_normalFrame b m k e
    (fun y i => a y (l i)) (fun y i => s y (l i))
    (fun y i => u y (l i) (fun v => i.2 (z' v)))
 let t(y) := (1-B y) * (π/2)
 let P := fun y => rotatedProj (Real.cos (t y)) (Real.sin (t y)) (M (R y)) (d y) (n y)
 have cn : Continuous n := continuous_iff_continuousAt.mpr fun x => (n₁ x).cont
 have cd : Continuous d := continuous_iff_continuousAt.mpr fun x => (d₁ x).cont
 have ct:Continuous t:= by unfold t;have cb:=continuous_iff_continuousAt.mpr fun y=>(h.smoothAt y).cont;fun_prop
 have h0(y)(i:B y=1): P y=extendLeft (M (R y)):=by simp [P,t,i,rotatedProj_zero]
 have h1(y)(i : y ∉ tsupport B) : P y = rightProj := by
    have g : B y = 0 := image_eq_zero_of_notMem_tsupport i
    simp [P, t, g, rotatedProj_one]

 refine ⟨P, continuous_iff_continuousAt.mpr ?_, ?_, fun x => ?_⟩
 · intro y
   by_cases i : y ∈ tsupport B
   · have : ContinuousAt (M ∘ R) y := (e _).cont.comp (a y (w y i)).cont
     unfold P rotatedProj rotatedCoframe rotatedFrame extendLeft
     have t0 := ct.continuousAt (x := y)
     have d0 : ContinuousAt (fun x => Real.sin (t x)) y := Real.continuous_sin.continuousAt.comp t0
     have d1 : ContinuousAt (fun x => Real.cos (t x)) y := Real.continuous_cos.continuousAt.comp t0
     refine ContinuousAt.add (ContinuousAt.clm_comp ?_ ?_) (d1.smul (continuousAt_const.clm_comp <| (this.sub (cn.continuousAt.clm_comp cd.continuousAt)).clm_comp continuousAt_const)) <;> fun_prop
   exact continuousAt_const.congr <|
      ((isClosed_tsupport B).isOpen_compl.eventually_mem i).mono fun y j => (h1 y j).symm
 · intro y
   by_cases v : y ∈ interior Z
   · rw[h0 y (interior_subset (s := Z) v)]
     exact extendLeft_isProjection (m _).isProjection
   by_cases i : y ∈ tsupport B
   · exact rotatedProj_normalFrame (q y ⟨i, v⟩) _ _ (by nlinarith [Real.sin_sq_add_cos_sq (t y)])
   rw[h1 y i]
   exact rightProj_isProjection
 rw[h0 _ (interior_subset (s:=Z) (z' <| mem_range_self _)),r x]

def normalExtension (R : ComplexPlanePair→X) (f : X→ComplexPlanePair) (M : X→PlanePairEnd)
    (v : ComplexPlanePair) :
    ComplexPlanePair :=
 f (R v) + M (R v) (v-f (R v))

lemma regular_normalExtension {x : X} (s : SmoothLeftInverseAt f R x) (m : SmoothAt M x)
   (u : M x = normalProj f x (ambientDeriv R (f x))) :
   RegularAt (normalExtension R f M) (f x) := by
 have g := s.smoothAt
 have h := s.smooth_inverse
 have d:SmoothAt f (R (f x)):=by rwa[s.left_apply]
 have e:SmoothAt M (R (f x)):=by rwa[s.left_apply]
 refine RegularAt.of_invertible (by unfold normalExtension;fun_prop) ?_
 have q : ambientDeriv (normalExtension R f M) (f x) = 1 := by
   refine ContinuousLinearMap.ext fun v => ?_
   unfold normalExtension
   simp only [ambientDerivProc, tangentProj_euclidean_apply, s.left_apply, sub_self, map_zero, u]
   rw [map_sub]
   have i := normalProjection_leftInverses s.immersionAt s.diff
   erw[i.kills, sub_zero, add_zero]

   show _ + (tangentProj (f x) v - ambientDeriv f x (ambientDeriv R (f x) (tangentProj (f x) v))) =
     v
   erw[tangentProj_euclidean_apply (f x) v]; exact add_sub_cancel ..
 erw[q];exact invertible_one _

/-- The normal bundle of a closed oriented surface embedded in four-space is trivial. -/
lemma exists_global_thickening [CompactSpace X] (b : Orientation X ℂ)
    (c : InjectiveImmersionOn f univ) :
   ∃j : X × ℂ → ComplexPlanePair, ∀x, ThickeningAt j f x := by
 cases isEmpty_or_nonempty X
 · exact ⟨f ∘ Prod.fst, fun x => isEmptyElim x⟩
 obtain ⟨R, j⟩ := c.smoothLeftInverseAt isCompact_univ
 let M x := normalProj f x (ambientDeriv R (f x))
 have snap x := j x (mem_univ _)
 have m x : NormalProjection (M x) f x :=
   normalProjection_leftInverses (snap x).immersionAt (snap x).diff
 have u(x) : SmoothAt M x := by
   have i := (snap x).smoothAt
   have h := (snap x).smooth_inverse.ambientDeriv
   unfold M normalProj tangentProj;fun_prop
 have t x := regular_normalExtension (snap x) (u x) (M := M) rfl
 have rf : LeftInverse R f := fun _ => (snap _).left_apply
 have r x:normalExtension R f M (f x)=f x:=by simp [normalExtension, rf x]
 let T(y : ComplexPlanePair) := y-f (R y)
 let U:={y| SmoothAt R y ∧ SmoothAt T y ∧ (y∉range f→ M (R y) (T y)≠0)}

 have w : U∈𝓝ˢ (range f) := by
    apply mem_nhdsSet_iff_forall.mpr
    rintro _ ⟨x, rfl⟩
    have h := (snap x).smooth_inverse
    have := (snap x).smoothAt
    obtain ⟨g, z⟩ := (t x).smoothInverseAt
    have s : ContinuousAt (f ∘ R) (f x) := (c.smoothAt _ trivial).cont.comp h.cont
    filter_upwards[h.eventually, z.left, s.eventually (by rw[Function.comp_apply, rf x];exact z.left)]
      with y p q j'
    refine ⟨p, (SmoothAt.id _).sub (p.compWith (c.smoothAt _ trivial)), fun a v => ?_⟩
    have i : normalExtension R f M y = f (R y) := add_eq_left.mpr v
    apply a
    exact ⟨R y,j'.symm.trans <| Eq.trans
      (congrArg g ((r _).trans i.symm)) q⟩
 obtain ⟨P, pc, pk, eq⟩ := extend_stabilized_projection b u m (U := U) (R := R) (T := T)
    (fun _ i => i.1) (fun _ i => i.2.1) (fun _ i => i.2.2) rf w

 classical
 let x : X := Classical.arbitrary _
 have d(y):localDim y+finrank ℝ ℂ=localDim (f y):=by simp [b.hasDimension y]
 obtain ⟨n, v⟩ := (m x).projectedIndependent ℂ (d x)
 let N : ℂ →L[ℝ] StabilizedPlanePair := inl .. ∘L n
 have p : HasProjectedFrame P ℂ univ (fun _ : X => f x) := by
    refine ⟨fun _ => N, continuousOn_const, fun _ _ => ?_⟩
    rw[eq]
    exact fun t s e => v (Prod.mk.inj e).1
 obtain ⟨D, cD, z⟩ :=
   HasProjectedFrame.relativeHomotopy isCompact_univ (fun _ _ => pk _) pc.continuousOn
   (HomotopicOn.of_segments_subset continuousOn_const c.cont (fun _ _ _ _ => mem_univ _)) p

 have j : HasProjectedFrame M ℂ univ id := by
    refine ⟨fun y => fst ℝ ComplexPlanePair ℂ ∘L D y, continuousOn_const.clm_comp cD, ?_⟩
    intro y i s t e
    apply z y i
    change P (f y) _ = P (f y) _
    rw[eq]
    exact Prod.ext e rfl
 obtain ⟨n, d⟩ :=
   HasProjectedFrame.smoothAt isCompact_univ (fun x _ => (u x).cont.continuousWithinAt) j
 exact ⟨_, fun y => (m y).tubeMap (d y trivial).1 (by simp [b.hasDimension y]) (d y trivial).2⟩

end

end OAI.Geometry.DifferentialTopology.Surgery
