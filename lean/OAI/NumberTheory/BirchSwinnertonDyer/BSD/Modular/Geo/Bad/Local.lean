module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Bad.Test
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Bad.Pointed

/-!
# Sheet implicit equations, ordinary disks and supersingular line charts

Here we convert two local raw criteria to patch input. Even though
the sheet with its elliptic kernels is useful for the algebra,
no moduli interpretation is required: criteria evaluated at points
already control the stabilizers. We use the implicit-function theorem
in the chart rings with just one unknown (lift of base coordinate),
avoiding any enumeration of charts or points.

See [Results](../Results.lean) for how these calculations apply to
Kummer classes at spherical, Iwahori and full level.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Bad
open BSD.Common

open IsLocalRing Sheet
open scoped LocalIntAlgebra

variable {q : Nat.Primes}

namespace Sheet

/-- Include the unramified sheet into the positive disk ring. -/
def disk (q : Nat.Primes) : Sheet q →+* DiskPos q :=
  DiskPos.unram.comp (series q).toRingHom

lemma disk_w (q : Nat.Primes) : disk q (w q) = DiskPos.X := by
  change DiskPos.unram (series q _) = _
  rw [series_w,DiskPos.unram_X]

lemma disk_ground (a : UO q) :
    disk q (ground q a) = algebraMap _ _ (algebraMap _ (ballCp q) a) := by
  change DiskPos.unram (series q _) = _
  rw [series_ground,DiskPos.unram_C]

lemma disk_center (a : Sheet q) : DiskPos.center (disk q a) = center q a := by
  rw [center_series,DiskPos.center_eq,disk,RingHom.comp_apply,DiskPos.coeff_unram,
    PowerSeries.coeff_zero_eq_constantCoeff]
  rfl

lemma disk_gal (σ : Gq q) (a) : disk q (gal σ a) = σ • disk q a := by
  change DiskPos.unram (series q _) = σ • DiskPos.unram (series q a)
  rw [series_gal,DiskPos.gq_unram]

variable {R : Type} [CommRing R] [IsLocalRing R]
  [Algebra (ballCp q) R] [HasDiskEval q R]

def fill (x : maximalIdeal R) : Sheet q →+* R :=
  (DiskPos.eval x).toRingHom.comp (disk q)

lemma fill_def (x : maximalIdeal R) (a : Sheet q) :
    fill x a = DiskPos.eval x (disk q a) := by rfl

lemma fill_w (x : maximalIdeal R) : fill x (w q) = x := by
  rw [fill_def,disk_w,DiskPos.eval_X]

lemma fill_ground (x : maximalIdeal R) (a : UO q) :
    fill x (ground q a) = algebraMap _ _ (algebraMap _ (ballCp q) a) := by
  rw [fill_def,disk_ground,AlgHom.commutes]

lemma fill_unit (x : maximalIdeal R) {a : Sheet q} (ha : center q a ≠ 0) :
    IsUnit (fill x a) :=
  ((unit_iff q _).mpr ha).map _

lemma fill_test (a : Sheet q) : EvalTest q (fun x : maximalIdeal R => fill x a) :=
  .disk _

lemma fill_map {S : Type} [CommRing S] [IsLocalRing S]
    [Algebra (ballCp q) S] [HasDiskEval q S]
    (f : R →ₐ[ballCp q] S) (x : maximalIdeal R) (y : maximalIdeal S)
    (h : f x = y) (a : Sheet q) :
    f (fill x a) = fill y a :=
  DiskPos.map_eval _ _ _ h _

lemma center_fill (s : Shape q) (x : maximalIdeal s.R) (a : Sheet q) :
    s.center (fill x a) = center q a := by
  rw [fill_def,Shape.center_eval,disk_center]

end Sheet

section Field

variable {K : Type} [NormedField K] [IsUltrametricDist K]
  [NormedAlgebra (Cp q) K] [CompleteSpace K]

lemma fill_pointed (x : maximalIdeal (LocalInt K)) :
    Pointed ((localSubring K).subtype.comp (fill (q := q) x)) where
  le a := (fill x a).property
  small := by rw [RingHom.comp_apply,fill_w]; exact normArg x
  base a := by rw [RingHom.comp_apply,fill_ground]; rfl

lemma exists_sheet (u : K) (hu : ‖u‖ < 1) :
    ∃ α, Pointed α ∧ α (w q) = u :=
  ⟨_, fill_pointed (smallArg u hu), by rw [RingHom.comp_apply,fill_w]; rfl⟩

lemma Pointed.eq_fill {α : Sheet q →+* K} (h : Pointed α)
    (x : maximalIdeal (LocalInt K)) (he : α (w q) = x.val.val) (a) :
    α a = (fill x a).val :=
  DFunLike.congr_fun (h.ext (fill_pointed x)
    (by rw [RingHom.comp_apply,fill_w]; exact he)) a

end Field

variable {α : Sheet q →+* ProbeField q} {s : Shape q} {P : s.Point}

lemma Pointed.read {W : maximalIdeal s.R} (h : Pointed α)
    (hw : P.readout W = α (w q)) (a) :
    P.readout (fill W a) = α a := by
  let x := smallArg _ h.small
  rw [Shape.Point.readout_eval,fill_map P.eval W x (Subtype.ext hw)]
  exact (h.eq_fill x rfl _).symm

lemma Pointed.probe (h : Pointed α) (ha : α (w q) = ProbeField.a q)
    {σ : Gq q} {g : ProbeField q ≃+* ProbeField q} (hg : ProbeCore σ g) :
    g.toRingHom.comp α = α.comp (gal σ) := by
  ext a
  change g (α a) = α (gal σ a)
  rw [h.eq_fill (ProbeField.arg q) ha,h.eq_fill (ProbeField.arg q) ha,
    fill_def,fill_def,disk_gal]
  exact hg.eval _

lemma Pointed.probe_one (h : Pointed α) (ha : α (w q) = ProbeField.a q)
    {g : ProbeField q ≃+* ProbeField q} (hg : ProbeCore 1 g) :
    g.toRingHom.comp α = α := by
  ext a
  change g (α a) = α a
  rw [h.eq_fill (ProbeField.arg q) ha,fill_def,hg.eval,one_smul]

/-! ## Fits criterion -/

variable {L : Type} [CommRing L] [Algebra ℂ L] {t : L}
  {φ : L →ₐ[ℂ] ProbeField q} {x : kq q}

lemma at_spot (h : Pointed α) (hw : α (w q) = Spot.coord (some x) (φ t)) :
    φ t = α (spot x) := by
  rw [h.spot,hw,Spot.coord_some,tl_teich,add_sub_cancel]

lemma probe_agrees {g} (hg : ProbeCore (1 : Gq q) g) (φ : L →ₐ[ℂ] ProbeField q) :
    Agrees (g.toRingHom.comp φ.toRingHom) φ.toRingHom := by
  intro c
  change g (φ _) = φ _
  rw [φ.commutes,hg.complex]

/-- Fits can be checked over the sheet and constants. For the reverse
direction one can also assume fixed readout of all chart functions. -/
lemma pointed_fits {W : maximalIdeal s.R} (h : Pointed α)
    (hw : α (w q) = Spot.coord (some x) (φ t))
    (he : P.readout W = α (w q))
    (left : ∀ g : ProbeField q →+* ProbeField q, g.comp α = α → Agrees (g.comp φ.toRingHom) φ.toRingHom →
      g.comp φ.toRingHom = φ.toRingHom → g P.x = P.x)
    (right : ∀ g : ProbeField q →+* ProbeField q, g.comp α = α → Agrees (g.comp φ.toRingHom) φ.toRingHom →
      (∀ a, g (P.readout a) = P.readout a) → g.comp φ.toRingHom = φ.toRingHom) :
    Fits P φ := by
  intro g hg Q hQ
  have aux (hf : Q.readout W = α (w q)) : g.toRingHom.comp α = α := by
    ext a
    change g (α a) = α a
    exact (congrArg g (h.read he a)).symm.trans ((hQ _).trans (h.read hf a))
  constructor
  · intro hφ
    refine left g.toRingHom (aux ?_) (probe_agrees hg φ) (RingHom.ext hφ)
    rw [← hQ,he,hw,Spot.coord_some,map_sub,hφ,hg.cp,one_smul]
  · intro hx
    have : Q = P := Q.ext _ ((hQ _).symm.trans hx)
    subst Q
    exact DFunLike.congr_fun (right g.toRingHom (aux he) (probe_agrees hg φ) hQ)

lemma control_fits {W : maximalIdeal s.R} (h : Pointed α)
    (hw : α (w q) = Spot.coord (some x) (φ t))
    (he : P.readout W = α (w q)) (hc : Control φ.toRingHom α P.x) :
    Fits P φ :=
  pointed_fits h hw he (fun g hg ha => (hc g hg ha).mp)
    (fun g hg ha he => (hc g hg ha).mpr (he _))

/-! ## One implicit equation for both ordinary and supersingular cases -/

open Polynomial

namespace Imp

variable {R T : Type} [CommRing R] [CommRing T]

@[expose]
def Eqn (b : Sheet q) (A : Polynomial (Sheet q)) (y z : R) (r : Sheet q →+* R) : Prop :=
  y^q.val + r (w q) * r b + z * A.eval₂ r y = 0

variable {b : Sheet q} {A : Polynomial (Sheet q)}

lemma mapped (y z : R) (r : Sheet q →+* R) (f : R →+* T) :
    Eqn b A (f y) (f z) (f.comp r) ↔
      f (y^q.val + r (w q) * r b + z * A.eval₂ r y) = 0 := by
  rw [Eqn,map_add,map_add,map_pow,map_mul,map_mul,hom_eval₂]
  rfl

variable [IsLocalRing R] [Algebra (ballCp q) R] [Responsive q R]

lemma solution (A : Polynomial (Sheet q)) (hb : center q b ≠ 0)
    {y z : R} (hy : y ∈ maximalIdeal R) (hz : z ∈ maximalIdeal R) :
    ∃! W : maximalIdeal R, Eqn b A y z (fill W) := by
  simp only [Eqn,fill_w]
  exact Responsive.implicit ((EvalTest.const y).eval₂ fill_test A) (fill_test b)
    (fill_unit _ hb) (Ideal.pow_mem_of_mem _ hy _ q.2.pos) hz

lemma lift (h : Pointed α) (hb : center q b ≠ 0)
    {y z : s.R} (hy : y ∈ maximalIdeal s.R) (hz : z ∈ maximalIdeal s.R)
    (hactual : Eqn b A (P.readout y) (P.readout z) α) :
    ∃ W : maximalIdeal s.R,
      P.readout W = α (w q) ∧ Eqn b A y z (fill W) := by
  obtain ⟨W,hw,-⟩ := solution A hb hy hz
  let i := (localSubring (ProbeField q)).subtype
  let v := smallArg _ (P.small W W.property)
  let v' := smallArg _ h.small
  have h1 : Eqn b A (P.eval y) (P.eval z) (fill v) := by
    rw [← show P.eval.toRingHom.comp (fill W (q := q)) = fill v from
      RingHom.ext (fill_map P.eval W v rfl)]
    exact (mapped _ _ _ P.eval.toRingHom).mpr
      ((congrArg P.eval.toRingHom hw).trans (map_zero _))
  have h2 : Eqn b A (P.eval y) (P.eval z) (fill v') := by
    rw [show α = i.comp (fill v') from RingHom.ext (h.eq_fill v' rfl)] at hactual
    exact Subtype.ext ((mapped _ _ _ i).mp hactual)
  have hm : ∀ a ∈ maximalIdeal s.R, P.eval a ∈ maximalIdeal (LocalInt (ProbeField q)) :=
    fun _ ha hu => ha (isUnit_of_map_unit P.eval _ hu)
  have he : v = v' := (solution A hb (hm y hy) (hm z hz)).unique h1 h2
  exact ⟨W,congrArg (fun u => u.val.val) he,hw⟩

lemma A_unit {y : s.R} (hy : y ∈ maximalIdeal s.R) (W : maximalIdeal s.R)
    (ha : center q (A.coeff 0) ≠ 0) :
    IsUnit (A.eval₂ (fill W) y) := by
  rw [← s.center_ne, hom_eval₂, s.center_zero.mpr hy,eval₂_eq_eval_map,
    ← coeff_zero_eq_eval_zero, coeff_map,RingHom.comp_apply,center_fill]
  exact ha

end Imp

/-! ## Ordinary disks -/

lemma Ordinary.diskAt (ho : Ordinary t x) : DiskAt t (some x) := by
  let s := Shape.disk (q := q)
  intro φ hi
  obtain ⟨α,h,hw⟩ := exists_sheet (q := q) _ hi.small
  rcases ho φ.toRingHom α (at_spot h hw) with hc | ⟨o,y,hy,hc⟩
  · let P := Shape.Point.onDisk _ h.small
    have hx : P.x = α (w q) := Shape.Point.onDisk_x ..
    have hc' : Control φ.toRingHom α P.x := by
      intro g hg ha
      have : g P.x = P.x := by rw [hx]; exact DFunLike.congr_fun hg _
      exact (hc g hg ha).trans (iff_of_true (map_zero g) this)
    exact ⟨P,control_fits (W := ⟨s.X,s.X_mem⟩) h hw hx hc', by rw [← hw,← hx]; exact Param.disk P⟩
  let P := Shape.Point.onDisk _ (h.ord o hy)
  have hx : P.x = y := Shape.Point.onDisk_x ..
  have hm : (q.val : s.R) ∈ maximalIdeal s.R := s.center_zero.mp (by
    rw [map_natCast,CharP.cast_eq_zero])
  have he : Imp.Eqn o.b o.A (P.readout s.X) (P.readout q.val) α := by
    rw [map_natCast,show P.readout s.X = y from hx]
    rw [o.shape] at hy
    simpa [Imp.Eqn,eval₂_mul] using hy
  obtain ⟨W,hW,heq⟩ := Imp.lift h o.b_unit s.X_mem hm he
  refine ⟨P, control_fits h hw hW (hx.symm ▸ hc), Param.of hi.small W (hW.trans hw) (fun b => ?_)⟩
  rw [Imp.Eqn,fill_w] at heq
  intro hz
  have he0 := congrArg (s.side b) heq
  rw [map_add,map_add,map_mul,hz,map_mul,map_natCast,
    ← map_natCast (PowerSeries.C (R := kq q)), CharP.cast_eq_zero,map_zero,zero_mul,zero_mul,
    add_zero,add_zero,map_pow,map_zero] at he0
  exact pow_ne_zero _ ((parameter_disk q).side b) he0

lemma Plain.diskAt (ho : Plain t x) : DiskAt t (some x) := by
  apply Ordinary.diskAt
  exact fun φ α h => .inl (ho φ α h)

/-! ## Supersingular line parameter -/

variable {o : LineForm q} {y : ProbeField q}

/-- Lift the supersingular map through positive rings whenever y and
q/y have lifts in the maximal ideal. Records an exact equation
useful for both levels I and F. -/
lemma LineForm.Near.solve (h : o.Near α y)
    {r z : s.R} (hr : r ∈ maximalIdeal s.R) (hz : z ∈ maximalIdeal s.R)
    (hyr : P.readout r = y) (hyz : P.readout z = q.val / y) :
    ∃ (W : maximalIdeal s.R) (a b : s.R), P.readout W = α (w q) ∧
      IsUnit a ∧ IsUnit b ∧ W.val * b = -(r^q.val + z*a) := by
  have he : Imp.Eqn o.b o.A (P.readout r) (P.readout z) α := by
    rw [hyr,hyz]; exact h.equation
  obtain ⟨W,hW,hf⟩ := Imp.lift h.point o.b_unit hr hz he
  refine ⟨W,_,_,hW,Imp.A_unit hr W o.A_unit,fill_unit W o.b_unit, ?_⟩
  rw [Imp.Eqn,fill_w] at hf
  rw [← add_eq_zero_iff_eq_neg, ← add_assoc,add_comm _ (r^q.val)]
  exact hf

variable {c : Thickness q}

lemma sideX (i) :
    (Shape.ann c).side i (AnnPos.X c) = if (i : Bool) then 0 else PowerSeries.X :=
  AnnPos.side_X c i

lemma sideY (i) :
    (Shape.ann c).side i (AnnPos.Y c) = if (i : Bool) then PowerSeries.X else 0 :=
  AnnPos.side_Y c i

lemma order_unit (i) {a} (ha : IsUnit a) : (s.side i a).order = 0 := by
  by_contra hn
  rw [← ne_eq,PowerSeries.order_ne_zero_iff_constCoeff_eq_zero,s.center_side] at hn
  exact (s.center_ne.mpr ha) hn

private lemma orders {a b f : (Shape.ann c).R} (ha : IsUnit a) (hb : IsUnit b)
    (he : f * b = -((AnnPos.X c)^q.val + AnnPos.Y c * a)) :
    (Shape.ann c).ord f false = q ∧ (Shape.ann c).ord f true = 1 := by
  have hi (i) := congrArg PowerSeries.order (congrArg ((Shape.ann c).side i) he)
  simp only [map_mul,map_pow,map_add,map_neg,PowerSeries.order_mul,
    PowerSeries.order_neg,order_unit _ hb,add_zero] at hi
  rw [Shape.ord,hi false,Shape.ord,hi true,sideX,sideX,sideY,sideY]
  simp [q.2.ne_zero,PowerSeries.order_X_pow,PowerSeries.order_mul,
    PowerSeries.order_X,order_unit _ ha]

/-- The supersingular line chart: annulus of width q (i.e. product
of coordinates equals q); degree q+1, with visibly unequal branch
orders. -/
lemma LineForm.Near.ann (h : o.Near α y) :
    let s := Shape.ann (.prime q)
    ∃ (P : s.Point) (f : s.R), P.x = y ∧ s.Parameter f ∧ P.readout f = α (w q) ∧
      Function.Injective (s.ord f) ∧ s.total f = q.val+1 := by
  let c := Thickness.prime q
  have he : y * (q.val / y) = algebraMap _ _ c.c := by
    rw [mul_div_cancel₀ _ h.ne,Thickness.prime_c,map_natCast]
  let P := Shape.Point.onAnn c _ _ h.small h.other_small he
  have hx : P.x = y := Shape.Point.onAnn_x ..
  have hy : P.y = q.val / y := Shape.Point.onAnn_y ..
  obtain ⟨W,a,b,hW,ha,hb,heq⟩ := h.solve (P := P) (AnnPos.X_mem c) (AnnPos.Y_mem c) hx hy
  obtain ⟨h0,h1⟩ := orders ha hb heq
  refine ⟨P,W,hx,(Shape.parameter_iff _).mpr ?_,hW,?_,?_⟩
  · rintro (_|_)
    · rw [h0]; exact q.2.pos
    · rw [h1]; exact Nat.zero_lt_one
  · have hn : q.val ≠ 1 := q.2.one_lt.ne'
    rintro (_|_) (_|_) h <;> first | rfl | rw [h0,h1] at h
    · exact (hn h).elim
    · exact (hn h.symm).elim
  · rw [Shape.total_ann,h0,h1]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Bad
