module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Refined
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Etch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Period
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.BaseIso
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.API
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Continuous
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Eta
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.LagoonAct
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.EtaCoherence
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Translation.ResultsFits

/-!
# Scalar transfer at a sensor

The sensor uses refined cuts for its completion structure, but we compare
ordinary windows. The two filtrations dominate one another.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P3.Mask.Test

open P2 P4 SharedCat Patch LegTwist _root_.CategoryTheory CategoryTheory Limits
open scoped SharedCat.Cut

variable {R : Realization} {A : Finset ℝ} {U : R.sat.C} (t : Test R A U)
  {I : Type} {p : Nat.Primes} (S : Sense R p I)

/-- Relation for sensor-level motion. Only ordinary twists. -/
structure OMatch (x y : STw p I) : Prop where
  src : x.leg = 0
  tgt : y.leg = 0
  rel : t.RMatch S x.twist y.twist

@[simp]
lemma omatch_plain (x y) :
    t.OMatch S (plain x) (plain y) ↔ t.RMatch S x y :=
  ⟨fun h => h.rel,fun h => ⟨rfl,rfl,h⟩⟩

@[simp]
lemma omatch_ofTT (x y) :
    t.OMatch S (STw.ofTT p x) (STw.ofTT p y) ↔
      x.leg = 0 ∧ y.leg = 0 ∧ t.ordMatch S x.twist y.twist :=
  ⟨fun h => ⟨h.src,h.tgt,(rmatch_ofOrd ..).mp h.rel⟩,
    fun ⟨a,b,c⟩ => ⟨a,b,(rmatch_ofOrd ..).mpr c⟩⟩

lemma omatch_elim {x y} (h : t.OMatch S x y) :
    ∃ a b, t.RMatch S a b ∧ x = plain a ∧ y = plain b :=
  ⟨_,_,h.rel,LegTwist.ext rfl h.src,LegTwist.ext rfl h.tgt⟩

abbrev curtain (p : Nat.Primes) (i : I) (d) := STw.plainCut (wcut p i d)

/-- Buffer clearance costs, to be used in the etched splice. -/
abbrev canopy : Net I (STw p I) := ⟨S.per,fun i => curtain p i 1⟩

lemma curtain_ge (i : I) (m : ℕ) : m • S.net.c i ≤ curtain p i m := by
  rw [Sense.nsmul_net_c]
  exact STw.plainCut_le.mpr (expPin_le_window ..)

lemma curtain_bounded (i : I) (d) : ∃ k : ℕ, curtain p i d ≤ k • S.net.c i := by
  rw [curtain,wcut,← durationPin_window]
  exact S.dur_bounded ..

lemma canopy_buffer : S.net.Buffer (canopy S) where
  ge _ := STw.plainCut_le.mpr (expPin_le_window ..)
  bounded i := curtain_bounded S i 1

lemma canopy_shift : Across.Shiftable (t.OMatch S) (canopy S) := by
  intro x y h i
  obtain ⟨a,b,⟨c,d,mth,rfl,rfl⟩,rfl,rfl⟩ := t.omatch_elim S h
  rw [show (canopy S).c i = curtain p i 1 from rfl,curtain,STw.coe_plainCut,
    ← map_add,← map_add,omatch_plain,← ofOrd_window,
    ← map_add,← map_add,rmatch_ofOrd]
  exact TMatch.add_same _ _ mth (window p i 1).property

lemma exists_wcorner (i : I) (e : ℕ) {x y} (h : t.RMatch S x y) :
    ∃ d : ℕ, e ≤ d ∧ (e : ℝ) ≤ t.band.slope.lo * d ∧ t.wcorner S i d e x y := by
  obtain ⟨a,b,mth,rfl,rfl⟩ := h
  obtain ⟨k,hk⟩ := exists_nat_gt (1 / t.band.slope.lo)
  have p : 0 < k := by exact_mod_cast (div_pos one_pos t.band.slope.pos).trans hk
  have l := ((div_lt_iff₀ t.band.slope.pos).mp hk).le
  refine ⟨k * e, Nat.le_mul_of_pos_left _ p, ?_, ?_⟩
  · rw [Nat.cast_mul,← mul_assoc,mul_comm t.band.slope.lo]
    exact le_mul_of_one_le_left (Nat.cast_nonneg _) l
  rw [Nat.cast_mul, ← nsmul_eq_mul]
  refine (wcorner_ofOrd ..).mpr (.single mth ?_)
  apply mth.lower (window _ _ _).property
  rw [map_nsmul]
  change _ ≤ _ • (k • ((window ..) e).val)
  rw [← Nat.cast_smul_eq_nsmul ℝ,← mul_smul,mul_comm]
  exact le_smul_of_one_le_left (window _ _ _).property l

def scene {i : I} {d e x y} (h : t.wcorner S i d e x y) :
    Across.Panorama (t.OMatch S) (S.net.c i) (plain x) (plain y) where
  src := curtain p i d
  tgt := curtain p i e
  sides := .single ((omatch_plain ..).mpr h.top) (by
    rw [curtain,curtain,STw.coe_plainCut,STw.coe_plainCut,
      ← map_sub,← map_sub,omatch_plain]
    exact h.bot)
  left := curtain_bounded ..
  right := curtain_bounded ..

end BSD.P3.Mask.Test

namespace BSD.P4.Across

open _root_.CategoryTheory CategoryTheory

lemma relabel
    {T U : Type*} [Preorder T] [Preorder U]
    {C D : Type*} [Category* C] [Category* D] {F : C ⥤ D}
    {X : T ⥤ C} {Y : U ⥤ C} {r : T → T → Prop}
    (f : Across.One F X X r) (τ : T ⥤ U) (i : X ≅ τ ⋙ Y) (s : U → U → Prop)
    (ho : ∀ ⦃x y⦄, τ.obj x ≤ τ.obj y → x ≤ y)
    (im : ∀ x y, s x y → ∃ a b, r a b ∧ x = τ.obj a ∧ y = τ.obj b) :
    ∃ g : Across.One F Y Y s, ∀ a b h k,
      F.map (i.hom.app a) ≫ g.app _ _ k = f.app a b h ≫ F.map (i.hom.app b) := by
  let h : Across.One F (τ ⋙ Y) (τ ⋙ Y) r :=
    ⟨fun a b h => F.map (i.inv.app a) ≫ f.app a b h ≫ F.map (i.hom.app b),
     fun x y h h' => by
      rw [← F.map_comp_assoc,i.inv.naturality,F.map_comp_assoc,
        f.naturality_assoc x y h, ← F.map_comp,i.hom.naturality,
        F.map_comp,Category.assoc,Category.assoc]⟩
  obtain ⟨g,e⟩ := lift_image τ τ h s ho ho (fun x y H => by
    obtain ⟨a,b,u,rfl,rfl⟩ := im x y H
    exact ⟨a,b,u,rfl,rfl⟩)
  exact ⟨g,fun a b u k => by rw [e a b u]; simp [h]⟩

end BSD.P4.Across

namespace BSD.P3.Mask.Test

open P2 P4 SharedCat Patch LegTwist _root_.CategoryTheory CategoryTheory Limits
open scoped SharedCat.Cut

variable {R : Realization} [R.World] {A : Finset ℝ} {U : R.sat.C} (t : Test R A U)
  {I : Type} [Finite I] [LinearOrder I] {p : Nat.Primes} (S : Sense R p I)
  (lit : Ready A S)

variable (U) in
abbrev gauges := Across.charts I (Fr U S)

abbrev Signal (a b : Wrd I) := Across.One (gauges U S) (S.X a) (S.X b) (t.OMatch S)

lemma exists_sun :
    ∃ g : t.Signal S 1 1, ∀ a b h k,
      (gauges U S).map (S.base.hom.app a) ≫ g.app (plain a) (plain b) k =
      (t.refined S lit).app a b h ≫ (gauges U S).map (S.base.hom.app b) :=
  (t.refined S lit).relabel (slice 0).functor S.base _ (fun _ _ h => h.1)
    (fun _ _ => t.omatch_elim S)

/-- Sensor motion on the scalar (unit word). -/
def sun : t.Signal S 1 1 := (t.exists_sun S lit).choose

lemma base_sun (a b h k) :
    (gauges U S).map (S.base.hom.app a) ≫ (t.sun S lit).app (plain a) (plain b) k =
    (t.refined S lit).app a b h ≫ (gauges U S).map (S.base.hom.app b) :=
  (t.exists_sun S lit).choose_spec a b h k

lemma base_sun_Γ (a b h k) :
    (Fr U S).map ((Γiso S.base).hom.app a) ≫ (t.sun S lit).Γ.app (plain a) (plain b) k =
    (t.refined S lit).Γ.app a b h ≫ (Fr U S).map ((Γiso S.base).hom.app b) :=
  Across.onSections_square (Fr U S) (Fr U S) _ _ _ _ (t.base_sun S lit a b h k)

end BSD.P3.Mask.Test

namespace BSD.P4.Rigid

open P3 _root_.CategoryTheory CategoryTheory WindowActions

variable {R : Type*} [Ring R] {p : Nat.Primes} {n : ℕ}

structure Beacon (A : WindowActions p R) (a : CA p n →+* R) : Prop where
  color (s) : a (color n s) = A.place s
  day (u : Day p) : a (u.light n) = A.time u.times
  ca (x) : a (ca n x) = A.t x

lemma Beacon.map {A : WindowActions p R} {a : CA p n →+* R}
    (h : Beacon A a) {S : Type*} [Ring S] (f : R →+* S) :
    Beacon (A.map f) (f.comp a) where
  color s := congrArg f (h.color s)
  day u := congrArg f (h.day u)
  ca x := congrArg f (h.ca x)

variable {C : Type*} [Category* C] [Preadditive C]
  {X Y : C} {J : Slope} {A : WindowActions p (End X)} {B : WindowActions p (End Y)}
  {f : X ⟶ Y} {a : CA p n →+* End X} {b : CA p n →+* End Y}

attribute [-simp] End.one_def End.mul_def

lemma Sharp.stripes (h : Sharp id J A B f) (s : Beacon A a) (t : Beacon B b)
    {α β δ ε} (m : Bars J n α β δ ε) :
    (a α).coeHom ≫ f ≫ (b β).coeHom = (a δ).coeHom ≫ f ≫ (b ε).coeHom := by
  cases m with
  | prism c =>
    rw [s.color,t.color,map_one,map_one]
    simpa [code,eval] using h (.place c)
  | day u v cert r =>
    rw [map_mul,map_mul,s.ca,s.day,t.ca,t.day]
    simpa [code,eval] using h (.block u.bounded v.bounded u.meas v.meas cert r)

end BSD.P4.Rigid

namespace BSD.P3.Mask.Test

open P2 P4 SharedCat Patch LegTwist _root_.CategoryTheory CategoryTheory Limits
open scoped SharedCat.Cut

variable {R : Realization} [R.World] {A : Finset ℝ} {U : R.sat.C} (t : Test R A U)
  {I : Type} [Finite I] [LinearOrder I] {p : Nat.Primes} (S : Sense R p I)
  (lit : Ready A S)

open Rigid Rigid.ScreenSlot QSlot

attribute [local irreducible] QSlot

abbrev moon : PhaseActions p S.n S.mat :=
  (R.refine p).phaseActions S.n S.B

variable (i : I)

omit [LinearOrder I] in
lemma live_moon (d) : Live S.mat [S.unet.c i] (watch p i d) :=
  live_expPin_iff.mpr (live_watch S i d)

abbrev moonSlot (d) : CA p S.n →+* End (QSlot S.mat (watch p i d)) :=
  (TowerEnd.slot _ (live_moon S i d)).comp ((moon S).actC i)

omit [Finite I] [LinearOrder I] in
private lemma beacon_of_fits {n : ℕ} {T C : Type*} [Category* C] [Preadditive C] [HasCokernels C]
    [AddCommGroup T] [PartialOrder T] [SeamFlip T] [IsOrderedAddMonoid T]
    {X : Twist I (RefinedPole p) T ⥤ C}
    {M : PhaseActions p n X} {W : (i : I) → WindowActions p (TowerEnd X [window p i 1])}
    (fit : M.Fits W) (ph : M.Rephased W) {qs} (l : Live X [expPin p i 1] qs) :
    Beacon ((W i).map (TowerEnd.slot qs (live_expPin_iff.mp l)))
      ((TowerEnd.slot qs l).comp (M.actC i)) := by
  constructor
  · intro s
    rw [RingHom.comp_apply,color,
      M.actC_indicator i (Phase.measurable_place s.isOpen.measurableSet),fit.place]
    rfl
  · intro u
    rw [RingHom.comp_apply,Day.light,
      M.actC_indicator i (Phase.measurable_time u.meas),fit.time _ _ u.meas]
    rfl
  · intro x
    exact ph.actC_atPlace i x _ _

lemma beacon_moon (d) : Beacon
    ((alarm S i).map (TowerEnd.slot _ (live_watch S i d)))
    (moonSlot S i d) := by
  have fit : (moon S).Fits (alarm S) := (R.refine p).phase_fits ..
  have ph : (moon S).Rephased (alarm S) := (R.refine p).phase_rephased S.n S.B
  exact beacon_of_fits i fit ph (live_moon S i d)

lemma nil_moon (d) : IsNilpotent (moonSlot S i d (CA.z p S.n)) := by
  rw [moonSlot,RingHom.comp_apply,
    show CA.z p S.n = CA.simple (phasePeriod p S.n).z from rfl,
    PhaseActions.actC_simple]
  exact LevelDuration.slot_nil ((moon S).duration_z i) _

variable (U) in
abbrev gazeMoon (d : NNReal) (x : SBase p I) :=
  (((evaluation _ _).obj x) ⋙ gauges U S).mapEndRingHom (QSlot S.mat (watch p i d))

variable (U) in
abbrev moonEdge (d : NNReal) (x : SBase p I) (a) :=
  (gazeMoon U S i d x (moonSlot S i d a)).coeHom

theorem moon_stripes {d e x y} (h : t.wcorner S i d e x y)
    {α β δ ε} (b : Bars t.band.slope S.n α β δ ε) :
    moonEdge U S i d x α ≫ ((t.refined S lit).qslot _ _).app x y h ≫ moonEdge U S i e y β =
    moonEdge U S i d x δ ≫ ((t.refined S lit).qslot _ _).app x y h ≫ moonEdge U S i e y ε :=
  Sharp.stripes (t.watch_sharp_chart S lit i h)
    ((beacon_moon S i d).map (gazeMoon U S i d x))
    ((beacon_moon S i e).map (gazeMoon U S i e y)) b

end BSD.P3.Mask.Test

/-!
# Finite sensor motion

We finish transferring scalar rigidity across the sensor base iso.
Agreement on completed coefficients follows by approximation. Then
we have the sunrise criterion, so we can lift through the splice
for each matched word pair.
-/

namespace BSD.P3.Mask.Test

open P2 P4 SharedCat Patch LegTwist _root_.CategoryTheory CategoryTheory Limits
open scoped SharedCat.Cut

variable {R : Realization} [R.World] {A : Finset ℝ} {U : R.sat.C} (t : Test R A U)
  {I : Type} [Finite I] [LinearOrder I] {p : Nat.Primes} (S : Sense R p I)
  (lit : Ready A S)

open Rigid Across QSlot

attribute [local irreducible] QSlot

private theorem read_gauges {C D : Type*} [Category* C] [Category* D]
    (F : C ⥤ D) {X X' Y Y' : C} (i : X ≅ Y) (j : X' ≅ Y')
    {f : X ⟶ X'} {g : Y ⟶ Y'} (h : f ≫ j.hom = i.hom ≫ g) :
    Link.Reads (L := 𝟭 D) ⟨F.mapIso i⟩ ⟨F.mapIso j⟩ (F.map f) (F.map g) := by
  constructor
  change F.map f ≫ F.map j.hom = F.map i.hom ≫ F.map g
  rw [← F.map_comp,h,F.map_comp]

variable (i : I)

lemma live_sun (d) : Live (S.X 1) [S.net.c i] [curtain p i d] :=
  pano_live _ (curtain_bounded ..)

private abbrev sunSlot (d) : CA p S.n →+* End (QSlot (S.X 1) [curtain p i d]) :=
  (TowerEnd.slot _ (live_sun S i d)).comp ((S.sky 1).sheen i)

private lemma nil_sun (d) : IsNilpotent (sunSlot S i d (CA.z p S.n)) :=
  ((S.sky 1).sheen_duration i).slot_nil _

variable (U) in
private abbrev root (x) : Link (𝟭 _) ((gauges U S).obj (S.mat.obj x))
    ((gauges U S).obj ((S.X 1).obj (plain x))) :=
  ⟨(gauges U S).mapIso (S.base.app x)⟩

variable (U) in
private abbrev bridge (d x) : Link (𝟭 _)
    ((gauges U S).obj ((QSlot S.mat (watch p i d)).obj x))
    ((gauges U S).obj ((QSlot (S.X 1) [curtain p i d]).obj (plain x))) :=
  ⟨(gauges U S).mapIso (S.lagoonAt _ _)⟩

variable (U) in
private lemma bridge_edge (d x a) :
    (bridge U S i d x).Reads (bridge U S i d x)
      (moonEdge U S i d x a)
      (border (Fr U S) (live_sun S i d) (plain x) ((S.sky 1).sheen i a)) := by
  refine read_gauges (gauges U S) (S.lagoonAt (watch p i d) x) (S.lagoonAt (watch p i d) x)
    (f := (moonSlot S i d a).coeHom.app x)
    (g := (sunSlot S i d a).coeHom.app (plain x)) ?_
  obtain ⟨b,u,v⟩ := CA.joint_near (nil_moon S i d) (nil_sun S i d) a
  rw [u,v,moonSlot,sunSlot,RingHom.comp_apply,RingHom.comp_apply,
    PhaseActions.actC_simple,Skylight.sheen_simple]
  exact S.pondAct_lagoon_live (live_moon S i d) (live_sun S i d) x b

variable (U) in
private lemma bridge_π (d x) :
    (root U S x).Reads (bridge U S i d x)
      ((gauges U S).map ((π _ _).app x))
      ((gauges U S).map ((π _ _).app (plain x))) :=
  read_gauges (gauges U S) (S.baseZero x) (S.lagoonAt _ _) (S.π_lagoon (watch p i d) x)

private lemma root_sun (x y h k) :
    (root U S x).Reads (root U S y)
      ((t.refined S lit).app x y h) ((t.sun S lit).app (plain x) (plain y) k) :=
  ⟨(t.base_sun S lit x y h k).symm⟩

private lemma bridge_sun {d e x y} (h : t.wcorner S i d e x y) k :
    (bridge U S i d x).Reads (bridge U S i e y)
      (((t.refined S lit).qslot _ _).app x y h)
      (((t.sun S lit).qslot _ _).app (plain x) (plain y) k) := by
  apply (bridge_π U S i d x).of_epi
  · rw [π_qslot,π_qslot]
    exact (t.root_sun S lit _ _ _ _).comp (bridge_π ..)
  · exact epi_map_π_app (gauges U S) _ _ _

theorem scene_ribbon {d e x y} (h : t.wcorner S i d e x y)
    {α β δ ε} (b : Bars t.band.slope S.n α β δ ε) :
    (t.sun S lit).Ribbon (t.scene S h)
      ((S.sky 1).sheen i α) ((S.sky 1).sheen i β)
      ((S.sky 1).sheen i δ) ((S.sky 1).sheen i ε) := by
  have r := t.bridge_sun S lit i h (t.scene S h).sides
  refine ((bridge_edge U S i d x α).comp (r.comp (bridge_edge U S i e y β))).unique ?_
  erw [t.moon_stripes S lit i h b]
  exact (bridge_edge U S i d x δ).comp (r.comp (bridge_edge U S i e y ε))

theorem sunrise : (t.sun S lit).Sunrise (S.sky 1) t.band.slope where
  narrow := t.narrow
  panorama j _ _ h m := by
    obtain ⟨a,b,mth,rfl,rfl⟩ := t.omatch_elim S h
    obtain ⟨d,_,_,c⟩ := t.exists_wcorner S j m mth
    exact ⟨t.scene S c, curtain_ge S j m, fun _ _ _ _ => t.scene_ribbon S lit j c⟩

section
omit [R.World] [Finite I] [LinearOrder I]

lemma basis_val (x : Wrd I) :
    (S.basis x i).val = (x.rotation p S.n i).grid.val := by
  rw [WW.rotation_grid,Sense.basis_def]
  rfl

lemma basis_carries {z : Duet I} {J : Slope} (h : z.Matches J) :
    (S.basis z.src).Carries J (S.basis z.tgt) := by
  intro i
  obtain ⟨K,q⟩ := z.exists_clear p
  exact ⟨_,_,K,basis_val S i z.src,basis_val S i z.tgt,h.carries S.n q i⟩

end

abbrev WMatch (x y : Wrd I) := WW.Matched t.band.slope x y

variable {x y : Wrd I}

lemma exists_signal (m : t.WMatch x y) :
    ∃ a : t.Signal S x y,
      a.Etches (S.eta x) (S.eta y) (canopy_buffer S) (congrArg Shape.Carrier m.ι) (t.sun S lit) := by
  obtain ⟨z,h,rfl,rfl⟩ := Duet.exists_of_matched m
  exact (t.sunrise S lit).exists_lift (canopy_buffer S) (t.canopy_shift S)
    _ _ (basis_carries S h)

/-- Motion at a finite sensor. -/
def signal (m : t.WMatch x y) : t.Signal S x y :=
  (t.exists_signal S lit m).choose

theorem signal_etches (m : t.WMatch x y) :
    (t.signal S lit m).Etches (S.eta x) (S.eta y) (canopy_buffer S) (congrArg Shape.Carrier m.ι) (t.sun S lit) :=
  (t.exists_signal S lit m).choose_spec

theorem signal_one (m : t.WMatch (1 : Wrd I) 1) :
    t.signal S lit m = t.sun S lit := by
  apply Etches.unique (t.canopy_shift S) (t.signal_etches S lit m)
  intro k hk hk' i
  simp only [Splice.etch,S.eta_one_out]
  apply TracksSat.relax
  apply TracksSat.relax
  intro d e d' e' h h' he he'
  exact ((t.sun S lit).naturality (by simpa using he) (by simpa using he') h h').symm

end BSD.P3.Mask.Test

end OAI.NumberTheory.BirchSwinnertonDyer
