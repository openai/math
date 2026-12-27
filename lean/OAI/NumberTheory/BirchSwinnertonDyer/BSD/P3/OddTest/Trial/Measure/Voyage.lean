module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.OddTest.Normalize
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.OddTest.Mirror
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.OddTest.Trial.Sample

/-!
# Infinite solutions via the comparison

The finite term and Betti recipe in `Rigging` speak in terms of inflating
on one leaf and converting at archimedean pins. Here we identify the
infinite-stage equations in terms of meromorphicity with budgets at
each place.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.OddTest

open Raw Recovery P4 _root_.CategoryTheory CategoryTheory

variable {C : Context}


namespace Trial.Measure

open Wide Common

variable {T : Trial C} {U : Actual C} (m : T.Measure) (e : T.E)

/-! ## Inflation and its price -/

lemma channel_comp {X Y Z : Ribbon} (j : Ribbon.Link C X Y) (k : Ribbon.Link C Y Z) :
    channel C m.p m.n X Y ≫ channel C m.p m.n Y Z =
    channel C m.p m.n X Z := by
  unfold channel
  rw [← freeze_comp,j.comp k]

lemma channel_cancel {X Y : Ribbon} (j : Ribbon.Link C X Y) (k : Ribbon.Link C Y X) :
    channel C m.p m.n X Y ≫ channel C m.p m.n Y X = 𝟙 _ := by
  unfold channel
  rw [← freeze_comp,j.cancel k]
  exact Hom.push_id ..

abbrev lease (T : Trial C) (e : T.E) :=
  (T.term e).resetFee atTwo (T.inlay e).width

lemma rent_next : Ribbon.Link C (T.inlay e) (T.term e) :=
  (T.inflate e).link (T.inlay_valid e) (T.term_valid e)

lemma rent_prev : Ribbon.Link C (T.term e) (T.inlay e) :=
  (T.inflate e).symm.link (T.term_valid e) (T.inlay_valid e)

abbrev rent : T.Portal (m.glass e.a e.c) (T.pane e m.p m.n) where
  api := {
    hom := channel C m.p m.n (T.inlay e) (T.term e)
    inv := channel C m.p m.n (T.term e) (T.inlay e)
    hom_inv_id := m.channel_cancel (rent_next e) (rent_prev e)
    inv_hom_id := m.channel_cancel (rent_prev e) (rent_next e)
  }
  forward := by
    have f := Ribbon.primary_fits (T.bed_valid e) (T.stage_valid e)
      le_rfl (T.base_le e)
      (Stars.Aster.canSwitch_same rfl (le_refl e.c)) T.P.A
    rw [Stars.Aster.primaryFee_same _
      (show (T.bed e).star.root = (T.stage e).star.root from rfl)] at f
    exact f.push _ _ _
  fee := Finsupp.single atTwo (lease T e)
  supported := Portal.supported_single T.atTwo_mem _
  arch_zero := Finsupp.single_eq_of_ne (by intro h; cases h)
  back := ((T.inflate e).symm.fits (T.term_valid e) (T.inlay_valid e)).push _ _ _

abbrev port : T.Portal (T.raw m.M e.a) (T.pane e m.p m.n) :=
  (m.mirror e.a e.c).comp (m.rent e)

lemma lease_eq : lease T e = e.u.toll atTwo (-(1+e.u.mass)) := by
  change ((T.bed e).reset _ _).resetFee atTwo (T.bed e).width = _
  rw [Ribbon.resetFee_reset,T.leaves,Finset.sum_singleton,reset,ite_eq_left rfl,
    ← sub_sub,sub_self,zero_sub,min_eq_left]
  · rfl
  exact neg_nonpos.mpr (add_nonneg zero_le_one e.u.mass_nonneg)

/-- Raw finite pole allowance. -/
def bill :=
  e.u.height * T.scale + m.expense T.P.A e.c + e.u.toll atTwo (-(1 + e.u.mass))

lemma bill_le {v} (hv : v ∈ T.region) (fin : v ≠ arch) :
    T.pole e v + (m.port e).fee v ≤ m.bill e := by
  rw [(T.budget e).rate v hv fin,bill,← lease_eq,add_assoc]
  have onePlace {a : ℝ} (w : Place ℚ) (h : 0 ≤ a) : Finsupp.single w a v ≤ a := by
    rcases eq_or_ne v w with rfl | n
    · rw [Finsupp.single_eq_same]
    · rwa [Finsupp.single_eq_of_ne n]
  exact add_le_add le_rfl (add_le_add
    (onePlace _ (show 0 ≤ m.expense T.P.A e.c by unfold expense; positivity))
    (onePlace _ ((T.term e).resetFee_nonneg ..)))

/-! ## The finite arc term as a meromorphic subobject -/

abbrev seatIn :=
  (T.pane e m.p m.n).ofE T.region (T.budget_high e) (T.budget e).supported.allowed

/-- Inclusion of $J_E$. -/
abbrev admit : T.JE e m.p m.n ⟶ T.G m.M e.a :=
  m.seatIn e ≫ (m.port e).across.inv

lemma admit_mono : Mono (m.admit e) := by unfold admit; infer_instance

def Member (z : U ⟶ T.G m.M e.a) : Prop :=
  ∃ j, j ≫ m.admit e = z

theorem member_iff (z : U ⟶ T.G m.M e.a) :
    m.Member e z ↔
      ∀ v ∈ T.region, At ((T.pane e m.p m.n).band v) (-T.pole e v)
        ((z ≫ T.loc m.M e.a v) ≫ (m.port e).far v) := by
  have h := image_le_window (T.pane e m.p m.n) T.region (T.pole e) (z ≫ (m.port e).across.hom)
  rw [(T.pane e m.p m.n).window_high (T.budget_high e) (T.budget e).supported,
    At.image_factor] at h
  simp only [Category.assoc,Portal.locate] at h ⊢
  refine Iff.trans ?_ h
  exact exists_congr fun j => by rw [← cancel_mono (m.port e).across.hom,
    admit,Category.assoc,Category.assoc,Iso.inv_hom_id,Category.comp_id]

/-- Raw finite pole bound. -/
lemma Member.finite {m : T.Measure} {e : T.E} {z : U ⟶ T.G m.M e.a} (h : m.Member e z)
    {v} (hv : v ∈ T.region) (fin : v ≠ arch) :
    At (T.band m.M e.a v) (-m.bill e) (z ≫ T.loc m.M e.a v) :=
  ((m.port e).return_fee ((m.member_iff e z).mp h v hv)).weaken (by
    rw [neg_sub_left,add_comm]
    exact neg_le_neg (m.bill_le e hv fin))

/-! ## Criterion from local finite Kummer lifts -/

/-- A meromorphic value becomes (in K) a difference of regular
Laurent vectors at v. -/
def Clears (z : U ⟶ T.G m.M e.a) (v : Place ℚ) : Prop :=
  ∃ (V : Actual C) (p : V ⟶ U) (_ : Epi p) (x : T.Pencil m.B v V),
    T.Near m.B v x ∧
    p ≫ z ≫ T.loc m.M e.a v ≫ T.mapL e.a v m.i = T.diff m.B v x e

lemma diff_merit (he : e.Good) {v} (hv : v ∈ T.region) (fin : v ≠ arch)
    (x : T.Pencil m.B v U) (hx : T.Near m.B v x) :
    At ((m.lamp e.a e.c).band v) (-T.pole e v) (T.diff m.B v x e ≫ m.ferry e.a e.c v) := by
  have one (i : T.I) (h : T.pt i ≤ e.a) (s : (T.pt i).val.CanSwitch e.a.val e.t e.c)
      (k : ((dot i).primaryFee e.a.val T.P.K v) 0 ≤ T.pole e v) :
      At ((m.lamp e.a e.c).band v) (-T.pole e v)
        ((x i ≫ T.moveL m.B v h) ≫ m.ferry e.a e.c v) := by
    rw [Category.assoc,← m.swing_K v h s, ← Category.assoc]
    have g := hx i
    rw [T.level_zero fin] at g
    exact (g.map ((m.bend_fits _ T.P.K e.t v).refl _)).map
      ((m.swing_fits _ h s v).allows (by rw [Toll.edge,neg_zero]; exact neg_le_neg k))
  rw [diff,Preadditive.sub_comp]
  apply At.sub (one _ _ e.rt_switch ?_) (one _ _ e.lf_switch ?_)
  · rw [Stars.Aster.primaryFee_same _ e.same]
    exact T.pole_nonneg e v hv
  · rw [Stars.Aster.primaryFee_move _ e.move,Spoke.primaryFee_at_zero,(T.budget e).rate v hv fin]
    apply (e.valid.cost_le T.P.K v).trans
    exact mul_le_mul_of_nonneg_left (by unfold scale; linarith [he.span]) e.valid.height_nonneg

/-- Criterion for membership in $J_E$. -/
theorem member (he : e.Good) (z : U ⟶ T.G m.M e.a)
    (regular : At (T.band m.M e.a arch) 0 (z ≫ T.loc m.M e.a arch))
    (clears : ∀ v ∈ T.region, v ≠ arch → m.Clears e z v) :
    m.Member e z := by
  rw [member_iff]
  intro v hv
  rcases eq_or_ne v arch with rfl | fin
  · exact (m.port e).pass (regular.weaken (neg_nonpos.mpr (T.pole_nonneg e arch hv)))
  obtain ⟨V,p,hp,x,hx,q⟩ := clears v hv fin
  rw [port,Portal.far_comp, ← Category.assoc]
  apply (m.rent e).pass
  apply m.strict v
  apply At.desc (p := p)
  rw [← Category.assoc,Category.assoc z, q]
  exact m.diff_merit e he hv fin x hx

/-! ## Arch incidences -/

open Band

section
variable {X : Ribbon} (hx : X.Valid C) (c : ℝ)

lemma palette_L {k} (x : U ⟶ (bandAt C (Betti.star X c) m.p m.n).L) :
    At _ k (x ≫ (palette m.p m.n hx c).hom.mapL) ↔ At _ k x := by
  constructor
  · intro h
    have b := h.map ((palette_inv m.p m.n hx c).refl k)
    rwa [Category.assoc,← Band.Hom.mapL_comp,Iso.hom_inv_id,Band.Hom.mapL_id,Category.comp_id] at b
  · exact fun h => h.map ((palette_fits _ _ _ _).refl _)

lemma palette_iso : IsIso (palette m.p m.n hx c).hom.mapL := by
  refine ⟨(palette m.p m.n hx c).inv.mapL,?_,?_⟩ <;> rw [← Band.Hom.mapL_comp]
  · rw [Iso.hom_inv_id,Band.Hom.mapL_id]
  · rw [Iso.inv_hom_id,Band.Hom.mapL_id]

end

section
variable (i : T.I)

abbrev lane := T.seat_band m.p m.n i

def focus : T.L m.M (T.pt i) arch ⟶ (m.lane i).L :=
  (m.mirror (T.pt i) 0).far arch ≫ (T.seat_palette m.p m.n i 0).hom.mapL

instance : IsIso (m.focus i) :=
  @IsIso.comp_isIso _ _ _ _ _ _ _ (Portal.far_iso ..) (m.palette_iso ..)

lemma at_focus {k} (x : U ⟶ T.L m.M (T.pt i) arch) :
    At (m.lane i) k (x ≫ m.focus i) ↔ At (T.band m.M (T.pt i) arch) k x := by
  rw [focus,← Category.assoc]
  exact (m.palette_L (T.seat_valid i) 0 _).trans ((m.mirror _ _).far_arch x)

lemma focus_eq :
    m.focus i = (m.mirror (T.pt i) e.t).far arch ≫ (T.seat_palette m.p m.n i e.t).hom.mapL := by
  have q := m.swing_A arch (le_refl (T.pt i)) (Stars.Aster.canSwitch_same rfl e.small)
  have eq : T.moveL m.M arch (le_refl (T.pt i)) = 𝟙 _ :=
    ((T.atlas.L m.M arch).system T.D).map_id (T.chart (T.pt i) arch)
  rw [eq,Category.id_comp] at q
  rw [focus,← q,Category.assoc,onL,← Band.Hom.mapL_comp]
  apply congrArg (_ ≫ ·)
  rw [show (m.swing T.P.A (le_refl (T.pt i)) (Stars.Aster.canSwitch_same rfl e.small)).localMap arch ≫
    (T.seat_palette m.p m.n i 0).hom = (T.seat_palette m.p m.n i e.t).hom from
    palette_le m.p m.n (T.seat_valid i) e.small]

end

abbrev quay := T.stage_band e m.p m.n

def burn : T.L m.M e.a arch ⟶ (m.quay e).L :=
  (m.port e).far arch ≫ (T.stage_palette e m.p m.n).hom.mapL

instance : IsIso (m.burn e) :=
  @IsIso.comp_isIso _ _ _ _ _ _ _ (Portal.far_iso ..) (m.palette_iso ..)

lemma at_burn {k} (x : U ⟶ T.L m.M e.a arch) :
    At (m.quay e) k (x ≫ m.burn e) ↔ At (T.band m.M e.a arch) k x := by
  rw [burn,← Category.assoc]
  exact (m.palette_L (T.stage_valid e) e.c _).trans ((m.port e).far_arch x)

@[reassoc] lemma drive (l : T.Leg e) :
    T.moveL m.M arch l.le ≫ m.burn e =
    m.focus l.i ≫ (l.arrow m.p m.n).mapL := by
  have hop : onL arch (m.swing T.P.A l.le l.switch) ≫ (m.rent e).far arch =
      onL arch (channel C m.p m.n (T.start l.i e.t) (T.term e)) := by
    rw [Portal.far,onL_comp]
    exact congrArg (onL arch) (m.channel_comp
      (Ribbon.primary_link (T.seat_valid _) (T.bed_valid e) l.le le_rfl l.switch T.P.A)
      (rent_next e))
  rw [burn,port,Portal.far_comp, Category.assoc,← m.swing_A_assoc arch l.le l.switch,
    ← Category.assoc (onL arch (m.swing T.P.A l.le l.switch)),hop,onL,
    ← Band.Hom.mapL_comp,l.inc,
    Band.Hom.mapL_comp, m.focus_eq e, Category.assoc]

abbrev Canvas (U : Actual C) := T.Pencil m.M arch U

lemma diff_burn (h : e.Good) (x : m.Canvas U) :
    T.diff m.M arch x e ≫ m.burn e =
      (x e.rt ≫ m.focus e.rt) ≫ ((T.root e).arrow m.p m.n).mapL -
      (x e.lf ≫ m.focus e.lf) ≫ ((T.leaf e h).arrow m.p m.n).mapL := by
  rw [diff,Preadditive.sub_comp,Category.assoc,Category.assoc,Category.assoc,Category.assoc,
    m.drive e (T.root e),m.drive e (T.leaf e h)]

/-- Even if a coarse depth estimate were negative, a difference
of regular inputs at arch is regular (Betti signs). -/
lemma regular (h : e.Good) (x : m.Canvas U) (hx : T.Near m.M arch x) :
    At (T.band m.M e.a arch) 0 (T.diff m.M arch x e) := by
  have q (i) : At (m.lane i) 0 (x i ≫ m.focus i) :=
    (m.at_focus i _).mpr ((hx i).weaken (by rw [level_arch]; exact C.R.b_pos.le))
  rw [← m.at_burn,m.diff_burn e h]
  exact ((q _).map ((T.root e).regular ..)).sub ((q _).map ((T.leaf e h).regular ..))

abbrev trace := m.admit e ≫ T.loc m.M e.a arch

lemma trace_mono : Mono (m.trace e) := by
  have := m.admit_mono e
  unfold trace
  infer_instance

lemma trace_burn :
    m.trace e ≫ m.burn e = T.shine e m.p m.n ≫ (m.quay e).jetι _ := by
  rw [trace,burn,Category.assoc, ← (m.port e).locate_assoc,
    admit, Category.assoc, Iso.inv_hom_id_assoc]
  rw [shine,Category.assoc,← Band.Hom.jetι_mapL, ← Category.assoc, ← Category.assoc ((T.pane ..).jetRead ..),
    ← (T.pane e m.p m.n).ofE_loc _ (T.budget_high e) (T.budget e).supported.allowed arch le_rfl]

/-! ## Full solution -/

variable (R : T.Round)

abbrev game := R.test m.p m.n

theorem sharp : (m.game R).Sharp where
  read i _ := T.read_mono i m.p m.n
  root i hi k := by
    refine At.app_mono ?_ _ _
    rintro V x
    change V ⟶ (m.lane i.val.rt).L at x
    obtain ⟨y,rfl⟩ : ∃ y, y ≫ m.focus i.val.rt = x :=
      ⟨x ≫ inv (m.focus i.val.rt), by rw [Category.assoc,IsIso.inv_hom_id,Category.comp_id]⟩
    intro hx
    apply (m.at_focus _ _).mpr
    have deep : T.Fast i := hi
    apply (T.root_reflect _ arch deep.1 y).mp
    rw [← m.at_burn,Category.assoc,m.drive i (R.rt i),← Category.assoc]
    exact hx

structure Voyage (x : m.Canvas U) : Prop where
  near : T.Near m.M arch x
  edge : ∀ e ∈ R.list, ∃ z, m.Member e z ∧
    z ≫ T.loc m.M e.a arch = T.diff m.M arch x e

lemma voyage_iff (x : m.Canvas U) :
    m.Voyage R x ↔ T.Near m.M arch x ∧ ∀ i : R.Index, ∃ j,
      j ≫ m.trace i = T.diff m.M arch x i := by
  constructor
  · intro h
    refine ⟨h.near,fun i => ?_⟩
    obtain ⟨_,⟨j,rfl⟩,q⟩ := h.edge i i.property
    exact ⟨j,(Category.assoc ..).symm.trans q⟩
  · rintro ⟨n,q⟩
    refine ⟨n,fun e he => ?_⟩
    obtain ⟨j,h⟩ := q ⟨e,he⟩
    exact ⟨_,⟨j,rfl⟩,(Category.assoc ..).trans h⟩

def Matches (x : m.Canvas U) (z : (m.game R).Variable U) : Prop :=
  ∀ i, z i ≫ (m.lane i).jetι _ = x i ≫ m.focus i

lemma exists_matches (z : (m.game R).Variable U) :
    ∃ x, m.Matches R x z :=
  ⟨fun i => z i ≫ (m.lane i).jetι _ ≫ inv (m.focus i), by intro i; simp⟩

lemma near_iff (x : m.Canvas U) :
    T.Near m.M arch x ↔ ∃ z, m.Matches R x z := by
  unfold Near
  rw [level_arch]
  simp_rw [← m.at_focus]
  exact Classical.skolem

variable {m R} {x : m.Canvas U} {z : (m.game R).Variable U}

lemma Voyage.pre (h : m.Voyage R x) {V : Actual C} (p : V ⟶ U) :
    m.Voyage R (fun i => p ≫ x i) := by
  obtain ⟨n,l⟩ := (m.voyage_iff R _).mp h
  refine (m.voyage_iff R _).mpr ⟨fun i => (n i).pre p,fun i => ?_⟩
  obtain ⟨j,q⟩ := l i
  exact ⟨p ≫ j, by rw [Category.assoc,q,diff_pre]⟩

lemma Voyage.desc {V : Actual C} {p : V ⟶ U} [Epi p]
    (h : m.Voyage R (fun i => p ≫ x i)) : m.Voyage R x := by
  obtain ⟨n,l⟩ := (m.voyage_iff R _).mp h
  refine (m.voyage_iff R _).mpr ⟨fun i => (n i).desc,fun i => ?_⟩
  have := m.trace_mono i
  rw [← At.image_factor, ← image_epi _ p, diff_pre, At.image_factor]
  exact l i

lemma Matches.detects_iff (h : m.Matches R x z) :
    T.Detects m.M arch x ↔ (m.game R).Detects z := by
  unfold Detects Rig.Detects
  refine forall_congr' fun Z => forall_congr' fun f => forall_congr' fun g =>
    imp_congr (forall_congr' fun i => ?_) Iff.rfl
  rw [← cancel_mono (m.focus i), Category.assoc, Category.assoc, ← h]
  rw [← Category.assoc, ← Category.assoc]
  exact cancel_mono ((m.lane i).jetι _)

lemma Matches.voyage_iff (h : m.Matches R x z) :
    m.Voyage R x ↔ (m.game R).Solves z := by
  rw [m.voyage_iff, and_iff_right ((m.near_iff R x).mpr ⟨z,h⟩)]
  refine forall_congr' fun i => exists_congr fun j => ?_
  rw [← cancel_mono (m.burn i),Category.assoc,trace_burn,
    diff_burn m i (R.good _ i.property), ← h, ← h]
  erw [← R.ray m.p m.n i]
  conv_rhs => rw [← cancel_mono ((m.game R).Y i |>.jetι _)]
  rw [Preadditive.sub_comp]
  simp only [Category.assoc, ← Band.Hom.jetι_mapL]

open SharedCat Filter
open scoped ENNReal

abbrev size (m : T.Measure) (R : T.Round) := (m.game R).mass

lemma Voyage.le_size (hx : m.Voyage R x) (d : T.Detects m.M arch x) :
    elen U ≤ m.size R := by
  obtain ⟨z,h⟩ := (m.near_iff R x).mp hx.near
  exact Rig.le_mass (h.voyage_iff.mp hx) (h.detects_iff.mp d)

lemma size_le {l : ℝ≥0∞}
    (h : ∀ {Z : Actual C} (x : m.Canvas Z),
      m.Voyage R x → T.Detects m.M arch x → elen Z ≤ l) :
    m.size R ≤ l := by
  apply Rig.mass_le
  intro Z z hz dz
  obtain ⟨a,f⟩ := m.exists_matches R z
  exact h a (f.voyage_iff.mpr hz) (f.detects_iff.mpr dz)

theorem transfer (first : m.n = 1) {B : ℝ}
    (h : m.size R < ENNReal.ofReal (B * Real.log m.p.val)) (q : Nat.Primes) :
    ∀ᶠ n in atTop, ∀ m' : T.Measure, m'.p = q → m'.n = n →
      m'.size R < ENNReal.ofReal (B * Real.log (q.val ^ n : ℕ)) := by
  rcases m with ⟨p, n, M, stamp⟩
  cases first
  apply (R.transfer (sharp ⟨p,1,M,stamp⟩ R) h q).mono
  rintro n hn m' rfl rfl
  exact hn (m'.sharp R)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.OddTest.Trial.Measure
