module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.OriginalBand
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Laurent.Model.Puncture
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windows.Tunnel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.RankApproxBan
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpenPort.Rank
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windows.Caliber
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LitWidth
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.ComplexCost
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windows.LakeY

/-!
# Giant-band tunnel, rank cost and caliber
-/

@[expose] public section
noncomputable section

/-!
## Punch: Prefix intertwining
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.Laurent.Model

open _root_.CategoryTheory CategoryTheory
open scoped ENNReal
open Depth Depth.DSeq Wide P5.Windows

variable {C : Type*} [Category* C] [Preadditive C]
  [∀ a b : C, TopologicalSpace (a ⟶ b)] [IsTopCat C]
  {V : Type} {X : Wide V C} {c : X.Coords} {s : Finset V}

section

variable {a : Pole V} (M : Model c s a)
  {f : X ⟶ X} (v : s) {k d j : ℤ}

/-- Band to the full Y, by passing to a prefix then extending by zero. -/
def σ (v : s) (k d : ℤ) : core ((X.band v).B k d) ⟶ M.Y :=
  M.punctureOut v k d ≫ M.Y.incl _

lemma intertwine
    (hoff : f.AllowsOff s a a)
    (ht : (M.actY M f).Allows d j) (hd : M.H ≤ d) (le : j ≤ d)
    (hl : (f.localMap v).Allows k k) (hr : (f.localMap v).Allows d d) :
    M.σ v k d ≫ M.actY M f ≫ M.Y.proj _ =
      coreMap ((f.localMap v).app hl hr) ≫ M.σ v k d ≫ M.Y.proj (M.Y.lt j) := by
  unfold σ
  conv_lhs =>
    rw [punctureOut]
    simp only [Category.assoc]
    rw [proj_incl_assoc, ht.head, M.proj_actY_assoc M hoff, f.σι_LA_assoc]
  rw [← (f.localMap v).laurent_app (c.band v) (c.band v) hl hr]
  conv_rhs =>
    rw [← Category.assoc ((c.band v).incl k d), Category.assoc (M.punctureOut ..),
      ← Category.assoc,
      M.punctureOut_col v _ (((c.band v).incl_allows k d).comp (hl.laurent _ _)) hd]
    simp only [Category.assoc]
    rw [proj_incl_assoc, mask_proj_of_le _ _ _ (fun _ h => lt_of_lt_of_le h le)]

lemma punch (F : X.Frame) {b} (e : M.Puncture b v k d)
    (hoff : f.AllowsOff s a a)
    (ht : (M.actY M f).Allows d j) (le : j ≤ d)
    (hl : (f.localMap v).Allows k k) (hr : (f.localMap v).Allows d d)
    {r : ∀ {A : C}, (A ⟶ A) → ℝ≥0∞} {K : ℝ≥0∞}
    (rank : r ((f.localMap v).app hl hr) ≤ K) {h : ℝ} (hj : h < j) :
    Tunnel r h K (M.actY M f).mat := by
  let pre := M.Y.proj (M.Y.lt d) ≫ (M.punctureSplit F e).s
  let w := (f.localMap v).app hl hr
  have rel : M.actY M f ≫ M.Y.proj (M.Y.lt j) =
      pre ≫ coreMap w ≫ M.σ v k d ≫ M.Y.proj (M.Y.lt j) := by
    unfold pre w
    rw [← M.intertwine v hoff ht e.depth le hl hr, σ]
    simp only [Category.assoc]
    rw [(M.punctureSplit F e).s_p_assoc, proj_incl_assoc, ht.head]
  have fin : Set.Finite {x | (M.Y.d x).natAbs ≤ d.natAbs} :=
    Set.finite_coe_iff.mp (M.Y.finite d.natAbs)
  refine ⟨_, w, pre (), fun y => M.σ v k d y (), fin.toFinset,rank, ?_, ?_⟩
  · intro x hx
    apply proj_comp_apply_zero
    intro l
    apply hx
    apply fin.mem_toFinset.mpr
    change M.Y.d x < d at l
    change (M.Y.d x).natAbs ≤ _
    have : 0 ≤ M.Y.d x := M.Y_nonneg _
    omega
  · intro y hy x
    have fy : M.Y.d y < j := Int.cast_lt.mp (hy.trans_lt hj)
    have p := ent_congr rel ⟨y,fy⟩ x
    rw [comp_proj_apply, comp_core_apply, coreMap_comp_apply, comp_proj_apply] at p
    exact p

end

lemma low_edge (M : Model c s 0) (v : s) {d t : ℤ} (hd : M.H ≤ d) (pos : 0 ≤ t)
    (high : X.ceil ≤ t) :
    M.Puncture (fill s 0 (-(d : ℝ)) + Finsupp.single (v : V) (t+s.card*(d : ℝ))) v
      (d - (t+s.card*d)) d where
  depth := hd
  le := sub_le_self _ (add_nonneg pos
    (mul_nonneg (Int.natCast_nonneg _) (M.pos.le.trans hd)))
  high := by
    rw [Data.High, deg_add, deg_single, deg_fill_zero]
    linarith
  edge := by simp; ring
  others w ne := by
    rw [Finsupp.add_apply, Finsupp.single_eq_of_ne (fun h => ne (Subtype.ext h))]
    simp
  closed {w} hw := by
    rw [Finsupp.add_apply, Finsupp.single_eq_of_ne (fun (e : w = (v : V)) => hw (e ▸ v.property))]
    simp [hw]

end BSD.P4.Laurent.Model

/-!
## Tunnel: The single giant-band tunnel
-/

namespace BSD.P5.Original

open _root_.CategoryTheory CategoryTheory
open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Depth P4 OpenPort Rope Wide Long

variable (B : Basin) (d : Port) (U : Entries d.S)

variable {n : ℤ} (i : Center n)

/-- Arithmetic wide endpoint, cutoff zero. -/
abbrev barge :=
  ((rig B d U).obj (.cell n i)).X 0

abbrev modal :=
  (((rig B d U).obj (.cell n i)).sea 0).model (opens d.S) 0 (arch_mem_opens d.S)

abbrev egress : barge B d U i ⟶ barge B d U i :=
  (smooth B d U i).app 0

/-- Additional total pole. -/
def extra : ℤ := max 1 ⌈(barge B d U i).ceil⌉

/-- Integer depth loss budget. -/
def leakage : ℤ := (modal B d U i).H + ⌈loss d n⌉

lemma leakage_pos : 0 < leakage B d U i :=
  add_pos_of_pos_of_nonneg (modal B d U i).pos (Int.ceil_nonneg (loss_nonneg d n))

lemma extra_pos : 0 < extra B d U i :=
  zero_lt_one.trans_le (le_max_left ..)

/-- Duration of the giant band, using the head through depth h. -/
def duration (h : ℝ) : ℤ :=
  extra B d U i +
    (opens d.S).card * (⌊h⌋ + 1 + leakage B d U i)

lemma duration_pos {h : ℝ} (pos : 0 ≤ h) : 0 < duration B d U i h :=
  add_pos_of_pos_of_nonneg (extra_pos ..)
    (mul_nonneg (Int.natCast_nonneg _) (add_nonneg
      (add_nonneg (Int.floor_nonneg.mpr pos) zero_le_one) (leakage_pos ..).le))

lemma egress_off : (egress B d U i).AllowsOff (opens d.S) 0 0 := by
  intro v hv
  apply ((receipt B d U i).fits 0 v).allows
  rw [Fee.shift_apply, Finsupp.single_eq_of_ne]
  · simp
  · intro e
    exact hv (e ▸ (finite_mem_opens _).mpr (two_mem d))

lemma egress_loss {j : ℤ} (hj : 0 ≤ j) :
    ((modal B d U i).actY (modal B d U i) (egress B d U i)).Allows
      (j + leakage B d U i) j := by
  classical
  refine DSeq.Hom.Allows.mono ((modal B d U i).actY_allows _
    (add_pos_of_nonneg_of_pos hj (leakage_pos B d U i)) (le_add_of_nonneg_left hj)
    (fun v _ => ((receipt B d U i).fits 0 v).allows ?_))
    le_rfl (le_add_of_nonneg_right (modal B d U i).pos.le)
  rw [Fee.shift_apply, Toll.shift_edge, leakage, Finsupp.single_apply]
  push_cast
  split
  · linarith [Int.le_ceil (loss d n)]
  · linarith [(loss_nonneg d n).trans (Int.le_ceil _)]

open Basin

def bandRank (h : ℝ) : ℝ :=
  seedMass U.obj * duration B d U i h * d.design.ratio ^ (n.toNat - 1)

lemma bandRank_nonneg {h : ℝ} (pos : 0 ≤ h) : 0 ≤ bandRank B d U i h :=
  mul_nonneg (mul_nonneg (seedMass_nonneg _)
    (Int.cast_nonneg (duration_pos B d U i pos).le))
    (pow_nonneg d.design.ratio_pos.le _)

theorem tunnel {h : ℝ} (pos : 0 ≤ h) :
    Windows.Tunnel (fun f => ENNReal.ofReal (RankCat.rk f))
      h (ENNReal.ofReal (bandRank B d U i h))
      ((modal B d U i).actY (modal B d U i) (egress B d U i)).mat := by
  let M := modal B d U i
  let v : opens d.S := ⟨giant d, (finite_mem_opens _).mpr d.giant_mem⟩
  let j := ⌊h⌋ + 1
  have jp : 0 ≤ j := add_nonneg (Int.floor_nonneg.mpr pos) zero_le_one
  have jh : h < j := by simp only [j, Int.cast_add, Int.cast_one]; exact Int.lt_floor_add_one h
  let D := j + leakage B d U i
  have hD : M.H ≤ D := le_trans (le_add_of_nonneg_right (Int.ceil_nonneg (loss_nonneg d n)))
    (le_add_of_nonneg_left jp : leakage B d U i ≤ D)
  have hx : (barge B d U i).ceil ≤ extra B d U i :=
    le_trans (Int.le_ceil _) (Int.cast_le.mpr (le_max_right ..))
  have e := M.low_edge v hD (extra_pos ..).le hx
  have shade : Calm.Shade v (smooth B d U i) :=
    (receipt B d U i).fits.shade (Finsupp.single_eq_of_ne (giant_ne d))
  refine M.punch v (((rig B d U).obj _).frame 0) e (egress_off ..) (egress_loss B d U i jp)
    (le_add_of_nonneg_right (leakage_pos ..).le) ((shade 0).refl _) ((shade 0).refl _) ?_ jh
  change ENNReal.ofReal
    (RankCat.rk (shade.map 0 ((D - duration B d U i h : ℤ) : ℝ) D)) ≤ _
  have p : 0 ≤ (duration B d U i h : ℝ) := Int.cast_nonneg (duration_pos B d U i pos).le
  rw [giant_band_rank, Int.cast_sub, sub_sub_cancel, max_eq_left p]
  exact le_refl _

end BSD.P5.Original

/-!
## Weight: Joint rank cost
-/

namespace BSD.P5.Original

open _root_.CategoryTheory CategoryTheory
open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Depth P4 OpenPort Rope Wide Long

section
variable (B : Basin) (d : Port) (U : Entries d.S)

lemma ratio_fine : d.design.ratio ≤ 1/3 + 16/d.T := by
  have e : d.P.scale = (4 * b₀ / 3) / d.T :=
    (eq_div_iff d.pos.ne').mpr d.scale_mul
  rw [Design.ratio, sub_le_iff_le_add, div_le_iff₀ b₀_pos]
  refine d.P.window_zero_mass_le.trans ?_
  rw [Horizon.P_T, mul_add, d.scale_mul,e]
  exact le_of_eq (by ring)

open Basin Windows

lemma ratio_extract {n} (i : Center n) :
    d.design.ratio ^ (n.toNat - 1) ≤ 3 * density d.T |(n : ℝ)| := by
  have p : 0 < n := lt_of_not_ge fun h => (Center.isEmpty n h).false i
  have hh : 1/3 ≤ d.design.ratio := d.endpoint_ratio.1
  have pw := pow_nonneg d.design.ratio_pos.le (n.toNat - 1)
  have step : d.design.ratio ^ (n.toNat - 1) ≤ 3 * d.design.ratio ^ n.toNat := by
    conv_rhs => rw [show n.toNat = (n.toNat - 1) + 1 by omega, pow_succ']
    linarith [mul_le_mul_of_nonneg_right hh pw]
  rw [abs_of_nonneg (Int.cast_nonneg p.le),
    show (n : ℝ) = n.toNat by exact_mod_cast (Int.toNat_of_nonneg p.le).symm]
  exact step.trans (mul_le_mul_of_nonneg_left (pow_le_density d.design.ratio_pos.le
    d.endpoint_ratio.2 (ratio_fine d) _) (by norm_num))

variable {n : ℤ} (i : Center n)

lemma duration_le {h : ℝ} (pos : 0 ≤ h) :
    (duration B d U i h : ℝ) ≤ duration B d U i 0 * (1+h) := by
  unfold duration
  rw [Int.floor_zero,zero_add]
  push_cast
  rw [add_mul, mul_assoc]
  refine add_le_add (le_mul_of_one_le_right
    (Int.cast_nonneg (extra_pos ..).le) (by linarith)) ?_
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  linarith [Int.floor_le h,
    mul_nonneg (Int.cast_nonneg (R := ℝ) (leakage_pos B d U i).le) pos]

/-- Coefficient multiplying density and length; include factor two for complexification. -/
def price : ℝ :=
  6 * seedMass U.obj * duration B d U i 0

lemma rank_le {h : ℝ} (pos : 0 ≤ h) :
    2 * bandRank B d U i h ≤ price B d U i * density d.T |(n : ℝ)| * (1+h) := by
  rw [bandRank, price]
  have dur0 : 0 ≤ (duration B d U i 0 : ℝ) :=
    Int.cast_nonneg (duration_pos B d U i le_rfl).le
  have left := mul_le_mul_of_nonneg_left (duration_le B d U i pos) (seedMass_nonneg U.obj)
  have both := mul_le_mul left (ratio_extract d i) (pow_nonneg d.design.ratio_pos.le _)
    (mul_nonneg (seedMass_nonneg U.obj) (mul_nonneg dur0 (by positivity)))
  exact (mul_le_mul_of_nonneg_left both (by norm_num : (0:ℝ) ≤ 2)).trans (le_of_eq (by ring))

end

open Basin Windows
variable {I : Type} (B : Basin) {Y : Primary} (p : I → Ports Y) (n : I → ℤ)

abbrev T := fun i => (p i).val.T
abbrev N := fun i => |(n i : ℝ)|
abbrev size := fun i => T p i + N n i
abbrev small := sizeTrack (T p) (N n)

lemma st : Lin (small p n) (T p) :=
  (Lin.refl _).of_le' (fun i => by
    rw [abs_of_pos (p i).val.pos]; exact le_add_of_nonneg_right (ell_nonneg _))

lemma small_lin : Lin (size p n) (small p n) :=
  (Lin.refl _).of_le' fun i => by
    change |T p i + ell (abs (n i : ℝ))| ≤ T p i + |(n i : ℝ)|
    rw [ell_abs,abs_of_nonneg (add_nonneg (p i).val.pos.le (ell_nonneg _))]
    gcongr; exact ell_le _

lemma rigged : LaneRig (size p n) (small p n) (fun i => (p i).val.design) n := by
  have ne : ExpLin (small p n) (N n) :=
    (Lin.refl _).of_le' fun i => by
      rw [abs_of_nonneg (ell_nonneg _)]
      exact le_add_of_nonneg_left (p i).val.pos.le
  have nu : Lin (size p n) (fun i => n i) :=
    (Lin.refl _).of_le' fun i => le_add_of_nonneg_left (p i).val.pos.le
  exact ⟨⟨(small_lin p n).poly,(st p n).expLin.add ne⟩,Port.design_control (st p n),nu.poly⟩

lemma center_cost : ExpLin (small p n) (fun i => Nat.card (Center (n i))) := by
  simp only [Nat.card_eq_fintype_card, Center.card]
  exact (rigged p n).toSounder.exp ((rigged p n).tier.num)

lemma loss_cost :
    ExpLin (small p n) (fun i => loss (p i).val (n i)) :=
  ((rigged p n).toSounder.exp (rigged p n).len).mul (toll_control (st p n))

variable (j : ∀ i, Center (n i))

lemma width :
    ExpLin (small p n) (fun i => (barge B (p i).val (p i).entry (j i)).ceil) ∧
    ExpLin (small p n) (fun i => (barge B (p i).val (p i).entry (j i)).floor) :=
  ((rigged p n).tier.spur_width B Y j).here (.const _ 0)

private lemma exp_ceil {u f : I → ℝ} (h : ExpLin u f) :
    ExpLin u (fun i => (⌈f i⌉ : ℝ)) := by
  refine (h.abs.add (.const _ 1)).of_le' (fun i => abs_le.mpr ⟨?_,?_⟩)
  · linarith [Int.le_ceil (f i), neg_abs_le (f i)]
  · linarith [Int.ceil_lt_add_one (f i), le_abs_self (f i)]

lemma extra_cost :
    ExpLin (small p n) (fun i => extra B (p i).val (p i).entry (j i)) := by
  simp only [extra, Int.cast_max, Int.cast_one]
  exact (ExpLin.const _ 1).max (exp_ceil (width B p n j).1)

lemma core_cost :
    ExpLin (small p n) (fun i => (modal B (p i).val (p i).entry (j i)).H) :=
  Laurent.expLin_radius (width B p n j).1 (width B p n j).2
    (fun i => opens (p i).val.S) (.const _ (height Place.sizeR 0))

lemma leakage_cost :
    ExpLin (small p n) (fun i => leakage B (p i).val (p i).entry (j i)) := by
  simp only [leakage, Int.cast_add]
  exact (core_cost B p n j).add (exp_ceil (loss_cost p n))

theorem price_cost :
    ExpLin (small p n) (fun i => price B (p i).val (p i).entry (j i)) := by
  simp only [price,duration,Int.floor_zero,zero_add, Int.cast_add,Int.cast_mul,
    Int.cast_natCast,Int.cast_one]
  exact (ExpLin.const _ (6 * seedMass Y)).mul ((extra_cost B p n j).add
    ((Port.places (st p n)).card.mul ((ExpLin.const _ 1).add (leakage_cost B p n j))))

end BSD.P5.Original

/-!
## Carry: Tunnel after realization
-/

namespace BSD.P5.Original

open _root_.CategoryTheory CategoryTheory
open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Depth P4 OpenPort Rope Wide Long

open scoped ENNReal
open Windows P3.Vol

section

variable (B : Basin) (d : Port) (U : Entries d.S)

variable {n : ℤ} (i : Center n)

/-- The complex ambient lane for one output center. -/
abbrev hold := (beam _).obj ((sysPM B d U).cell 0 n i)

/-- P⁺ (one center), viewed as a static arrow. -/
def plus : (hold B d U i).seq.base.prop ⟶ (hold B d U i).seq.base.prop :=
  (PropCat.complexify _).map
    (litYMap (opens d.S) 0 0 (arch_mem_opens _) ((smooth B d U i).sea 0))

lemma plus_static :
    (EntCat.static _).map (plus B d U i) =
      (beam _).map ((sysPM B d U).residual 0 n i) :=
  (beam_static _).symm.trans (congrArg _ (receipt B d U i).realize)

theorem plus_tunnel {h : ℝ} (pos : 0 ≤ h) :
    Tunnel ShrinkRank.rk h (ENNReal.ofReal (2 * bandRank B d U i h)) (plus B d U i).mat := by
  refine (tunnel B d U i pos).map (r' := ShrinkRank.rk)
    (Ban.evalRaw B.R.W.actArchA ⋙ Ban.complexify _) ?_
  intro A b hb
  refine (Ban.rk_complex ((Ban.evalRaw B.R.W.actArchA).map b)).le.trans ?_
  rw [rk_evalRaw,
    ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2), ENNReal.ofReal_ofNat]
  exact mul_le_mul_right hb _

end

/-- The entire ambient lane (all centers). -/
abbrev whole (B : Basin) (d : Port) (U : Entries d.S) (n : ℤ) :=
  DCat.sum (fun i : Center n => hold B d U i)

/-- Joint rank, using only that W is fixed by the smooth projector. -/
theorem whole_freight {I : Type} (B : Basin) {Y : Primary} (p : I → Ports Y) (n : I → ℤ)
    {X : I → EntCat (Ban ℂ B.R.P.up)}
    (W : ∀ i, X i ⟶ (whole B (p i).val (p i).entry (n i)).obj)
    (fixed : ∀ i j, W i ≫ (whole B _ _ _).π j ≫
        (beam _).map ((((p i).val.fleet B).sys (p i).entry).residual 0 (n i) j) =
      W i ≫ (whole B _ _ _).π j) :
    Freight (T p) (N n) W := by
  refine Freight.sum (fun i => (p i).val.one_le) (center_cost p n) ?_
  refine Freight.of_cost (fun i => (p i.1).val.one_le)
    (price_cost B (p ∘ Sigma.fst) (n ∘ Sigma.fst) Sigma.snd) ?_
  rintro ⟨i,j⟩ h pos
  refine ((plus_tunnel B (p i).val (p i).entry j pos).loads
    (W := W i ≫ (whole B _ _ _).π j) ?_).mono
      (ENNReal.ofReal_le_ofReal (rank_le B (p i).val (p i).entry j pos))
  rw [Category.assoc, plus_static]
  exact fixed i j

end BSD.P5.Original

/-!
## Axle: Caliber of the endpoint lanes
-/

namespace BSD.P5.Original

open _root_.CategoryTheory CategoryTheory
open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Depth P4 OpenPort Rope Wide Long

open Windows Basin P3.Vol

variable {I : Type} (B : Basin) {Y : Primary} (p : I → Ports Y) (n : I → ℤ)
    (j : ∀ i, Center (n i))

lemma lithe :
    Lithe (size p n) 0 (fun i => barge B (p i).val (p i).entry (j i)) := by
  obtain ⟨c,f⟩ := width B p n j
  have hn : Lin (size p n) (N n) :=
    (Lin.refl _).of_le' fun i => by
      rw [N, abs_abs]; exact le_add_of_nonneg_left (p i).val.pos.le
  refine .of_unit (c.mono (small_lin p n)) (f.mono (small_lin p n))
    ((ExpLin.const _ (seedMass Y)).mul hn.exp) ?_
  intro i v x
  let d := (p i).val
  refine (B.skiff_rank d.design Y v 0 x (x+1) (Petal.cell _ (j i))).le.trans ?_
  rw [add_sub_cancel_left,max_eq_left (by norm_num : (0:ℝ) ≤ 1),
    mul_one, Petal.leaves_cell_card]
  apply mul_le_mul_of_nonneg_left _ (seedMass_nonneg Y)
  have p0 := d.design.ratio_pos
  have p1 := d.design.ratio_le
  unfold Design.ratio at p0 p1
  calc
    _ ≤ Real.exp 1 ^ ((n i).toNat - 1) := by
      gcongr
      · linarith
      · linarith [Real.add_one_le_exp 1]
    _ ≤ _ := by
      rw [← Real.exp_nat_mul,mul_one]
      have : (((n i).toNat - 1 : ℕ) : ℤ) ≤ |n i| := by
        have := le_abs_self (n i); have := abs_nonneg (n i); omega
      exact Real.exp_le_exp.mpr (by dsimp [N]; exact_mod_cast this)

theorem hold_caliber : Caliber Ban.rank (size p n)
    (fun i => (hold B (p i).val (p i).entry (j i)).seq.base) :=
  lakey (A := fun i => (((rig B (p i).val (p i).entry).obj
      (.cell _ (j i))).sea 0))
    (lithe B p n j) (Port.places ((small_lin p n).trans (st p n))).card (fun _ => arch_mem_opens _)

theorem whole_caliber : Caliber Ban.rank (size p n)
    (fun i => (whole B (p i).val (p i).entry (n i)).obj.seq.base) :=
  .sigma (X := fun i (k : Center (n i)) => (hold B (p i).val (p i).entry k).seq.base)
    ((center_cost p n).mono (small_lin p n))
    (hold_caliber B (fun q : Σ i, Center (n i) => p q.1) (fun q => n q.1) Sigma.snd)

end BSD.P5.Original

end OAI.NumberTheory.BirchSwinnertonDyer
