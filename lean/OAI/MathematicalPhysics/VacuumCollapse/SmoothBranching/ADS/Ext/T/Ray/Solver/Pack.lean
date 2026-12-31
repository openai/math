module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Ray.Solver.Wheel

/-!
# Storing and matching the two reductions

Zero extension and gluing, while supplying actual lifts for storage.
All local assertions are on the strip; scale off the strip by conicity.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Ray.Solver

set_option autoImplicit false

@[expose] public section
noncomputable section

section
open scoped ZoomCalc.KRing ZoomCalc.ZMove KArith
open ZoomCalc

-- We use the Zoom theories as a package throughout the solver.

set_option linter.unusedSectionVars false
set_option genSizeOf false
set_option genInjectivity false

variable [Zoom] [ArcTheory] [ElemTheory] [IntegrationTheory] [FourierTheory] [GenericTheory]
variable [Label]
variable [TransferTheory] [FilterTheory]
open Set Function
variable [ActionTheory]

variable {z y : E} {f g : Fn} {a r : K} {p : ℝ}

theorem width_pos : 0 < width := by unfold width; linarith [ap]
theorem width_le : width ≤ cost := by unfold width; linarith [regime]

abbrev smallPrice := 10^160*α
theorem small_room : 4*width < smallPrice := by unfold smallPrice width; linarith [ap]

theorem strip_disc (h : z ∈ strip) : disc width z ⊆ strip := by
  intro y d
  have u : High width (P y-P z) := (mem_disc.mp d).snd.apply 0
  change 0 < P y ∧ ExactPrice 0 (P y)
  zprice +sign [h.1,h.2,u,width_pos]

theorem same_symm (k : Same z y) : Same y z :=
  ⟨k.pos_eq.symm,k.j_eq.symm,k.k_eq.symm⟩

theorem Same.table (k : Same z y) : s.Table a y ↔ s.Table a z := by
  simp [Rig.Table,k.pos_eq,k.j_eq,k.k_eq]

structure Fresh (D : E → Prop) (f : Fn) (p : ℝ) : Prop where
  lifts : LiftsOn f {z | D z}
  hol : ∀ ⦃z⦄, D z → Hol f (disc width z)
  zoom : ∀ ⦃z r⦄, D z → Scale r → f (Plate.zoom r z) = r * f z
  deck : ∀ ⦃z⦄, D z → ∀ ⦃a⦄, CartInt a → f (s.act a z) = f z
  price : ∀ ⦃z⦄, D z → Price p (f z)

abbrev FreshAll (f : Fn) (p : ℝ) := Fresh (· ∈ strip) f p

theorem fresh_zero : FreshAll 0 p where
  lifts := .const 0
  hol _ _ := .const 0
  zoom _ _ _ _ := (mul_zero _).symm
  deck _ _ _ _ := rfl
  price _ _ := Price.zero

structure Box (D : E → Prop) (sieve : Fn) : Prop where
  disc : ∀ ⦃z y⦄, D z → y ∈ ZoomCalc.disc width z → D y
  same : ∀ ⦃z y⦄, Same z y → D z → y ∈ Ray.strip → D y
  lifts : LiftsOn sieve Ray.strip
  enter : ∀ ⦃z⦄, z ∈ Ray.strip → sieve z < 10 → D z

variable {U : E → Prop} {sieve : Fn}

theorem Box.same_iff (k : Box U sieve) (t : z ∈ strip) (u : y ∈ strip) (e : Same z y) :
    U y ↔ U z :=
  ⟨fun d => k.same (same_symm e) d t,fun d => k.same e d u⟩

open Classical in
def insertAt (U : E → Prop) (f g : Fn) : Fn := fun z => if U z then f z else g z

theorem insert_yes (d : U z) : insertAt U f g z = f z := ite_eq_left d
theorem insert_no (d : ¬ U z) : insertAt U f g z = g z := ite_eq_right d

theorem insert_fresh (k : Box U sieve) (l : Fresh U f p) (v : FreshAll g p)
    (w : ∀ z, U z → 9 < sieve z → f z = g z) :
    FreshAll (insertAt U f g) p where
  lifts := by
    refine LiftsOn.glue (fun i : Bool =>
      bif i then fun z => sieve z < 10 else fun z => 9 < sieve z) ?_ ?_ ?_
    · rintro (_|_)
      · exact .lt (.const _) k.lifts
      · exact .lt k.lifts (.const _)
    · intro z _
      rcases lt_or_ge (sieve z) 10 with h|h
      · exact ⟨true,h⟩
      · exact ⟨false,lt_of_lt_of_le (by norm_num) h⟩
    · rintro (_|_)
      · refine (v.lifts.mono (fun _ h => h.1)).congr (fun z h => ?_)
        by_cases d : U z
        · rw [insert_yes d,w z d h.2]
        · rw [insert_no d]
      · exact (l.lifts.mono (fun _ h => k.enter h.1 h.2)).congr
          (fun _ h => (insert_yes (k.enter h.1 h.2)).symm)
  hol z t := by
    by_cases d : U z
    · exact (l.hol d).congr (fun _ h => (insert_yes (k.disc d h)).symm)
    · exact (v.hol t).congr (fun _ h => (insert_no
        (fun u => d (k.disc u (mem_disc.mp h).sub_symm))).symm)
  price z t := by
    by_cases d : U z
    · rw [insert_yes d]; exact l.price d
    · rw [insert_no d]; exact v.price t
  zoom z _ t s := by
    have e := k.same_iff t (strip_zoom t s) (zoom_same z s.1.ne')
    by_cases d : U z
    · rw [insert_yes d,insert_yes (e.mpr d),l.zoom d s]
    · rw [insert_no d,insert_no (e.not.mpr d),v.zoom t s]
  deck z t a i := by
    have e := k.same_iff t (show s.act a z ∈ strip from t) (act_same z a)
    by_cases d : U z
    · rw [insert_yes d,insert_yes (e.mpr d),l.deck d i]
    · rw [insert_no d,insert_no (e.not.mpr d),v.deck t i]

/-! ## Table cutoff and boxes -/

def grids (z : E) : Ang :=
  triple (s.t^60*pos z) (j z / s.edge) (B z / s.edge)

def indexT (z : E) :=
  max |grids z 0| (max |grids z 1| |grids z 2|)

theorem edgeP : 0 < s.edge := lt_of_lt_of_le (inv_pos.mpr tp) ms.bounds.edge
theorem edgeVal : ExactPrice (-cost) s.edge := by zprice [hval,ew.unit]

theorem table_iff : s.Table a z ↔ indexT z ≤ a := by
  simp [Rig.Table,indexT,grids,abs_div,abs_of_pos edgeP,div_le_iff₀ edgeP,B,τ]

theorem grids_iff : s.Table a z ↔ ∀ i, |grids z i| ≤ a := by
  rw [table_iff,indexT,max_le_iff,max_le_iff]
  constructor
  · rintro ⟨x,y,w⟩ i
    fin_cases i <;> assumption
  · exact fun t => ⟨t 0,t 1,t 2⟩

theorem table_mono {u} (h : s.Table a z) (l : a ≤ u) : s.Table u z :=
  table_iff.mpr ((table_iff.mp h).trans l)

theorem table_here (t : z ∈ strip) (u : s.Table 10 z) : Here z := by
  have k (i) : Limited (grids z i) :=
    (Shadows.ofNat 10).limited.of_abs_le ((grids_iff.mp u i).trans (le_abs_self _))
  have r (a) (l : Limited (a/s.edge)) : Limited (m.h*a) := by
    rw [show m.h*a = (m.h*s.edge)*(a/s.edge) by kring [edgeP.ne']]
    exact ew.lim.mul l
  refine ⟨t,?_,r _ (k 1),r _ (k 2)⟩
  have e : Price 0 (s.t^60*pos z) := (k 0).price
  change Price (-(70*α)) (pos z)
  zprice [e,tval,ap]

theorem Close.grids_high (k : Close z y) (h : Here z) (i) :
    High 0 (grids y i-grids z i) := by
  fin_cases i <;> simp [grids]
  · rw [← mul_sub]; zprice [tval,k.xpos,ap]
  · rw [← sub_div]; zprice [edgeVal,k.jdiff h,h.g_lo]
  · rw [← sub_div]; zprice [edgeVal,k.Bdiff h,h.g_lo]

theorem grids_lift (i) : LiftsOn (fun z => grids z i) strip := by
  fin_cases i <;> simp [grids,j,B,Rig.k,P,J,b,pos] <;> zmove
  · exact fun _ h => h.1.ne'
  · exact fun _ h => mul_ne_zero qw.nz h.1.ne'

theorem close_disc (d : y ∈ disc width z) : Close z y :=
  Close.disc (disc_anti (by unfold width; linarith [ap]) d)

theorem grids_clear (i) : Clear primary (fun z => grids z i) := by
  fin_cases i <;> simp [grids]
  · exact .mul .const pos_clear
  · exact j_clear.div_const
  · exact B_clear.div_const

theorem table_slide (t : z ∈ strip) (u : s.Table 5 z) (d : y ∈ disc width z) :
    s.Table 7 y := by
  have h := table_here t (table_mono u (by norm_num))
  refine grids_iff.mpr fun i => ?_
  have a : |grids y i-grids z i| ≤ 1 := by zprice +sign [(close_disc d).grids_high h i]
  karith [a,grids_iff.mp u i,abs_sub_abs_le_abs_sub (grids y i) (grids z i)]

theorem table_box : Box Here indexT where
  disc _ _ h d := (close_disc d).here h
  same _ _ := Same.here
  lifts := .max (grids_lift 0).abs (.max (grids_lift 1).abs (grids_lift 2).abs)
  enter _ t l := table_here t (table_iff.mpr l.le)

def cloth (x : K) := (8+x).smoothTransition * (8-x).smoothTransition

def cutting (z : E) := cloth (grids z 0) * cloth (grids z 1) * cloth (grids z 2)

theorem cloth_one {x} (k : |x| ≤ 7) : cloth x = 1 := by
  have b := abs_le.mp k
  rw [cloth,K.smoothTransition.one_of_one_le (show 1 ≤ 8+x by karith [b]),
    K.smoothTransition.one_of_one_le (show 1 ≤ 8-x by karith [b]),one_mul]

theorem cloth_limit {x} (l : cloth x ≠ 0) : |x| ≤ 8 := by
  rw [abs_le]
  unfold cloth at l
  constructor
  · by_contra! k
    exact l (by rw [K.smoothTransition.zero_of_nonpos (show 8+x ≤ 0 by karith [k]),zero_mul])
  · by_contra! k
    exact l (by rw [K.smoothTransition.zero_of_nonpos (show 8-x ≤ 0 by karith [k]),mul_zero])

theorem cutting_one (t : s.Table 7 z) : cutting z = 1 := by
  simp [cutting,fun i => cloth_one (grids_iff.mp t i)]

theorem cutting_table (l : cutting z ≠ 0) : s.Table 8 z := by
  simp only [cutting,mul_ne_zero_iff] at l
  apply grids_iff.mpr
  intro i
  apply cloth_limit
  fin_cases i
  · exact l.1.1
  · exact l.1.2
  · exact l.2

theorem Same.cutting_eq (k : Same z y) : cutting y = cutting z := by
  simp [cutting,grids,B,k.j_eq,k.k_eq,k.pos_eq]

theorem cloth_price (x) : Price 0 (cloth x) :=
  ((Price.smoothTransition _).mul (Price.smoothTransition _)).mono (by norm_num)

theorem cutting_price (z) : Price 0 (cutting z) :=
  (((cloth_price _).mul (cloth_price _)).mul (cloth_price _)).mono (by norm_num)

theorem cloth_clear (i) : Clear primary (fun z => cloth (grids z i)) where
  lifts := by unfold cloth; zmove [(grids_clear i).lifts]
  hol z h := by
    unfold cloth
    have b := (grids_clear i).hol h
    exact ((hol_smoothTransition (8+grids z i)).comp (.add (.const _) b)
      (fun _ l => mem_disc.mpr (by simpa using Close.grids_high l h i))).mul
        ((hol_smoothTransition (8-grids z i)).comp (.sub (.const _) b)
          (fun _ l => mem_disc.mpr (by
            rw [sub_sub_sub_cancel_left]; exact (Close.grids_high l h i).sub_symm)))

theorem cutting_clear : Clear primary cutting :=
  ((cloth_clear _).mul (cloth_clear _)).mul (cloth_clear _)

def indexD (z) := s.t^18 * gauge z

theorem cold_disk (l : 9 < indexD z) : ¬ Inside 8 z := by
  intro u
  unfold indexD at l
  unfold Inside at u
  zprice +sign [u,l,tval,ap]

theorem disk_box : Box Disk indexD where
  disc _ _ h d := secondary.around h d
  same _ _ k h t := (k.disk h.strip t).mpr h
  lifts := (LiftsOn.const _).mul gauge_lift
  enter z t l := by
    refine disk_iff.mpr ⟨t,?_⟩
    unfold Inside
    unfold indexD at l
    zprice +sign [l,gauge_nn z,tp,tval,ap]

/-! ## Scaling off the strip -/

theorem strip_one (e : P z = 1) : z ∈ strip := by
  change 0 < P z ∧ ExactPrice 0 (P z)
  rw [e]; exact ⟨one_pos,.one⟩

def bench (z : E) := Plate.zoom (P z)⁻¹ z

theorem P_zoom (z : E) (r) : P (Plate.zoom r z) = r * P z := rfl

theorem bench_strip (h : 0 < P z) : bench z ∈ strip :=
  strip_one (inv_mul_cancel₀ h.ne')

theorem bench_same (h : 0 < P z) : Same z (bench z) := zoom_same z (inv_pos.mpr h).ne'

def coneOf (f : Fn) : Fn := fun z => P z * f (bench z)

theorem cone_conic (f) : Conic (coneOf f) := by
  intro z r _ l
  rw [coneOf,bench,← Plate.zoom_mul,P_zoom,mul_inv_rev,mul_assoc (P z)⁻¹,
    inv_mul_cancel₀ l.ne',mul_one,mul_assoc]
  rfl

theorem cone_support (h : 0 < P z) (k : ∀ y ∈ strip, f y ≠ 0 → s.Table a y)
    (l : coneOf f z ≠ 0) : s.Table a z :=
  (bench_same h).table.mp (k _ (bench_strip h) (right_ne_zero_of_mul l))

namespace Fresh
variable (k : Fresh (· ∈ strip) f p)
include k

theorem cone (t : z ∈ strip) : coneOf f z = f z := by
  have l : Scale (P z)⁻¹ := ⟨inv_pos.mpr t.1,by zprice [t.2]⟩
  rw [coneOf,bench,k.zoom t l,mul_inv_cancel_left₀ t.1.ne']

theorem cone_hol (t : z ∈ strip) : Hol (coneOf f) (disc width z) :=
  (k.hol t).congr fun _ d => (k.cone (strip_disc t d)).symm

theorem cone_price (t : z ∈ strip) : ∀ y ∈ disc width z, Price p (coneOf f y) := by
  intro y d
  rw [k.cone (strip_disc t d)]
  exact k.price (strip_disc t d)

theorem cone_save (l : -cost ≤ p) : Save s (coneOf f) cost where
  conic := cone_conic _
  deck z h _ i := congrArg (P z * ·) (k.deck (bench_strip h) i)
  data :=
    { lifts := k.lifts.congr fun _ t => (k.cone t).symm
      hol := fun _ t => (k.cone_hol t).mono (disc_anti width_le)
      paid := fun _ t => (k.cone_price t _ mem_disc_self).mono l }

theorem rate (t : z ∈ strip) (l : 0 < r) : ZoomRate (coneOf f) z r :=
  zoomRate ⟨_,k.cone_hol t⟩ l.ne' (Filter.mem_of_superset (disc_mem_nhdsZ width)
    (fun _ d => cone_conic f (strip_disc t d).1 l))

end Fresh

namespace Fresh
variable (k : Fresh (· ∈ strip) f smallPrice)
include k

open ZoomCalc.GenericAPI.SizeTheory in
theorem small : Small (1/10^9) (coneOf f) := by
  intro z e n l d c
  have t := strip_one e
  have v : Price 0 d := price_pi_iff.mpr (fun i =>
    price_size.mp (by zprice +sign [c i,size_nonneg (d i)]))
  have r : (n:ℝ) ≤ 2 := by exact_mod_cast l
  have a := ((k.cone_hol t).price_iterZ_disc' (k.cone_price t) mem_disc_self n v).high
    (show 0 < _ by nlinarith [small_room,width_pos])
  zprice +sign [a]

theorem mix (c : ∀ z ∈ strip, f z ≠ 0 → s.Table 1 z) :
    SaveMix s (coneOf f) cost :=
  ⟨k.cone_save (by linarith [small_room,width_pos,width_le]),k.small,
    fun _ h => cone_support h c⟩

theorem leap_high (t : z ∈ strip) (d) : High width (leap d (coneOf f) z) :=
  (price_leap d (k.cone_hol t) (k.cone_price t)).high
    (by linarith [small_room,width_pos])

theorem src (t : z ∈ strip) : Plate.src (coneOf f) z ∈ disc width z := by
  rw [leap_src,mem_disc,add_sub_cancel_left]; exact k.leap_high t _

theorem dst (t : z ∈ strip) : Plate.dst (coneOf f) z ∈ disc width z := by
  rw [leap_dst,mem_disc,add_sub_cancel_left]; exact k.leap_high t _

end Fresh

def Fits (H S N : Fn) (z : E) :=
  N (Plate.dst S z) = H (Plate.src S z) + Plate.dt S z

theorem Fresh.extend {H S N : Fn}
    (k : FreshAll S smallPrice) (ch : Conic H) (cn : Conic N)
    {R : E → Prop} (same : ∀ ⦃z y⦄, Same z y → R y → R z)
    (fit : ∀ z ∈ strip, R (Plate.src (coneOf S) z) → Fits H (coneOf S) N z) :
    ∀ z, 0 < P z → R (Plate.src (coneOf S) z) → Fits H (coneOf S) N z := by
  suffices l : ∀ z ∈ strip, ∀ r : K, 0 < r →
      R (Plate.src (coneOf S) (Plate.zoom r z)) → Fits H (coneOf S) N (Plate.zoom r z) from by
    intro z h
    simpa [bench,← Plate.zoom_mul,mul_inv_cancel₀ h.ne'] using l _ (bench_strip h) _ h
  intro z t r l
  have v := k.rate t l
  have a : Plate.src (coneOf S) (Plate.zoom r z) = Plate.zoom r (Plate.src (coneOf S) z) := by
    rw [leap_src,v.leap_zoom,leap_src]
    exact (map_add (ZL r) ..).symm
  have b : Plate.dst (coneOf S) (Plate.zoom r z) = Plate.zoom r (Plate.dst (coneOf S) z) := by
    rw [leap_dst,v.leap_zoom,leap_dst]
    exact (map_add (ZL r) ..).symm
  rw [Fits,a,b,v.dt,ch (strip_disc t (k.src t)).1 l,cn (strip_disc t (k.dst t)).1 l,← mul_add]
  intro u
  exact congrArg (r * ·) (fit _ t (same (zoom_same _ l.ne') u))

theorem action_congr (e : EqOn f g (disc width z)) :
    Plate.src f z = Plate.src g z ∧ Plate.dst f z = Plate.dst g z ∧
    Plate.dt f z = Plate.dt g z := by
  have k := funext (difZ_congr (Filter.mem_of_superset (disc_mem_nhdsZ _) e))
  unfold Plate.src Plate.dst Plate.dt Plate.dx Plate.dp
  simp only [k]
  trivial

theorem action_id (e : ∀ y ∈ disc width z, f y = 0) :
    Plate.src f z = z ∧ Plate.dst f z = z ∧ Plate.dt f z = 0 := by
  obtain ⟨a,b,c⟩ := action_congr (g:=fun _ => 0) (fun y => e y)
  rw [a,b,c]
  have u : Plate.dx (fun _ => 0) z = 0 := funext fun _ => difZ_const ..
  have v : Plate.dp (fun _ => 0) z = 0 := funext fun _ => difZ_const ..
  have w : (Fin.cons 0 0 : Fin 4 → K) = 0 := by funext i; fin_cases i <;> rfl
  exact ⟨by simp [Plate.src,u], by simp [Plate.dst,v,w],difZ_const ..⟩

/-! ## The sheet -/

theorem primary_width : primary.B ≤ width := by
  change 1000*α ≤ _; unfold width; linarith [ap]

theorem gold_here (l : Gold primary f) (c : ∀ z, Here z → Price p (f z)) :
    Fresh Here f p :=
  ⟨l.lifts,fun _ h => (l.toGood.disc h).mono (disc_anti primary_width),
    l.zoom,l.deck,fun z => c z⟩

theorem gold_disk (l : Gold secondary f) (c : ∀ z, Disk z → Price p (f z)) :
    Fresh Disk f p :=
  ⟨l.lifts,fun _ h => l.toGood.disc h,l.zoom,l.deck,fun z => c z⟩

theorem Result.target_price {A : Arena} {C : Act} {W : Weights} {F H S N}
    (k : Result A C W p F H S N) (l : Bill A (-A.B) F)
    (a : A.B ≤ width) (b : 0 ≤ p) (z) (t : z ∈ A.U) :
    Price (-cost) (N z) := by
  have v : Price (-cost) (N z-F z) :=
    (k.error z t).mono (by linarith [A.wnn t,width_pos,width_le])
  exact sub_add_cancel (N z) (F z) ▸
    v.add ((l.paid z t).mono (by linarith [A.wnn t,width_le]))

namespace PhaseTwo
variable (k : PhaseTwo)

def single := insertAt Here k.S 0
def double := insertAt Disk k.S₂ 0
def partialCut (z) := cutting z * k.H₁ z
def midGraph := insertAt Here k.partialCut 0
def finish := insertAt Disk k.H₂ k.midGraph

def pack := sheet (coneOf k.single) (coneOf k.double) (coneOf k.finish)

theorem single_room : smallPrice ≤ premium - 10*primary.B := by
  unfold smallPrice premium; linarith [primary_width,show width=10^130*α from rfl,ap]

theorem double_room : smallPrice ≤ grant - 10*width := by
  unfold smallPrice grant width; linarith [ap]

theorem single_fresh : FreshAll k.single smallPrice := by
  refine insert_fresh table_box (gold_here k.r.gen
    (fun z h => (k.r.small z h).mono single_room)) fresh_zero ?_
  intro z h b
  change k.S z = 0
  by_contra l
  exact (not_lt_of_ge (table_iff.mp (k.support h l)))
    (lt_trans (by norm_num) b)

theorem double_fresh : FreshAll k.double smallPrice := by
  refine insert_fresh disk_box (gold_disk k.r₂.gen
    (fun z h => (k.r₂.small z h).mono double_room)) fresh_zero ?_
  intro z h b
  change k.S₂ z = 0
  by_contra l
  exact cold_disk b (k.active h l)

theorem single_mix : SaveMix s (coneOf k.single) cost := by
  apply k.single_fresh.mix
  intro z _
  unfold single
  by_cases h : Here z
  · rw [insert_yes h]
    exact fun l => table_mono (k.support h l) (by norm_num)
  · rw [insert_no h]; simp

theorem double_mix : SaveMix s (coneOf k.double) cost := by
  apply k.double_fresh.mix
  intro z _
  by_cases h : Disk z
  · exact fun _ => h.table
  · rw [double,insert_no h]; simp

theorem partial_table (l : k.partialCut z ≠ 0) : s.Table 8 z :=
  cutting_table (left_ne_zero_of_mul l)

theorem partial_fresh : Fresh Here k.partialCut (-cost) where
  lifts := cutting_clear.lifts.mul k.r.target.lifts
  hol _ h := ((cutting_clear.hol h).mul (k.r.target.hol h)).mono (fun _ => close_disc)
  price z h := ((cutting_price z).mul (k.r.target_price base_bill primary_width
    (by linarith [single_room,small_room,width_pos]) z h)).mono (by linarith)
  zoom z _ h l := by
    rw [partialCut,(zoom_same z l.1.ne').cutting_eq,k.r.target.zoom h l,partialCut]
    kring
  deck z h a i := congrArg₂ (· * ·) (act_same z a).cutting_eq (k.r.target.deck h i)

theorem mid_fresh : FreshAll k.midGraph (-cost) := by
  refine insert_fresh table_box k.partial_fresh fresh_zero (fun z _ b => ?_)
  change k.partialCut z = 0
  by_contra l
  exact (not_lt_of_ge (table_iff.mp (k.partial_table l))) (lt_trans (by norm_num) b)

theorem mid_seven (t : z ∈ strip) (u : s.Table 7 z) : k.midGraph z = k.H₁ z := by
  rw [midGraph,insert_yes (table_here t (table_mono u (by norm_num))),partialCut,cutting_one u,one_mul]

theorem mid_disk (h : Disk z) : k.midGraph z = k.H₁ z :=
  k.mid_seven h.strip (table_mono h.table (by norm_num))

theorem finish_fresh : FreshAll k.finish (-cost) := by
  refine insert_fresh disk_box (gold_disk k.r₂.target
    (k.r₂.target_price second_bill le_rfl (by
      linarith [double_room,small_room,width_pos]))) k.mid_fresh ?_
  intro z h b
  have e : ∀ y ∈ disc width z, k.S₂ y = 0 := by
    intro y d
    by_contra l
    have u := k.active (disk_box.disc h d) l
    exact cold_disk b ((h.inside_stable (disc_anti Disk.rim_le_width d) 8 (by norm_num)).mp u)
  obtain ⟨a,c,d⟩ := action_id e
  have u := k.r₂.matchesGraph z h
  rw [a,c,d,add_zero] at u
  rw [k.mid_disk h,u]

theorem finish_support (l : k.finish z ≠ 0) : s.Table 8 z := by
  by_cases h : Disk z
  · exact table_mono h.table (by norm_num)
  rw [finish,insert_no h,midGraph] at l
  by_cases u : Here z
  · rw [insert_yes u] at l; exact k.partial_table l
  · rw [insert_no u] at l; exact absurd rfl l

theorem target_disk (h : Disk z) : k.pack.target z = k.H₂ z :=
  (k.finish_fresh.cone h.strip).trans (insert_yes h)

theorem finish_move (t : z ∈ strip) (x ζ) (u : ζ = 0 ∨ ¬ Core z) :
    k.finish (move x ζ 0 z) = k.finish z := by
  have t' : move x ζ 0 z ∈ strip := t
  have e := move_same z x ζ 0
  have r := disk_box.same_iff t t' e
  have s := table_box.same_iff t t' e
  unfold finish
  by_cases h : Disk z
  · rw [insert_yes h,insert_yes (r.mpr h)]
    rcases u with rfl|u
    · exact k.r₂.target.static h x
    · exact k.r₂.target.outer h u x ζ
  rw [insert_no h,insert_no (r.not.mpr h)]
  unfold midGraph
  by_cases g : Here z
  · rw [insert_yes g,insert_yes (s.mpr g)]
    refine congrArg₂ (· * ·) e.cutting_eq ?_
    rcases u with rfl|u
    · exact k.static g x
    · exact k.outer g u x ζ
  · rw [insert_no g,insert_no (s.not.mpr g)]; rfl

theorem target_move (h : 0 < P z) (x ζ) (u : ζ = 0 ∨ ¬ Core z) :
    k.pack.target (move x ζ 0 z) = k.pack.target z :=
  congrArg (P z * ·) (k.finish_move (bench_strip h) x ζ
    (u.imp_right ((bench_same h).onDisk _).not.mpr))

end PhaseTwo

theorem widen_written {A B R S : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A]
    [Prices B] [Arcs B] [Reps A R] [Reps B S] {F : A → B} {d : Set A} {v w}
    (l : Written F d v) (c : v ≤ w) : Written F d w :=
  ⟨l.lifts, fun _ h => (l.hol _ h).mono (disc_anti c),
    fun _ h => (l.paid _ h).mono (neg_le_neg c)⟩

theorem rotor_saved : rotor.Ok margin cost :=
  have d : fee ≤ cost := by unfold fee; linarith [regime]
  ⟨widen_written rotor_ok.center d,widen_written rotor_ok.density d,
    rotor_ok.center_le,rotor_ok.density_le⟩

theorem tempo_saved : Written tempo univ cost := by
  refine widen_written (v:=10^62*α)
    ⟨tempo_lift,fun a _ => (tempo_fair a).hol,fun a _ => (tempo_fair a).price⟩
      (by linarith [regime])

namespace PhaseTwo
variable (k : PhaseTwo)

theorem stored : k.pack.Stored s cost where
  rotor := rotor_saved
  tempo := tempo_saved
  φ_bounds x := ⟨(tempo_range x).1,(tempo_range x).2.1⟩
  turn_lower x := (tempo_range x).2.2
  first := k.single_mix
  second := k.double_mix
  target := k.finish_fresh.cone_save le_rfl
  autonomous _ h x := k.target_move h x 0 (.inl rfl)
  support _ h := cone_support h (fun _ _ => k.finish_support)

theorem target_coefficient (h : 0 < P z) (d : Disk (bench z)) (n) :
    mode wheel k.pack.target n z = KC.ofK (P z) • mode wheel k.H₂ n (bench z) := by
  have q a : k.pack.target (wheel a z) = P z * k.H₂ (wheel a (bench z)) := by
    change P z * k.finish (Plate.zoom (P z)⁻¹ (wheel a z)) = _
    rw [← wheel_zoom (inv_pos.mpr h).ne']
    exact congrArg (P z * ·) (insert_yes (d.wheeled a))
  unfold mode
  rw [← fourierCoeffZ_smul]
  simp only [q,KC.ofK_mul,smul_eq_mul]

theorem lower_resonance (h : 0 < P z) (n) (l : k.pack.Resonance s n (bench z)) :
    k.pack.Resonance s n z := by
  have b := bench_same h
  have v : k.pack.rotor.point s (bench z) = k.pack.rotor.point s z := b.point_eq
  have p : k.pack.rotor.I s (bench z) / P (bench z) = k.pack.rotor.I s z / P z := by
    rw [Rotor.I,b.j_eq,v,Rotor.I]; kring [h.ne',(bench_strip h).1.ne']
  refine ⟨l.charged,l.charge,l.offset,l.radial,?_,?_⟩
  · have e : k.pack.omega s (bench z) = k.pack.omega s z := by
      funext i
      rw [Sheet.omega,Sheet.omega,b.j_eq,v]
    simpa only [Sheet.beat,e] using l.near
  · simpa only [Sheet.gap,b.j_eq,p] using l.clear

theorem normal : k.pack.Normal s where
  outer _ h w x ζ := k.target_move h x ζ (.inr w)
  inner z h c n i nz l := by
    have u : Inner (bench z) := ((bench_same h).onDisk _).mpr c
    have d := u.disk (bench_strip h)
    have v : mode wheel k.H₂ n (bench z) ≠ 0 := fun e => l (by
      change mode wheel _ _ _ = 0
      rw [k.target_coefficient h d,e,smul_zero])
    exact k.lower_resonance h n (k.inner d u i nz v _ _ _)

theorem mid_packed (t : z ∈ strip) (u : s.Table 7 z) :
    coneOf k.midGraph z = k.H₁ z :=
  (k.mid_fresh.cone t).trans (k.mid_seven t u)

theorem first_matches (ch : Conic k.H) :
    ∀ z, 0 < P z → s.Table 5 (Plate.src (coneOf k.single) z) →
      Fits k.H (coneOf k.single) (coneOf k.midGraph) z := by
  refine Fresh.extend k.single_fresh ch (cone_conic _) (R:=s.Table 5)
    (fun _ _ a => a.table.mp) (fun z t u => ?_)
  have a := k.single_fresh.src t
  have b := k.single_fresh.dst t
  have y := strip_disc t a
  have h : Here z := table_box.disc (table_here y (table_mono u (by norm_num)))
    (mem_disc.mp a).sub_symm
  have w := table_slide y u (mem_disc.mpr ((mem_disc.mp b).sub_trans (mem_disc.mp a).sub_symm))
  obtain ⟨r,l,c⟩ := action_congr (g:=k.S) (fun _ d =>
    (k.single_fresh.cone (strip_disc t d)).trans (insert_yes (table_box.disc h d)))
  rw [Fits,k.mid_packed (strip_disc t b) w,r,l,c,k.r.matchesGraph z h]

theorem disk_target (h : Disk z) : coneOf k.finish z = k.H₂ z := k.target_disk h

theorem second_matches (t : 0 < P z) :
    Fits (coneOf k.midGraph) (coneOf k.double) (coneOf k.finish) z := by
  refine Fresh.extend k.double_fresh (cone_conic _) (cone_conic _) (R:=fun _ => True)
    (by simp) ?_ z t trivial
  intro y u _
  by_cases h : Disk y
  · have a := disk_box.disc h (k.double_fresh.src u)
    have b := disk_box.disc h (k.double_fresh.dst u)
    obtain ⟨r,l,c⟩ := action_congr (g:=k.S₂) (fun _ d =>
      (k.double_fresh.cone (strip_disc u d)).trans (insert_yes (disk_box.disc h d)))
    rw [Fits,k.mid_packed a.strip (table_mono a.table (by norm_num)),k.disk_target b,
      r,l,c,k.r₂.matchesGraph y h]
  · obtain ⟨r,l,c⟩ := action_id (fun _ d =>
      (k.double_fresh.cone (strip_disc u d)).trans (insert_no
        (fun v => h (disk_box.disc v (mem_disc.mp d).sub_symm))))
    rw [Fits,r,l,c,add_zero,k.mid_fresh.cone u,k.finish_fresh.cone u]
    exact insert_no h

theorem fit (ch : Conic k.H) : k.pack.Matches s k.H := by
  intro z y t u _ b e
  have a : Fits k.H k.pack.first (coneOf k.midGraph) z := k.first_matches ch z t b
  have d : Fits (coneOf k.midGraph) k.pack.second k.pack.target y := k.second_matches u
  unfold Fits at a d
  rw [d,← e,a]

end PhaseTwo

end

section
open ZoomCalc

theorem theory [ArcTheory] [ElemTheory] [IntegrationTheory] [FourierTheory] [GenericTheory]
    [TransferTheory] [FilterTheory] [ActionTheory] : ReductionTheory where
  reduction M H sound h := by
    let : Label := ⟨M,sound⟩
    obtain ⟨k,rfl⟩ := reductions h
    exact ⟨k.pack,k.stored,k.normal,k.fit h.conic⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.T.Ray.Solver.theory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Ray.Solver
