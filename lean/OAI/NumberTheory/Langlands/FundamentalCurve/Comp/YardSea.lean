module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.YardFare
public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Hardy
import OAI.NumberTheory.Langlands.PrimeBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.PlaceLen
import OAI.NumberTheory.Langlands.SatMonoReduce
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.WindowMonic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.EmitterBasic

/-!
# Vertical experiments over dyadic fields
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp
open ArithmeticIntersections
open Arith (Coherent)
open Audit
open Shutter Toric
variable {B : Base} {L : ℝ}

open WithZero WithZeroMulInt in
private lemma value_gap {F : LField} (v : FinPlace F) (h : v.absRamIdx = 1)
    {x : F} (p : 0 < v.toPlace.abv x) (lt : v.toPlace.abv x < 1) :
    logPrime v.p ≤ -Real.log (v.toPlace.abv x) := by
  have se : (v.scale : ℝ) = (v.p.val : ℝ) := by
    have w := v.scale_pow
    rw [h,pow_one] at w
    exact_mod_cast w
  let n := log (v.valuation F x)
  have e : v.valuation F x = exp n :=
    (exp_log ((map_ne_zero _).mpr (v.toPlace.abv.pos_iff.mp p))).symm
  have f : v.toPlace.abv x = (v.p.val : ℝ) ^ n := by
    rw [v.abv_eq, e,toNNReal_neg_apply _ exp_ne_zero, ←se]
    exact NNReal.coe_zpow _ _
  have z := Real.log_neg p lt
  rw [f, Real.log_zpow] at z ⊢
  have g := logPrime_pos v.p
  unfold logPrime at g ⊢
  have a : n < 0 := by exact_mod_cast neg_of_mul_neg_left z g.le
  have b : (n : ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
  linarith only [mul_le_mul_of_nonneg_right b g.le]

lemma sea_fee {n} (v : FinPlace (sea n)) (big : 5 ≤ v.p.val)
    {P Q : Site} (pos : 0 < Site.contact v P Q) :
    logPrime v.p ≤ Site.contact v P Q := by
  rw [Site.contact, neg_pos] at pos
  have d : 0 < Site.dist v P Q :=
    (Site.dist_nonneg ..).lt_of_ne (fun e => by simp [← e] at pos)
  exact value_gap v (DyadRoot.absRamIdx_cyclo v (by omega)) d ((Real.log_neg_iff d).mp pos)

open Filter

lemma sea_deep (n) : ∀ᶠ v : FinPlace (sea n) in cofinite, 5 ≤ v.p.val := by
  have fin : {p : Nat.Primes | p.val < 5}.Finite :=
    (Set.finite_Iio 5).preimage Subtype.val_injective.injOn
  rw [eventually_cofinite]
  exact (fin.biUnion (fun p _ => (FinPlace.placesOver (sea n) p).finite_toSet)).subset
    fun v h => Set.mem_biUnion (show v.p ∈ _ from lt_of_not_ge h)
      (by simp [FinPlace.mem_placesOver])

open MDS
namespace Yard
variable (Y : Yard B L) (a : Shape) (I : Box L) (w : ℝ) (i : ℕ)
  [Coherent B.R] {F : LField}
  [∀ v : B.R.Place, v.canSpec.Good]

omit [∀ v : B.R.Place, v.canSpec.Good] in
lemma clear (v : FinPlace F) (big : 5 ≤ v.p.val) :
    Clear (Y.slot a I w) (Y.axis a I w i) v := by
  intro ι _ s o far l b
  obtain ⟨d,T,e,t⟩ := stencil a i s
  rcases le_total l b with ld|ld
  · have zv := Y.laws.sp_mds v a I w i T d big ld
        (fun P p => by obtain ⟨j,rfl,-⟩ := t P p; exact o j) (by
          intro P p Q q n
          obtain ⟨j,rfl,-⟩ := t P p
          obtain ⟨k,rfl,-⟩ := t Q q
          exact far (fun h => n (congrArg _ h))) e.le
    rw [e,mul_one] at zv
    let g := pt B v
    let U := T.sup (fun P => snap (Y.slot a I w) v l b (Y.pkt a I w i P (d P)))
    have top : U = ⊤ := by
      change g.len U.obj = _ at zv
      refine eq_of_le_of_rk_ge le_top ?_
      rw [Arith.rk_sb_top,Arith.rk_sb,g.deg_reduce,← g.weight_mul_len, zv, Arith.width,
        max_eq_left (sub_nonneg.mpr ld),mul_assoc]
      rw [show B.R.rk (Y.slot a I w).obj = (Y.slot a I w).rank from B.R.rank_iso (Y.slot a I w).iso]
    refine top_unique (top.ge.trans (Finset.sup_le (fun P p => ?_)))
    obtain ⟨j,q,r⟩ := t P p
    rw [←r,←q]
    exact Finset.le_sup_of_le (Finset.mem_univ j) le_rfl
  · refine eq_of_le_of_rk_ge le_top ?_
    rw [Arith.rk_sb_top,Arith.Place.deg_reduce,Arith.width,max_eq_right (sub_nonpos.mpr ld)]
    rw [mul_zero,zero_mul]
    rw [Arith.rk_sb]
    exact B.R.deg_nonneg _

variable {I} {K : Box L} [ETape.StructureAPI]

omit [∀ v : B.R.Place, v.canSpec.Good] [Coherent B.R] in
private lemma push_age (k : K ≤ I) (r : Tax I) (j : Strip)
    (lo : coord I j.lo = K.band.lo) (hi : coord I j.hi = K.band.hi)
    (t) (ht : r.clock t ≤ K.age) :
    ((Y.tape a).resG I K w).push (Y.jet.age a K w (r.clock t))
      ≤ (Y.base a w r).room j t := by
  rw [Y.room, Jets.age]
  split
  · rename_i p
    let D : Box L := ⟨K.band,_,p⟩
    change ((Y.tape a).resG I K w).push ((Y.tape a).resG K D w).range ≤ _
    rw [← Mor.range_seq,(Y.valid a).res_resG w k (show D ≤ K from ⟨le_rfl,ht⟩)]
    exact ((SlotBand.panel ..).tile_cell D lo hi).ge
  · rw [Mor.push_bot]
    exact bot_le

omit [Coherent B.R] [ETape.StructureAPI] in
lemma snap_push (k : K ≤ I) (v : FinPlace F) (l d) (X) :
    (((pt B v).reduce l d).map ((Y.tape a).res I K w)).push
      (snap (Y.slot a K w) v l d X) =
    snap (Y.slot a I w) v l d (((Y.tape a).resG I K w).push X) :=
  (pt B v).canSpec.push_sp_monic l d _ _ (((Y.valid a).res_sat w k).reduce_monic _ _ _) X

lemma slab (r : Tax I) {n} (v : FinPlace (sea n)) (big : 5 ≤ v.p.val) :
    Slab (Y.slot a I w) (Y.axis a I w i) (Y.base a w r) v (logPrime v.p) where
  clear := Y.clear a _ w i v big
  zero := by simp [base,SlotBand.pattern,Fresco.base,r.zero,Fresco.tile_zero]
  nonneg := (logPrime_pos _).le
  fee _ _ := sea_fee v big
  through := by
    intro P Q p q c j u t hj ht tu l d y y' ld low
    rw [ray,Y.room]
    let s I := snap (Y.slot a I w) v l d
    refine (SlotBand.panel (Y.valid a) I w).tile_induction j.lo j.hi _ (r.le u)
      (fun U => s I (Y.pkt a I w i P y ⊓ U) ≤
        s I ((Y.base a w r).room j t) ⊔ s I (Y.pkt a I w i Q y')) ?_ ?_
    · rw [inf_bot_eq]
      exact le_sup_of_le_left (Arith.Specialization.sp_mono _ _ _ _ bot_le)
    intro K k lo hi hu
    have bound : j.lo ≤ K.band.lower := by
      rw [FBand.lower,←lo]
      exact (coord_span (y:=j.hi) (by rw [lo,hi]; exact K.band.lt)).1
    have tk : r.clock t ≤ K.age := (r.mono tu).trans hu.le
    have g : s K (Y.pkt a K w i P y) ≤ s K (Y.jet.age a K w (r.clock t)) ⊔
        s K (Y.pkt a K w i Q y') := Y.laws.slab v a K w i big ld p q c (r.nn t) tk (by
          rw [← hu]
          refine low.trans (mul_le_mul bound
            (sub_le_sub le_rfl (mul_le_mul_of_nonneg_right (r.speed ht tu)
              (logPrime_pos _).le)) ?_ K.band.lower_pos.le)
          exact nonneg_of_mul_nonneg_right ((sub_nonneg.mpr ld).trans low)
            (r.pos.trans_le hj.1))
    have h := Mor.push_mono (((pt B v).reduce l d).map ((Y.tape a).res I K w)) g
    unfold s at h
    rw [snap_push _ _ _ k,Mor.push_sup,snap_push _ _ _ k,snap_push _ _ _ k,
      Y.window _ _ _ k,Y.window _ _ _ k] at h
    exact h.trans (sup_le_sup
      (Arith.Specialization.sp_mono _ _ _ _ (Y.push_age a w k r j lo hi t tk))
      (Arith.Specialization.sp_mono _ _ _ _ inf_le_left))

lemma hardy (r : Tax I) :
    Hardy (Y.slot a I w) (Y.axis a I w i) (Y.base a w r) where
  fit := Y.fit a w i r
  field := .of_forall fun n =>
    ⟨Y.firm a w i r _, (sea_deep n).mono fun v k => ⟨_,Y.slab a w i r v k⟩⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Yard
