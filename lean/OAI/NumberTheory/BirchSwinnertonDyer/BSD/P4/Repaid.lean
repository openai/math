module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.High
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Voucher
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.TollShrink
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.CatalogPort
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SlotPort
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coherence
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PtPMat

/-!
# Repayment after eliminating the auxiliary axis

Use two auxiliary expansions, each supplying a return axis.
Cutoff operation compatibility and uniqueness of scaled inverses
descend the repayment.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory SharedCat P2 Log

variable {α I J : Type} {b : Budget α}
variable [Finite I] [LinearOrder I]

namespace ModelPlan

variable {M : ModelPlan}

omit [Finite I] [LinearOrder I] in
private lemma add {B : AxBlock ℝ I} (hb : M.Allows B)
    {x} (ha : x ∈ M.axes) (hx : x ∉ Set.range B.k) :
    ∃ C : AxBlock ℝ (WithTop I),
      B.Sub ⟨(↑),WithTop.coe_injective⟩ C ∧ M.Allows C ∧ C.s = B.s ∪ M.pool x := by

  let k : WithTop I → ℝ := WithTop.recTopCoe x B.k
  have inj : Function.Injective k := by
    intro i j
    cases i <;> cases j <;> intro e
    · rfl
    · exact (hx ⟨_,e.symm⟩).elim
    · exact (hx ⟨_,e⟩).elim
    · exact congrArg _ (B.k.injective e)
  have pool (i) : M.pool (k i) ⊆ B.s ∪ M.pool x := by
    cases i
    · exact Set.subset_union_right
    · exact (hb.pool _).trans Set.subset_union_left
  refine ⟨⟨⟨k,inj⟩,_,fun i => pool i (M.mem_pool _)⟩,
    ⟨Set.subset_union_left,fun _ => rfl⟩,⟨?_,pool⟩,rfl⟩
  intro i
  cases i
  · exact ha
  · exact hb.mem _

omit [LinearOrder I] in
lemma add_two {B : AxBlock ℝ I} (hb : M.Allows B) :
    let e : I ↪ WithTop I := ⟨(↑),WithTop.coe_injective⟩
    ∃ C D, B.Sub e C ∧ M.Allows C ∧ B.Sub e D ∧ M.Allows D ∧ C.s ∩ D.s ⊆ B.s := by
  obtain ⟨x,hx,nx⟩ := M.infinite_axes.exists_notMem_finite (Set.finite_range B.k)
  obtain ⟨y,hy,ny⟩ := M.infinite_axes.exists_notMem_finite ((Set.finite_range B.k).insert x)
  simp only [Set.mem_insert_iff,not_or] at ny
  obtain ⟨C,a,b,c⟩ := add hb hx nx
  obtain ⟨D,l,m,d⟩ := add hb hy ny.2
  refine ⟨C,D,a,b,l,m,?_⟩
  rw [c,d,← Set.union_inter_distrib_left,(M.pool_disjoint hx hy (Ne.symm ny.1)).inter_eq]
  simp

end ModelPlan

variable [Finite J] [LinearOrder J]
variable {R : Realization} [R.World] {M : Model R}
variable {B : α → AxBlock ℝ I} {C : α → AxBlock ℝ J}
variable (e : I ↪ J) (sub : ∀ i, (B i).Sub e (C i)) (hc : ∀ i, M.Allows (C i))

namespace Haul.Pass

variable (f : Pass b) (x : I)

include hc in
private lemma grows {v : α → Wrd I}
    (sx : (M.station b B).Slot [f.pin x] v)
    (sy : (M.station b C).Slot [f.pin (e x)] (fun i => (v i).reaxis e)) :
    ∃ F : Txn (Obj.change (House.larger (fun i => (sub i).subset))) (inflateTw R b e) _ _,
       sx.Grows id e sub sy F := by
  have ar : (inflateTw R b e).Arranges [f.pin x] [f.pin (e x)] := by
    have : (inflateTw R b e).cut (f.pin x) = f.pin (e x) := by
      apply Subtype.ext
      simp [pin,inflateTw]
    simp [TMap.Arranges,this]
  have k := (M.catalog.fits_inflate sx.valid e sub hc).qslot sx.regScan sy.regScan ar
  exact ⟨_,fun t => ⟨_,k t⟩⟩



variable {w : α → Wrd I}

private lemma zone (w : α → Wrd I) (s : Sonde R b B) :
    s.Zoned (.ord b I) [f.pin x] (f.raise x w) WKey.glob.zone :=
  ⟨by simp,by simp,by change ∀ k ∈ [WKey.glob], _; simp⟩

variable [M.Full] (l : Load M b B w)

private lemma inc_eq :
    f.inc x l = (M.station b B).eval0 [f.pin x] (f.raise x w) := by
  unfold Station.eval0
  rw [← (f.has x l).evalX_qslot (f.source x l) (f.target x l)]
  rfl


include hc in
private lemma after {y : J} (ne : e x ≠ y) :
    (f.toll l.light).AfterGrowth (d := .ord b I) (fun i => (sub i).subset) (f.inc x l) := by
  have k : Load M b C (fun i => (w i).reaxis e) :=
    ⟨⟨l.light,hc⟩,l.valid.reaxis hc _⟩
  obtain ⟨F,hF⟩ := grows e sub hc f x (f.source x l) (f.source (e x) k)
  obtain ⟨G,hG⟩ := grows e sub hc f x (f.target x l) (f.target (e x) k)
  refine Toll.afterGrowth (e := .ord b J) _ _ (F := F) (G := G) ?_ (f.two_axes ne k)
  have a := (f.has x l).qslot (f.source x l) (f.target x l)
  have j := (f.has (e x) k).qslot (f.source (e x) k) (f.target (e x) k)
  rw [inc_eq,inc_eq]
  refine Txn.Rel.nat ?_
  refine Txn.rel_pt (Twist.inflateMap_rays _ _ _) j.tgt.scan.pm.toIsWeak
    a.src.scan.pm.spannedHigh a.tgt.scan.pm.spannedHigh (fun v => ?_)
  refine (Pt.eq_of_le (a.pt_grow_le j hF hG (fun t => ?_) (by simp) v) ?_).ge
  · exact ⟨_,f.zone _ _ _,f.zone _ _ _,fun _ _ => rfl⟩
  · simp


lemma redeem :
    (f.toll l.light).sh.Invertible (f.inc x l) := by
  have : Finite (WithTop I) := inferInstanceAs (Finite (Option I))
  choose C D a ha c hc sep using fun i => ModelPlan.add_two (l.allows i)
  exact Toll.shrink _ (f.nz _) _ _ sep (f.source x l).scan.pm (f.target x l).scan.pm _
    (after _ a ha f x l WithTop.coe_ne_top) (after _ c hc f x l WithTop.coe_ne_top)

end Haul.Pass

namespace Model

variable (M b B) [M.Full] (x : I)

open Haul

lemma rush_tate : M.Rush b B (.plus .tate) x := by
  intro P c d s tiny le hx hy w hw
  let f : Pass b := ⟨P,s,c,d,hx.lin_ins,hy.lin_ins,le,fun i => by
    have h := Swoop.half_p (P.p i)
    rw [div_le_iff₀ (by linarith)]
    apply (tiny i).trans
    nlinarith [Real.exp_pos (min (c i) (d i))]⟩
  have l : Load M b B w := ⟨⟨hx.light_ins,hx.allows⟩,hw⟩
  exact ⟨f.has x l,f.redeem x l⟩

theorem tickets_tate : M.Tickets b B (.plus .tate) x :=
  tickets_of_rush Primary.height_tate (fun _ => M.rush_tate _ _ x)

end Model
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
