module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Passage
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Puff

/-!
# Transporting columns via spies

If the scalar discrepancy vanishes in sink tests, transportation holds on
the slot, and hence by restriction on any further slot.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense
open P2 P3 SharedCat Surf Patch _root_.CategoryTheory CategoryTheory Limits Preadditive LegTwist
open scoped SharedCat.Cut

variable {R : Realization} [R.World] {p : Nat.Primes} {I : Type}
variable [Finite I] [LinearOrder I] {S : Sense R p I}
variable {ps : List (Cut (SBase p I))} {rs qs : List (Cut (STw p I))}
variable {r : Crossing I} {bg : Option (Wrd I)} {E : Cut Seam} {d : Cut (SBase p I)}

namespace Crew
variable (f : S.Crew r bg E d)
variable (c : S.Channel r.x r.y E ps) (a b : r.ι → Mist p)
variable (k : S.Restr (shallow ps) rs)

include c
abbrev sailX (bg) := S.puff r.X bg r.unaryX (c.mooredX.res k) (Brume.ofMist p ∘ a)
abbrev sailY (bg) := S.puff r.Y bg r.unaryY (c.mooredY.res k) (Brume.ofMist p ∘ b)

def cargo :=
  (f.onSlot (c.boards.trans k)).prepend (sailX c a k bg) -
    (Sat.ofNat (sailY c b k bg)).relax (STw.plainCut d).2

lemma res_cargo (h : S.Restr rs qs)
    {s t} (st : s + (STw.plainCut d).val ≤ t) :
    (S.res _ h).app s ≫ (f.cargo c a b (k.trans h)).app _ _ st =
      (f.cargo c a b k).app _ _ st ≫ (S.res _ h).app t := by
  have x : S.res _ h ≫ sailX c a (k.trans h) bg =
      sailX c a k bg ≫ S.res _ h :=
    S.res_puff ..
  have y : S.res _ h ≫ sailY c b (k.trans h) bg =
      sailY c b k bg ≫ S.res _ h :=
    S.res_puff ..
  simp only [cargo,Sat.sub_app,Sat.prepend_app,Sat.relax_app,Sat.ofNat_app,
    comp_sub,sub_comp,← Category.assoc,← NatTrans.comp_app,x,y]
  apply congrArg₂ (· - ·)
  · rw [NatTrans.comp_app,Category.assoc,← descend_onSlot (c.boards.trans k) h,Sat.res_descend,
      Category.assoc]
  · rw [NatTrans.comp_app,Category.assoc,Category.assoc,NatTrans.naturality]

lemma restrict_cargo (h : S.Restr rs qs)
    {n : ℕ} (z : n • f.cargo c a b k = 0) : n • f.cargo c a b (k.trans h) = 0 := by
  refine Sat.ext fun s t st => ?_
  rw [← cancel_epi ((S.res (bg.getD 1) h).app s),Sat.zero_app,comp_zero,Sat.nsmul_app,
    comp_nsmul,res_cargo f c a b k,← nsmul_comp,← Sat.nsmul_app,z,Sat.zero_app,zero_comp]

variable (d) in
def tipping (i : r.ι) :=
  (∑ j, (S.route r E ps d i j).prepend
    (S.pondAct r.src c.mooredX.pond (Mist.red p S.n (a j)))) -
    (Sat.ofNat (S.pondAct r.dest c.mooredY.pond (Mist.red p S.n (b i)))).relax d.2

variable {l : I → Leg} (ψ : S.Spy r.both (bg.getD 1) l) {s t u v : SBase p I}

@[reassoc]
lemma spy_puff (x : Wrd I) {j} (m : S.Moored (shallow ps) j) (hx : x.axes ⊆ {j})
    (b : x.ι → Mist p) (i) (st : s + ψ.cost ≤ t) :
    (S.puff x bg hx m (Brume.ofMist p ∘ b)).app (atLeg l s) ≫
      ((S.white x bg hx m).π i).app _ ≫ ψ.watch c.harbor st =
    ψ.watch c.harbor st ≫ (S.pondAct j m.pond (Mist.red p S.n (b i))).app t := by
  rw [← Category.assoc,← NatTrans.comp_app,puff_π,brume_apply,
    Function.comp_apply,Brume.red_ofMist]
  exact ψ.act_watch c.harbor m _ st

lemma spy_shift (su : s ≤ u) (ut : u + ψ.cost ≤ t)
    (sv : s + ψ.cost ≤ v) (vt : v ≤ t) :
    (S.slot (bg.getD 1) (shallow ps)).map (homOfLE (atLeg_mono l su)) ≫ ψ.watch c.harbor ut =
      ψ.watch c.harbor sv ≫ (S.pond ps).map (homOfLE vt) :=
  ((ψ.see c.harbor).pre (homOfLE su) ut).trans ((ψ.see c.harbor).post sv (homOfLE vt)).symm

variable {f} (w : r.Paid E d) (hf : Pilots f)
variable (hw : ∀ i t (m : S.Moored (shallow ps) i),
  S.canvas r.A i t bg m = S.white _ bg (r.A.hull i t) m)
include w hf hw

lemma spy_cargo (i) (su : s + d.val ≤ u) (ut : u + ψ.cost ≤ t)
    (sv : s + ψ.cost ≤ v) (vt : v + d.val ≤ t) :
    (f.cargo c a b (S.restr_self _)).app _ _ (atLeg_paid l su) ≫
      ((S.white r.Y bg r.unaryY c.mooredY).π i).app _ ≫ ψ.watch c.harbor ut =
    ψ.watch c.harbor sv ≫ (tipping d c a b i).app _ _ vt := by
  have hs : s ≤ u := (le_add_of_nonneg_right d.2).trans su
  have hv : v ≤ t := (le_add_of_nonneg_right d.2).trans vt
  rw [cargo,tipping,Sat.sub_app,Sat.sub_app,sub_comp,comp_sub]
  apply congrArg₂ (· - ·)
  · rw [Sat.prepend_app,Category.assoc]
    have row := hf.row w c ψ i su ut sv vt
    simp only [Channel.whiteX, Channel.whiteY, hw] at row
    rw [row,Sat.sum_app,comp_sum,comp_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [sailX,spy_puff_assoc c ψ _ c.mooredX r.unaryX,Sat.prepend_app]
  · rw [Sat.relax_app,Sat.relax_app,Sat.ofNat_app,Sat.ofNat_app]
    rw [← NatTrans.naturality,Category.assoc,sailY,
      spy_puff c ψ _ c.mooredY r.unaryY,← Category.assoc,spy_shift c ψ hs ut sv hv,
      Category.assoc,NatTrans.naturality]

/-- No discrepancy after paying the fee. -/
lemma cargo_balances (hr : S.ClearView rs r.both) (n : ℕ)
    (h : ∀ i v t (vt : v + d.val ≤ t) B (σ : (S.pond ps).obj t ⟶ B),
      Sink (bg.getD 1) k σ → (n • tipping d c a b i).app _ _ vt ≫ σ = 0) :
    n • f.cargo c a b k = 0 := by
  refine slice_crew_ext (b := d.val) rfl fun l s u su _ => ?_
  rw [Sat.zero_app,Sat.nsmul_app,← cancel_epi ((S.res (bg.getD 1) k).app (atLeg l s)),
    comp_zero,comp_nsmul,res_cargo f c a b (S.restr_self _) k]
  let tcol := S.white r.Y bg r.unaryY (c.mooredY.res k)
  refine (tcol.map ((evaluation _ _).obj (atLeg l u))).π_ext fun i => ?_
  refine Eq.trans ?_ zero_comp.symm
  have commute : (S.res _ k).app (atLeg l u) ≫ (tcol.π i).app (atLeg l u) =
      ((S.white r.Y bg r.unaryY c.mooredY).π i).app _ ≫ (S.res _ k).app _ :=
    NatTrans.congr_app (S.res_white_π _ bg r.unaryY c.mooredY k i) _
  change _ ≫ (tcol.π i).app _ = 0
  rw [nsmul_comp,Category.assoc,commute,← Category.assoc,← nsmul_comp]
  refine spy_zero c.harbor k hr (fun ψ t ut B σ hσ => ?_)
  have vt : s + ψ.cost + d.val ≤ t :=
    (add_right_comm ..).le.trans ((add_le_add_left su _).trans ut)
  rw [← Category.assoc,nsmul_comp,Category.assoc,spy_cargo c a b ψ w hf hw i su ut le_rfl vt,
    ← comp_nsmul,← Sat.nsmul_app,Category.assoc,h i _ t vt B σ hσ,comp_zero]

end Crew

namespace Passage
variable (q : Passage I) (bg) (u v : q.A.obj.ι → Mist p)
variable (c : S.Channel q.cross.x q.cross.y q.E ps)

abbrev skew := Crew.tipping (q.fee p) c v u

/-- Transport from a column `v` to a column `u`. -/
def KeepsColumn (mx : S.Moored qs q.x) (my : S.Moored qs q.y) (n : ℕ) : Prop :=
  n • ((q.op bg).eval S qs).prepend
      (S.puff _ bg q.cross.unaryX my (Brume.ofMist p ∘ v)) =
  n • (Sat.ofNat (S.puff _ bg q.cross.unaryY mx (Brume.ofMist p ∘ u))).relax
      (q.cost_nonneg bg p)

lemma keeps_column (hr : S.ClearView rs q.cross.both)
    (k : S.Restr (shallow ps) rs) (l : S.Restr rs qs) (n : ℕ)
    (h : ∀ i s t (st : s + (q.fee p).val ≤ t) B (σ : (S.pond ps).obj t ⟶ B),
      Sink (bg.getD 1) k σ → (n • q.skew u v c i).app _ _ st ≫ σ = 0) :
    q.KeepsColumn bg u v (c.left.res (k.trans l)) (c.right.res (k.trans l)) n := by
  have z := Crew.restrict_cargo (q.crew bg S) c v u k l
    (Crew.cargo_balances c v u k (q.walkable p) (q.pilots bg S)
      (fun i t m => S.canvas_eq i t bg m q.A) hr n h)
  rw [Crew.cargo,crew_onSlot,smul_sub,sub_eq_zero] at z
  exact congrArg (Sat.relax · (q.cost bg p).ge) z

end Passage
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense
