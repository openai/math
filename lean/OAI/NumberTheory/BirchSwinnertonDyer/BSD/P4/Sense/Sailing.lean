module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Echo
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Sat.SatAdd

/-! # Comparison via étale sails -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense
open P2 P3 SharedCat Surf Patch _root_.CategoryTheory CategoryTheory Limits LegTwist
open scoped SharedCat.Cut

variable {R : Realization} [R.World] {p : Nat.Primes} {I : Type}
variable [Finite I] [LinearOrder I] (S : Sense R p I)
variable {ps qs : List (Cut (SBase p I))} {rs : List (Cut (STw p I))}
variable {x y i : I} {E D : Cut Seam}

variable {S} {r : Crossing I} {bg : Option (Wrd I)} {d : Cut (SBase p I)}
variable {l : I → Leg} {s t u v : SBase p I}


variable {f : S.Crew r bg E d}
variable (c : S.Channel r.x r.y E ps) (ψ : S.Spy r.both (bg.getD 1) l)

/-- Vanishing if vanishes on sails. -/
lemma sail_clear (w : r.Paid E d) {X : Chart I ⥤ Obj S.P}
    {k} (hk : (S.basis r.X).Clears k)
    {a b : STw p I} (hle : a + (S.net.cost k).val ≤ b)
    (z : (S.slot (r.X.onRight bg) rs).obj b ⟶ X)
    (h : ∀ j, (S.sailCol bg rs r.A r.src r.cs w.valid.effective j).app b ≫ z = 0) :
    (S.slot (r.X.onRight bg) rs).map (homOfLE
      ((le_add_of_nonneg_right (S.net.cost k).2).trans hle)) ≫ z = 0 := by
  have hb := S.net.pay_zero_self b
  have hab := (add_assoc ..).ge.trans ((add_le_add_left hle _).trans hb)
  have hh := congrArg (fun g => (g.qslot rs).app a b hab) ((S.addOn r.X bg).out_back k hk 0
    (S.clears_canvas r.A r.src r.cs w.valid.effective))
  simp only [Sat.sum_qslot,Sat.comp_qslot,Sat.sum_app,Sat.comp_app _ _ hle hb,Sat.relax_qslot,
    Sat.id_qslot,Sat.relax_app,Sat.id_app] at hh
  rw [← hh,Preadditive.sum_comp]
  refine Finset.sum_eq_zero fun j _ => ?_
  specialize h j
  rw [sailCol,Splice.back0,← Sat.nat_qslot,Sat.relax_qslot,Sat.nat_app,Sat.relax_app] at h
  rw [Category.assoc,h,comp_zero]

lemma Crew.match_sail (w : r.Paid E d)
    (h : ∀ ⦃ps⦄ (c : S.Channel r.x r.y E ps) ⦃l⦄ (ψ : S.Spy r.both (bg.getD 1) l)
      (i) ⦃s t⦄ (st : s + (d.val + ψ.cost) ≤ t) (j),
      (S.sailCol bg (shallow ps) r.A r.src r.cs w.valid.effective j).app (atLeg l s) ≫ f.sound c ψ i st = 0) :
    f.Match := by
  obtain ⟨n,hn⟩ := (S.unary_basis _ _ r.unaryX).clear
  refine f.match_net w n (fun _ c l ψ i s _ st => sail_clear w hn ?_ _ (h c ψ i st))
  rw [Net.cost_single, ← plainCut_unet_c, ← map_nsmul]
  exact atLeg_paid l le_rfl

abbrev Channel.shootX (j k) :=
  S.pondAct r.src c.mooredX.pond ((r.rep p).globalShoot S.n r.cs j k)
abbrev Channel.shootY (j k) :=
  S.pondAct r.dest c.mooredY.pond ((r.rep p).globalShoot S.n r.cd j k)

variable (w : r.Paid E d)

lemma sail_X (j k) (st : s + ψ.cost ≤ t) :
    (S.sailCol bg (shallow ps) r.A r.src r.cs w.valid.effective j).app (atLeg l s) ≫
      ((c.whiteX bg).π k).app _ ≫ ψ.watch c.harbor st =
    ψ.watch c.harbor st ≫ (c.shootX k j).app t := by
  rw [← Category.assoc, ← NatTrans.comp_app,Channel.whiteX,sailCol,S.canvas_column _ _ _ _ c.mooredX w.valid.effective]
  exact ψ.act_watch c.harbor c.mooredX _ _

lemma sail_Y (j k) (st : s + ψ.cost ≤ t) :
    (S.sailCol bg (shallow ps) r.A r.dest r.cd w.valid.effective j).app (atLeg l s) ≫
      ((c.whiteY bg).π k).app _ ≫ ψ.watch c.harbor st =
    ψ.watch c.harbor st ≫ (c.shootY k j).app t := by
  rw [← Category.assoc, ← NatTrans.comp_app,Channel.whiteY,sailCol,S.canvas_column _ _ _ _ c.mooredY w.valid.effective]
  exact ψ.act_watch c.harbor c.mooredY _ _

open Disk
variable {M : r.Colors p S.n} (hM : r.Solid E M)
variable (m : Matrix r.ι r.ι ℤ) (hm : ∀ i j, (m i j : Salt p S.n) = M i j)

include w hM hm in
lemma sail_route (i j) (st : s + d.val ≤ t) :
    (∑ k, (c.shootX k j).app s ≫ (S.route r E ps d i k).app _ _ st) =
      (S.pond ps).map (homOfLE ((le_add_of_nonneg_right d.2).trans st)) ≫
        (∑ k, m k j • (c.shootY i k).app t) := by
  let U := ((r.rep p).globalShoot S.n r.cd *
    M.map (algebraMap _ (Spume p S.n))) i j
  have hw : (∑ k, (S.route r E ps d i k).prepend (c.shootX k j)) =
      (Sat.ofNat (S.pondAct r.dest c.mooredY.pond U)).relax d.2 :=
    Walk.solid (G := r.rep p) (o := r.o) (cx := r.cx) (cy := r.cy) (c.rides w) hM i j
  have := congrArg (fun z => z.app _ _ st) hw
  simp only [Sat.sum_app,Sat.prepend_app,Sat.relax_app,Sat.ofNat_app] at this
  rw [this, ← NatTrans.naturality]
  have hu : U = ∑ k, m k j • ((r.rep p).globalShoot S.n r.cd i k) := by
    rw [show U = _ from Matrix.mul_apply ..]
    simp [← hm,zsmul_eq_mul,mul_comm]
  rw [hu, map_sum]
  simp only [map_zsmul]
  change _ ≫ ((evaluation _ _).obj t).map (∑ k, m k j • (c.shootY i k : _ ⟶ _)) = _
  rw [Functor.map_sum]
  refine congrArg (_ ≫ ·) (Finset.sum_congr rfl fun k _ => ((evaluation _ _).obj t).map_zsmul)

include w hM hm in
lemma sail_move (hf : Pilots f) (j) (l) (st : s + d.val ≤ t) :
    (S.sailCol bg (shallow ps) r.A r.src r.cs w.valid.effective j).app (atLeg l s) ≫ f.move c l st =
      (S.slot _ _).map (homOfLE (atLeg_mono l ((le_add_of_nonneg_right d.2).trans st))) ≫
        ∑ k, m k j • (S.sailCol bg (shallow ps) r.A r.dest r.cd w.valid.effective k).app (atLeg l t) := by
  have h0 := (add_zero (atLeg l s)).le
  have hd : atLeg l s + (STw.plainCut d).val ≤ atLeg l t := atLeg_paid l st
  have h := congrArg (fun z => z.app _ _ ((add_assoc ..).ge.trans
    ((add_le_add_left h0 _).trans hd))) (hf.sailing w.valid.effective w.compact hM m hm c.boards j)
  rw [Sat.comp_app _ _ h0 hd, Sat.ofNat_app, Sat.relax_app,Sat.sum_app] at h
  simp only [homOfLE_refl,Sat.zsmul_app,Sat.ofNat_app] at h
  rw [CategoryTheory.Functor.map_id,Category.comp_id] at h
  rw [Crew.move,Crew.here,h,Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Preadditive.comp_zsmul,NatTrans.naturality]

include w hM hm in
lemma sail_aboard (hf : Pilots f) (i j)
    (su : s + d.val ≤ u) (ut : u + ψ.cost ≤ t) :
    (S.sailCol bg (shallow ps) r.A r.src r.cs w.valid.effective j).app (atLeg l s) ≫
      f.move c l su ≫ ((c.whiteY bg).π i).app _ ≫ ψ.watch c.harbor ut =
      ψ.watch c.harbor ((add_le_add_left
        ((le_add_of_nonneg_right d.2).trans su) ψ.cost).trans ut) ≫
        (∑ k, m k j • (c.shootY i k).app t) := by
  have le := (le_add_of_nonneg_right d.2).trans su
  rw [← Category.assoc,sail_move c w hM m hm hf,Category.assoc,Preadditive.sum_comp]
  have nat : (S.slot _ _).map (homOfLE (atLeg_mono l le)) ≫ ψ.watch c.harbor ut =
      ψ.watch c.harbor ((add_le_add_left le _).trans ut) :=
    (ψ.see c.harbor).pre (homOfLE le) ut
  rw [← nat,Category.assoc]
  refine congrArg (_ ≫ ·) ?_
  rw [Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Preadditive.zsmul_comp,Preadditive.comp_zsmul,sail_Y c ψ w]

include w hM in
lemma Pilots.match_solid (hf : Pilots f) : f.Match := by
  let m : Matrix r.ι r.ι ℤ := Matrix.of fun i j => ZMod.val (M i j)
  have hm : ∀ i j, (m i j : Salt p S.n) = M i j := by simp [m]
  refine Crew.match_sail w ?_
  intro ps c l ψ i s t st j
  have ut := (add_assoc ..).le.trans st
  have vt := (add_right_comm ..).le.trans ut
  let v := s + ψ.cost
  have sv : s + ψ.cost ≤ v := le_rfl
  have le : v ≤ t := (le_add_of_nonneg_right d.2).trans vt
  have post : ψ.watch c.harbor sv ≫ (S.pond ps).map (homOfLE le) =
      ψ.watch c.harbor le := (ψ.see c.harbor).post _ _
  rw [Crew.sound_eq _ _ _ _ le_rfl ut sv vt, Preadditive.comp_sub,
    sail_aboard c ψ w hM m hm hf, sub_eq_zero, ← post, Category.assoc,
    ← sail_route c w hM m hm i j vt, Preadditive.comp_sum, Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Category.assoc, ← sail_X c ψ w, Category.assoc, Category.assoc]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense
