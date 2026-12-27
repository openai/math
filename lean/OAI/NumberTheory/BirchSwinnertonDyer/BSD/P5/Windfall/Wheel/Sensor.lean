module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall.Wheel.Clock
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall.Wheel.Stamp
import OAI.NumberTheory.BirchSwinnertonDyer.Tag
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Ribbon
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.LocalAccess

/-! # Characteristic equation on sensors -/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall.Wheel
open _root_.CategoryTheory CategoryTheory Limits P2 P3 P4 SharedCat Haul
open scoped SharedCat.Cut

open LegTwist

variable {p ℓ : Nat.Primes}

section
variable (V : Coeff) (ℓ : Nat.Primes) (n : ℕ)
private abbrev red : Matrix V.ι V.ι ℤ_[ℓ] →+* Matrix V.ι V.ι (ZMod (ℓ.val ^ n)) :=
  (PadicInt.toZModPow n).mapMatrix

private def ink : GQ →* (Matrix V.ι V.ι (ZMod (ℓ.val ^ n)))ˣ :=
  (((red V ℓ n).toMonoidHom).comp (V.act ℓ)).toHomUnits

private lemma reads (good : V.GoodAt p) (ne : p ≠ ℓ) : Reads p (ink V ℓ n) where
  lvl := by
    have c : Continuous (fun g => (ink V ℓ n g).val) :=
      continuous_matrix fun i j =>
        (PadicInt.continuous_toZModPow n).comp ((V.continuous_act ℓ).matrix_elem i j)
    obtain ⟨F,h⟩ := Raw.lc_level ((IsLocallyConstant.iff_continuous _).mpr c)
    exact ⟨F,fun _ _ e => Units.ext (h e)⟩
  clear w hw := by
    apply Units.ext
    change red V ℓ n ((V.atPrime p ℓ).act _) = _
    rw [good.unram ne.symm (WeilGroup.gal_mem w hw), map_one]; rfl

private lemma pass {R : Type*} [Ring R] {x y z : R}
    (eq : x * y = y * z) (a : List ℤ) :
    hval x a * y = y * hval z a := by
  induction a with
  | nil => simp [hval]
  | cons n a ih =>
    rw [hval,hval,add_mul,mul_add,smul_mul_assoc,mul_smul_comm,one_mul,mul_one,
      mul_assoc,eq,← mul_assoc,ih,mul_assoc]

private lemma stops {f : Swoop} {a} (ne : f.p ≠ ℓ) (m : Matches V f.p f.n a) (k) :
    hval (ink V ℓ n (turnover f k)).val a = 0 := by
  have hz : hval (ink V ℓ n ((ratPlace f.p).arithFrob ^ f.n)).val a = 0 := by
    change hval (red V ℓ n _) _ = _
    rw [← hval_map,m ℓ ne,map_zero]
  apply (ink V ℓ n k).isUnit.mul_right_cancel
  rw [pass (z := (ink V ℓ n ((ratPlace f.p).arithFrob ^ f.n)).val) _ a,hz,mul_zero,zero_mul]
  simp [turnover,mul_assoc]
end

variable {R : Realization} [R.World] {I : Type} [Finite I] [LinearOrder I]
variable {S : Sense R ℓ I} {ps : List (Cut (STw ℓ I))}
variable {x y : I}
variable {f : Swoop} {V : Primary} {U W : Pole}
variable {d d' d'' : Cut (STw ℓ I)}
variable {F : Sat (S.slot (X V x f.c) ps) (S.slot (X V x f.d) ps) 0}
variable {E : Sat (S.slot (X V x f.d) ps) (S.slot (X V y f.H) ps) 0}
variable {G : Sat (S.slot (X V y f.H) ps) (S.slot (X V x f.c) ps) 0}

private lemma jump_prints (q : Quote (jump V x f) F d)
    {e} (l : Ratio.Lit S ps x y f.p f.a e) :
    Prints f.p x y F 1 := by
  refine q.prints l (i:=x) (by simp) (by simp) (j:=x) (by simp) (by simp) ?_ ?_
  · simp [jump]; exact .glob
  · intro g _
    rw [jump,WOp.testMat,WOp.mat_cutoff]
    exact Matrix.map_one _ (map_zero _) (map_one _)

private lemma east_prints (q : Quote (east V x y f U) E d)
    {e r} (l : Ratio.Lit S ps x y f.p f.a e)
    (he : e ≤ revCut f.E) (hr : Hue (ink V.obj ℓ S.n) e r) :
    Prints f.p x y E r.val := by
  refine q.prints l (i:=x) (by simp) (by simp) (j:=y) (by simp) (by simp) ?_ ?_
  · simp only [east,WOp.keys_tranSign_plus,List.mem_singleton,forall_eq]
    exact .spoke (by simp) he
  · intro k hk
    rw [east,WOp.testMat,WOp.mat_tranSign]
    obtain ⟨_,ht⟩ := Ratio.labels hk
    exact congrArg Units.val (hr _ ht)

private lemma west_prints (q : Quote (west V x y f W) G d)
    {g r} (l : Ratio.Lit S ps x y f.p f.a (revCut g))
    (hg : g ≤ f.G) (hr : Hue (ink V.obj ℓ S.n) g r) :
    Prints f.p x y G r.val := by
  refine q.prints l (i:=y) (by simp) (by simp) (j:=x) (by simp) (by simp) ?_ ?_
  · simp only [west,WOp.keys_tranSign_plus,List.mem_singleton,forall_eq]
    exact .spoke_rev (e:=revCut g) (by simp) (by simpa)
  · intro k hk
    rw [west,WOp.testMat,WOp.mat_tranSign]
    have hh : (WKey.edge y x (revCut g)).Labels k := Ratio.labels hk
    have hx : (WKey.edge x y g).Labels k := by simpa using hh.rev
    obtain ⟨_,ht⟩ := hx
    exact congrArg Units.val (hr _ ht)

private lemma seq_des {u v w : Wrd I} (g : Sat (S.slot u ps) (S.slot v ps) 0)
    (k : Sat (S.slot v ps) (S.slot w ps) 0)
    {qs} (h : S.Restr ps qs) :
    (seq g k).descend (h _) (h _) = seq (g.descend (h _) (h _)) (k.descend (h _) (h _)) := by
  rw [seq,seq,Sat.descend_relax,Sat.descend_comp _ _ _ (h _)]

private lemma ring_des {u : Wrd I} (g : Sat (S.slot u ps) (S.slot u ps) 0)
    {qs} (h : S.Restr ps qs) (a) :
    (ringOut g a).descend (h _) (h _) = ringOut (g.descend (h _) (h _)) a := by
  induction a with
  | nil => rw [ringOut,Sat.descend_zero,ringOut]
  | cons _ _ ih =>
    rw [ringOut,Sat.descend_add,seq_des,ih,Sat.descend_zsmul,Sat.descend_id,← ringOut]

theorem sensor (qF : Quote (jump V x f) F d)
    (qE : Quote (east V x y f U) E d')
    (qG : Quote (west V x y f W) G d'')
    (ne : x ≠ y) (away : f.p ≠ ℓ) (good : V.obj.GoodAt f.p)
    (pin : S.Killed ps (STw.ordPin ℓ x (WKey.duration (.finite f.p) f.a)))
    (edge : S.Killed ps (edgeCut x y f.E))
    {a} (m : Matches V.obj f.p f.n a) :
    ringOut (seq F (seq E G)) a = 0 := by
  apply test_matched (f:=f) (reads _ ℓ S.n good away) ne pin (by simpa)
  intro qs hq e he g hg k r ee gg ke kg
  rw [ring_des,seq_des,seq_des]
  have red : Ratio.Lit S qs x y f.p f.a e :=
    ⟨ne, away, Ratio.compact_smaller f.compact_E.transpose he, ke, pin.res hq⟩
  have blue : Ratio.Lit S qs x y f.p f.a (revCut g) :=
    ⟨ne, away, (Ratio.compact_smaller f.compact_G hg).transpose, by simpa, pin.res hq⟩
  have jump := jump_prints (qF.res hq) red
  have east := east_prints (qE.res hq) red he ee
  have west := west_prints (qG.res hq) blue hg gg
  apply ((jump.seq (east.seq west)).ringOut a).zero red
  rw [mul_one, Units.val_mul,mul_assoc,Units.inv_mul,mul_one]
  exact stops _ _ _ away m k

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall.Wheel
