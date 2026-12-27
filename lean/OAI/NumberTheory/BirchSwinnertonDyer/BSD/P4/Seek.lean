module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Lens
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Channel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Recite
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pin.Perform
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plume
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Rudder

/-!
# From lens to slot

Evaluates a pupil column on a bare slot imposing the edge, with fee at the
root. In white coordinates this is just the named scalar operators. This
description gives the needed formulas on the actual morphisms in the
sensor.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.Sense
open _root_.CategoryTheory CategoryTheory P3 P2 SharedCat LegTwist Surf

variable {R : Realization} [R.World] {p : Nat.Primes} {I : Type}
variable [Finite I] [LinearOrder I] {S : Sense R p I}
variable {x y : I} {E E' : Cut Seam} {f : NNReal}
variable {ps qs : List (Cut (SBase p I))} {t u z : SBase p I}

namespace Channel

variable (b : S.Channel x y E ps) (A : Primary) (c : ℝ)
variable (h : t + (physPin p x f).val ≤ u)
variable (v : A.obj.ι → S.Pupil x y E f)

/-- Matrix column with the prescribed entries in white coordinates. -/
def watch :
    (S.slot 1 (shallow ps)).obj (plain t) ⟶
      (S.slot (A.printAt x c) (shallow ps)).obj (plain u) :=
  (S.tuft A c b.left u).lift fun i =>
    (S.lagoonAt ps t).inv ≫ (Pupil.op b.wade (v i)).app t u h

@[reassoc] lemma watch_tuft (i) :
    b.watch A c h v ≫ (S.tuft A c b.left u).π i =
      (S.lagoonAt ps t).inv ≫ (Pupil.op b.wade (v i)).app t u h :=
  Parts.lift_π ..

lemma watch_add (w) :
    b.watch A c h (v + w) = b.watch A c h v + b.watch A c h w := by
  refine (S.tuft A c b.left u).π_ext fun i => ?_
  rw [watch_tuft,Preadditive.add_comp,watch_tuft,watch_tuft,
    Pi.add_apply,map_add,Sat.add_app,Preadditive.comp_add]

lemma watch_dark {k} (d : S.Flood (shallow ps) x k)
    (hv : ∀ i, v i ∈ Pupil.darkCone k) :
    b.watch A c h v = 0 := by
  refine (S.tuft A c b.left u).π_ext fun i => ?_
  rw [watch_tuft,hv i b.wade d.pond]
  simp

lemma watch_cast (v) (l : plain t ≤ (plain u : STw p I)) :
    b.watch A c h (S.castP x y E f ∘ v) =
      (S.feather A c b.left v).app (plain t) ≫
        (S.slot _ _).map (homOfLE l) := by
  refine (S.tuft A c b.left u).π_ext fun i => ?_
  rw [watch_tuft,Function.comp_apply,op_castP,Category.assoc,map_tuft_π,feather_tuft_assoc]
  rfl

lemma watch_go
    (d : S.Channel x y E' qs) (l : E' ≤ E)
    (k : S.Step (shallow ps) (plain u) (shallow qs) (plain z))
    (r : S.Restr (shallow ps) (shallow qs))
    (h' : t + (physPin p x f).val ≤ z) :
    b.watch A c h v ≫ k.hom _ =
      (S.res 1 r).app (plain t) ≫ d.watch A c h' (Pupil.see l ∘ v) := by
  refine (S.tuft A c d.left z).π_ext fun i => ?_
  rw [k.hom_res_map r,Category.assoc,Category.assoc,Category.assoc,
    map_tuft_π, S.res_tuft_π_assoc _ _ b.left,
    watch_tuft_assoc,watch_tuft,res_lagoon_inv_assoc,Pupil.op_res_assoc,
    Sat.post]
  rfl

variable {i j : I}

/-- Watch, preceded by the assignment from the empty slot, and
allowing for a root axis equality on the target. -/
def seek (e : x = i) :
    (S.slot 1 []).obj (plain t) ⟶
      (S.slot (A.printAt i c) (shallow ps)).obj (plain u) :=
  e ▸ (((S.restr_nil _).step le_rfl).hom 1 ≫ b.watch A c h v)

lemma seek_add (w) (e : x = i) :
    b.seek A c h (v + w) e = b.seek A c h v e + b.seek A c h w e := by
  subst i
  simp only [seek,watch_add,Preadditive.comp_add]

lemma seek_dark (e : x = i) {k} (d : S.Flood (shallow ps) x k)
    (hv : ∀ i, v i ∈ Pupil.darkCone k) :
    b.seek A c h v e = 0 := by
  subst i
  simp only [seek,b.watch_dark A c h v d hv,Limits.comp_zero]

lemma seek_write (d : S.Channel x y E' qs) (l : E' ≤ E)
    (k : S.Step (shallow ps) (plain u) (shallow qs) (plain z))
    (r : S.Restr (shallow ps) (shallow qs))
    (h' : t + (physPin p x f).val ≤ z) (e : x = i) (w : x = j) :
    b.seek A c h v e ≫ k.write (congrArg (fun s => A.printAt s c) (e.symm.trans w)) =
      d.seek A c h' (Pupil.see l ∘ v) w := by
  subst i j
  dsimp only [seek,Step.write]
  rw [Category.assoc,b.watch_go A c h v d l k r h',← (r.step le_rfl).hom_res,
    Step.hom_comp_assoc]

lemma seek_cast (e : z = t) (k : S.Step [] (plain t) (shallow ps) (plain z))
    (m : S.Step (shallow ps) (plain z) (shallow ps) (plain u)) (v) :
    (k.hom 1 ≫ (S.feather A c b.left v).app (plain z)) ≫ m.hom _ =
      b.seek A c h (S.castP x y E f ∘ v) rfl := by
  subst z
  dsimp only [seek]
  rw [b.watch_cast A c h v m.le,m.hom_map,Category.assoc]

lemma walks_agree {ι : Type} [Fintype ι] [DecidableEq ι]
    {j : Job p ι} {P Q}
    (r : S.Walk x y E ps j P) (s : S.Walk x y E' ps j Q)
    (l : E' ≤ E) (h : t + P.val ≤ u) (k : t + Q.val ≤ u) (i a) :
    (S.walk x y E ps j P i a).app t u h =
      (S.walk x y E' ps j Q i a).app t u k := by
  let D : Cut (SBase p I) := ⟨u - t, sub_nonneg.mpr ((le_add_of_nonneg_right P.2).trans h)⟩
  have pD : P ≤ D := le_sub_comm.mp (le_sub_iff_add_le.mpr h)
  have qD : Q ≤ D := le_sub_comm.mp (le_sub_iff_add_le.mpr k)
  have d : t + D.val ≤ u := (add_sub_cancel ..).le
  rw [← Sat.relax_app _ (show P.val ≤ D.val from pD) t u d,
    ← Sat.relax_app _ (show Q.val ≤ D.val from qD) t u d,
    r.walk_relax pD, s.walk_relax qD, (r.raise pD).walk_restrict l s.seam]

variable {d : ℝ} {P : Pole}
variable (wind : Wind x y E (A.obj.localRep p) c d f)
variable (l : E' ≤ E) (hf : Forward E'.val c d)
variable (fee : Pays A E'.val true P)
variable (kill : S.Killed (shallow ps) (edgeCut x y E'))

include l hf fee kill

lemma watch_sail (v)
    (paid : plain t + STw.ofTT p (WAtom.tran A x y c d E' true P).cost ≤ plain u) :
    (S.feather A d b.right v).app (plain t) ≫
      ((WAtom.tran A x y c d E' true P).eval S (shallow ps)).app _ _ paid =
        b.watch A c h (S.sail wind v) := by
  refine (S.tuft A c b.left u).π_ext fun i => ?_
  rw [watch_tuft,op_sail,Category.assoc]
  refine feather_voyage b.left b.right h _ (fun i k => ?_) v i
  rw [S.tuft_tran b.left b.right wind.ne hf fee kill]
  exact (walks_agree (b.wade.walk wind)
    (S.go_walk wind.ne hf fee kill b.left b.right) l _ _ i k).symm

lemma seek_sail
    (m : S.Moored (shallow qs) y) (e : z = t)
    (k : S.Step [] (plain t) (shallow qs) (plain z))
    (r : S.Restr (shallow qs) (shallow ps))
    (paid : plain z + STw.ofTT p (WAtom.tran A x y c d E' true P).cost ≤ plain u) (v) :
    (k.hom 1 ≫ (S.feather A d m v).app (plain z)) ≫
      ((S.res (A.printAt y d) r).app (plain z) ≫
        ((WAtom.tran A x y c d E' true P).eval S (shallow ps)).app _ _ paid) =
      b.seek A c h (S.sail wind v) rfl := by
  subst z
  have step :
      (S.feather A d m v).app (plain t) ≫ (S.res _ r).app (plain t) =
        (r.step le_rfl).hom 1 ≫ (S.feather A d b.right v).app (plain t) := by
    rw [Step.hom_res]
    exact NatTrans.congr_app (S.res_feather A d m r v).symm _
  rw [Category.assoc,← Category.assoc ((S.feather A d m v).app _),step,Category.assoc,
    b.watch_sail A c h wind l hf fee kill, Step.hom_comp_assoc]
  rfl

end Channel
end BSD.P4.Sense

namespace BSD.P4.Pin.Tape
open _root_.CategoryTheory CategoryTheory P3 P2 SharedCat LegTwist Sense

variable {α I : Type} {R : Realization} [R.World] {bu : Log.Budget α}
variable {B : α → AxBlock ℝ I} [Finite I] [LinearOrder I]
variable {s : Sonde R bu B}
variable {t u z : SBase s.p I}
variable {x y i j : I} {E E' : Cut Seam} {f : NNReal}
variable {ps qs : List (Cut (SBase s.p I))} {A : Primary} {c : ℝ}
variable {X Y Z : R.sat.RAb}

abbrev QuerySource (s : Sonde R bu B) (t : SBase s.p I) (Z) :=
  Tape s ((s.sense.slot 1 []).obj (plain t)) Z

abbrev QueryTarget (s : Sonde R bu B) (A : Primary) (c : ℝ) (i ps u X) :=
  Tape s ((s.sense.slot (A.printAt i c) (shallow ps)).obj (plain u)) X

/-- Confirmation of address and fee. -/
structure Aims (_ : QuerySource s t Z) (_ : QueryTarget s A c i ps u X)
    (x y : I) (E : Cut Seam) (f : NNReal) : Prop where
  field : s.sense.Channel x y E ps
  paid : t + (physPin s.p x f).val ≤ u
  root : x = i

namespace Aims
variable {r : QuerySource s t Z} {q : QueryTarget s A c i ps u X}

def runAt (b : Aims r q x y E f)
    (v : A.obj.ι → s.sense.Pupil x y E f) : Z ⟶ X :=
  r.run q (b.field.seek A c b.paid v b.root)

section
variable (b : Aims r q x y E f)

lemma runAt_add (v w) :
    b.runAt (v + w) = b.runAt v + b.runAt w := by
  rw [runAt,runAt,runAt, Channel.seek_add,run_add]

lemma runAt_dark {k} (d : s.sense.Flood (shallow ps) x k)
    (v) (hv : ∀ i, v i ∈ Pupil.darkCone k) :
    b.runAt v = 0 := by
  rw [runAt, Channel.seek_dark _ _ _ _ _ _ d hv,run_zero]

variable {p : QueryTarget s A c j qs z Y}

lemma runAt_see (e : Aims r p x y E' f) (l : E' ≤ E) {g} (a : q.Recites p g)
    (k : s.sense.Restr (shallow ps) (shallow qs)) (v) :
    b.runAt v ≫ g = e.runAt (Pupil.see l ∘ v) := by
  rw [runAt,runAt,← show _ = g from a.says, ← run_comp]
  exact congrArg (r.run p)
    (b.field.seek_write A c b.paid v e.field l a.step k e.paid b.root e.root)

lemma runAt_go (e : Aims r p x y E f) {g} (a : q.Recites p g)
    (k : s.sense.Restr (shallow ps) (shallow qs)) (v) :
    b.runAt v ≫ g = e.runAt v :=
  b.runAt_see e le_rfl a k v

end

variable (b : Aims r q i y E f)

lemma runAt_cast
    {p : QueryTarget s A c i ps z Y}
    {g h} (a : p.Recites q g)
    (e : z = t)
    (k : s.sense.Step [] (plain t) (shallow ps) (plain z))
    (v)
    (pulse : r.Says p
      (k.hom 1 ≫ (s.sense.feather A c b.field.left v).app (plain z)) h) :
    h ≫ g = b.runAt (s.sense.castP i y E f ∘ v) :=
  (pulse.comp a.says).unique (r.says_run q _)
    (b.field.seek_cast A c b.paid e k a.step v)

lemma runAt_sail {d : ℝ} {P : Pole}
    {p : QueryTarget s A d y qs z Y}
    (wind : Wind i y E (A.obj.localRep s.p) c d f)
    (l : E' ≤ E)
    (hf : Forward E'.val c d)
    (fee : Pays A E'.val true P)
    (kill : s.sense.Killed (shallow ps) (edgeCut i y E'))
    {g h} (a : p.Performs q (WAtom.tran A i y c d E' true P).op g)
    (e : z = t)
    (k : s.sense.Step [] (plain t) (shallow qs) (plain z))
    (m : s.sense.Moored (shallow qs) y)
    (v)
    (pulse : r.Says p (k.hom 1 ≫ (s.sense.feather A d m v).app (plain z)) h) :
    h ≫ g = b.runAt (s.sense.sail wind v) :=
  (pulse.comp a.says).unique (r.says_run q _)
    (b.field.seek_sail A c b.paid wind l hf fee kill m e k a.restr a.fee v)

end Aims
end BSD.P4.Pin.Tape

end OAI.NumberTheory.BirchSwinnertonDyer
