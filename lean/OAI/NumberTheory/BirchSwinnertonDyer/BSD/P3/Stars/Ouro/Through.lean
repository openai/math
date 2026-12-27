module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.ReadThread
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Station
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Ouro.WindTest
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Ouro.WindRail
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Realize

/-!
# A precisely read self join is gusty
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Ouro

open _root_.CategoryTheory CategoryTheory Limits SharedCat Mix

universe v
variable {ι G : Type} [Group G] [LinearOrder ι]
variable {p : Aster ι G → Prop} {b : Base ι G} {ℓ : ℝ} {bw : ι → ℝ}
variable {C : Type*} [Category.{v} C]

/-- Copy pure target to pure source. -/
def copy {A : Sample p} {j : Join A A} {X : Subtype p ⥤ C} (R : j.View X) :
    targetDiag R.diagram ⟶ sourceDiag R.diagram :=
  R.targetIso.hom ≫ R.sourceIso.inv

def fixed {A : Subtype p} {J} (t : Tape A J) :
    Tape (p:=Fixed p A.val.root) ⟨A.val,A.property,rfl⟩ J :=
  { t with
    good_piece := fun i s h => ⟨t.good_piece i s h,rfl⟩
    good_overlap := fun i s h => ⟨t.good_overlap i s h,rfl⟩ }

variable [Preadditive C] [FDel C]
variable {A : Sample p} {j : Join A A} {X : Subtype p ⥤ C} {R : j.View X}
variable (hp : Habitat b p) (h : FastPlacid X) (k : ∀ x, (R.read x).Precise)
include hp h k

lemma del {x y} (f : x ⟶ y) {d}
    (e : Thread.Delay d (j.art x) (j.art y)) :
    Del d (R.diagram.map f) :=
  Reading.del_res hp h (k x) (k y) (j.mono f.le) e

lemma quick (a) ⦃s t⦄ (f : s ⟶ t) :
    Del 0 ((rowDiag R.diagram a).map f) := by
  refine del hp h k (homOfLE ((row A.block a).monotone f.le)) ?_
  rw [j.art_row,j.art_row]
  intro _ _
  rw [Tape.thread_root,Tape.thread_root, sub_self]

lemma copy_del (a) :
    Del 0 ((copy R).app a) := by
  change Del 0 (R.targetIso.hom.app a ≫ R.sourceIso.inv.app a)
  apply Del.zero_comp
  · rw [R.targetIso_app]
    apply Reading.del_proj hp h (k _)
    intro _ _
    rw [j.art_target]
    exact (sub_self _).ge
  · apply Reading.del_res hp h (Reading.precise_const ..) (k _) (j.art_source a).ge
    rw [j.art_source]
    exact fun _ _ => (sub_self _).ge

omit hp h in
lemma precise_row (a) (s) : (R.onRow a s).Precise :=
  Reading.precise_adjust (k _) _

/-- Leg system for a row inside fast. -/
def legs (a) : ((fixed (j.tape a)).eval (h.timed.fixed _)).Legs
    (Fast.lift _ (quick hp h k a)) where
  π i := Fast.liftNatTrans ((R.legs a).π i) (fun s => (precise_row k a s).fast i)
  eq i := NatTrans.ext (funext fun s =>
    Fast.Hom.ext (((R.legs a).app s).eq i))

lemma core (a) (s) : Rail.Core ((legs hp h k a).app s) :=
  fast_core _ (R.core a s) (precise_row k a s)

omit h
attribute [local instance] Abelian.hasFiniteBiproducts
variable [HasFastSums C]

lemma gust (hf : Fast13 X ℓ bw)
    (l : j.Large ℓ bw)
    {r H B : ℝ} (g : A.test.val.Bounded r H)
    (e : j.Forward B) :
    Gust (copy R) r B where
  copy := copy_del hp hf.fastPlacid k
  target _ _ ne f := del hp hf.fastPlacid k f (j.delay_target g f.le ne)
  leap _ _ eq ne f := del hp hf.fastPlacid k f (e f.le eq ne)
  quick := quick hp hf.fastPlacid k
  test a F _ i hi := by
    let t := fixed (j.tape a)
    have h := hf.fixed (A.stars.obj a).val.root
    have ac := (h.map F).tests13.insert
    exact core_test _ (core hp hf.fastPlacid k a)
      (fun s i => h.split (homOfLE (t.right i s.val s.property)) rfl rfl) F _ _
      (fun i => ac (t.piece i) ((l a).piece i) _ hi)
      (fun i => ac (t.overlap i) ((l a).overlap i) _ (by omega))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Ouro
