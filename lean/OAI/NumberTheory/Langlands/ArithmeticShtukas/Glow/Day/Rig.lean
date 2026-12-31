module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow.Mast
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow.Day.Vessel
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Fork

/-!
# Rigging the spare

A mast on the spare vessel. At packet level, both paid and
after flattening, its arrows have the expected literal representatives.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow.Day

open DG _root_.CategoryTheory LatticeModifications Cube PIT Peak Wall Emission Supply

variable {I : Type} {A : Ac.{0}} [Tensor A] {T : Theme I} {x : Years A T}
  {r : Roster} {S : Wall.Shape r} [Serre.Available.{0}]
  {d : Day S x} {p q : Pass x}

abbrev tester (d : Day S x) (p : Pass x) := (d.ed p).program.test

namespace Vessel

open Edict

variable {n : ℕ} {w : Col → ℚ} {a : d.Q.Yaw}
    (v : d.Vessel p q n w a)

abbrev sail := v.runs.cube

abbrev tether : (d.berth p q).Packet ⥤ d.Pack q ⥤ d.Pack p :=
  v.twin.fork.tensor v.twin.lhs.basic

@[instance_reducible]
def mast : Mast n (d.tester q) (d.tester p) where
  rise := v.sail ⋙ v.tether
  add s := inferInstanceAs (((v.twin.fork.tensor v.twin.lhs.basic).obj (v.sail.obj s))).Additive
  preserves s _ h :=
    (v.twin.fork.tiled v.twin.lhs.basic (v.sail.obj s)).null
      ((d.tester q).null_of_rel h)
  free X := by
    have u := (d.berth p q).program.test.null_of_rel (v.tile.rel v.runs)

    have z := v.twin.fork.flip_null v.twin.lhs.basic X u
    rw [map_tot] at z
    exact z

abbrev wind (s : Vtx n) : d.Pack q ⥤ d.Pack p :=
  v.mast.rise.obj s

variable {s t : Vtx n}

lemma line_wind {X Y : d.Pack q} {f : X ⟶ Y} {b} (h : Line f b) (s) :
    Line ((v.wind s).map f) (b.wl (v.g s).box) where
  go := by
    apply Program.Go.wl
    · exact (v.twin.fork.snd.inc.obj X).ok
    · exact (v.twin.fork.snd.inc.obj Y).ok
    · exact (v.twin.fork.fst.inc.obj (v.sail.obj s)).ok
    · exact v.twin.fork.snd.enlarges.go h.go
  arrow := by
    rw [h.arrow]
    exact v.twin.fork.tensor_arrow v.twin.lhs.basic (v.sail.obj s) X h.go

lemma line_hoist (f : s ⟶ t) (X : d.Pack q) :
    Line ((v.mast.rise.map f).app X) ((v.mx (Cube.le f)).wr X.val.box) where
  go :=
    go_wr v.twin.lhs.basic
      (v.twin.fork.separate.compatible (v.sail.obj s) X)
      (v.twin.fork.separate.compatible (v.sail.obj t) X)
      (v.twin.fork.fst.enlarges.go (v.runs.go _))
  arrow := v.twin.fork.flip_arrow v.twin.lhs.basic (v.sail.obj s) X (v.runs.go _)

variable (k : Spar (d.ed q))

abbrev tack (r : ℚ) (s : Vtx n) : d.Pack q ⥤ d.Pack p :=
  v.mast.heel k.warp r s

abbrev step {r : ℚ} (h : 0 ≤ r) (f : s ⟶ t) :
    v.tack k r s ⟶ v.tack k r t :=
  v.mast.bend k.warp h f

lemma line_tack {X Y : d.Pack q} {f : X ⟶ Y} {b} (h : Line f b) (r s) :
    Line ((v.tack k r s).map f) (b.wl (v.g s).box) :=
  v.line_wind (h.wind k.air _) s

variable {r : ℚ}

lemma line_step (h : 0 ≤ r) (f : s ⟶ t) (X : d.Pack q) :
    Line ((v.step k h f).app X) ((v.mx (Cube.le f)).wr X.val.box) := by
  have l := (v.line_wind (k.line (pay_mono f h) X) s).comp (v.line_hoist f _)
  erw [MX.wl_id, MX.id_seq] at l
  exact l

lemma tag (ha : k.fee r = a) (s : Vtx n) (X : d.Pack q) :
    ((v.tack k r s).obj X).val.tag = ((v.g s).sheet 0).tag + X.val.tag := by
  have fee : k.fee (pay s r) = level s • a := by
    rw [pay,← nsmul_eq_mul,map_nsmul,ha]
  apply Entry.ext
  · exact congrArg (_ + ·) (add_zero _)
  · exact congrArg (_ + ·) (add_zero _)
  · change level s • a + (X.val.tag.yaw + -k.fee (pay s r)) = 0 + _
    rw [fee, add_left_comm,add_neg_cancel,add_zero,zero_add]


end Vessel

open Shuttle
open scoped Ac

omit [Serre.Available] in
private lemma copy {B : Bench} {H} (e : B.Eye H) (R : Graded B.N PIT.Grade) (x : B.N)
    {g} (h : 0 = g) :
    Car.mk (e.map ((Car.pure R B.A (aid (B.F x))).regrade h).arr) =
      (Car.pure R e.active (aid (e.eval x))).regrade h := by
  cases h
  simp [Car.pure,Car.regrade]

def calm (y : d.Seed p) : d.Air p y y :=
  ⟨Shoot.id _ _, .of_forall fun _ => le_rfl,
    .of_forall fun _ => supports_id .., .of_forall fun _ => trivial⟩

abbrev drift {y z : d.Seed p} (f : d.Air p y z) : y ⟶ z :=
  catchEdge y z f

lemma still (y : d.Seed p) : drift (calm y) = 𝟙 y := by
  apply Yard.year_ext
  filter_upwards [yearCatch (a := y) (b := y) (calm y),Yard.year_id y] with i h k
  exact h.trans ((copy ..).trans k.symm)

abbrev wx (y : d.Seed p) (X : d.Pack p) :=
  (d.kiosk p).wx (d.active p) y X

def Turn {y z : d.Seed p} {X Y : d.Pack p} (u : y ⟶ z) (f : X ⟶ Y)
    (g : Tape d.M (wx y X).box (wx z Y).box) :=
  ∃ k l, drift k = u ∧ Edict.Line f l ∧
    pair _ k.shoot.tape (l.tape (d.kiosk p).mask) = g


open Rees

lemma Turn.presents {y z : d.Seed p} {X Y : d.Pack p} {u : y ⟶ z} {f : X ⟶ Y}
    {g} (h : Turn u f g) :
    Kiosk.Presents (d.active p) d.y u f (𝟙 d.static) (g.wr _) := by
  obtain ⟨k,l,rfl,v,rfl⟩ := h
  refine Or.inr ⟨k,l,MX.id _ _, ?_,v.go,v.arrow.symm,.id _,rfl,product_id ..⟩
  exact (yearCatch (a := y) (b := z) k).mono fun _ h => congrArg Car.arr h

namespace Vessel

variable {n : ℕ} {w : Col → ℚ} {a : d.Q.Yaw}
    (v : d.Vessel p q n w a) (k : Spar (d.ed q)) (e : ℚ)

/-- Permutation turning a read as a seed into a read as a packet. -/
def slip (s : Vtx n) (y : d.Seed p) (X : d.Pack q) :
    Rib (wx (v.ride s y) X).box
      (wx (v.trim y) ((v.tack k e s).obj X)).box :=
  (v.apart s y).slide _ _

lemma equal (he : k.fee e = a) (s) (y) (X) :
    (wx (v.ride s y) X).tag =
      (wx (v.trim y) ((v.tack k e s).obj X)).tag := by
  have r : ((v.ride s y).grain.sheet (0 : d.Q.Yaw)).tag =
      ((v.trim y).grain.sheet 0).tag + ((v.g s).sheet 0).tag :=
    Entry.ext rfl (funext ((v.apart s y).year)) (zero_add _).symm
  dsimp [wx,Kiosk.wx,Sheet.mul_tag]
  erw [r, v.tag k he s X, ← add_assoc, ← add_assoc]
  rfl


variable {s t : Vtx n} {y z : d.Seed p} {X Y : d.Pack q}

def Paths
    (u : v.ride s y ⟶ v.ride t z) (f : X ⟶ Y)
    (u' : v.trim y ⟶ v.trim z)
    (f' : (v.tack k e s).obj X ⟶ (v.tack k e t).obj Y) :=
  ∃ g g', Turn u f g ∧ Turn u' f' g' ∧
    (v.slip k e s y X).band.seq g' = g.seq (v.slip k e t z Y).band

lemma paths_across (s) (u : d.Air p y z) (f : X ⟶ Y) :
    v.Paths k e (drift (v.across s u)) f (drift (v.replace u)) ((v.tack k e s).map f) :=
  ⟨_,_, ⟨v.across s u,_,rfl,.rep f,rfl⟩,
    ⟨v.replace u,_,rfl,v.line_tack k (.rep f) e s,rfl⟩,
    (v.apart s y).slide_first _ (v.apart s z) (v.replace u).shoot
      (((d.ed q).program.rep f).tape _)⟩

lemma paths_step (h : 0 ≤ e) (l : s ⟶ t) (y : d.Seed p) (X) :
    v.Paths k e (drift (v.along (Cube.le l) y)) (𝟙 X)
      (𝟙 _) ((v.step k h l).app X) := by
  refine ⟨_,_,⟨_,MX.id _ _,rfl,⟨.id _,rfl⟩,rfl⟩,
    ⟨_,_,still _,v.line_step k h l X,rfl⟩,?_⟩
  rw [show (calm (v.trim y)).shoot.tape = _ from Shoot.tape_id ..]

  exact (v.apart s y).slide_second _ (v.apart t y) X.val.box (v.chute (Cube.le l))

lemma paths_packet (s : Vtx n) (y : d.Seed p) (f : X ⟶ Y) :
    v.Paths k e (𝟙 (v.ride s y)) f (𝟙 _) ((v.tack k e s).map f) := by
  refine ⟨_,_,⟨_,_,still _, .rep f,rfl⟩,
    ⟨_,_,still _, v.line_tack k (.rep f) e s,rfl⟩,?_⟩
  have id : ((v.apart s y).first (v.apart s y) (calm (v.trim y)).shoot).tape =
      (calm (v.ride s y)).shoot.tape := by
    dsimp only [calm]
    rw [Apart.first,Tape.shoot_tape,Shoot.tape_id,Shoot.tape_id,Tape.wr_id,
      Tape.id_seq,Rib.band_rewind]
    rfl
  rw [← id]
  exact (v.apart s y).slide_first _ (v.apart s y) (calm (v.trim y)).shoot
    (((d.ed q).program.rep f).tape _)

end Vessel
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow.Day
