module

import OAI.NumberTheory.Langlands.AcReassociation
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Display.Make.Dressing
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Display.Make.Voicing
import OAI.NumberTheory.Langlands.Wires.RunningPeriod
import OAI.NumberTheory.Langlands.Stored.Active
public import OAI.NumberTheory.Langlands.Active.ActiveMore

/-!
Voice from a fixed-center slot. Padded reading via left whiskering.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Display.Make

open scoped Ac
open Cloud Wires

open Filter
open scoped Topology
variable [Serre.Available.{0}] [Brew]
variable {B : Cloud} [B.Central] {D : DiskChart} {P : Pod B D} {a : Band D}
variable {J : Type} {V : UFrame J} {S : Slots B D V} (l : S.Valid P)

local notation "H" => V.brew fun _ => B
local notation "W" => Cloud.W H
local notation "G" => V.bconst B
local notation "E" => (V.bdiag B)
local notation "M" => (Wires.wire W)
local notation "ac" => Running.active (Cloud.R H)
local notation "wr" => Active.wr ac
local notation "wl" => Active.wl ac

structure Reed (a : Band D) where
  z : a.End
  t : ℝ
  pos : 0 < t

namespace Reed
variable (p : Reed a) {X Y : B.N} {d : ℝ}
local notation "Tp" => S.T p.t
local notation "center" p => Wave.fixed (I := J) (D := D) (Reed.z p)
local notation "e" => S.eval a.c (center p) p.t

omit [Serre.Available] [Brew] in
lemma fits : (center p).Fits a.c :=
  Wave.fits_fixed a.pos p.z.2.1

include l in
lemma acts : S.Acts P a.c (center p) p.t := l.acts p.fits p.pos

variable (B V) in
@[instance_reducible]
def row (T : (H).N) : AF B.N (H).N := (G).toAF.seq (tLeft T)

def read : Reading P H (row B V Tp) where
  mat t := e t.atPt
  mat_seq t u := (p.acts l).eval_seq t.poly u.poly
  mat_add t u := (p.acts l).eval_add t.poly u.poly
  mat_neu f := by
    refine ((p.acts l).eval_const (B.W.wire.map f)).trans ?_
    rw [Emb.mat_wire, Active.wl_passive]
    rfl
  mat_sc r X := by
    refine ((p.acts l).eval_const (B.W.scalar r X)).trans ?_
    rw [V.bdiag_central B r X, Dress.scalar_wl]
    rfl

lemma voice : Voice a (p.read l) p.t where
  nn := p.pos.le
  upper d m := by
    rw [dew_gauss a l.law]
    exact l.upper p.fits p.pos d m.poly
  lower d m b hb := by
    obtain ⟨n,hn⟩ := m.poly
    apply le_trans _ (l.lower a.pos p.z.2.1 p.pos d hn)
    apply mul_le_mul_of_nonneg_left _ p.pos.le
    have pos : (0 : ℝ) < (D.patch n).card := by
      exact_mod_cast Finset.card_pos.mpr ⟨_,D.one_mem n⟩
    rw [DiskChart.mean, le_div_iff₀ pos, mul_comm, ← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun g _ => ?_
    exact hb ⟨_,D.rot_val g p.z ▸ p.z.2⟩

variable (K : (V.brew fun _ => B).N)
local notation "aX" => tAssoc K Tp
local notation "big" => K ⊗ₒ Tp

def padMat (m : Ink P X Y) : (W).Mat (big ⊗ₒ G X) (big ⊗ₒ G Y) :=
  (M).map (aX _).hom ≫ₐ wl K ((p.read l).mat m) ≫ₐ (M).map (aX _).inv

lemma padMat_const (f : B.W.Mat X Y) :
    p.padMat l K (.const f) = wl big ((E).mat f) := by
  have h : (p.read l).mat (.const f) = _ := (p.acts l).eval_const f
  rw [padMat, h, ← Mor.seq_assoc, ← Active.wl_assoc, Mor.seq_assoc,
    ← AF.map_seq]
  erw [IsoA.hom_inv, AF.map_aid, Mor.seq_aid]

lemma padMat_comp (m : Ink P X Y) :
    p.padMat l K m ≫ₐ (M).map (aX _).hom =
    (M).map (aX _).hom ≫ₐ wl K ((p.read l).mat m) := by
  rw [padMat, Mor.seq_assoc, Mor.seq_assoc, ← AF.map_seq,
    IsoA.inv_hom, AF.map_aid, Mor.seq_aid]

def pad : Reading P H (row B V big) where
  mat t := p.padMat l K t
  mat_seq t u := by
    rw [padMat, Reading.mat_seq, Active.wl_seq]
    conv_rhs => rhs; rw [padMat]
    rw [← Mor.seq_assoc (p.padMat l K t), padMat_comp, Mor.seq_assoc, Mor.seq_assoc]
  mat_add t u := by
    unfold padMat
    rw [Reading.mat_add, Active.wl_add, Mor.add_seq, Mor.seq_add]
  mat_neu f := by
    rw [Ink.neu, padMat_const, Emb.mat_wire, Active.wl_passive]
    rfl
  mat_sc r X := by
    rw [Ink.sc, padMat_const, V.bdiag_central B r X, Dress.scalar_wl]
    rfl

lemma price (m : Ink P X Y) (d : ℝ) :
    rk ((p.pad l K).co d m).range = (W).rank K * rk ((p.read l).co d m).range := by
  change (len _).rk ((W).coeff (p.padMat l K m) d) = _
  rw [padMat, coeff_seq, coeff_seq, coeff_wire, coeff_wire, Length.rk_epic_seq, Length.rk_seq_monic]
  · exact (H).R.crk_wl d K _
  · exact (((W).eval d).iso _).inv_monic
  · exact (((W).eval d).iso _).hom_epic

include l in
lemma weight : (W).rank big = (W).rank K * p.t := by
  rw [(H).R.rank_tensor, l.rank p.pos]

lemma pad_voice : Voice a (p.pad l K) ((W).rank big) where
  nn := (W).rank_nonneg _
  lower d m b hb := by
    rw [weight (l := l), price, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((p.voice l).lower _ _ _ hb) ((W).rank_nonneg _)
  upper d m := by
    rw [weight (l := l), price, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((p.voice l).upper ..) ((W).rank_nonneg _)

local notation "α" K:arg T:arg X:arg => AF.map M (IsoA.hom (tAssoc K T X))

lemma padMat_wr (m : Ink P X Y) (Z : B.N) :
    wr (p.padMat l K m) (G Z) ≫ₐ α big (G Y) (G Z) =
      α big (G X) (G Z) ≫ₐ p.padMat l K ((Stencil.right P Z).ink m) := by
  have pent (x : B.N) :
      α big (G x) (G Z) ≫ₐ α K Tp (G (x ⊗ₒ Z)) =
        wr (α K Tp (G x)) (G Z) ≫ₐ α K (Tp ⊗ₒ G x) (G Z) ≫ₐ
          wl K (α Tp (G x) (G Z)) := by
    rw [Active.wr_passive, Active.wl_passive, ← AF.map_seq, ← AF.map_seq, ← AF.map_seq]
    exact congrArg _ (tPentagon K Tp (G x) (G Z)).symm
  have h :
      wr ((p.read l).mat m) (G Z) ≫ₐ α Tp (G Y) (G Z) =
        α Tp (G X) (G Z) ≫ₐ (p.read l).mat ((Stencil.right P Z).ink m) :=
    ((p.acts l).eval_wr m.poly Z).symm
  apply ((M).map_isIso (aX (G (Y ⊗ₒ Z))).hom_isIso).cancel_right.mp
  rw [Mor.seq_assoc, pent, ← raₐ% (ac).wr_seq, padMat_comp, raₐ% (ac).wr_seq]
  erw [raₐ% (ac).w_assoc, ← Active.wl_seq, h, Active.wl_seq, ← raₐ% pent,
    Mor.seq_assoc, padMat_comp]
  rfl

local notation "traceM" g:arg => V.cls (fun _ => g)
local notation "move" => Stored.move (Running.stored (Cloud.R H))

lemma padMat_move (m : Ink P X Y) (g : B.S.Move) :
    move (traceM g) (p.padMat l K m) =
      p.padMat l K ((Stencil.move P g).ink m) := by
  have h : move (traceM g) ((p.read l).mat m) =
      (p.read l).mat ((Stencil.move P g).ink m) :=
    ((p.acts l).eval_move m.poly g).symm
  rw [padMat, Stored.move_seq, Stored.move_passive, Stored.move_seq, Stored.move_wl,
    Stored.move_passive, h, padMat]
  rfl

variable [ExtensionKit.{0,0}]

lemma cyl_pad (f : Form P X d) (Z : B.N) :
    (f.cyl Z).val (p.pad l K) =
      (((W).eval d).map (tAssoc big (G X) (G Z)).hom).push
        ((H).R.cyl (G Z) (f.val (p.pad l K))) :=
  (Stencil.right P Z).dressed (p.pad l K) (p.pad l K) ((H).R.whiskEx (G Z))
    (fun X => tAssoc big (G X) (G Z)) (fun m => p.padMat_wr l K m Z) f

lemma move_pad (f : Form P X d) (g : B.S.Move) :
    (f.move g).val (p.pad l K) = (H).R.moveSb (traceM g) (f.val (p.pad l K)) := by
  refine ((Stencil.move P g).dressed (p.pad l K) (p.pad l K)
    ((H).R.moveEx (traceM g)) (fun _ => IsoA.refl _) ?_ f).trans ?_
  · intro X Y m
    change _ ≫ₐ (M).map (aid _) = (M).map (aid _) ≫ₐ _
    rw [AF.map_aid, Mor.seq_aid, AF.map_aid, Mor.aid_seq]
    exact p.padMat_move l K m g
  · change (((W).eval d).map (aid _)).push _ = _
    rw [AF.map_aid, Mor.aid_push]
    rfl

lemma val_pad (f : Form P X d) :
    f.val (p.pad l K) =
      (((W).eval d).map (aX (G X)).inv).push
        ((Dress.left H K).sub (f.val (p.read l))) := by
  let s : Stencil P (.id _) := ⟨fun m => m⟩
  refine s.dressed (p.read l) (p.pad l K) (Dress.left H K)
    (fun x => (aX (G x)).symm) ?_ f
  intro X Y m
  change _ = (M).map (aX (G X)).inv ≫ₐ p.padMat l K m
  rw [padMat, ← Mor.seq_assoc, ← AF.map_seq, IsoA.inv_hom, AF.map_aid, Mor.aid_seq]
  rfl

end Reed
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Display.Make
