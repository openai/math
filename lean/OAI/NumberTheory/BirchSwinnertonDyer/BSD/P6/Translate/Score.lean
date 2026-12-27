module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Translate.Pane


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits SharedCat Log P2 P3.Vol P4 BSD.Bound

namespace P6.Translate

set_option maxHeartbeats 30000
open Divide

open WX.Paint

/-! ## Reading meromorphic scores -/

section
variable {C : Context} {W : WX C}
variable {x y z : W.α → Wrd W.I} {ps qs : List (Cut W.T)}
variable {B : W.Probe → WBoard W.I}
variable {f g : ∀ i, WOp (x i) (y i)}
variable {a b : Tent0 W x ps y ps}

def Reads (B : W.Probe → WBoard W.I)
    (a : Tent0 W x ps y ps) (f : ∀ i, WOp (x i) (y i)) : Prop :=
  ∃ t, Mer.Fee W.punct t ∧ ∃ h : Sat (origin W x ps) (origin W y ps) t,
    Mer.ofSat _ h = a ∧
      ∀ s, W.station.Shows s (B s).Fits h ((f s.i).testMat s.p s.n)

namespace Reads

lemma desc {k t} (hf : W.station.Works k t f) (hg : W.station.Has qs t f)
    (hx : W.station.Slot ps x) (hy : W.station.Slot ps y)
    (r : W.station.Restr qs ps)
    (ht : Mer.Fee W.punct t)
    (h : ∀ s, (B s).Fits (k.key s.i)) :
    Reads B (Mer.ofSat _ ((W.station.eval qs t f).descend (hx.restr r) (hy.restr r))) f :=
  ⟨_,ht,_,rfl,fun s => (hg.shows s (by
    intro l m
    rcases hf.single _ l m with rfl|rfl|rfl
    · exact .glob
    · exact h s
    · exact .rev (h s))).descend hx hy r⟩

lemma comp {m : ∀ i, WOp (y i) (z i)} {r : Tent0 W y ps z ps}
    (ha : Reads B a f) (hr : Reads B r m) :
    Reads B (a.comp r) (fun i => (f i).comp (m i)) := by
  obtain ⟨_,l,t,rfl,u⟩ := ha
  obtain ⟨_,k,v,rfl,w⟩ := hr
  refine ⟨_,l.add k,t.comp v,Mer.ofSat_comp ..,fun s => ?_⟩
  dsimp only
  rw [funext (WOp.testMat_comp _ _ _ _)]
  exact (u s).comp (w s)

lemma ext (hx : W.station.Slot ps x) (hy : W.station.Slot ps y)
    (ha : Reads B a f) (hb : Reads B b g)
    (r : ∀ s : W.Probe, s.sense.Accurate (B s).Fits (s.cuts W.dial ps) (B s).Labels)
    (e : ∀ i p l, (f i).mat p l = (g i).mat p l) :
    a = b := by
  obtain ⟨_,l,t,rfl,u⟩ := ha
  obtain ⟨d,k,v,rfl,w⟩ := hb
  obtain ⟨q,h,le⟩ := (l.sub k).1.add_le
  have m : Mer.Fee W.punct (d+q) := k.add (.of_mem h)
  refine Mer.ofSat_eq_of_relax le (le_add_of_nonneg_right q.2)
    (m.sub l).1 (m.sub k).1 (Station.ext_shows hx hy fun s =>
      ((u s).relax le).compared ((w s).relax _) (r s) fun l _ => ?_)
  unfold WOp.testMat
  rw [e]

end Reads

lemma beam_fee (m : Lane W) : Mer.Fee W.punct m.beam.val := by
  have e : (Lane.sun W).val = (W.north.single (Ctrl.const _ (1 : ℝ))).uniform :=
    Ctrl.ext (funext fun _ => (Pole.uniform_single (.infinite ratInf) 1).trans
      (one_smul ℝ _) |>.symm)
  change Mer.Fee _ (LegTwist.unary _ (Lane.sun W).val)
  rw [e]
  exact W.fee_pole ..

end

variable {X : Stage} {A B : Spot X}
variable (e : Passage A B)

/-! ## Scores on the pane -/

namespace Flare

variable {p : B.Peep Trial.b} (f : Flare p A)

/-- Integral gauge score at the beacon. -/
abbrev lever : Tent0 (X.W Trial.b) (A.split Trial.b) p.pane (A.right Trial.b) p.pane :=
  Mer.ofSat _ (((A.coast Trial.b).lever f.a).descend
    (f.restrict (A.split_valid Trial.b)) (f.restrict ((A.atTag true).valid Trial.b)))

abbrev needle := (Mer.ofSat _ (A.fuse Trial.b p.pane)).comp f.lever

abbrev bar (j) : WOp (A.left Trial.b j) (A.right Trial.b j) :=
  (A.fork Trial.b j).comp (Coast.Meets.shipOp _ f.a j)

lemma needle_reads : Reads p.board f.needle f.bar := by
  have h := A.forkWorks Trial.b
  have g := Coast.Meets.shipWorks _ f.pulse
  exact (Reads.desc h h.has (p.solid h.src) (p.solid h.tgt)
    (X.W Trial.b).station.restr_nil .zero (fun _ => .glob)).comp
    (Reads.desc g g.has (p.solid g.src) (p.solid g.tgt) f.restr (beam_fee _) f.fits)

end Flare

namespace Passage

variable (i : Bool) (p : B.Peep Trial.b)

abbrev foil (_e : Passage A B) (i : Bool) (p : B.Peep Trial.b) :
    Tent0 (X.W Trial.b) ((A.atTag i).score Trial.b) p.pane ((B.atTag i).score Trial.b) p.pane :=
  Mer.ofSat _ ((A.rudder B Trial.b i).descend (QSlot.killed_of_subset _ p.ribs_pane)
    (QSlot.killed_of_subset _ p.ribs_pane))

lemma foil_reads : Reads p.board (e.foil i p) (A.laneOp B Trial.b i) :=
  Reads.desc (e.works Trial.b i) (e.has Trial.b i) (p.solid ((A.atTag i).valid Trial.b))
    (p.solid ((B.atTag i).valid Trial.b))
    ((X.W Trial.b).station.restr p.ribs_pane) (WX.fee_pole ..) (e.booth_fits i p)

end Passage

/-! ## Matrix computation -/

open scoped Kronecker

private abbrev ident (A : Coeff) (l : Nat.Primes) :
    Matrix A.ι A.ι ℤ_[l.val] := 1

private lemma square_matrix (V H T : Coeff) (r : Coeff.unit.tensor V ⟶ T.tensor H)
    (l : Nat.Primes) (x w y : GQ) :
    let m := r.matrix.castInt ℤ_[l.val]
    ((T.act l (y / w) ⊗ₖ ident H l) * m) * (ident .unit l ⊗ₖ V.act l (w / x)) =
    (ident T l ⊗ₖ H.act l (w / x)) * ((T.act l (y / x) ⊗ₖ ident H l) * m) := by
  intro m
  have h :
      m * (ident .unit l ⊗ₖ V.act l (w / x)) =
        (T.act l (w / x) ⊗ₖ H.act l (w / x)) * m :=
    (r.isEquivariant l (w / x)).symm
  rw [Matrix.mul_assoc, h, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
  simp only [ident, Matrix.mul_one, Matrix.one_mul, ← map_mul, div_mul_div_cancel]

namespace Setup

abbrev mainPart (X : Setup) (i : Bool) : Coeff := (X.epoch i).V.obj

abbrev socket (X : Setup) :
    Coeff.unit.tensor (X.mainPart false) ⟶ Coeff.tate.tensor (X.mainPart true) :=
  X.pinFork.hom

end Setup

namespace Flare

variable {p : B.Peep Trial.b} (i : Bool)
variable (j : ℕ) (l : Nat.Primes) (g : X.axes → GQ)

private lemma change_mat (A B : Spot X) :
    (A.changeOp B Trial.b i j).mat l g =
      (X.mainPart i).act l (g B.pivot / g A.pivot) := by
  erw [Spot.changeOp, WX.Pose.go, Spoke.mat_go]
  change (Ribbon.align (X.mainPart i).ι (X.mainPart i).ι).castInt _ *
    ((X.mainPart i).act l) (g B.pivot / g A.pivot) = _
  erw [Ribbon.align_self, Matrix.castInt_one, Matrix.one_mul]

private lemma lane_false (A B : Spot X) :
    (A.laneOp B Trial.b false j).mat l g =
      ident .unit l ⊗ₖ (X.mainPart false).act l (g B.pivot / g A.pivot) := by
  rw [Spot.laneOp, WOp.mat_left,change_mat]

private lemma lane_true (A B : Spot X) :
    (A.laneOp B Trial.b true j).mat l g =
      ident .tate l ⊗ₖ (X.mainPart true).act l (g B.pivot / g A.pivot) := by
  rw [Spot.laneOp, WOp.mat_left,change_mat]

private lemma bar_mat (f : Flare p A) :
    (f.bar j).mat l g =
      (Coeff.tate.act l (g X.center / g A.pivot) ⊗ₖ ident (X.mainPart true) l) *
        X.socket.matrix.castInt _ := by
  erw [bar,WOp.mat_comp,Coast.Meets.shipOp,Lane.swing,Ratio.hop,WOp.mat_right,WOp.mat_tranSign]
  rfl

lemma square (a : Flare p A) (b : Flare p B) :
    (e.foil false p).comp b.needle = a.needle.comp (e.foil true p) := by
  refine Reads.ext (p.solid ((A.atTag false).valid _)) (p.solid ((B.atTag true).valid _))
    ((e.foil_reads false p).comp b.needle_reads) (a.needle_reads.comp (e.foil_reads true p))
    p.accuracy (fun j l g => ?_)
  exact (WOp.mat_comp (A.laneOp B Trial.b false j) (b.bar j) l g).trans
    ((congrArg₂ (· * ·) (b.bar_mat j l g) (lane_false j l g A B)).trans
      ((square_matrix _ _ _ X.socket l (g A.pivot) (g B.pivot) (g X.center)).trans
        ((WOp.mat_comp (a.bar j) (A.laneOp B Trial.b true j) l g).trans
          (congrArg₂ (· * ·) (lane_true j l g A B) (a.bar_mat j l g))).symm))

end Flare
end P6.Translate
end OAI.NumberTheory.BirchSwinnertonDyer.BSD
