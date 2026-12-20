module
public import OAI.NumberTheory.BSD.RADCOM.C10.Kernel.Raw
public import OAI.NumberTheory.BSD.RADCOM.C10.Qry.RankLaw
public import OAI.NumberTheory.BSD.RADCOM.C10.Qry.KernelLaw
public import OAI.NumberTheory.BSD.RADCOM.C10.PP.InstallJoint
public import OAI.NumberTheory.BSD.RADCOM.C09.Matrix.Lipschitz
public import OAI.NumberTheory.BSD.RADCOM.C10.PP.Law
import OAI.NumberTheory.BSD.RADCOM.C10.PP.Basic
import OAI.NumberTheory.BSD.RADCOM.Cat.Image
import OAI.NumberTheory.BSD.RADCOM.HMat.HBlock

/-!
# Joint volume formulas

Conclusions of calibration in the presence of a valid desk.
No legality assumption.

* Volume local Lipschitz and ranks of cores and joints (`RankLaw`
  apart from critical projections).
* Shortening on one individual slot in a canonical joint.
* Residual formulas on pure pins, individuals, and mixed tests.
-/

@[expose] public noncomputable section
set_option autoImplicit false
namespace OAI.NumberTheory.BSD.RADCOM.C10

open Sheet OAI.NumberTheory.HeckeWeil.AR C09 Function

variable {I J K : Type}

namespace Kit

variable (s : Kit) [s.OfSky]

lemma locallyLipschitz_vol_of_sky [Fintype J] [Fintype K] (bg : Edges K Packet) :
    LocallyLipschitz (s.vol (J := J) bg) := by
  obtain ⟨_, S, _, h⟩ := OfSky.sky (s := s)
  rw [funext (h (J := J) bg)]
  exact S.locallyLipschitz_spreadVol bg

variable [s.AtomLaw] [s.Calib]

lemma len_core_of_calib (d : Desk) (hd : d.P.base.PosDef) :
    len (d.core s) = d.P.base.det ^ s.a := by
  rw [d.core_eq, s.len_atom]
  exact s.vol_pins _ _ hd

variable [Finite I] {d : Desk}

lemma len_combine (hd : d.P.base.PosDef) (f : I ↪ d.I) (B : Atom I) :
    len (s.atom d.shade (d.combine f B)) =
      len (d.core s) * s.vol B.bg (B.res s.a (d.seen f)) := by
  rw [s.len_core_of_calib _ hd, s.len_atom]
  rw [Desk.seen, ← B.res_map]
  exact s.vol_withPins (B.map f) _ (pinTint d.paint) hd

lemma len_joint_of_calib {f : I ↪ d.I} {B A} (j : d.Joint f B A) (hd : d.P.base.PosDef) :
    len (s.atom d.shade A) = len (d.core s) * s.vol B.bg (B.res s.a (d.seen f)) := by
  rw [j.canonical s, s.len_combine hd]

lemma vol_combine_offset (hd : d.P.base.PosDef) (f : I ↪ d.I) (B : Atom I) (E : HMat B.K) :
    s.vol B.bg ((d.combine f B).rawOffset s.a 0 E) =
      len (d.core s) * s.vol B.bg (B.res s.a (d.seen f) + .block 0 0 E) := by
  have h' := s.vol_offset_withPins (B.map f) d.P (pinTint d.paint)
    (T := 0) (by rwa [add_zero]) E
  rw [add_zero, B.res_map] at h'
  rw [s.len_core_of_calib _ hd]
  exact h'

end Kit

namespace Kernel

lemma diag_exit [Finite J] [Finite K] (k : K) (x : ℝ) (A : HMat (J ⊕ K)) :
    A - x • HMat.diagId {Sum.inr k} = A + .block 0 0 ((-x) • HMat.diagId {k}) := by
  classical
  have h : (HMat.diagId {Sum.inr k} : HMat (J ⊕ K)) =
      .block 0 0 (HMat.diagId {k}) := by
    apply HMat.ext; apply QMat.ext; rintro (j|j) (i|i) <;> simp [QMat.diagId_apply]
  rw [h, sub_eq_add_neg, ← neg_smul]
  hblock

end Kernel

namespace Kit

variable (s : Kit) [s.OfSky] [s.AtomLaw] [s.Calib]
variable [Finite I] {d : Desk}

lemma len_ker_combine_exitInd (hd : d.P.base.PosDef) (f : I ↪ d.I) (B : Atom I)
    (k : B.K) {l r : ℝ} (hl : 0 ≤ l) (hlr : l ≤ r) (hr : r ≤ (B.ind k).h) :
    len (s.atom d.shade (d.combine f B) ⊓
        (s.exitInd d.shade (d.combine f B) k l r).ker) =
      len (d.core s) * s.vol B.bg
        (B.res s.a (d.seen f) - ((r - l) / s.a) • HMat.diagId {Sum.inr k}) := by
  rw [s.len_ker_exitInd d.shade (d.combine f B) k hl hlr hr, Kernel.diag_exit, Kernel.diag_exit,
      ← s.vol_combine_offset hd, Atom.rawOffset_add, block_zero]
  rfl

end Kit

namespace Solo

def nil (I : Type) : Solo I Empty where
  ind := Empty.elim
  ink := .ofIsEmpty

variable [Fintype K]

/-- Atom with both pin and individual slots. Pure cases
`R.atom t` (`B = nil`) and `B.atom` (`R = empty`) definitionally. -/
@[instance_reducible] def mixed (B : Solo I K) (R : Pins I) (t : R.J ↪ Shade) : Atom I :=
  { B.atom with spr := R, tint := t }

lemma nil_mixed (R : Pins I) (t : R.J ↪ Shade) :
    (nil I).mixed R t = R.atom t := rfl

lemma mixed_empty (B : Solo I K) :
    B.mixed (.empty I) B.atom.tint = B.atom := rfl

variable [Fintype I]

lemma mixed_res (B : Solo I K) (R : Pins I) (t : R.J ↪ Shade) (a : ℕ) (X : HMat I) :
    (B.mixed R t).res a X = HMat.block (R.res X) (B.cross R X) (B.res a X) := by
  have he : (B.mixed R t).eff = (fun k => (B.ind k).b) := by
    funext k
    change (B.ind k).b - Edges.fee (ι := K) 0 k = _
    simp [Edges.fee_zero]
  unfold Atom.res Atom.indD
  rw [he]
  let Y := HMat.diag fun k => (B.ind k).b / a
  change HMat.block 1 0 Y - X.pull (R.mat.hcat B.asks) =
    HMat.block (1 - X.pull R.mat) (-(R.mat.adj * X.mat * B.asks))
      (Y - X.pull B.asks)
  hblock
  simp [QMat.mul_assoc]

lemma atom_res_lr (B : Solo I K) (a : ℕ) (X : HMat I) :
    (B.atom.res a X).lr = B.res a X :=
  (congrArg HMat.lr (B.mixed_res (.empty I) B.atom.tint a X)).trans
    (HMat.lr_block ..)

end Solo

lemma Pins.atom_res_ul [Fintype I] (R : Pins I) (t : R.J ↪ Shade) (a : ℕ) (X : HMat I) :
    ((R.atom t).res a X).ul = R.res X :=
  (congrArg HMat.ul ((Solo.nil I).mixed_res R t a X)).trans (HMat.ul_block ..)

namespace Kit

variable (s : Kit) [s.OfSky] [s.AtomLaw] [s.Calib]
variable [Fintype I] [Fintype K] {d : Desk}

lemma len_combine_pins (hd : d.P.base.PosDef) (f : I ↪ d.I)
    (R : Pins I) (t : R.J ↪ Shade) :
    len (s.atom d.shade (d.combine f (R.atom t))) =
      len (d.core s) * (R.res (d.seen f)).detP ^ s.a := by
  let : IsEmpty (R.atom t).K := inferInstanceAs (IsEmpty Empty)
  rw [s.len_combine hd, s.vol_all_spread, R.atom_res_ul]

lemma len_combine_solo (hd : d.P.base.PosDef) (f : I ↪ d.I) (B : Solo I K) :
    len (s.atom d.shade (d.combine f B.atom)) =
      len (d.core s) * s.bareVol (B.res s.a (d.seen f)) := by
  let : IsEmpty B.atom.spr.J := inferInstanceAs (IsEmpty Empty)
  rw [s.len_combine hd, s.vol_no_spread, B.atom_res_lr]
  rfl

lemma len_ker_combine_exitInd_solo (hd : d.P.base.PosDef) (f : I ↪ d.I) (B : Solo I K)
    (k : K) {l r : ℝ} (hl : 0 ≤ l) (hlr : l ≤ r) (hr : r ≤ (B.ind k).h) :
    len (s.atom d.shade (d.combine f B.atom) ⊓
        (s.exitInd d.shade (d.combine f B.atom) k l r).ker) =
      len (d.core s) * s.bareVol
        (B.res s.a (d.seen f) - ((r - l) / s.a) • HMat.diagId {k}) := by
  let : IsEmpty B.atom.spr.J := inferInstanceAs (IsEmpty Empty)
  rw [s.len_ker_combine_exitInd hd f B.atom k hl hlr hr, s.vol_no_spread,
      Kernel.diag_exit, ← (B.atom.res s.a (d.seen f)).block_parts,
      HMat.add_block, HMat.lr_block, B.atom_res_lr,
      neg_smul, ← sub_eq_add_neg]
  rfl

end Kit

namespace Kernel

lemma seen_eq [Finite I] {P : Pins I} {c : Ctx P} {X} (w : c.Weighs X) :
    c.seen c.incl.anc = X := by
  obtain ⟨Y, h, rfl⟩ := w.covariance
  have : c.P.floor = Y := HMat.ext (QMat.inv_eq_of_mul_eq_one h)
  rw [Desk.seen, this]

end Kernel

namespace Solo

variable [Fintype K] (B : Solo I K) (s : Kit)

lemma clean : B.atom.Clean := fun j => Empty.elim j

variable [Fintype I] {P : Pins I}

lemma panel : s.panel B.atom = s.tray B.atom := by
  let : IsEmpty B.atom.spr.J := inferInstanceAs (IsEmpty Empty)
  simp [Kit.panel, Kit.plate, Kit.pinWindows]

lemma eval_section [s.PPLaw] (c : Ctx P) :
    (B.section s P).eval c = s.atom c.shade (c.combine c.incl.anc B.atom) := by
  have h : (s.tray B.atom).id :ₒ s.panel B.atom ⟶ s.tray B.atom := ⟨(B.panel s).symm, rfl⟩
  rw [Solo.section, Term.eval_map _ _ h, ← Tensor.id_mul, Ob.map_id, ← B.panel,
      inf_eq_left.mpr (Term.eval_le_full ..)]
  exact Term.eval_atom s B.clean (c.joint _ _ (B.clean.sep _))

lemma len_section [s.OfSky] [s.AtomLaw] [s.Calib] [s.PPLaw] {c : Ctx P} {X}
    (w : c.Weighs X) :
    len ((B.section s P).eval c) = len (c.core s) * s.bareVol (B.res s.a X) := by
  rw [B.eval_section, s.len_combine_solo w.pos, Kernel.seen_eq w]

def mixedToWithPins (R : Pins I) (t : R.J ↪ Shade) :
    AtomEmb (.refl I) (B.mixed R t) (B.atom.withPins R t) where
  spr := .inl
  ind := .refl _
  cols := (R.inl B.atom.spr).compat
  verts _ := (Ind.map_refl _).symm
  edges _ _ := rfl

lemma preserving_mixedToWithPins (R : Pins I) (t : R.J ↪ Shade) :
    (B.mixedToWithPins R t).Preserving :=
  ⟨stitch'_inl t B.atom.tint, fun _ => rfl⟩

lemma full_mixedToWithPins (R : Pins I) (t : R.J ↪ Shade) :
    (B.mixedToWithPins R t).Full := by
  constructor
  · rintro (k|k)
    · exact ⟨k,rfl⟩
    · exact Empty.elim k
  · exact surjective_id

end Solo

/-- The canonical combination respects color-preserving reindexings. -/
lemma Kernel.atom_combine_iso
    (s : Kit) [s.AtomLaw] [Finite I] (d : Desk) (f : I ↪ d.I)
    {B C : Atom I} (hs : Sep (pinTint d.paint) C.tint)
    (e : AtomEmb (.refl _) B C) (hp : e.Preserving) (he : e.Full) :
    s.atom d.shade (d.combine f C) = s.atom d.shade (d.combine f B) := by
  let j := d.joint f C hs
  exact Desk.Joint.canonical s {
    desk := j.desk
    atomEmb := e.trans j.atomEmb
    desk_colors := j.desk_colors
    atom_colors := hp.trans j.atom_colors
    surj := j.surj.comp he.ind
    split := {
      disj := fun i k => j.split.disj i (e.spr k)
      cover := by
        intro i
        rcases j.split.cover i with h | ⟨k,rfl⟩
        · exact Or.inl h
        · obtain ⟨k,rfl⟩ := he.spr k
          exact Or.inr ⟨k,rfl⟩ } }

lemma Solo.eval_install
    [Fintype I] [Fintype K] (B : Solo I K) (s : Kit) [s.PPLaw] [s.AtomLaw]
    {P R Q : Pins I} {t : PinSplit P R Q} {α c d} (k : t.Pair α c d) :
    (B.section s Q).eval d =
      s.atom c.shade (c.combine c.incl.anc (B.mixed R (pinTint α))) := by
  rw [B.eval_section, k.atom_withPins s (B.clean.sep _)]
  exact Kernel.atom_combine_iso s _ _ (k.adds.sep_withPins (B.clean.sep _))
    (B.mixedToWithPins _ _) (B.preserving_mixedToWithPins ..) (B.full_mixedToWithPins ..)

end OAI.NumberTheory.BSD.RADCOM.C10
