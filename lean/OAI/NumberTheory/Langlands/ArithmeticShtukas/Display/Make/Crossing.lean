module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Display.Make.Reed
import OAI.NumberTheory.Langlands.AcReassociation

/-!
The finite-width crossing budget for a slot-to-slot link. To
cross on the joint witness presentation we first enlarge
the source thickness, so the large presentation width is also
covered. Then cut back down. Order estimates say the joint
doesn't lose more than the source gross-rank loss.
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
local notation "M" => (Wires.wire W)
local notation "ac" => Running.active (Cloud.R H)
local notation "wr" => Active.wr ac
local notation "wl" => Active.wl ac

namespace Reed
variable (p q : Reed a) {X Y : B.N} {d ε : ℝ}
local notation "Tp" => S.T p.t
local notation "Tq" => S.T q.t
local notation "center" p => Wave.fixed (I := J) (D := D) (Reed.z p)

local notation "co" => Wires.coeff W
local notation "link" d:arg m:arg X:arg => Wires.coeff W (Active.wr ac m (G X)) d
local notation "cut" p:arg q:arg => S.cut a.c (center q) (Reed.t p) (Reed.t q)
local notation "ins" p:arg q:arg => S.ins a.c (center p) (Reed.t p) (Reed.t q)

/-- A through-window intertwiner. -/
def Ties (d : ℝ) (m : (W).Mat Tp Tq) : Prop :=
  ∀ ⦃X Y⦄ (u : Ink P X Y),
    link d m X ≫ₐ (q.read l).co d u = (p.read l).co d u ≫ₐ link d m Y

variable {p q l}

lemma Ties.joint {m} {f : Form P X d} (h : Ties l p q f.w m) :
    (link f.w m f.U).push (f.joint (p.read l)) ≤ f.joint (q.read l) := by
  rw [Mor.push_le_iff, Form.joint, Form.joint, Form.eqn, Form.eqn, ← Mor.ker_seq, h f.M,
    Mor.ker_seq, ← Mor.push_le_iff, Mor.push_ker]
  exact bot_le

lemma Ties.carry {m} {f : Form P X d} (h : Ties l p q f.w m) :
    (link d m X).push (f.val (p.read l)) =
      (f.out (q.read l)).push ((link f.w m f.U).push (f.joint (p.read l))) := by
  rw [Form.val]
  erw [← Mor.seq_push (f.out (p.read l)), ← Mor.seq_push (link f.w m f.U)]
  rw [Form.out, Form.out]
  erw [Mor.seq_assoc, ← coeff_down, ← raₐ% h f.R]
  rfl

lemma Ties.value {m} {f : Form P X d} (h : Ties l p q f.w m) :
    (link d m X).push (f.val (p.read l)) ≤ f.val (q.read l) :=
  (h.carry (f := f)).trans_le ((f.out _).push_mono h.joint)

variable (l)
lemma ties_cut (hz : p.z = q.z) (ht : q.t ≤ p.t) (d : ℝ) :
    Ties l p q d (cut p q) := by
  intro X Y u
  have h := congrArg (fun m => co m d) (l.cut_eval q.fits q.pos ht u.poly)
  simp only [coeff_seq] at h
  cases p; cases q; dsimp at hz; cases hz
  exact h

lemma ties_cross (ht : q.t ≤ p.t) {b} (hb : D.Close p.z q.z b)
    (cap : d ≤ (b - a.c) * (p.t - q.t)) :
    Ties l p q d (cut p q) := by
  intro X Y u
  have h := l.cross_eval p.fits q.fits (Wave.close_fixed hb) q.pos ht cap u.poly
  rw [coeff_seq, coeff_seq] at h
  exact h

lemma ties_ins (hz : p.z = q.z) (ht : p.t < q.t) (d : ℝ) :
    Ties l p q d (ins p q) := by
  intro X Y u
  have h := congrArg (fun m => co m d) (l.ins_eval p.fits p.pos ht u.poly)
  simp only [coeff_seq] at h
  cases p; cases q; dsimp at hz; cases hz
  exact h

variable (f : Form P X d)

variable (p) in
def loss : ℝ := p.t * f.gross (dew P a) - f.gross (p.read l)

lemma via_cut (hz : p.z = q.z) (ht : q.t ≤ p.t) :
    gap (f.val (q.read l)) ((link d (cut p q) X).push (f.val (p.read l))) ≤ loss l q f := by
  have h := ties_cut l hz ht f.w
  rw [h.carry]
  apply ((f.out (q.read l)).gap_push (f.joint (q.read l)) _).trans
  rw [gap, inf_eq_right.mpr h.joint]
  have s : q.t * (f.w * B.W.rank f.U - f.gross (dew P a)) ≤
      rk ((link f.w (cut p q) f.U).push (f.joint (p.read l))) := by
    have g : f.gross (dew P a) = P.gauss a.c f.w f.M.atPt := dew_gauss a l.law f.M f.w
    rw [g]
    have b := l.cut_ker p.fits q.pos ht f.w f.M.poly
    cases p; cases q; dsimp at hz; cases hz
    exact b
  have w : rk (f.joint (q.read l)) + f.gross (q.read l) =
      q.t * (f.w * B.W.rank f.U) := by
    refine (f.len_joint _).trans ?_
    rw [(q.voice l).length, len_eval, max_eq_left f.pos.le]
  rw [loss]
  linarith only [s,w]

include l in
private lemma link_three {r : Reed a} (hp : p.t ≤ r.t)
    (ht : q.t ≤ p.t) {b} (hb : D.Close p.z q.z b)
    (cap : d ≤ (b - a.c) * (p.t - q.t)) (X) :
    link d (cut r p) X ≫ₐ link d (cut p q) X = link d (cut r q) X := by
  rw [← coeff_seq, ← Active.wr_seq, Running.coeff_wr, Running.coeff_wr,
    l.cut_cross p.fits q.fits (Wave.close_fixed hb) q.pos ht hp cap]

lemma via_large (hd : 0 < d) (ht : q.t ≤ p.t) {b} (hb : D.Close p.z q.z b)
    (cap : d ≤ (b - a.c) * (p.t - q.t)) :
    gap ((link d (cut p q) X).push (f.val (p.read l))) (f.val (q.read l)) ≤ loss l p f := by
  have s : 0 < b - a.c :=
    pos_of_mul_pos_left (hd.trans_le cap) (sub_nonneg.mpr ht)
  let u := max (f.w / (b - a.c) + q.t) p.t
  have hu : p.t ≤ u := le_max_right ..
  let r : Reed a := ⟨p.z, u, p.pos.trans_le hu⟩
  have big : f.w ≤ (b - a.c) * (r.t - q.t) := by
    rw [mul_comm, ← div_le_iff₀ s, le_sub_iff_add_le]
    exact le_max_left ..
  have k : (link d (cut p q) X).push
      ((link d (cut r p) X).push (f.val (r.read l))) ≤ f.val (q.read l) := by
    rw [← Mor.seq_push, link_three l (show p.t ≤ r.t from hu) ht hb cap]
    exact (ties_cross l (p := r) (ht.trans hu) hb big).value
  exact (gap_anti_right k _).trans (((link d (cut p q) X).gap_push ..).trans
    (via_cut l f (p := r) rfl hu))

/-- An insertion or budgeted crossing. -/
def Admissible (p q : Reed a) (d : ℝ) (m : (W).Mat (S.T p.t) (S.T q.t)) : Prop :=
  (m = (ins p q) ∧ p.z = q.z ∧ p.t < q.t) ∨
  (m = (cut p q) ∧ q.t ≤ p.t ∧
    (p.z = q.z ∨ ∃ b, D.Close p.z q.z b ∧ d ≤ (b - a.c) * (p.t - q.t)))

lemma cross (hd : 0 < d) {m} (h : Admissible (S := S) p q d m) :
    gap ((link d m X).push (f.val (p.read l))) (f.val (q.read l)) ≤ loss l p f := by
  rcases h with ⟨rfl,hz,ht⟩ | ⟨rfl,ht,hz|⟨b,hb,cap⟩⟩
  · exact (gap_eq_zero.mpr ((ties_ins l hz ht f.w).value (f := f))).trans_le
      ((p.voice l).gross f)
  · exact (gap_eq_zero.mpr ((ties_cut l hz ht f.w).value (f := f))).trans_le
      ((p.voice l).gross f)
  · exact via_large l f hd ht hb cap

variable [ExtensionKit.{0,0}]
open Wires.MatMap.Extension

variable (K : (V.brew fun _ => B).N)
local notation "aX" => tAssoc K Tp
local notation "big" => K ⊗ₒ Tp

local notation "aY" => tAssoc K Tq
local notation "L" => Dress.left H K
local notation "F" => Wires.eval W d

omit [B.Central] in
lemma adjust (m : (W).Mat Tp Tq) (X : B.N) (d : ℝ) :
    ((W).eval d).map (aX (G X)).inv ≫ₐ link d (wl K m) X =
      (L).arr (link d m X) ≫ₐ ((W).eval d).map (aY (G X)).inv := by
  rw [arr_coeff]
  change _ = co (wl K (wr m (G X))) d ≫ₐ _
  rw [← coeff_wire, ← coeff_wire, ← coeff_seq, ← coeff_seq]
  congr 1
  apply ((M).map_isIso (aY (G X)).hom_isIso).cancel_right.mp
  rw [Mor.seq_assoc, Active.w_assoc, ← Mor.seq_assoc, ← AF.map_seq, IsoA.inv_hom,
    AF.map_aid, Mor.aid_seq, Mor.seq_assoc, ← AF.map_seq, IsoA.inv_hom, AF.map_aid]
  exact (Mor.seq_aid _).symm

omit [B.Central] in
lemma gap_left {X : (H).N} (u v : Sb ((F) X)) :
    gap ((L).sub u) ((L).sub v) = (W).rank K * gap u v := by
  have h (x : Sb ((F) X)) : rk ((L).sub x) = rk x * (W).rank K :=
    (L).sb_sub (Dress.scales H K) x
  rw [gap, gap, ← (L).sub_inf, h, h, ← sub_mul, mul_comm]

lemma pad_cross (hd : 0 < d) {m} (h : Admissible (S := S) p q d m) :
    gap ((link d (wl K m) X).push (f.val (p.pad l K))) (f.val (q.pad l K)) ≤
      (W).rank big * f.gross (dew P a) - f.gross (p.pad l K) := by
  have pr : f.gross (p.pad l K) = (W).rank K * f.gross (p.read l) := p.price l K f.M f.w
  rw [pr, weight (l := l), mul_assoc, ← mul_sub, val_pad, val_pad]
  erw [← Mor.seq_push ((F).map (aX (G X)).inv) (link d (wl K m) X),
    adjust (p := p) (q := q), Mor.seq_push, ← (L).sub_push]
  apply (((F).map (aY (G X)).inv).gap_push ..).trans
  rw [gap_left]
  exact mul_le_mul_of_nonneg_left (cross l f hd h) ((W).rank_nonneg _)

end Reed
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Display.Make
