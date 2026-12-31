module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Display.Make.Prep
public import OAI.NumberTheory.Langlands.UFrame.BrewWindow

/-!
Pointwise readings bounded by Gauss. Here Gauss itself is an actual reading,
 not just a rank functional.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Display.Make

open scoped Ac
open Cloud Wires

variable {B : Cloud} {D : DiskChart}

open Filter
open scoped Topology
variable [B.Central] [Serre.Available.{0}] [Brew]
variable {P : Pod B D} {a : Band D}
variable {X Y : B.N} {d ε : ℝ}
local notation "C" => fun _ : D.Pt => B
local notation "G" => a.g.bconst B
local notation "W" => Cloud.W (a.g.brew C)

variable (P a) in
def dew : Reading P (a.g.brew C) (G) where
  mat {X Y} f := a.g.bmat C (G X) (G Y) f.atPt
  mat_seq {X Y Z} f g := a.g.bmat_seq C (G X) (G Y) (G Z) f.atPt g.atPt
  mat_add {X Y} f g := a.g.bmat_add C (G X) (G Y) f.atPt g.atPt
  mat_neu f := a.g.bmat_wire C _ _ ((G).map f)
  mat_sc t X := a.g.bmat_scalar C t (G X)

section
variable (a)
lemma bedge_dew (d) (m : Ink P X Y) :
    a.g.bedge C d d (G X) (G Y) (fun z => (pt P z).co d m) =
      (dew P a).co d m :=
  a.g.bedge_coeff C d (G X) (G Y) m.atPt

lemma bsub_dew (f : Form P X d) :
    a.g.bsub C d (G X) f.spot = f.val (dew P a) := by
  unfold Form.spot Form.val Form.out Form.joint Form.eqn
  rw [← bedge_dew, ← bedge_dew, ← a.g.bedge_down, ← a.g.bedge_seq,
    ← a.g.bsub_ker, ← a.g.bsub_push]
  rfl

lemma dew_rate (m : Ink P X Y) (d) :
    Tendsto (fun z => rk ((pt P z).co d m).range) a.g.f
      (𝓝 (rk ((dew P a).co d m).range)) := by
  rw [← bedge_dew]
  exact a.g.bedge_rk ..

lemma dew_gauss (l : P.Law) (m : Ink P X Y) (d) :
    rk ((dew P a).co d m).range = P.gauss a.c d m.atPt :=
  tendsto_nhds_unique (dew_rate a m d) (l.lim m.poly a.pos d)

lemma dew_len (f : Form P X d) :
    Tendsto (fun z => rk (f.spot z)) a.g.f (𝓝 (rk (f.val (dew P a)))) := by
  rw [← bsub_dew]; exact a.g.bsub_len ..

lemma dew_dist (f g : Form P X d) :
    Tendsto (fun z => dist (f.spot z) (g.spot z)) a.g.f
      (𝓝 (dist (f.val (dew P a)) (g.val (dew P a)))) := by
  have h := dew_len a (f.meet g)
  simp only [Form.spot, Form.val_meet] at h
  simp only [dist_formula, gap]
  exact ((((dew_len a f).sub h).const_mul _).add (dew_len a g)).sub (dew_len a f)
end

variable {H : Cloud} [H.Central] {F : AF B.N H.N}

structure Voice (a : Band D) (r : Reading P H F) (s : ℝ) : Prop where
  nn : 0 ≤ s
  lower {X Y : B.N} (d : ℝ) (m : Ink P X Y) (b : ℝ)
      (h : ∀ z : a.End, b ≤ rk ((pt P z).co d m).range) :
    s * b ≤ rk (r.co d m).range
  upper {X Y : B.N} (d : ℝ) (m : Ink P X Y) :
    rk (r.co d m).range ≤ s * rk ((dew P a).co d m).range

lemma dew_le {m : Ink P X Y} {b : ℝ} (h : ∀ z : a.End, rk ((pt P z).co d m).range ≤ b) :
    rk ((dew P a).co d m).range ≤ b :=
  le_of_tendsto (dew_rate a m d) (a.ae.mono fun z hz => h ⟨z,hz⟩)

lemma voice_pt (l : P.Law) (z : a.End) : Voice a (pt P z) 1 where
  nn := zero_le_one
  lower _ _ _ h := (one_mul _).trans_le (h z)
  upper d m := by
    rw [one_mul, dew_gauss a l]
    exact l.upper m.poly a.pos d z z.2.1.le

lemma voice_dew : Voice a (dew P a) 1 where
  nn := zero_le_one
  lower d m _ h := (one_mul _).trans_le (ge_of_tendsto
    (dew_rate a m d) (a.ae.mono fun z hz => h ⟨z,hz⟩))
  upper _ _ := (one_mul _).symm.le

namespace Voice
variable {r : Reading P H F} {s : ℝ} (v : Voice a r s)
include v

lemma osc {m : Ink P X Y}
    (h : Osc a (fun z => rk ((pt P z).co d m).range) ε) :
    s * rk ((dew P a).co d m).range - rk (r.co d m).range ≤ s * ε := by
  have k (z : a.End) :
      rk ((dew P a).co d m).range - ε ≤ rk ((pt P z).co d m).range :=
    sub_le_iff_le_add.mpr (dew_le fun y => h y z)
  rw [sub_le_comm, ← mul_sub]
  exact v.lower d m _ k

lemma gross (f : Form P X d) :
    0 ≤ s * f.gross (dew P a) - f.gross r := sub_nonneg.mpr (v.upper ..)

lemma bill (f : Form P X d) :
    0 ≤ s * f.bill (dew P a) - f.bill r := by
  rw [Form.bill_paid, Form.bill_paid]
  exact sub_nonneg.mpr (v.upper ..)

lemma excess {f : Form P X d} (h : Excess a f ε) :
    s * f.gross (dew P a) - f.gross r ≤ s * ε :=
  v.osc h

lemma slack {f : Form P X d} (h : Slack a f ε) :
    s * f.bill (dew P a) - f.bill r ≤ s * ε := by
  rw [Form.bill_paid, Form.bill_paid]
  apply v.osc
  intro z y
  have k := h z y
  simp only [Form.bill_paid] at k
  exact k

lemma length (d) (X : B.N) :
    len H.C (H.W.eval d (F X)) = s * len B.C (B.W.eval d X) := by
  let m : Ink P X X := .one X
  have h (z) : rk ((pt P z).co d m).range = len B.C (B.W.eval d X) := by
    rw [Reading.co_one, Mor.range_aid]
    simp
  rw [← show rk (r.co d m).range = len H.C (H.W.eval d (F X)) by
    rw [Reading.co_one, Mor.range_aid]
    simp]
  exact le_antisymm ((v.upper d m).trans (mul_le_mul_of_nonneg_left
    (dew_le fun z => (h z).le) v.nn)) (v.lower d m _ fun z => (h z).ge)

lemma rank (X : B.N) : H.W.rank (F X) = s * B.W.rank X := by
  simpa [len_eval] using v.length 1 X

end Voice
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Display.Make
