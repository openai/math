module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Display.Make.Form.Merge
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Display.Shot
public import OAI.NumberTheory.Langlands.LengthRanked
import Mathlib.Tactic.LinearCombination

/-!
# Preparation of a formula by a flat generating column

Pointwise estimates in the low cloud. At actual endpoints the column
is an approximate graph with flat bills. Near Gauss it almost generates
the desired formula; the generated length elsewhere hardly drops.
`KPlus`, `KMinus` are patch lemma goals that will imply `Preparation`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Display.Make

open scoped Ac
open Cloud Wires

open Filter bip

variable {B : Cloud} {D : DiskChart}

variable [B.Central] {P : Pod B D} {a : Band D}
variable {X Y Z : B.N} {d ε : ℝ}

namespace Form

/-- Formula value at a point. -/
def spot (f : Form P X d) (z : D.Pt) : Sb (B.W.eval d X) := f.val (pt P z)

lemma spot_length (f : Form P X d) (z : D.Pt) :
    rk (f.spot z) = f.bill (pt P z) - f.gross (pt P z) :=
  f.length _

def proj (f : Form P (bip X Y) d) : Form P Y d := f.post (.neu snd)

lemma spot_proj (f : Form P (bip X Y) d) (z : D.Pt) :
    f.proj.spot z = ((B.W.eval d).map snd).push (f.spot z) := by
  rw [proj, spot, val_post, Reading.co_neu]
  rfl

end Form

def Osc (a : Band D) (f : D.Pt → ℝ) (ε : ℝ) : Prop :=
  ∀ z y : a.End, f z ≤ f y + ε

def Slack (a : Band D) (f : Form P X d) : ℝ → Prop :=
  Osc a fun z => f.bill (pt P z)

def Excess (a : Band D) (f : Form P X d) : ℝ → Prop :=
  Osc a fun z => f.gross (pt P z)

structure Flat (a : Band D) (f : Form P X d) (ε : ℝ) : Prop where
  bill : Slack a f ε
  gross : Excess a f ε

/-- Almost a graph over the first projection. -/
structure Almost {C : Ac} [Abel C] [Measured C] {X Y : C} (g : Mor X Y)
    (p : Sb X) (ε : ℝ) : Prop where
  dom : gap ⊤ (g.push p) ≤ ε
  total : rk p ≤ len C Y + ε

def GraphLike (a : Band D) (f : Form P (bip X Y) d) (ε : ℝ) : Prop :=
  ∀ z : a.End, Almost ((B.W.eval d).map (@fst _ X Y)) (f.spot z) ε

/-- A column. -/
structure Column (a : Band D) (f : Form P (bip X Y) d) (ε : ℝ) : Prop where
  almost : GraphLike a f ε
  flat : Flat a f ε

/-- A match near Gauss, at the level of directed gap and lower bounds on
length (uniform across the annulus). -/
def Hits {C : Ac} [Abel C] [Measured C] {X : C}
    (a : Band D) (p q : D.Pt → Sb X) (ε : ℝ) : Prop :=
  ∀ᶠ z in a.g.f, gap (p z) (q z) ≤ ε ∧ ∀ y : a.End, rk (q z) ≤ rk (p y) + ε

structure Prepares (a : Band D) (f : Form P (bip X Y) d)
    (g : Form P Y d) (ε : ℝ) : Prop where
  col : Column a f ε
  hits : Hits a f.proj.spot g.spot ε

variable (P a) in
def Preparation : Prop :=
  ∀ ⦃X d⦄ (g : Form P X d), ∀ ε : ℝ, 0 < ε →
    ∃ f : Form P (bip X X) d, Prepares a f g ε
-- Note X used twice; need d≤0 too.

def Ink.kernel (m : Ink P X Y) (d : ℝ) (z : D.Pt) : Sb (B.W.eval d X) :=
  (B.W.coeff (m.atPt z) d).ker

variable (P a) in
def KPlus : Prop :=
  ∀ ⦃X Y⦄ (m : Ink P X Y) (d : ℝ), 0 < d → ∀ ε : ℝ, 0 < ε →
    ∃ (A : B.N) (f : Form P (bip A X) d),
      Column a f ε ∧ Hits a f.proj.spot (m.kernel d) ε ∧
      ∀ z : a.End, gap (f.proj.spot z) (m.kernel d z) ≤ ε

variable (P a) in
def KMinus : Prop :=
  ∀ ⦃X Y⦄ (m : Ink P X Y) (d : ℝ), 0 < d → ∀ ε : ℝ, 0 < ε →
    ∃ f : Form P Y d,
      Slack a f ε ∧
      ∀ᶠ z in a.g.f, dist (f.spot z) (B.W.coeff (m.atPt z) d).range ≤ ε

variable {δ : ℝ}

section Metric
variable {C : Ac} [Abel C] [Measured C] {A R : C}

lemma rk_push_add (g : Mor A R) (p : Sb A) :
    rk (g.push p) + rk (p ⊓ g.ker) = rk p :=
  Length.sb_push_add ..

lemma gap_top (p : Sb A) : gap ⊤ p = len C A - rk p := by simp [gap]

lemma delta (p q : Sb A) : rk p - rk q ≤ gap p q :=
  sub_le_sub le_rfl (rk_mono inf_le_right)

lemma delta_dist (p q : Sb A) : rk p - rk q ≤ dist p q :=
  (delta p q).trans (gap_le_rdist ..)

lemma dist_formula (p q : Sb A) :
    dist p q = 2 * gap p q + rk q - rk p := by
  change gap p q + gap q p = _
  rw [gap, gap, inf_comm p q]
  ring

lemma rk_push_le (g : Mor A R) (p : Sb A) : rk (g.push p) ≤ rk p := by
  rw [← rk_push_add g p]
  exact le_add_of_nonneg_right ((len C).nonneg _)

lemma Almost.lower {g : Mor A R} {p} (h : Almost g p ε) :
    len C R ≤ rk p + ε := by
  have hd := h.dom
  rw [gap_top] at hd
  exact (sub_le_iff_le_add'.mp hd).trans (by gcongr; exact rk_push_le ..)

lemma Almost.weaken {g : Mor A R} {p} (h : Almost g p ε) (e : ε ≤ δ) :
    Almost g p δ :=
  ⟨h.dom.trans e, h.total.trans (by gcongr)⟩

lemma Hits.dist {p q : D.Pt → Sb A} (h : Hits a p q ε) :
    ∀ᶠ z in a.g.f, dist (p z) (q z) ≤ 3 * ε := by
  filter_upwards [h, a.ae] with z hz ha
  have hy : rk (q z) ≤ rk (p z) + ε := hz.2 ⟨z,ha⟩
  rw [dist_formula]
  linear_combination 2 * hz.1 + hy

lemma Hits.weaken {p q : D.Pt → Sb A} (h : Hits a p q ε) (e : ε ≤ δ) :
    Hits a p q δ :=
  h.mono fun _ hz => ⟨hz.1.trans e, fun y => (hz.2 y).trans (by gcongr)⟩

end Metric

lemma Osc.nn {p : D.Pt → ℝ} (h : Osc a p ε) : 0 ≤ ε := by
  obtain ⟨z⟩ := (inferInstance : Nonempty a.End)
  linear_combination h z z

lemma Osc.weaken {p : D.Pt → ℝ} (h : Osc a p ε) (e : ε ≤ δ) : Osc a p δ :=
  fun z y => (h z y).trans (by gcongr)

variable {f : Form P (bip X Y) d}

lemma GraphLike.osc (h : GraphLike a f ε) :
    Osc a (fun z => rk (f.spot z)) (2*ε) := by
  intro z y
  linear_combination (h z).total + (h y).lower

lemma GraphLike.weaken (h : GraphLike a f ε) (e : ε ≤ δ) : GraphLike a f δ :=
  fun z => (h z).weaken e

lemma Flat.weaken {p : Form P X d} (h : Flat a p ε) (e : ε ≤ δ) : Flat a p δ :=
  ⟨Osc.weaken h.bill e, Osc.weaken h.gross e⟩

lemma Column.weaken (h : Column a f ε) (e : ε ≤ δ) : Column a f δ :=
  ⟨h.almost.weaken e, h.flat.weaken e⟩

lemma Prepares.weaken {p : Form P Y d} (h : Prepares a f p ε) (e : ε ≤ δ) :
    Prepares a f p δ :=
  ⟨h.col.weaken e, h.hits.weaken e⟩

lemma Excess.slack {p : Form P X d} (h : Excess a p ε)
    (k : Osc a (fun z => rk (p.spot z)) δ) :
    Slack a p (ε + δ) := by
  intro z y
  have w := k z y
  dsimp only at w
  rw [Form.spot_length, Form.spot_length] at w
  linear_combination h z y + w

lemma Slack.excess {p : Form P X d} (h : Slack a p ε)
    (k : Osc a (fun z => rk (p.spot z)) δ) :
    Excess a p (ε + δ) := by
  intro z y
  have w := k y z
  dsimp only at w
  rw [Form.spot_length, Form.spot_length] at w
  linear_combination h z y + w

lemma Excess.column (h : Excess a f ε) (k : GraphLike a f δ) :
    Column a f (ε + 2 * δ) :=
  ⟨k.weaken (by linarith [Osc.nn h, k.osc.nn]), h.slack k.osc,
    Osc.weaken h (le_add_of_nonneg_right k.osc.nn)⟩

lemma Slack.column (h : Slack a f ε) (k : GraphLike a f δ) :
    Column a f (ε + 2 * δ) :=
  ⟨k.weaken (by linarith [Osc.nn h, k.osc.nn]),
    Osc.weaken h (le_add_of_nonneg_right k.osc.nn), h.excess k.osc⟩

open scoped Topology
lemma Form.bill_best (p : Form P X d) (law : P.Law) (a : Band D) (e : 0 < ε) :
    ∀ᶠ z in a.g.f, ∀ y : a.End, p.bill (pt P y) ≤ p.bill (pt P z) + ε := by
  have h := law.lim p.charges.poly a.pos p.w
  filter_upwards [h.eventually (le_mem_nhds (sub_lt_self _ e))] with z hz y
  rw [bill_paid, bill_paid]
  exact (law.upper p.charges.poly a.pos p.w y y.property.1.le).trans (sub_le_iff_le_add.mp hz)

lemma Excess.upper {p : Form P X d} (h : Excess a p ε)
    (law : P.Law) (e : 0 < δ) :
    ∀ᶠ z in a.g.f, ∀ y : a.End, rk (p.spot y) ≤ rk (p.spot z) + (ε + δ) := by
  filter_upwards [p.bill_best law a e, a.ae] with z hz ha y
  rw [Form.spot_length, Form.spot_length]
  have w : p.gross (pt P z) ≤ p.gross (pt P y) + ε := h ⟨z,ha⟩ y
  linear_combination w + hz y

lemma Excess.hit_flat {p : Form P X d} (h : Excess a p ε)
    {q} (k : Hits a p.spot q ε) (law : P.Law) :
    Flat a p (3 * ε) := by
  refine ⟨?_, Osc.weaken h (by linarith [Osc.nn h])⟩
  intro v y
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  obtain ⟨z,⟨hh,hb⟩,ha⟩ := ((k.and (p.bill_best law a hδ)).and a.ae).exists
  have w : p.gross (pt P z) ≤ p.gross (pt P y) + ε := h ⟨z,ha⟩ y
  linear_combination hb v + (delta _ _).trans hh.1 + hh.2 y + w -
    (p.spot_length z) + p.spot_length y

lemma Column.proj_excess (h : Column a f ε) : Excess a f.proj ε :=
  h.flat.gross

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Display.Make
