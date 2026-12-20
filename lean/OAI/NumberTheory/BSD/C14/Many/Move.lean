module

public import OAI.NumberTheory.BSD.C14.Many.Pair
public import OAI.NumberTheory.BSD.C14.Register.Bank
public import OAI.NumberTheory.ShaFiniteness.Direct.Mix

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.C14.Many
open HeckeWeil.AR HeckeWeil.JM ShaFiniteness

variable {σ K : Type*} {B : Bank σ}

/-- Shift data for one active position. `x` word, `u` probe, `Z` controller. -/
structure Move (B : Bank σ) (K : Type*) [Fintype K] where
  (x u : Finset ℕ)
  Z : Finset (Addr σ)
  xu : Disjoint x u
  clean : Disjoint (bits (x ∪ u)) Z
  sectors : Blocks B.L K
  support (k) : B.Here Z (sectors.block k)
  X : B.L
  probe : B.Here (bits u) X
  g : K → Gate
  on_bits (k) : (g k).On (x ∪ u : Finset ℕ)

lemma apart {S T : Finset (Addr σ)} (h : Disjoint S T) :
    Apart (B.sub S) (B.sub T) :=
  fun _ _ hx hy => B.indep (Finset.disjoint_coe.mpr h) hx hy

def paid (X : B.L) (b : ℝ) (f : B.X) : B.X :=
  shift (cadd f (dil b (indic X))) (-b)

lemma cap_add {Y : Type*} [Flags Y] {f g : Y} {a b c d : ℝ}
    (hf : InCap a b f) (hg : InCap c d g) :
    InCap (a+c) (b+d) (cadd f g) :=
  ⟨by simpa only [cadd_anchor, shift_anchor] using cadd_mono hf.1 hg.1,
   by simpa only [cadd_anchor, shift_anchor] using cadd_mono hf.2 hg.2⟩

lemma cap_paid (X : B.L) {b a : ℝ} {f : B.X} (hb : 0 ≤ b) (hf : InCap (-a) a f) :
    InCap (-(a+b)) (a+b) (paid X b f) :=
  ((cap_add hf ((inCap_ind X).dil hb)).shift (-b)).mono (by linarith) (by linarith)

lemma on_paid {S X} {f : B.X} (hx : B.Here S X) (b : ℝ) (hf : B.On S f) :
    B.On S (paid X b f) :=
  (hf.cadd ((Bank.on_indic.mpr hx).dil b)).shift (-b)

lemma value_paid (X : B.L) {b : ℝ} (hb : 0 ≤ b) (f : B.X) :
    value X f ≤ value X (paid X b f) := by
  rw [paid, value_shift]
  let e : B.X := indic X
  have h := pair_cadd f (dil b e) e
  rw [pair_dil_left hb, pair_self, show size e ^ 2 = len X from size_sq_ind (X := B.X) X,
    pair_comm f, pair_comm (cadd ..)] at h
  change pair e f ≤ pair e (cadd f (dil b e)) + _
  linear_combination h

lemma value_d1 {Y : Type*} [Flags Y] [CutTheory Y] [ScoreTheory Y]
    (x : Obj Y) (f g : Y) : value x f - value x g ≤ d1 f g := by
  refine le_trans ?_ (gap_le_d1 f g)
  have h := rise_mono (show x ≤ ⊤ from le_top) (show f ⊓ g ≤ f from inf_le_left)
  rw [rise, rise, value_top, value_top] at h
  rw [gap_eq]
  linarith only [h, value_mono x (show f ⊓ g ≤ g from inf_le_right)]

lemma value_act (X : B.L) (g : Gate) (f : B.X) :
    value (B.gate g X) (B.act g f) = value X f := by
  change pair (indic (B.gate g X)) (B.act g f) = pair (indic X) f
  simpa only [B.act_indic] using B.pair_act g (indic X) f

namespace Move

variable [Fintype K] (m : Move B K)

/-- Support of active bits. -/
def desk : Finset (Addr σ) := bits (m.x ∪ m.u)

/-- Whole active support. -/
def work := m.desk ∪ m.Z

lemma left : bits m.x ⊆ m.desk := bits_mono Finset.subset_union_left
lemma right : bits m.u ⊆ m.desk := bits_mono Finset.subset_union_right
lemma in_work : m.desk ⊆ m.work := Finset.subset_union_left
lemma rest : m.Z ⊆ m.work := Finset.subset_union_right
lemma here : B.Here m.desk m.X := m.probe.mono m.right

/-- Sectorwise shift. -/
def turn (U : B.L) : B.L := m.sectors.glue (fun k => B.gate (m.g k) U)

def turnF (f : B.X) : B.X := m.sectors.mix (fun k => B.act (m.g k) f)

lemma cut_turn (f : B.X) (t : ℝ) : cut (m.turnF f) t = m.turn (cut f t) := by
  simp only [turnF, Blocks.cut_mix, B.cut_act, turn]

lemma turn_mono : Monotone m.turn :=
  fun _ _ h => m.sectors.mono_glue (fun k => (B.gate (m.g k)).toOrderIso.monotone h)

lemma turn_inf (U V : B.L) : m.turn (U ⊓ V) = m.turn U ⊓ m.turn V := by
  simp only [turn, map_inf, Blocks.glue_inf]

lemma cap_turn {f : B.X} {a b : ℝ} (hf : InCap a b f) : InCap a b (m.turnF f) :=
  m.sectors.mix_cap (fun k =>
    ⟨by rw [← B.act_anchor (m.g k)]; exact B.act_mono _ hf.1,
     by rw [← B.act_anchor (m.g k)]; exact B.act_mono _ hf.2⟩)

variable {S : Finset (Addr σ)} {U : B.L} {f : B.X}

lemma turn_here (hU : B.Here m.desk U) : B.Here m.work (m.turn U) :=
  B.here_iSup (fun k =>
    ((m.support k).mono m.rest).inf ((hU.gate (m.on_bits k) le_rfl).mono m.in_work))

lemma turn_on (hf : B.On m.desk f) : B.On m.work (m.turnF f) := by
  intro t; rw [cut_turn]; exact m.turn_here (hf t)

lemma split (hU : B.Here S U) (hd : Disjoint S m.Z) : m.sectors.Split U := by
  rw [m.sectors.split_iff_len]
  simp_rw [fun k => (m.support k).len_inf hU hd.symm, ← Finset.sum_mul,
    m.sectors.mass, B.total_eq, one_mul]

lemma turn_fix (hU : B.Here S U) (hd : Disjoint S m.Z)
    (he : ∀ k, B.gate (m.g k) U = U) : m.turn U = U := by
  simp only [turn, he]
  exact m.split hU hd

lemma gate_fixed (hU : B.Here S U) (hd : Disjoint S m.work) (k) :
    B.gate (m.g k) U = U :=
  hU.gate_fix (m.on_bits k) (hd.symm.mono_left m.in_work)

lemma turn_fixed (hU : B.Here S U) (hd : Disjoint S m.work) : m.turn U = U :=
  m.turn_fix hU (hd.mono_right m.rest) (m.gate_fixed hU hd)

lemma len_turn (hU : B.Here S U) (hd : Disjoint S m.Z) : len (m.turn U) = len U := by
  rw [turn, m.sectors.len_glue]
  refine Eq.trans ?_ (m.split hU hd).len_eq.symm
  apply Finset.sum_congr rfl
  intro k _
  rw [← (B.gate (m.g k)).len_eq (m.sectors.block k ⊓ U), map_inf,
    (m.support k).gate_fix (m.on_bits k) m.clean]

lemma value_turn (hU : B.Here m.desk U) (hf : B.On m.desk f) :
    value (m.turn U) (m.turnF f) = value U f := by
  rw [value_integral, value_integral]
  apply MeasureTheory.integral_congr_ae
  refine Filter.Eventually.of_forall (fun t => ?_)
  simp only [density, upper, cut_turn, m.len_turn hU m.clean]
  rw [← turn_inf, m.len_turn (hU.inf (hf t)) m.clean]

/-- The copies used in the cone definition. -/
def echo (r : K) := B.gate (m.g r) m.X

lemma echo_here (r) : B.Here m.desk (m.echo r) :=
  m.here.gate (m.on_bits r) le_rfl

lemma len_echo (r) : len (m.echo r) = len m.X := (B.gate _).len_eq _

variable [Neg K]

/-- The test at label `r`: shift per sector, offsetting by `-r`. -/
def test (r : K) := m.turn (m.echo (-r))

lemma test_here (r) : B.Here m.work (m.test r) :=
  m.turn_here (m.echo_here _)

lemma len_test (r) : len (m.test r) = len m.X :=
  (m.len_turn (m.echo_here _) m.clean).trans (m.len_echo _)

/-- Sampling on the test. -/
lemma sample (hU : B.Here S U) (hd : Disjoint S m.Z)
    (hu : Disjoint S (bits m.u)) (he : ∀ k, B.gate (m.g k) U = U) (r) :
    len (U ⊓ m.test r) = len U * len (m.test r) := by
  have h : U ⊓ m.echo (-r) = B.gate (m.g (-r)) (U ⊓ m.X) := by rw [echo, map_inf, he]
  rw [m.len_test, test]
  nth_rw 1 [← m.turn_fix hU hd he]
  rw [← turn_inf, m.len_turn _ (Finset.disjoint_union_left.mpr ⟨hd, m.clean⟩),
    h, (B.gate _).len_eq, hU.len_inf m.probe hu]
  exact (hU.mono Finset.subset_union_left).inf ((m.echo_here _).mono Finset.subset_union_right)

/-- The active charge on the test is bounded below via a movement estimate. -/
lemma lower {b : ℝ} (hb : 0 ≤ b) (hf : B.On (bits m.x) f) (h0 : len f = 0) (r) :
    -d1 (B.act (m.g (-r)) (paid m.X b f)) (paid m.X b f) ≤
      value (m.test r) (m.turnF (paid m.X b f)) := by
  rw [test, m.value_turn (m.echo_here _) (on_paid m.here b (hf.mono m.left)), echo]
  have h := value_d1 (B.gate (m.g (-r)) m.X) (B.act (m.g (-r)) (paid m.X b f)) (paid m.X b f)
  rw [value_act] at h
  have k := value_paid m.X hb f
  have zero := (apart (disjoint_bits.mpr m.xu)).value m.probe hf.over
  rw [zero, h0, mul_zero] at k
  linarith only [h, k]

end Move

end OAI.NumberTheory.BSD.C14.Many
