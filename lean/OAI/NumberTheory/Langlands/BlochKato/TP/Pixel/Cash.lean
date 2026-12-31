module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.Brush
public import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.Buoy
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.HT

/-!
# Pixel: time bounds for tags and values

P9 TP.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Pixel



open Studio Filter Scale Real

variable {I J : ℕ → Type}

/-- Tag radii are quasipolynomial. -/
def Budgeted {K : Type} (z : ∀ n, I n → TimeGroup K) : Prop :=
  TimeFit (fun n i => (z n i).1.toAdd)

lemma Budgeted.inv {K : Type} [Group K] {z : ∀ n, I n → TimeGroup K}
    (h : Budgeted z) : Budgeted (fun n i => (z n i)⁻¹) := TimeFit.neg h

lemma Budgeted.div {K : Type} [Group K] {z w : ∀ n, I n → TimeGroup K}
    (h : Budgeted z) (g : Budgeted w) : Budgeted (fun n i => z n i / w n i) := by
  simp only [div_eq_mul_inv]
  exact TimeFit.add h (TimeFit.neg g)

/-- Values quasipolynomial at any budgeted array. -/
def Cash {K : Type} (f : Hue I K) : Prop :=
  ∀ {J : ℕ → Type} (s : ∀ n, J n → I n),
    ∀ {z}, Budgeted z → RowQP (fun n j => f n (s n j) (z n j))

lemma Letter.qp {K : Type} [Group K] [TopologicalSpace K] {l : LieQuotient K}
    {α} (h : Letter l α) {z : ∀ n, I n → TimeGroup K} (b : Budgeted z) :
    RowQP (fun n i => α (z n i)) := by
  obtain ⟨C,h⟩ := h
  obtain ⟨m, hm⟩ := exists_nat_gt C
  refine ((RowQP.const C).mul (RowQP.pow b m)).of_abs_le ?_
  filter_upwards with n i
  apply (h.bound _).trans
  rw [← exp_nat_mul]
  have := h.one_le
  gcongr


lemma Letter.cash {K : Type} [Group K] [TopologicalSpace K] {l : LieQuotient K}
    {α} (h : Letter l α) :
    Cash (I := I) (fun _ _ => α) := by
  intro _ _ _ b
  exact h.qp b

lemma Cash.cuff {K : Type} {f : Hue I K} (h : Cash f) (t : RowSeq I ℝ) :
    Cash (fun n i => cuffed (t n i) (f n i)) := by
  intro _ s _ b
  exact (h s b).abs.of_abs_le (.of_forall fun _ _ => abs_cuffed_le ..)

lemma Buoy.Floats.tags {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K] {x : Buoy I K}
    (h : x.Floats) (u : Mesh K) (s : ∀ n, J n → I n)
    (k : ∀ n j, (x.lace u n (s n j)).I) :
    Budgeted (fun n j => (x.lace u n (s n j)).tag (k n j)) := by
  obtain ⟨c,hc,h⟩ := h
  refine ⟨c,hc,?_⟩
  filter_upwards [h] with n h j
  rw [abs_of_pos (exp_pos _)]
  exact (h _ _ (x.tag_pos u _ _ _)).2

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K] {b : Brush I K} {R : Rates K} {E : HS I K} {side : Bool} {fee : HP I K}


lemma Brush.Etches.tags (h : b.Etches R E side fee)
    (t : ∀ n, J n → b.teeth n) :
    Budgeted (fun n j => (b.c n (t n j).1).tag (t n j).2) := by
  obtain ⟨T,q,g⟩ := h.short
  refine ⟨_,q,?_⟩
  filter_upwards [g,h.ok] with n gn hn j
  obtain ⟨ok,p,-⟩ := hn (t n j).1
  rw [abs_of_pos (exp_pos _)]
  apply exp_le_exp.mpr
  apply gn (t n j).1
  rw [← p]
  exact (ok.pos _).ne'

lemma Brush.Etches.sample (h : b.Etches R E side fee) {f : Hue I K} (g : Cash f) :
    RowQP (b.sample f) :=
  g (J := b.teeth) (fun _ t => t.1) (h.tags (fun _ x => x))

end OAI.NumberTheory.Langlands.BlochKato.TP.Pixel

