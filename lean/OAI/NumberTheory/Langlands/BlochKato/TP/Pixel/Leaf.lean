module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.Stock.Etch
public import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.Brush
public import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.ScaleFits

/-!
# Pixel: finite comb realizing one row

P9 TP.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Pixel

set_option linter.unusedSectionVars false

open Studio Scale Real  Set Filter _root_.Topology
open scoped NNReal

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

open scoped Slices
variable {I : ℕ → Type}

open Light

universe u

lemma choice_array {D : Type u} (z : D) {p : ∀ n, I n → D → Prop}
    (h : ∀ᶠ n in uf.f, ∀ i, ∃ d, p n i d) :
    ∃ a : ∀ n, I n → D, ∀ᶠ n in uf.f, ∀ i, p n i (a n i) := by
  classical
  refine ⟨fun n i => if h : ∃ d, p n i d then h.choose else z, ?_⟩
  filter_upwards [h] with n hn i
  rw [dite_eq_left (hn i)]
  exact (hn i).choose_spec

variable (K) in
def blank : Echo K where
  I := Empty
  P := 0
  F := Empty.elim
  tag := Empty.elim
  side := false
  fee := 0
  r := 0
  deep := Empty.elim

variable {B : Type}

structure Leaf (R : Rates K) (l : LieQuotient K) (n : ℕ) (A : ℝ)
    (side : Bool) (Y : Pin) (p : Seam K) (α : B → TimeGroup K → ℝ) (c : Comb K) : Prop where
  ok : c.OK R
  edge (z) : c.P z = p z
  loss : c.loss ≤ blur n
  face : c.side = side
  fee : c.fee = Y
  rate : c.r = scrip R l A (gain n) Y
  reads (b) : Continuous (α b) ∧ c.Sampled (α b) (blur n / 2)

variable {R : Rates K} {l : LieQuotient K} {side : Bool}

lemma Fits.leaf [Fintype B] [R.Valid] {n A P} {α : B → TimeGroup K → ℝ}
    (f : Fits l A (gain n) P α) (o : Option ℝ) {p} (pr : Print p P)
    {Y} (pay : (f.stock o).Pays R side Y) :
    Leaf R l n A side Y p (fun b => tint o (α b)) ((f.stock o).echo R side Y).toComb :=
  ⟨(f.stock o).ok pay, pr.eqn, (f.stock o).echo_loss .., rfl, rfl, rfl,
    fun b => ⟨continuous_tint (f.cap b).choose_spec.1.continuous _,
      (f.stock o).echo_sampled R side Y b⟩⟩

lemma etches_leaves {b : Brush I K} {A : Allowance} {E : HS I K} {Y : RowSeq I Pin}
    {fee : HP I K} {α : B → Hue I K} (nn : 0 ≤ E) (short : E.Short)
    (draw : Draw fee (fun n i => Pole.pin K (Y n i)))
    (h : ∀ᶠ n in uf.f, ∀ i,
      Leaf R l n (A n) side (Y n i) (reps E n i) (fun j => α j n i) (b.c n i)) :
    b.Etches R E side fee ∧ ∀ j, b.Reads (α j) := by
  refine ⟨⟨nn,short,?_,?_,?_,?_⟩,?_⟩
  · apply (Studio.Slices.reel_pin draw).mpr
    filter_upwards [h] with n hn i
    rw [← (hn i).fee]
    exact ⟨⟨(hn i).ok.fee,le_rfl⟩,rfl⟩
  · have yr : RowQP (fun n i => Pin.width (Y n i)) := by
      simpa using draw.poleFit.width
    have ar := A.rows (I := I)
    have sr : RowQP (fun n i => scrip R l (A n) (gain n) (Y n i)) :=
      (toll_rows R l ar
        ((RowQP.const 2).mul (((RowQP.const 2).mul ar).mul ar))
        ((RowQP.const 10).mul (.uniform gain_qp))).add yr
    apply sr.congr
    filter_upwards [h] with n hn i using (hn i).rate.symm
  · apply draw.iff.mpr
    filter_upwards [h] with n hn i
    rw [(hn i).fee]
  · filter_upwards [h] with n hn i using
      ⟨(hn i).ok,(hn i).edge,(hn i).loss,(hn i).face⟩
  · intro j
    filter_upwards [h] with n hn i using (hn i).reads j


end OAI.NumberTheory.Langlands.BlochKato.TP.Pixel
