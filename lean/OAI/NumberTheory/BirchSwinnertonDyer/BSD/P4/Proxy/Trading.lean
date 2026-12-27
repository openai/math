module
-- The deck mask estimate in [Trade](Trade.lean) uses `Trade.sum`.
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Columns.Silence
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.RawPulse
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.IntRectWire
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.TidyPane

/-!
# Cost of sums and products of slot actions
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Proxy
open P2 P3 Columns _root_.CategoryTheory CategoryTheory
open scoped _root_.Matrix


open Log _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

variable {R : Realization} [R.World] {I J : Type} {b : Budget I} {x : I → ℝ}

/-- Simple profile condition, satisfied by our slots. -/
def Level (b : Budget I) (S : I → Pane arch) : Prop :=
  ∃ d : I → ℝ, ScaledModerate b.v b.T d ∧ ∀ i, (S i).depth = d i • Pole.atBase arch

variable {S : I → Pane arch}

lemma Level.pull (h : Level b S) (p : J → I) : Level (b.comp p) (fun i => S (p i)) :=
  h.elim fun _ ⟨hd,he⟩ => ⟨_,hd.comp p,fun _ => he _⟩

lemma Level.translate (h : Level b S) (l : I → Pole) :
    Level b (fun i => translate (S i) (l i)) :=
  h.elim fun _ ⟨hd,he⟩ => ⟨_,hd,fun i => (translate_depth ..).trans (he i)⟩

lemma Level.width (h : Level b S) :
    ScaledModerate b.v b.T (fun i => (S i).depth.width) := by
  obtain ⟨d,hd,e⟩ := h
  exact hd.congr fun i => by simp [e i]


lemma Level.eq (h : Level b S) (i) (y : PlaceOver arch) :
    (S i).depth y.lab = (S i).depth.width := by
  obtain ⟨d,-,e⟩ := h
  simp [e i]

lemma Level.fits (h : Level b S) (R : Realization) [R.World] (x : I → ℝ) :
    b.Fits (fun i => ((S i).obj (R.sWire (x i))).raw.shape) :=
  (R.tidy_sWire b x).fits (WidthOK.pane_iff.mpr h.width)


structure Trade (b : Budget I) (k : I → Pole)
    (w : ∀ i, Tone (R.sWire (x i)) arch) : Prop where
  paid (i) : Paid (k i) (w i)
  good {S T} (hs : Level b S) (ht : Level b T)
    (hm : ∀ i, (S i).CanMove (k i) (T i)) :
    R.plot.GoodOver b (fun i => (S i).transport (T i) (w i))

namespace Trade

variable {k l : I → Pole} {w z : ∀ i, Tone (R.sWire (x i)) arch}

lemma congr (h : Trade b k w) (e : ∀ i, w i = z i) : Trade b k z :=
  funext e ▸ h

lemma mono (h : Trade b k w) (le : ∀ i, k i ≤ l i) : Trade b l w where
  paid i := (h.paid i).mono (le i)
  good hs ht hm := h.good hs ht (fun i => (hm i).mono (le i))

lemma zero : Trade b k (fun i => (0 : Tone (R.sWire (x i)) arch)) where
  paid _ := .zero
  good hs ht hm := (Plot.GoodOver.zero (hs.fits R x) (ht.fits R x)).congr
    (fun i => (Pane.transport_zero (R.binary_sWire _) (hm i).sub).symm)


lemma add (h : Trade b k w) (g : Trade b k z) : Trade b k (fun i => w i + z i) where
  paid i := (h.paid i).add (g.paid i)
  good hs ht hm := ((h.good hs ht hm).add (g.good hs ht hm)).congr fun i =>
    (Pane.transport_add (R.binary_sWire _) ((h.paid i).allows (hm i))
      ((g.paid i).allows (hm i))).symm

lemma sub (h : Trade b k w) (g : Trade b k z) : Trade b k (fun i => w i - z i) where
  paid i := (h.paid i).sub (g.paid i)
  good hs ht hm := ((h.good hs ht hm).sub (g.good hs ht hm)).congr fun i =>
    (Pane.transport_sub (R.binary_sWire _) ((h.paid i).allows (hm i))
      ((g.paid i).allows (hm i))).symm

lemma mul (h : Trade b k w) (g : Trade b l z) :
    Trade b (fun i => k i + l i) (fun i => w i * z i) where
  paid i := (h.paid i).mul (g.paid i)
  good hs ht hm :=
    ((g.good hs (hs.translate l) (fun _ => canMove_translate ..)).comp
      (h.good (hs.translate l) ht (fun i => canMove_after (hm i)))).congr fun i =>
      (Pane.transport_mul (R.binary_sWire _) ((h.paid i).allows (canMove_after (hm i)))
        ((g.paid i).allows (canMove_translate ..))).symm


lemma sum [Fintype J] {w : J → ∀ i, Tone (R.sWire (x i)) arch}
    (h : ∀ j, Trade b k (w j)) :
    Trade b k (fun i => ∑ j, w j i) := by
  classical
  suffices ∀ s : Finset J, Trade b k (fun i => ∑ j ∈ s, w j i) from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using zero
  | insert j s hj ih =>
    simpa only [Finset.sum_insert hj] using (h j).add ih

lemma manyShape {n : I → Log.Shape} (fits : b.Fits n)
    (w : ∀ i, n i → Tone (R.sWire (x i)) arch)
    (h : Trade (x := fun ij : (Σ i, n i) => x ij.1) (b.comp Sigma.fst) (fun ij : (Σ i, n i) => k ij.1)
      (fun ij => w ij.1 ij.2)) :
    Trade b k (fun i => ∑ j, w i j) where
  paid i := .sum fun j _ => h.paid ⟨i,j⟩
  good {S T} hs ht hm := by
    exact (Plot.GoodOver.sum fits (fun i j => (S i).transport (T i) (w i j))
      (hs.fits R x) (ht.fits R x)
      (h.good (hs.pull Sigma.fst) (ht.pull Sigma.fst) (fun _ => hm _))).congr fun i =>
      (Pane.transport_sum (f := w i) (R.binary_sWire (x i)) (hm i).sub
        (fun j _ => (h.paid ⟨i,j⟩).allows (hm i))).symm


lemma many {n : I → ℕ} (hn : ScaledModerate b.v b.T (fun i => (n i : ℝ)))
    (w : ∀ i, Fin (n i) → Tone (R.sWire (x i)) arch)
    (h : Trade (x := fun ij : (Σ i, Fin (n i)) => x ij.1) (b.comp Sigma.fst) (fun ij : (Σ i, Fin (n i)) => k ij.1)
      (fun ij => w ij.1 ij.2)) :
    Trade b k (fun i => ∑ j, w i j) :=
  manyShape (n := fun i => .of (Fin (n i)))
    (hn.congr fun _ => congrArg _ (Fintype.card_fin _).symm) w h

lemma cases (p : I → Prop)
    (h : Trade (b.comp Subtype.val) (fun i : Subtype p => k i) (fun i => w i))
    (g : Trade (b.comp Subtype.val) (fun i : {i // ¬ p i} => k i) (fun i => w i)) :
    Trade b k w where
  paid i := by
    by_cases e : p i
    · exact h.paid ⟨i,e⟩
    · exact g.paid ⟨i,e⟩
  good hs ht hm :=
    Plot.GoodOver.cases p
      (h.good (hs.pull _) (ht.pull _) (fun _ => hm _))
      (g.good (hs.pull _) (ht.pull _) (fun _ => hm _))

lemma neg (h : Trade b k w) : Trade b k (fun i => -w i) :=
  (zero.sub h).congr (fun _ => zero_sub _)

lemma one : Trade b (fun _ => 0) (fun i => (1 : Tone (R.sWire (x i)) arch)) where
  paid _ := .one
  good hs ht hm :=
    ((R.tidy_sWire b x).pane_move (WidthOK.pane_iff.mpr hs.width)
      (WidthOK.pane_iff.mpr ht.width) hm).congr fun i =>
        (Pane.transport_one (R.binary_sWire (x i)) (hm i)).symm

end Trade
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Proxy
