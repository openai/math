module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Display
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.PromoSplit
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.WireBox.Records.Lifted

/-!
# Linear tests for coated wire families

The splittings and operations for E and B are cheap locally, via
the Strict records. Thus cheap globally.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Dart.Coated

open Log Wide _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound _root_.CategoryTheory CategoryTheory

variable {I J : Type} {C : Context} {u : I → ℝ} {s : I → Set ℝ} {D : I → Dart}

variable {X : I → TreeWire C} (h : Coated u X)
include h

variable {a b : I → Pole (Place ℚ)} {v : I → Place ℚ} {k l k' l' m : I → ℝ}

lemma inc (ma : PoleCtrl u a) (mb : PoleCtrl u b)
    (ha : ∀ i, (X i).High (a i)) (ab : ∀ i, a i ≤ b i) :
    Promo C (.basic u) (fun i => (X i).support)
      (fun i => (X i).wide.inc (ha i) (ab i)) := by
  refine Promo.locally (h.local ?_)
  intro V r W _ S x p t
  let A : W.Cap := ⟨a ∘ r,(ma.comp r).mono W.b.v_lin⟩
  let B : W.Cap := ⟨b ∘ r,(mb.comp r).mono W.b.v_lin⟩
  have H := (p.high A).mpr fun _ => ha _
  have e : A ≤ B := fun _ => ab _
  exact (p.lifts_inc H e).promo (t.strictE A H)
    (t.strictE B (H.trans (P2.Ctrl.deg_mono e))) S

lemma tr (mv : ExpLin u (Place.sizeR ∘ v)) (mk : ExpLin u k) (ml : ExpLin u l)
    (mk' : ExpLin u k') (ml' : ExpLin u l')
    (hk : ∀ i, k' i ≤ k i) (hl : ∀ i, l' i ≤ l i) :
    Promo C (.basic u) (fun i => (X i).support)
      (fun i => ((X i).wide.band (v i)).tr (hk i) (hl i)) := by
  refine Promo.locally (h.local ?_)
  intro V₀ r W _ S x p t
  let V : W.Plc := ⟨v ∘ r,(mv.comp r).mono W.b.v_lin⟩
  let K : W.Depth := ⟨k ∘ r,(mk.comp r).mono W.b.v_lin⟩
  let L : W.Depth := ⟨l ∘ r,(ml.comp r).mono W.b.v_lin⟩
  let K' : W.Depth := ⟨k' ∘ r,(mk'.comp r).mono W.b.v_lin⟩
  let L' : W.Depth := ⟨l' ∘ r,(ml'.comp r).mono W.b.v_lin⟩
  have f := p.lifts_tr V (show K' ≤ K from fun _ => hk _) (show L' ≤ L from fun _ => hl _)
  exact f.promo (t.strictB ..) (t.strictB ..) S

lemma read (mv : ExpLin u (Place.sizeR ∘ v)) (ma : PoleCtrl u a)
    (mk : ExpLin u k) (ml : ExpLin u l)
    (ha : ∀ i, (X i).High (a i)) (hk : ∀ i, k i ≤ -(a i) (v i)) :
    Promo C (.basic u) (fun i => (X i).support)
      (fun i => (X i).wide.read (v i) (l i) (ha i) (hk i)) := by
  refine Promo.locally (h.local ?_)
  intro V₀ r W _ S x p t
  let V : W.Plc := ⟨v ∘ r,(mv.comp r).mono W.b.v_lin⟩
  let A : W.Cap := ⟨a ∘ r,(ma.comp r).mono W.b.v_lin⟩
  let K : W.Depth := ⟨k ∘ r,(mk.comp r).mono W.b.v_lin⟩
  let L : W.Depth := ⟨l ∘ r,(ml.comp r).mono W.b.v_lin⟩
  have H := (p.high A).mpr fun _ => ha _
  have f := p.lifts_read V L H (show K ≤ -V.get A from fun _ => hk _)
  exact f.promo (t.strictE A H) (t.strictB ..) S

lemma good_E (ma : PoleCtrl u a) (ha : ∀ i, (X i).High (a i)) :
    C.tame.GoodObj u (fun i => (X i).wide.E (a i)) := by
  have p := h.inc ma ma ha (fun _ => le_rfl)
  simp_rw [Data.inc_refl] at p
  exact p.good

lemma good_B (mv : ExpLin u (Place.sizeR ∘ v)) (mk : ExpLin u k) (ml : ExpLin u l) :
    C.tame.GoodObj u (fun i => ((X i).wide.band (v i)).B (k i) (l i)) := by
  have p := h.tr mv mk ml mk ml (fun _ => le_rfl) (fun _ => le_rfl)
  simp_rw [BandData.tr_refl] at p
  exact p.good

lemma split (mv : ExpLin u (Place.sizeR ∘ v))
    (mk : ExpLin u k) (ml : ExpLin u l) (mm : ExpLin u m)
    (hk : ∀ i, k i ≤ l i) (hl : ∀ i, l i ≤ m i) :
    PromoSplits C (.basic u) (fun i => (X i).support)
      (fun i => ((X i).wide.band (v i)).tr (hk i) (le_refl (m i)))
      (fun i => ((X i).wide.band (v i)).tr le_rfl (hl i)) := by
  refine PromoSplits.locally (h.local ?_)
  intro V₀ r W _ S x p t
  let V : W.Plc := ⟨v ∘ r,(mv.comp r).mono W.b.v_lin⟩
  let K : W.Depth := ⟨k ∘ r,(mk.comp r).mono W.b.v_lin⟩
  let L : W.Depth := ⟨l ∘ r,(ml.comp r).mono W.b.v_lin⟩
  let M : W.Depth := ⟨m ∘ r,(mm.comp r).mono W.b.v_lin⟩
  have f := p.splits_band V (show K ≤ L from fun _ => hk _) (show L ≤ M from fun _ => hl _)
  exact PromoSplits.vp S (t.strictB ..) (t.strictB ..) (t.strictB ..) f

lemma bump (mv : ExpLin u (Place.sizeR ∘ v)) (ma : PoleCtrl u a) (mb : PoleCtrl u b)
    (ha : ∀ i, (X i).wide.High (a i))
    (hab : ∀ i, Bump (v i) (a i) (b i)) :
    PromoSplits C (.basic u) (fun i => (X i).support)
      (fun i => (X i).wide.inc (ha i) (hab i).le)
      (fun i => (X i).wide.read (v i) (-(a i) (v i)) ((ha i).mono (hab i).le) le_rfl) := by
  refine PromoSplits.locally (h.local ?_)
  intro V₀ r W _ S x p t
  let V : W.Plc := ⟨v ∘ r,(mv.comp r).mono W.b.v_lin⟩
  let A : W.Cap := ⟨a ∘ r,(ma.comp r).mono W.b.v_lin⟩
  let B : W.Cap := ⟨b ∘ r,(mb.comp r).mono W.b.v_lin⟩
  have H := (p.high A).mpr fun _ => ha _
  have e : V.Bump A B := fun _ => hab _
  exact PromoSplits.vp S (t.strictE A H)
    (t.strictE B (H.trans (P2.Ctrl.deg_mono e.le))) (t.strictB ..) (p.splits_bump H e)

lemma detect (mv : ExpLin u (Place.sizeR ∘ v)) (ma : PoleCtrl u a) (mb : PoleCtrl u b)
    (ha : ∀ i, (X i).Low (a i)) (hb : ∀ i, (X i).High (b i))
    (hab : ∀ i, Bump (v i) (a i) (b i)) :
    PromoDetect C (.basic u) (fun i => (X i).support)
      (fun i => (X i).wide.read (v i) (-(a i) (v i)) (hb i) le_rfl) := by
  refine PromoDetect.locally (h.local ?_)
  intro V₀ r W _ S x p t
  let V : W.Plc := ⟨v ∘ r,(mv.comp r).mono W.b.v_lin⟩
  let A : W.Cap := ⟨a ∘ r,(ma.comp r).mono W.b.v_lin⟩
  let B : W.Cap := ⟨b ∘ r,(mb.comp r).mono W.b.v_lin⟩
  have H := (p.high B).mpr fun _ => hb _
  have e : V.Bump A B := fun _ => hab _
  exact PromoDetect.vp S (t.strictE B H) (t.strictB ..)
    (p.detect_isSplitMono ((p.low A).mpr fun _ => ha _) H e)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Dart.Coated
