module
public import OAI.NumberTheory.BSD.RADCOM.C07.B.Two.Horizontal
public import OAI.NumberTheory.BSD.RADCOM.C04.Packet.Pricing
public import OAI.NumberTheory.BSD.RADCOM.C04.Packet.Fundamentals
public import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.JetLaw
import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.Total
public import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Product
public import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Cross
import OAI.NumberTheory.BSD.RADCOM.Cat.Meets.Basic

/-!
# Envelope calculus for the two-pair argument

Given a family indexed by sites of rectangular cuts, keep a bound
on the codimension of their simultaneous kernel.
-/

public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.SecondDiff
open Sheet OAI.NumberTheory.HeckeWeil.AR

section
variable {C : Sheet} [C.Length] [C.Tensor] [C.Rectangle] {G : Type*}

structure Envelope (X Y : C.Ob) (U V : G → C.Cut) (c : ℝ) : Prop where
  left (g) : U g ≤ X.full
  right (g) : V g ≤ Y.full
  big : ∃ K ≤ (X * Y).full, (X * Y).rk - len K ≤ c ∧ ∀ g, K ≤ X.cross Y (U g) (V g)

namespace Envelope
variable {X Y : C.Ob} {U V : G → C.Cut} {c : ℝ}

lemma of_finite [C.Complete]
    (hu : ∀ g, U g ≤ X.full) (hv : ∀ g, V g ≤ Y.full)
    (hf : ∀ s : Finset G, ∃ K ≤ (X * Y).full, (X * Y).rk - len K ≤ c ∧
      ∀ g ∈ s, K ≤ X.cross Y (U g) (V g)) :
    Envelope X Y U V c := by
  let cuts := fun g => X.cross Y (U g) (V g)
  refine ⟨hu, hv, meets _ cuts, meets_le_self .., ?_, meets_le _ cuts⟩
  refine le_of_tendsto' (tendsto_const_nhds.sub
    (Cut.len_lipschitz.continuous.continuousAt.tendsto.comp (tendsto_meetsFin _ cuts))) (fun s => ?_)
  obtain ⟨_,hk,hc,h⟩ := hf s
  exact (sub_le_sub_left (len_mono (le_meetsFin (f := cuts) (s := s) hk h)) _).trans hc

lemma tensor [C.ProductLength] (h : Envelope X Y U V c) (Z : C.Ob) :
    Envelope X (Y*Z) U (fun g => V g * Z.full) (c * Z.rk) := by
  obtain ⟨K,hk,hc,hle⟩ := h.big
  refine ⟨h.left, fun g => Cut.mul_le_full (h.right g) le_rfl, K * Z.full, ?_, ?_, ?_⟩
  · rw [← mul_assoc]
    exact Cut.mul_le_full hk le_rfl
  · rw [← mul_assoc, Ob.rk_mul, Cut.len_mul hk le_rfl, Ob.len_full, ← sub_mul]
    exact mul_le_mul_of_nonneg_right hc Z.rk_nonneg
  · intro g
    rw [← Ob.cross_bot_right Y Z (V g), ← Ob.cross_assoc, Ob.cross_bot_right]
    exact mul_le_mul_left (hle g) _

lemma map_cross (h : Envelope X Y U V c)
    {f t : C.Arr} {X' Y' : C.Ob} (hf : f :ₒ X ⟶ X') (ht : t :ₒ Y ⟶ Y') (g : G) :
    (f*t).map (X.cross Y (U g) (V g)) ≤ X'.cross Y' (f.map (U g)) (t.map (V g)) := by
  rw [← hf.src, ← ht.src, ← hf.tgt, ← ht.tgt]
  exact Arr.map_mul_cross_le (by rw [hf.src]; exact h.left _) (by rw [ht.src]; exact h.right _)

lemma iso (h : Envelope X Y U V c)
    {Y' : C.Ob} {f : C.Arr} (hf : f :ₒ Y ⟶ Y') (hi : f.Iso) :
    Envelope X Y' U (fun g => f.map (V g)) c := by
  obtain ⟨K,hk,hc,hle⟩ := h.big
  have hx : X.id :ₒ X ⟶ X := by constructor <;> simp
  have ho := hx.mul hf
  have ha := X.iso_id.mul hi
  refine ⟨h.left, (fun g => by rw [← hf.tgt]; exact Arr.map_le_full ..),
    (X.id * f).map K, ?_, ?_, ?_⟩
  · rw [← ho.tgt]; exact Arr.map_le_full ..
  · rw [ha.mono.len_map (by rwa [ho.src]), ← ho.tgt, ← ha.rk_eq, ho.src]; exact hc
  · intro g
    have he := h.map_cross hx hf g
    rw [Ob.map_id, inf_of_le_left (h.left g)] at he
    exact (Arr.map_mono _ (hle g)).trans he

end Envelope
end

open HMat

variable {y z : Finset ℕ} {W : Coh} [W.Coords] {P : GoodSet} [W.RRegular P] {b n r : ℚ}

lemma Pair.packetRow (p : Pair y) : PacketRow y p.row :=
  .pair p.hi p.hj p.ne p.hs

section
variable {E : Curve} {c K : ℝ} {q : PacketRF W P E}

lemma dbRect_eq (q : PacketRF W P E) (p : Pair y) (A B w) (g : E.dyadic) (n r : ℝ) :
    (q.rf A).dbRect (q.packet A p.row) B w n B.h g r r =
      (q.gS A B w).cross (W.η.ob (W.unary 0 n))
        (q.cut A B w p.row g r) (W.jet E 0 n g r) := by
  have h : (q.rf A).res B B w = ((q.rf A).S B w).id := (W.isRF _).res_self ..
  rw [Table.dbRect, B.box_h, h, W.η.arr_idT, Ob.ker_id, bot_sup_eq]

def threshold (B : Box) (r : ℝ) := B.nuLo * (B.h + r) + r

def coeff (p : Pair y) (B : Box) (c r : ℝ) (b : ℚ) :=
  (c * B.mass * ((p.D b 1).restr y).detP) *
    DiagBound.frac B 1 1 0 (threshold B r) (∅ : Finset Unit) 0

lemma frac_identity {G : Type*} (B : Box) {n : ℝ} (hn : 0 < n) (t : ℝ) :
    n * DiagBound.frac B n n 0 t (∅ : Finset G) 0 =
      DiagBound.frac B 1 1 0 t (∅ : Finset Unit) 0 := by
  simp only [DiagBound.frac, Finset.sum_empty, mul_zero, zero_add, sub_zero,
    ← add_one_mul, mul_one, div_eq_mul_inv, mul_inv_rev]
  field_simp

variable [PacketRF.Pricing] [JetLaw]

lemma envelope_zero (hq : q.Full y c K) (p : Pair y) (B : Box) (w : ℝ)
    (hb : 0 < b) (hn : 0 < n) {r : ℝ} (hr : 0 ≤ r) :
    Envelope (q.gS (p.D b n) B w) (W.η.ob (W.unary 0 n))
      (fun g => q.cut (p.D b n) B w p.row g r) (fun g => W.jet E 0 n g r)
      (coeff p B c r b * n) := by
  have ha := p.wall hb hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hrk : ((q.rf (p.D b n)).dbAmbient B w n).rk =
      c * B.mass * ((p.D b 1).restr y).detP * n * n := by
    change (q.gS (p.D b n) B w * W.η.ob (W.unary 0 n)).rk = _
    rw [Ob.rk_mul, hq.toCore.rk_gS ha.valid, p.detP_D hb hn, W.rk_eta, W.r_unary,
      max_eq_left hn'.le, ← mul_assoc]
  refine Envelope.of_finite (fun _ => hq.le ha.valid p.packetRow ..)
    (fun _ => (W.reg_jet ..).le) ?_
  intro s
  rcases B.h_nonneg.eq_or_lt with hb0|hb0
  · refine ⟨⊥, bot_le, ?_, fun _ _ => bot_le⟩
    change ((q.rf (p.D b n)).dbAmbient B w n).rk - _ ≤ _
    rw [hrk]
    simp [coeff, Box.mass, hb0.symm]
  have db := hq.diagBound ha.valid ha.pd p.packetRow hn' (.cast n) B w
  rw [p.span_D hb hn] at db
  have valid : DiagBound.Valid B n n 0 (threshold B r) (∅ : Finset E.dyadic) 0 :=
    ⟨hb0, le_rfl, hb0.le, by unfold threshold; positivity, by simp,
      by rw [Finset.sum_empty]; positivity⟩
  let t (g : E.dyadic) : DiagBound.Test E.dyadic := ⟨B.h,g,r,r⟩
  classical
  obtain ⟨K', hk, -, hg, hc⟩ := db valid (tests := s.image t) (by
    intro _ hm
    obtain ⟨g, -, rfl⟩ := Finset.mem_image.mp hm
    exact ⟨hb0.le, le_rfl, hr, hr, trivial, .inl (by simp [t, threshold])⟩)
  refine ⟨K', hk, hc.trans_eq ?_, ?_⟩
  · rw [Ob.len_full, hrk, coeff, ← frac_identity (G := E.dyadic) B hn']
    ring
  · intro g hmem
    rw [← dbRect_eq]
    exact hg (t g) (Finset.mem_image_of_mem t hmem)

lemma envelope_tag (hq : q.Full y c K) (p : Pair y) (B : Box) (w i : ℝ)
    (hb : 0 < b) (hn : 0 < n) {r : ℝ} (hr : 0 ≤ r) :
    Envelope (q.gS (p.D b n) B w) (W.η.ob (W.unary i n))
      (fun g => q.cut (p.D b n) B w p.row g r) (fun g => W.jet E i n g r)
      (coeff p B c r b * n) := by
  have hf : W.η.arr (W.unaryTag 0 i n) :ₒ W.η.ob (W.unary 0 n) ⟶ W.η.ob (W.unary i n) := by
    constructor
    · rw [W.η.src_arr, W.src_unaryTag]
    · rw [W.η.tgt_arr, W.tgt_unaryTag]
  simpa only [W.unaryTag_jet] using (envelope_zero hq p B w hb hn hr).iso hf
    (W.η.iso_arrT (W.iso_unaryTag ..))

end

variable [PacketRF.Pricing] [JetLaw] [Coh.HJetAPI] [Coh.MarkerAPI]

lemma envelope {E : Curve} {h : Color} {q : PacketRF W P (h.curve E)} {c K : ℝ}
    (hq : q.Full y c K) (p : Pair y) (s : Pair z) (B : Box) (w : ℝ)
    (hc : color s.i = h) (hb : 0 < b) {r : ℝ} (hr : 0 ≤ r) :
    ∃ C : ℝ, ∀ n, 0 < n →
      Envelope (q.gS (p.D b n) B w) (W.η.ob (W.horiz E (s.D b n)))
        (fun g => q.cut (p.D b n) B w p.row g r)
        (fun g => (s.shearMap W E b n).map (W.hjet E h (s.plain b n) s.i g r))
        (C * n) := by
  let Z := W.η.ob (W.horiz E (b • diagId (z.erase s.i)))
  refine ⟨coeff p B c r b * Z.rk, fun n hn => ?_⟩
  refine Envelope.iso (V := fun g : (h.curve E).dyadic => W.hjet E h (s.plain b n) s.i g r)
    ?_ (s.shearMap_on ..) (s.iso_shearMap W E hb hn)
  have ha := (DP.diagId {s.i}).rat_smul hn
  have hd := (DP.diagId (z.erase s.i)).rat_smul hb
  have dis : Disjoint ({s.i} : Finset ℕ) (z.erase s.i) := by simp
  rw [Pair.plain, W.horiz_add E ha.toPD hd.toPD dis, W.horiz_axis E _ hn,
    W.η.ob_mul (W.η.dom_all _) (W.η.dom_all _), mul_right_comm]
  simp only [W.hjet_add_left E ha hd dis (by simp) hc, W.hjet_axis E hc hn]
  exact (envelope_tag hq p B w s.i hb hn hr).tensor Z

end OAI.NumberTheory.BSD.RADCOM.SecondDiff
