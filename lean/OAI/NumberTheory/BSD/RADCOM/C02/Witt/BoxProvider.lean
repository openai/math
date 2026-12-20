module

public import OAI.NumberTheory.BSD.RADCOM.C02.Witt.BoxAPI
public import OAI.NumberTheory.BSD.RADCOM.C02.Witt.DigitAPI
public import OAI.NumberTheory.RankCircuits.Prism
import OAI.NumberTheory.BSD.RADCOM.C02.Witt.BoxProduct
import OAI.NumberTheory.BSD.RADCOM.C02.Witt.ActiveIntegral

set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Witt

open OAI.NumberTheory.RankCircuits
namespace BoxProof
open Length Tape NumberField Filter Topology
open Digit.Pos (pull)
open PosLat (Same)

variable {p : Nat.Primes} {M : WeightPlan}

variable {s t : ℝ}

/-- Extensive convergence. -/
def Grows (u : ℕ → ℝ) (a : ℝ) : Prop :=
  Tendsto (fun i => u i / n i) limFilter (𝓝 a)

namespace Grows
variable {u v : ℕ → ℝ} {a b : ℝ}

lemma add (h : Grows u a) (k : Grows v b) : Grows (fun i => u i + v i) (a+b) := by
  unfold Grows at *
  simpa only [add_div] using h.add k

lemma sub (h : Grows u a) (k : Grows v b) : Grows (fun i => u i - v i) (a-b) := by
  unfold Grows at *
  simpa only [sub_div] using h.sub k

lemma const_mul (c : ℝ) (h : Grows u a) : Grows (fun i => c*u i) (c*a) := by
  unfold Grows at *
  simpa only [mul_div_assoc] using h.const_mul c

lemma linear (a : ℝ) : Grows (fun i => a*n i) a :=
  tendsto_const_nhds.congr (fun i => (mul_div_cancel_right₀ _ (n_pos_real i).ne').symm)

lemma nominal (p : Nat.Primes) (ht : 0 ≤ t) : Grows (nominal p t) t :=
  tendsto_nominal p ht

lemma layers (B : Box) : Grows (fun i => layers B i) B.h := tendsto_layers B

lemma compare (h : Grows u a) (k : Grows v b) (hab : a < b) :
    ∀ᶠ i in limFilter, u i ≤ v i := by
  unfold Grows at *
  exact (h.eventually_lt k hab).mono fun i hi =>
    ((div_lt_div_iff_of_pos_right (n_pos_real i)).mp hi).le

lemma upper (h : Grows u a) (p : Nat.Primes) (I : Band) (ht : 0 ≤ t)
    (hl : t < I.nuLo * a) :
    ∀ᶠ i in limFilter, ∀ (m : Mesh p i) (j : ℤ), Active p I m.r j →
      m.depth t ≤ (p.val:ℝ)^(-j) * u i := by
  filter_upwards [(nominal p ht).compare (h.const_mul _) hl] with i hi m j hj
  rw [zpow_neg, le_inv_mul_iff₀ (W.qpow_pos _ _)]
  exact (hj.depth_le t).trans ((div_le_iff₀' I.nuLo_pos).mpr hi)

lemma lower (h : Grows u a) (p : Nat.Primes) (I : Band) (ht : 0 ≤ t)
    (hl : I.nuHi * a < t) :
    ∀ᶠ i in limFilter, ∀ (m : Mesh p i) (j : ℤ), Active p I m.r j →
      (p.val:ℝ)^(-j) * u i ≤ m.depth t := by
  filter_upwards [(h.const_mul _).compare (nominal p ht) hl] with i hi m j hj
  rw [zpow_neg, inv_mul_le_iff₀ (W.qpow_pos _ _)]
  exact ((le_div_iff₀' I.nuHi_pos).mpr hi).trans (hj.depth_ge t)

end Grows

variable {A B : Box} {w w' : ℝ}

lemma late_nonneg (hs : 0 ≤ s) (hl : (s + B.h*lg p)*B.nuHi < t) : 0 ≤ t :=
  (mul_nonneg (add_nonneg hs (mul_nonneg B.h_nonneg (lg_pos p).le)) B.nuHi_pos.le).trans hl.le

lemma late (hs : 0 ≤ s) (hl : (s + B.h*lg p)*B.nuHi < t) :
    ∀ᶠ i in limFilter, ∀ (m : Mesh p i) (j : ℤ), Active p B.band m.r j →
      pitch p j * (layers B i + (radixExp p s i:ℝ)) ≤ m.depth t := by
  have h := ((Grows.layers B).const_mul (lg p)).add (Grows.nominal p hs)
  filter_upwards [h.lower p B.band (late_nonneg hs hl)
    (by rw [add_comm, mul_comm, mul_comm (lg p)]; exact hl)] with i hi m j hj
  simpa only [pitch, nominal, lg, mul_assoc, mul_add] using hi m j hj

lemma early_precise (hl : t < (s - B.h*lg p)*B.nuLo) :
    Precise p s B t :=
  lt_sub_iff_add_lt'.mp ((div_lt_iff₀ B.nuLo_pos).mpr hl)

lemma crossing_estimate (k : ℤ) (hh : A.h < B.h) (ht : 0 ≤ t)
    (hl : t < (B.h - A.h)*lg p * min A.nuLo (A.nuLo / (p.val:ℝ)^k)) :
    ∀ᶠ i in limFilter, ∀ (m : Mesh p i) (j : ℤ), Active p A.band m.r j →
      m.depth t ≤ pitch p (max j (j+k)) * ((layers B i:ℝ)-layers A i) := by
  have h := ((Grows.layers B).sub (Grows.layers A)).const_mul (lg p)
  have hp := mul_pos (sub_pos.mpr hh) (lg_pos p)
  have h₁ : t < A.nuLo * (lg p * (B.h-A.h)) := by
    rw [mul_comm (lg p), mul_comm]
    exact hl.trans_le (mul_le_mul_of_nonneg_left (min_le_left ..) hp.le)
  have h₂ : t < A.nuLo * ((p.val:ℝ)^(-k) * (lg p * (B.h-A.h))) := by
    rw [← mul_assoc A.nuLo, zpow_neg, ← div_eq_mul_inv, mul_comm (lg p), mul_comm]
    exact hl.trans_le (mul_le_mul_of_nonneg_left (min_le_right ..) hp.le)
  filter_upwards [h.upper p A.band ht h₁,
    (h.const_mul _).upper p A.band ht h₂] with i hlow hhigh m j hj
  rw [pitch, mul_assoc]
  rcases le_total j (j+k) with hjk|hjk
  · rw [max_eq_right hjk, neg_add, zpow_add₀ (prime_pos p).ne', mul_assoc]
    exact hhigh m j hj
  · rw [max_eq_left hjk]
    exact hlow m j hj

variable {F : Type} [Field F] [NumberField F] (σ : FinEmb F p)

/-- Uniform precision before code reduction. -/
lemma safe (hw : Precise p w B t) (ht : 0 ≤ t) :
    ∀ᶠ i in limFilter, ∀ m : Mesh p i,
      LinearMap.ker (codeMap p F ((radix p w).val i)) ≤ boxCoord σ B t m := by
  filter_upwards [hw.eventually_depth_le ht] with i hi m
  refine le_iInf₂ fun j hj => code_ker_le_jet (radix_val p w i) ?_
  rw [pitch, mul_assoc, zpow_neg, le_inv_mul_iff₀ (W.qpow_pos _ _),
    mul_comm (Real.log _)]
  exact (hi.2 m j hj).trans (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right zero_le_one) (lg_pos p).le)

variable [DigitAPI] [PrismAPI] [IsGalois ℚ F]
variable (d : Dim M)

lemma coord_tight (B : Box) (t : ℝ) {i : ℕ} (m : Mesh p i) :
    Tight (boxCoord σ B t m) ⊤ := by
  by_cases h : ∃ j, Active p B.band m.r j
  · obtain ⟨j,hj⟩ := h
    rw [boxCoord_active σ t hj]
    exact (jet_chain (DigitAPI.attain_depth m t)).tight
  · rw [boxCoord_inactive σ t h]
    exact Tight.refl _

omit [NumberField F] [PrismAPI] [IsGalois ℚ F] in
lemma coord_shift_le (B : Box) (t : ℝ) {i : ℕ} (m : Mesh p i) :
    shift ⊤ (m.depth t) ≤ boxCoord σ B t m :=
  le_iInf₂ fun _ _ => shift_top_le_jet (DigitAPI.attain_depth m t)

lemma box_val (w : ℝ) (B : Box) (t : ℝ) :
    (box σ d w B t).val = boxRaw σ d w B t := by
  rw [box]
  refine Digit.Pos.val_of ⟨max t 0, le_max_right _ _, ?_⟩
  filter_upwards [eventually_depth_mono p (le_max_left t 0)] with i hi m
  exact ⟨(shift_anti (DigitAPI.attain_depth m t) (DigitAPI.attain_depth m _) (hi m)).trans
    (packed_shift_le (coord_shift_le σ B t m)), packed_tight (coord_tight σ B t m)⟩

lemma box_packed (w : ℝ) (B : Box) (t : ℝ) (i : ℕ) (m : Mesh p i) :
    (box σ d w B t).val i m = packed d (radix p w) i (boxCoord σ B t m) := by
  rw [box_val]
  rfl

lemma box_le (w : ℝ) (B : Box) (ht : 0 ≤ t) :
    box σ d w B t ≤ PosLat.shift ⊥ t := by
  rw [Digit.Pos.le_iff]
  refine Eventually.of_forall fun i m => ?_
  rw [box_packed, DigitAPI.val_shift _ ht, Digit.Pos.val_bot]
  exact packed_shift_le (coord_shift_le ..)

lemma box_thin (w : ℝ) (h : B.h = 0) (t : ℝ) :
    box σ d w B t ≤ ⊥ := by
  rw [Digit.Pos.le_iff]
  refine Eventually.of_forall fun i m => ?_
  have he : boxCoord σ B t m = ⊤ := by
    simp [boxCoord, layers, h, jet_pow_zero]
  rw [box_packed, he, packed_top]
  exact le_top

lemma box_mono (w : ℝ) (hAB : A ≤ B) (hst : s ≤ t) :
    box σ d w A s ≤ box σ d w B t := by
  rw [Digit.Pos.le_iff]
  filter_upwards [eventually_depth_mono p hst] with i hi m
  rw [box_packed, box_packed]
  refine packed_mono (le_iInf₂ fun j hj => ?_)
  rw [boxCoord_active σ _ (hj.mono hAB.1)]
  exact (jet_pow_mono (layers_mono hAB.2 i)).trans (jet_anti _ _ _ (hi m))

lemma box_cross (hu : Unram F p) (v : FinEmb F p) (g : Gal(F/ℚ)) (w : ℝ) (k : ℤ)
    (hb : A.band.translate (-(k:ℝ) * lg p) ≤ B.band)
    (hh : A.h < B.h) (ht : 0 ≤ t)
    (hl : t < (B.h - A.h)*lg p * min A.nuLo (A.nuLo / (p.val:ℝ)^k)) :
    box (v.comp g.toAlgHom.toRingHom) d w A t ≤
      box (v.comp (frobeniusAt v ^ k * g).toAlgHom.toRingHom) d w B t := by
  rw [Digit.Pos.le_iff]
  filter_upwards [crossing_estimate k hh ht hl] with i hi m
  rw [box_packed, box_packed]
  refine packed_mono (le_iInf₂ fun j hj => ?_)
  rw [boxCoord_active _ _ ((hj.translate m.r_pos k).mono hb)]
  exact jet_cross hu v g j k (DigitAPI.attain_depth m t)
    (layers_mono hh.le i) (hi m j hj)

omit [DigitAPI] [PrismAPI] in
lemma pos_same {D : Digit p M} {x y : D.Pos}
    (h : ∀ᶠ i in limFilter, ∀ m, x.val i m = y.val i m) :
    Same x y :=
  ⟨(Digit.Pos.le_iff ..).mpr (h.mono fun _ hi m => (hi m).ge),
   (Digit.Pos.le_iff ..).mpr (h.mono fun _ hi m => (hi m).le)⟩

lemma box_suffix (hs : 0 ≤ s) (ht : 0 ≤ t) (hw : Precise p w B (s+t)) :
    Same (box σ d w B (s+t) ⊔ PosLat.shift ⊥ s) (PosLat.shift (box σ d w B t) s) := by
  apply pos_same
  filter_upwards [eventually_depth_add p hs ht, safe σ hw (add_nonneg hs ht)]
    with i hadd hi m
  rw [DigitAPI.val_sup, DigitAPI.val_shift _ hs, DigitAPI.val_shift _ hs,
    Digit.Pos.val_bot, box_packed, box_packed]
  refine packed_suffix (fun x => ?_) (hi m)
  simp only [boxCoord, Submodule.mem_iInf, hadd m,
    smul_mem_jet (DigitAPI.attain_depth m s) (DigitAPI.attain_depth m t)]

lemma pull_box_change (ht : 0 ≤ t) (hw : Precise p w B t) (hw' : w ≤ w') :
    Same (pull (tapeDigit p F d w') ((Op.id F d).reduce (radix p w') (radix p w))
        (box σ d w B t))
      (box σ d w' B t) := by
  apply pos_same
  filter_upwards [eventually_radix_dvd p (hw.width_pos ht).le hw', safe σ hw ht]
    with i hd hi m
  rw [DigitAPI.val_pull, box_packed, box_packed]
  exact packed_change hd (hi m)

omit [PrismAPI] [IsGalois ℚ F] in
lemma pull_box_other (w : ℝ) {q : Nat.Primes} (h : p ≠ q) (s : ℝ) (B : Box) (t : ℝ) :
    Same (pull (tapeDigit p F d w)
        ((Op.scalar F d (radix q s).val).reduce (radix p w) (radix p w)) (box σ d w B t))
      (box σ d w B t) := by
  refine pos_same (Eventually.of_forall fun i m => ?_)
  rw [DigitAPI.val_pull, ambMap_scalar, radix_val q]
  exact comap_other _ h _

lemma pull_box_early (w : ℝ) (ht : 0 ≤ t) (hlt : t < (s - B.h*lg p)*B.nuLo) :
    pull (tapeDigit p F d w)
      ((Op.scalar F d (radix p s).val).reduce (radix p w) (radix p w))
        (box σ d w B t) ≤ ⊥ := by
  rw [Digit.Pos.le_iff]
  filter_upwards [safe σ (early_precise hlt) ht] with i hi m
  rw [Digit.Pos.val_bot, DigitAPI.val_pull, ambMap_scalar, box_packed]
  apply packed_scalar_kill
  intro x
  apply hi m
  rw [code_ker]
  exact ⟨x,rfl⟩

variable {d} {e : Dim M}
open scoped Classical

lemma pull_box_field {G : Type} [Field G] [NumberField G] [IsGalois ℚ G]
    (f : F →+* G) (τ : FinEmb G p) (C : Op F d G e)
    (hC : ∀ i (a : 𝓞 F) x, C i (a • x) = RingOfIntegers.mapRingHom f a • C i x)
    (w : ℝ) (B : Box) (t : ℝ) :
    pull (tapeDigit p F d w) (C.reduce (radix p w) (radix p w))
        (box τ e w B t) ≤ box (τ.comp f) d w B t := by
  rw [Digit.Pos.le_iff]
  refine Eventually.of_forall fun i m => ?_
  rw [DigitAPI.val_pull, box_packed, box_packed]
  refine packed_map C fun j k x hx => ?_
  rw [Submodule.mem_comap]
  simp only [boxCoord, Submodule.mem_iInf] at hx ⊢
  intro l hl
  exact jet_semilinear f τ _ (block_semilinear C f hC j k)
    (DigitAPI.attain_depth m t) (hx l hl)

lemma pull_matrix_of (C : Mat F d e) (w : ℝ)
    (hb : A.band = B.band) (hh : A.h ≤ B.h)
    (h : ∀ᶠ i in limFilter, ∀ (m : Mesh p i) (l : ℤ), Active p B.band m.r l →
      ∀ j k, Over.ofR (Ainf p) (C i j k) ∈ jet σ l (layers B i - layers A i) (m.depth t)) :
    pull (tapeDigit p F d w) ((Op.ofMatrix C).reduce (radix p w) (radix p w))
        (box σ e w B t) ≤ box σ d w A t := by
  rw [Digit.Pos.le_iff]
  filter_upwards [h] with i hi m
  rw [DigitAPI.val_pull, box_packed, box_packed]
  refine packed_map _ fun j k x hx => ?_
  rw [Submodule.mem_comap, ambMap_mul _ _ (block_matrix C j k)]
  simp only [boxCoord, hb, Submodule.mem_iInf] at hx ⊢
  intro l hl
  rw [← Nat.sub_add_cancel (layers_mono hh i)]
  exact jet_mul (hi m l hl j k) (hx l hl)

lemma pull_box_matrix (C : Mat F d e) (w : ℝ) (B : Box) (t : ℝ) :
    pull (tapeDigit p F d w) ((Op.ofMatrix C).reduce (radix p w) (radix p w))
        (box σ e w B t) ≤ box σ d w B t := by
  apply pull_matrix_of _ _ _ rfl le_rfl
  simp [jet_pow_zero]

lemma pull_box_deep (C : Mat F d e)
    (hC : ∀ᶠ i in limFilter, ∀ j k, ‖σ (C i j k)‖ ≤ Real.exp (-s * n i))
    (w : ℝ) (hb : A.band = B.band) (hh : A.h ≤ B.h)
    (ht : 0 ≤ t) (hl : t < B.nuLo * (s - lg p * (B.h - A.h))) :
    pull (tapeDigit p F d w) ((Op.ofMatrix C).reduce (radix p w) (radix p w))
        (box σ e w B t) ≤ box σ d w A t := by
  apply pull_matrix_of _ _ _ hb hh
  have h := (Grows.linear s).sub (((Grows.layers B).sub (Grows.layers A)).const_mul (lg p))
  filter_upwards [hC, h.upper p B.band ht hl] with i hi hbudget m l hl j k
  apply deep_entry (s := s * n i)
  · rw [← neg_mul]
    exact hi j k
  · rw [Nat.cast_sub (layers_mono hh i), mul_comm _ (Real.log _)]
    exact hbudget m l hl

end BoxProof
end OAI.NumberTheory.BSD.RADCOM.Witt

/-! ## Lengths and service -/

namespace OAI.NumberTheory.BSD.RADCOM.Witt
namespace BoxProof

open OAI.NumberTheory.RankCircuits
open Length Tape NumberField Filter Topology
open Digit.Pos (pull)
open PosLat (Same)

variable {p : Nat.Primes} {M : WeightPlan}


def HasCost (M : WeightPlan) (f : ∀ i, Mesh p i → ℝ) (a : ℝ) : Prop :=
  Tendsto (fun i => Mesh.avg (f i) / ((n i : ℝ)^2 * M.val i)) limFilter (𝓝 a)

section
variable {f g : ∀ i, Mesh p i → ℝ} {a b : ℝ}

lemma HasCost.sub (h : HasCost M f a) (k : HasCost M g b) :
    HasCost M (fun i m => f i m - g i m) (a-b) := by
  unfold HasCost at *
  simpa only [Mesh.avg_sub, sub_div] using h.sub k

variable [DigitAPI] {D : Digit p M} (x : D.Pos)

lemma HasCost.eq (h : HasCost M f a)
    (he : ∀ᶠ i in limFilter, ∀ m, colength (x.val i m) = f i m) :
    PosLat.len x = a := by
  unfold HasCost at h
  apply tendsto_nhds_unique (DigitAPI.tendsto_nlen x)
  refine h.congr' ?_
  filter_upwards [he] with i hi
  rw [Digit.Pos.nlen]
  simp only [hi]

lemma HasCost.le (h : HasCost M f a)
    (he : ∀ᶠ i in limFilter, ∀ m, f i m ≤ colength (x.val i m)) :
    a ≤ PosLat.len x := by
  refine le_of_tendsto_of_tendsto h (DigitAPI.tendsto_nlen x) ?_
  filter_upwards [he] with i hi
  exact div_le_div_of_nonneg_right (Mesh.avg_mono hi) (by positivity)

end

variable (d : Dim M) (B : Box) {t s : ℝ}

def bill (p : Nat.Primes) (t : ℝ) (f : ℝ → ℝ) (i : ℕ) (m : Mesh p i) : ℝ :=
  Fintype.card (d.idx i) * (layers B i * (nominal p t i * f m.r))

lemma cost_bill (ht : 0 ≤ t) {f : ℝ → ℝ} {a : ℝ}
    (hf : Tendsto (fun i => Mesh.avg (fun m : Mesh p i => f m.r)) limFilter (𝓝 a)) :
    HasCost M (bill d B p t f) (t * (d.ratio * (B.h * a))) := by
  have h := (tendsto_nominal p ht).mul (d.tendsto_ratio.mul ((tendsto_layers B).mul hf))
  refine h.congr fun i => ?_
  unfold bill
  rw [Mesh.avg_const_mul, Mesh.avg_const_mul, Mesh.avg_const_mul]
  ring

open Folding (density)

lemma cost_mass (p : Nat.Primes) (ht : 0 ≤ t) :
    HasCost M (bill d B p t (density p B.band id)) (t * (d.ratio * B.mass)) :=
  cost_bill d B ht (Folding.tendsto_id p B.band)

lemma cost_vol (p : Nat.Primes) (ht : 0 ≤ t) :
    HasCost M (bill d B p t (density p B.band (fun _ => 1))) (t * (d.ratio * B.vol)) :=
  cost_bill d B ht (Folding.tendsto_one p B.band)

variable [PrismAPI] [DigitAPI]
variable {F : Type} [Field F] [NumberField F] [IsGalois ℚ F] (σ : FinEmb F p)
variable {w : ℝ}

theorem len_box (ht : 0 ≤ t) (hw : Precise p w B t) :
    PosLat.len (box σ d w B t) = t * (d.ratio * B.mass) := by
  apply (cost_mass d B p ht).eq
  filter_upwards [safe σ hw ht] with i hi m
  rw [box_packed, packed_length ((coord_tight σ B t m).sized) (hi m), bill]
  by_cases h : ∃ j, Active p B.band m.r j
  · obtain ⟨j,hj⟩ := h
    rw [boxCoord_active σ t hj, jet_length, max_eq_left (m.depth_nonneg t), m.depth_eq,
      Folding.active_id _ _ m.r_pos hj, mul_comm _ m.r]
  · rw [boxCoord_inactive σ t h, colength_top, Folding.inactive _ h]
    ring

theorem len_pull_box (hs : 0 ≤ s) (hl : (s + B.h*lg p)*B.nuHi < t)
    (hw : Precise p w B t) :
    PosLat.len (pull (tapeDigit p F d w)
        ((Op.scalar F d (radix p s).val).reduce (radix p w) (radix p w))
        (box σ d w B t)) = t * (d.ratio * B.mass) - s * (d.ratio * B.vol) := by
  have ht := late_nonneg hs hl
  apply ((cost_mass d B p ht).sub (cost_vol d B p hs)).eq
  filter_upwards [safe σ hw ht, late hs hl] with i hi hbudget m
  rw [DigitAPI.val_pull, ambMap_scalar, box_packed,
    packed_scalar_length ((coord_tight σ B t m).sized) (hi m), bill, bill]
  by_cases h : ∃ j, Active p B.band m.r j
  · obtain ⟨j,hj⟩ := h
    rw [boxCoord_active σ t hj, colength_jet_pull (radix_val p s i) (hbudget m j hj),
      m.depth_eq, pitch, Folding.active_id _ _ m.r_pos hj, Folding.active _ m.r_pos hj]
    simp only [nominal, lg]
    ring
  · rw [boxCoord_inactive σ t h, Submodule.comap_top, colength_top,
      Folding.inactive _ h, Folding.inactive _ h]
    ring

open PrismRaw (changeColor)
variable {d}

lemma len_period (hu : Unram F p) (v : FinEmb F p)
    {a h : ℝ} (hh : 0 ≤ h) {ι : Type} [Finite ι]
    {f : ι → Band} (hf : Band.Partition a (a + lg p) f)
    (ht : 0 ≤ t) (hw : ∀ r, Precise p w ((f r).box h) t)
    {x : (tapeDigit p F d w).Pos}
    (hx : ∀ (g : Gal(F/ℚ)) r,
      box (v.comp g.toAlgHom.toRingHom) d w ((f r).box h) t ≤ x) :
    t * (d.ratio * Module.finrank ℚ F * (h * lg p)) ≤ PosLat.len x := by
  let B : Box := ⟨default, h, hh⟩
  let degree : ℝ := Module.finrank ℚ F
  rw [show d.ratio * Module.finrank ℚ F * (h * lg p) =
    d.ratio * (B.h * (degree * lg p)) by dsimp [degree,B]; ring]
  have hlim : Tendsto (fun i => Mesh.avg (fun m : Mesh p i => degree * m.r))
      limFilter (𝓝 (degree * lg p)) := by
    simp only [Mesh.avg_const_mul]
    exact ((Mesh.tendsto_avg_r p).mono_left limFilter_le).const_mul _
  apply (cost_bill d B (p := p) (f := fun y => degree*y) ht hlim).le
  obtain ⟨_, -, hvalid⟩ := x.valid
  filter_upwards [hvalid, eventually_all.mpr (fun g => eventually_all.mpr (fun r =>
      safe (changeColor v g) (hw r) ht)),
    eventually_all.mpr (fun g => eventually_all.mpr (fun r =>
      (Digit.Pos.le_iff ..).mp (hx g r)))] with i hi hsafe hbox m
  obtain ⟨r,j,hj⟩ := active_period m.r_pos hf
  have hj' : Active p ((f r).box h).band m.r j := hj
  have hcoord (g) := boxCoord_active (changeColor v g) t hj'
  have he : layers B i = layers ((f r).box h) i := by
    simp [layers, B, max_eq_left hh]
  rw [bill, he]
  refine le_trans ?_ (packed_period (d := d) (N := radix p w) hu v
    (DigitAPI.attain_depth m t) (hi m).2.sized (j := j) (q := layers ((f r).box h) i)
    (fun g => by rw [← hcoord]; exact hsafe g r m)
    (fun g => by rw [← hcoord, ← box_packed]; exact hbox g r m))
  rw [m.depth_eq]
  exact le_of_eq (by unfold degree; ring)

end BoxProof

open OAI.NumberTheory.RankCircuits

public theorem boxAPI [DigitAPI] [PrismAPI] : BoxAPI where
  box_val σ d w B t := BoxProof.box_val σ d w B t
  box_le σ d w B _ ht := BoxProof.box_le σ d w B ht
  box_thin σ d w _ h t := BoxProof.box_thin σ d w h t
  box_mono σ d w _ _ hAB _ _ _ hst := BoxProof.box_mono σ d w hAB hst
  box_cross hu v g d w k _ _ hb hh _ ht hl := BoxProof.box_cross d hu v g w k hb hh ht hl
  box_suffix σ d _ _ _ _ hs ht hw := BoxProof.box_suffix σ d hs ht hw
  pull_box_change σ d _ _ _ _ ht hw hw' := BoxProof.pull_box_change σ d ht hw hw'
  pull_box_matrix σ _ _ C w B t := BoxProof.pull_box_matrix σ C w B t
  pull_box_deep σ _ _ C _ hC w _ _ hb hh _ ht hl :=
    BoxProof.pull_box_deep σ C hC w hb hh ht hl
  pull_box_field f τ _ _ C hC w B t := BoxProof.pull_box_field f τ C hC w B t
  pull_box_other σ d w _ h s B t := BoxProof.pull_box_other σ d w h s B t
  pull_box_early σ d w _ _ _ _ ht hlt := BoxProof.pull_box_early σ d w ht hlt
  len_box σ d _ B _ ht hw := BoxProof.len_box d B σ ht hw
  len_pull_box σ d _ B _ _ hs hl hw := BoxProof.len_pull_box d B σ hs hl hw
  len_period hu v _ _ _ _ hh _ _ _ hf _ ht hw _ hx :=
    BoxProof.len_period hu v hh hf ht hw hx

end OAI.NumberTheory.BSD.RADCOM.Witt
