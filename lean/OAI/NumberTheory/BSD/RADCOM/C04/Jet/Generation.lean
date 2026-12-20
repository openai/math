module
public import OAI.NumberTheory.HeckeWeil.AR.Generation
import OAI.NumberTheory.HeckeWeil.AR.Ind
import OAI.NumberTheory.HeckeWeil.AR.Height

/-!
# Dual generation and comparison of specialized flags
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Jet

open OAI.NumberTheory.HeckeWeil.AR MeasureTheory

/-- Counterpart of `OAI.NumberTheory.HeckeWeil.AR.right_bound` with the increment bounded above. -/
lemma left_bound (f g : ℝ → ℝ) (hf : Antitone f) {T : ℝ} (hT : 0 ≤ T)
    (inc : ∀ a b, 0 ≤ a → a ≤ b → b ≤ T → g b - g a ≤ (b - a) * f a) :
    g T - g 0 ≤ ∫ t in (0 : ℝ)..T, f t := by
  have hc := right_bound (fun t => - f (T - t)) (fun t => g (T - t))
    (fun _ _ h => neg_le_neg (hf (sub_le_sub_left h T))) hT (by
      intro a b ha hab hb
      have e := inc (T - b) (T - a) (sub_nonneg.mpr hb) (sub_le_sub_left hab _)
        (sub_le_self _ ha)
      rw [show T - a - (T - b) = b - a by ring] at e
      simpa [mul_neg] using neg_le_neg e)
  rw [intervalIntegral.integral_neg, intervalIntegral.integral_comp_sub_left, sub_zero, sub_self] at hc
  simpa using neg_le_neg hc

variable {X Y : Type*} [Flags X] [WBT Y] {T : ℝ} {f g : X}

/-- Length upper bound by specialized suffixes. -/
lemma suffix_len {S : Obj X → ℝ → Y} (s : IsSpec S) (hT : 0 ≤ T)
    (hf : InCap 0 T f) {y : Y} (hy : InCap 0 T y)
    (hub : ∀ t, 0 ≤ t → t ≤ T → y ≤ shift (S (cut f t) (T - t)) t) :
    len y ≤ len f := by
  rw [len_capped hT hf]
  have endl : len (y ⊓ anchor T) - len (y ⊓ anchor 0) = len y := by
    rw [inf_eq_left.mpr hy.2, inf_eq_right.mpr hy.1]
    simp
  rw [← endl]
  refine left_bound _ (fun t => len (y ⊓ anchor t)) (fun _ _ h =>
    len_mono (antitone_cut f h)) hT ?_
  intro a b ha hab hb
  have i : y ⊓ anchor b ≤ shift (S (cut f a) (b - a)) a := by
    refine (inf_le_inf_right _ (hub a ha (hab.trans hb))).trans ?_
    rw [show anchor b = shift (anchor (b - a) : Y) a by rw [shift_anchor, sub_add_cancel],
      ← shift_inf, s.inf_anchor _ (sub_nonneg.mpr hab) (sub_le_sub_right hb _)]
  calc
    len (y ⊓ anchor b) - len (y ⊓ anchor a) = gap (y ⊓ anchor b) (anchor a) := by
      rw [gap_eq, inf_assoc, inf_eq_right.mpr (anchor_mono hab)]
    _ ≤ gap (shift (S (cut f a) (b - a)) a) (anchor a) := gap_mono_left i _
    _ = (b - a) * len (cut f a) := by
      rw [← shift_origin, gap_shift, gap_of_ge (s.nonneg ..), s.len _ (sub_nonneg.mpr hab)]
      simp

variable {R : X → Y}

lemma specialize_le (m : Monotone R) (s : IsSpec (specialize R))
    (l : ∀ x, len (R x) = len x)
    (hT : 0 ≤ T) (hf : InCap 0 T f) (hg : InCap 0 T g)
    (cmp : ∀ a b, 0 < a → a < b → b ≤ T →
      specialize R (cut f b) (b - a) ≤ specialize R (cut g a) (b - a)) :
    R f ≤ R g := by
  have cf := specialize_cap m s hT hf
  have cg := specialize_cap m s hT hg
  have cp : InCap 0 T (R f ⊔ R g) :=
    ⟨cf.1.trans le_sup_left, sup_le cf.2 cg.2⟩
  apply sup_eq_right.mp
  symm
  apply cg.capped.tight.eq_of_len cp.capped.tight le_sup_right
  rw [l g]
  refine suffix_len s hT hg cp ?_
  intro a ha hT'
  rcases ha.eq_or_lt with rfl | ha'
  · simpa [hg.cut_top (show (0:ℝ) ≤ 0 from le_rfl), s.top hT] using cp.2
  have aux (x : X) (hx : InCap 0 T x)
      (h : ∀ b, a < b → b ≤ T →
        specialize R (cut x b) (b - a) ≤ specialize R (cut g a) (b - a)) :
      R x ≤ shift (specialize R (cut g a) (T - a)) a := by
    apply (generation m s hT hx (l x).le).2
    rintro _ ⟨b, ⟨hb, hb'⟩, rfl⟩
    rcases lt_or_ge a b with hab | hab
    · apply (le_sup_left (b := anchor a)).trans
      rw [s.sup_anchor _ ha hab.le, shift_le_shift_iff]
      exact (h b hab hb').trans (s.mono_time _ (sub_le_sub_right hb' _))
    · refine (s.cap _ hb).2.trans ((anchor_mono hab).trans ?_)
      rw [← shift_origin, shift_le_shift_iff]
      exact s.nonneg ..
  exact sup_le (aux f hf (fun b hab hb => cmp a b ha' hab hb))
    (aux g hg (fun _ hab _ => s.mono (antitone_cut g hab.le) _))


/-! ## Generation as a closed additive cone -/

/-- Take a positive bounded flag `f`. A closed set `G` containing 0,
closed under cone addition, and containing dilated positive-level
indicators of `f`, contains `f`.

Use a length potential—largest length attainable in `G` below both the
flag and a scalar bound. Adding one layer shows increment lower bounds.
-/
lemma cone_generation (G : Set X) (hG : IsClosed G)
    (zero : (0:X) ∈ G)
    (add : ∀ x ∈ G, ∀ y ∈ G, cadd x y ∈ G)
    (hT : 0 ≤ T) (hf : InCap 0 T f)
    (h : ∀ b, 0 < b → b ≤ T → ∀ t : ℝ, 0 ≤ t → dil t (ind (cut f b)) ∈ G) :
    f ∈ G := by
  let S (a : ℝ) := len '' {x : X | x ∈ G ∧ x ≤ f ∧ InCap 0 a x}
  have mem (a : ℝ) (ha : 0 ≤ a) : len (0 : X) ∈ S a :=
    ⟨0, ⟨zero, by simpa using hf.1, by simp, anchor_nonneg ha⟩, rfl⟩
  have bd (a) : BddAbove (S a) :=
    ⟨len f, by rintro _ ⟨x, ⟨-, hx, -⟩, rfl⟩; exact len_mono hx⟩
  have hh : len f ≤ sSup (S T) - sSup (S 0) := by
    rw [len_capped hT hf]
    refine right_bound _ (fun t => sSup (S t)) (fun _ _ le => len_mono (antitone_cut f le)) hT ?_
    intro a b ha ab hb
    rcases ab.eq_or_lt with rfl | hab
    · simp
    have hba : 0 < b - a := sub_pos.mpr hab
    let z := dil (b - a) (ind (cut f b))
    have zlen : len z = (b - a) * len (cut f b) := by rw [len_dil hba.le, ind_len]
    have zcap : InCap 0 (b-a) z := by
      simpa [z] using (inCap_ind (cut f b)).dil hba.le
    have zle : z ≤ shift (f ⊔ anchor a) (-a) := by
      have hz : 0 ≤ shift (f ⊔ anchor a) (-a) := by
        rw [le_shift_iff, neg_neg, shift_origin]; exact le_sup_right
      rw [dil_ind_le hba hz, cut_shift, show b-a - -a = b by ring]
      exact cut_mono le_sup_left b
    rw [← zlen, le_sub_comm]
    apply csSup_le (Set.nonempty_of_mem (mem a ha))
    rintro _ ⟨x, ⟨xG, xf, xc⟩, rfl⟩
    rw [le_sub_iff_add_le, ← len_cadd]
    apply le_csSup (bd b)
    refine ⟨_, ⟨add x xG z (h b (ha.trans_lt hab) hb _ hba.le), ?_, ?_, ?_⟩, rfl⟩
    · exact (cadd_mono (le_inf xf xc.2) zle).trans_eq (by
        rw [cadd_shift_right, cadd_sort, cadd_anchor, shift_shift_neg])
    · simpa using cadd_mono xc.1 zcap.1
    · simpa [cadd_anchor, shift_anchor] using cadd_mono xc.2 zcap.2
  have h0 : 0 ≤ sSup (S 0) := by simpa using le_csSup (bd 0) (mem 0 le_rfl)
  replace hh := hh.trans (sub_le_self _ h0)
  apply hG.closure_subset
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨_, ⟨x, ⟨xG, xf, xc⟩, rfl⟩, hx⟩ :=
    exists_lt_of_lt_csSup (Set.nonempty_of_mem (mem T hT))
      ((sub_lt_self (len f) (show 0 < ε^2 / (T+1) by positivity)).trans_le hh)
  rw [sub_lt_comm, lt_div_iff₀' (by positivity)] at hx
  refine ⟨x, xG, lt_of_pow_lt_pow_left₀ 2 hε.le ((dist_sq_cap hf xc).trans_lt ?_)⟩
  rw [d1_of_ge xf]
  linarith [len_mono xf]

/-- Per-length upper bound on costs of positive levels extends to flag. -/
lemma cone_cost_le {g : X → WithTop ℝ} (hg : ConeCost g)
    (hT : 0 ≤ T) (hf : InCap 0 T f) (B : ℝ)
    (h : ∀ t, 0 < t → t ≤ T →
      g (ind (cut f t)) ≤ ↑(len (cut f t) * B : ℝ)) :
    g f ≤ ↑(len f * B : ℝ) := by
  apply cone_generation {x | g x ≤ ↑(len x * B : ℝ)} _ _ _ hT hf
  · intro b hb hbT t ht
    simp only [Set.mem_ofPred_eq, hg.homog ht, len_dil ht, ind_len]
    rw [mul_assoc, WithTop.coe_mul]
    exact WT.mul_le ht (h b hb hbT)
  · exact hg.lsc.isClosed_epigraph.preimage
      (continuous_id.prodMk (WithTop.continuous_coe.comp (continuous_len.mul continuous_const)))
  · simp [hg.zero]
  · intro x hx y hy
    simp only [Set.mem_ofPred_eq, len_cadd]
    rw [add_mul, WithTop.coe_add]
    exact (hg.cadd x y).trans (add_le_add hx hy)

lemma height_le {ι : Type*} {ν : ι → ℝ} (A : Arith ν) {f : A.X}
    (hT : 0 ≤ T) (hf : InCap 0 T f) (B : ℝ)
    (h : ∀ t, 0 < t → t ≤ T → A.ht (cut f t) ≤ ↑(len (cut f t) * B : ℝ)) :
    A.h f ≤ ↑(len f * B : ℝ) :=
  cone_cost_le A.arith.toGoodHeight.coneCost hT hf B h

end OAI.NumberTheory.BSD.RADCOM.Jet
