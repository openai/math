module

public import OAI.NumberTheory.HeckeWeil.Interp.Rect

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Interp

open AR

variable {K : Type} [Field K] [NumberField K] {A : Geo K}

/-- Capacity input. Choose an HN cut for the indicated references. -/
def CutProperty (A : Geo K) : Prop :=
  ∀ (s : Finset (PrimeOne K)) (z : ∀ v, A.Y v) (T : ℝ),
    0 ≤ T → (∀ v ∈ s, InCap 0 T (z v)) → ∀ t, 0 < t →
    let P := hn (aug (ponWt K) A.R A.h s z 0)
    ∃ x : A.L, A.ht x ≤
      ↑((∑ v ∈ s, ponWt K v * len (A.spec v x T ⊓ z v)) -
        t * len x - call 0 P t : ℝ)

def loss (v : PrimeOne K) (z : A.Y v) (x : A.L) (T t : ℝ) :=
  call 0 z t - len (A.spec v x T ⊓ z) + t * len x

section
variable [AngleAPI.{1, 0}] {v : PrimeOne K} (z : A.Y v) (x : A.L) {T t : ℝ}

theorem loss_eq (ht : 0 ≤ t) (hT : t ≤ T) :
    loss v z x T t = gap (A.spec v x t) z +
      gap (z ⊔ anchor t) (A.spec v x T ⊓ z ⊔ anchor t) := by
  have h := len_val (A.spec v x T ⊓ z) (anchor t)
  rw [inf_right_comm, (A.isSpec v).inf_anchor x ht hT] at h
  rw [loss, call, shift_origin, gap_eq_sup,
      gap_of_ge (sup_le_sup (inf_le_right (a := A.spec v x T) (b := z)) le_rfl),
      gap, (A.isSpec v).len _ ht]
  linarith

theorem loss_gap (ht : 0 ≤ t) (hT : t ≤ T) :
    gap (A.spec v x t) z +
      gap (z ⊔ anchor t) (A.spec v x T ⊔ anchor t) ≤ loss v z x T t := by
  rw [loss_eq z x ht hT]
  exact add_le_add le_rfl (gap_anti_right _ (sup_le_sup inf_le_left le_rfl))

theorem loss_nonneg (ht : 0 ≤ t) (hT : t ≤ T) : 0 ≤ loss v z x T t :=
  (add_nonneg (gap_nonneg ..) (gap_nonneg ..)).trans (loss_gap z x ht hT)

end

/-- Total weight. -/
def weight (s : Finset (PrimeOne K)) := ∑ v ∈ s, ponWt K v

theorem weight_pos {s : Finset (PrimeOne K)} (hs : s.Nonempty) : 0 < weight s :=
  Finset.sum_pos (fun _ _ => ponWt_pos _ _) hs

variable {J : Jets A} {S : System K} {D : ℝ} {I : Band} {w W T : ℝ} {v : PrimeOne K}

theorem Full.mono (h : Full S D v I W) (hw : 0 < w) (hle : w ≤ W) :
    Full S D v I w :=
  ⟨h.prime, h.valid, h.len, hw,
    (mul_le_mul_of_nonneg_right hle (S.L_pos.le.trans h.prime)).trans_lt h.fits⟩

theorem Full.profile (h : Full S D v I W) {z : ℝ} (hz : z ∈ Set.Ico 0 1) :
    Full S D v I (W * (1 - z)) :=
  h.mono (mul_pos h.pos (sub_pos.mpr hz.2)) (by linarith [mul_nonneg h.pos.le hz.1])

theorem Local.gen (H : Local S D J) (h : Full S D v I W) (hT : 0 ≤ T)
    {z : ℝ} (hz : z ∈ Set.Ico 0 1) :
    J.jet v I (W * (1 - z)) (T * z) ≤ J.ramp v I W T :=
  (H.generation h hT).1 (Set.mem_image_of_mem _ hz)

theorem Local.cap_ramp (H : Local S D J) (h : Full S D v I W) (hT : 0 ≤ T) :
    InCap 0 T (J.ramp v I W T) := by
  constructor
  · have := H.gen h hT (z := 0) ⟨le_rfl, zero_lt_one⟩
    rwa [mul_zero, sub_zero, mul_one, (H.rect h).zero, ← anchor_zero] at this
  · apply (H.generation h hT).2
    rintro _ ⟨z, hz, rfl⟩
    exact ((H.rect (h.profile hz)).cap (mul_nonneg hT hz.1)).2.trans
      (anchor_mono (mul_le_of_le_one_right hT hz.2.le))

theorem Local.cover (H : Local S D J) (h : Full S D v I W) (hT : 0 ≤ T)
    {z : ℝ} (hz : z ∈ Set.Ico 0 1) :
    J.ramp v I W T ≤ J.jet v I (W * (1 - z)) T ⊔ anchor (T * z) := by
  apply (H.generation h hT).2
  rintro _ ⟨y, hy, rfl⟩
  have fy := h.profile hy
  have yp := mul_nonneg hT hy.1
  rcases le_total y z with hle | hle
  · exact (((H.rect fy).cap yp).2.trans
      (anchor_mono (mul_le_mul_of_nonneg_left hle hT))).trans le_sup_right
  · have wle : W * (1 - y) ≤ W * (1 - z) := by gcongr; exact h.pos.le
    exact ((H.rect fy).mono yp (mul_le_of_le_one_right hT hy.2.le)).trans
      ((H.mono fy (h.profile hz) I.sub_refl wle hT).trans le_sup_left)

private theorem Rect.projection {X : Type*} [ShiftLat X] [IsModularLattice X]
    {j : ℝ → X} {r} (h : Rect j r) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T) :
    (j T ⊔ anchor a) ⊓ anchor b = shift (j (b - a)) a := by
  rw [← clip_eq_inf _ hab, clip, h.lower (ha.trans hab) hb, h.upper ha hab]

variable [AngleAPI.{1, 0}]

/-- Read two windows of length `T * δ`, immediately below and above
the threshold at fraction `z + δ`. Below: ramp fits in jet of width
`W * (1 - z)`. Above: ramp contains jet of slightly smaller width. -/
theorem Local.extract (H : Local S D J) (h : Full S D v I W) (hT : 0 ≤ T)
    {z δ : ℝ} (hz : 0 ≤ z) (hd : 0 ≤ δ) (hle : z + δ + δ < 1) (x : A.L) :
    d1 (A.spec v x (T * δ)) (J.jet v I (W * (1 - z)) (T * δ)) ≤
      loss v (J.ramp v I W T) x T (T * (z + δ)) + (T * δ) * (W * 2 * δ * I.len) := by
  let B := J.ramp v I W T
  let t := T * (z + δ)
  let w := W * (1 - z)
  let w' := W * (1 - (z + δ + δ))
  have z0 : z ∈ Set.Ico 0 1 := ⟨hz, by linarith⟩
  have z1 : z + δ + δ ∈ Set.Ico 0 1 := ⟨by positivity, hle⟩
  have hw := h.profile z0
  have hw' := h.profile z1
  have hdiff : w - w' = W * 2 * δ := by unfold w w'; ring
  have hww : w' ≤ w := by
    rw [← sub_nonneg, hdiff]
    have := h.pos
    positivity
  have ha := mul_nonneg hT hz
  have hat : T * z ≤ t := by unfold t; gcongr; linarith
  have ht := ha.trans hat
  have htu : t ≤ T * (z + δ + δ) := by unfold t; gcongr; linarith
  have hu := mul_le_of_le_one_right hT hle.le
  have htT := htu.trans hu
  have lo : gap (A.spec v x (T * δ)) (J.jet v I w (T * δ)) ≤ gap (A.spec v x t) B := by
    have cover : B ≤ J.jet v I w T ⊔ anchor (T * z) := H.cover h hT z0
    calc
      _ = gap ((A.spec v x t ⊔ anchor (T * z)) ⊓ anchor t)
            ((J.jet v I w T ⊔ anchor (T * z)) ⊓ anchor t) := by
        rw [(spec_rect v x).projection ha hat le_rfl,
          (H.rect hw).projection ha hat htT, gap_shift,
          show t - T * z = T * δ by unfold t; ring]
      _ ≤ gap (A.spec v x t ⊔ anchor (T * z)) (B ⊔ anchor (T * z)) :=
        (gap_inf_right_le ..).trans (gap_anti_right _ (sup_le cover le_sup_right))
      _ ≤ _ := gap_sup_right_le ..
  have hi : gap (J.jet v I w' (T * δ)) (A.spec v x (T * δ)) ≤
      gap (B ⊔ anchor t) (A.spec v x T ⊔ anchor t) := by
    calc
      _ = gap ((J.jet v I w' (T * (z + δ + δ)) ⊔ anchor t) ⊓ anchor (T * (z + δ + δ)))
          ((A.spec v x T ⊔ anchor t) ⊓ anchor (T * (z + δ + δ))) := by
        rw [(spec_rect v x).projection ht htu hu,
          (H.rect hw').projection ht htu le_rfl, gap_shift,
          show T * (z + δ + δ) - t = T * δ by unfold t; ring]
      _ ≤ _ := (gap_inf_right_le ..).trans
        (gap_mono_left (sup_le_sup (H.gen h hT z1) le_rfl) _)
  have tri := gap_triangle (J.jet v I w (T * δ)) (J.jet v I w' (T * δ)) (A.spec v x (T * δ))
  have layer : gap (J.jet v I w (T * δ)) (J.jet v I w' (T * δ)) = T * δ * (W * 2 * δ * I.len) := by
    have hl := mul_nonneg hT hd
    rw [gap_of_ge (H.mono hw' hw I.sub_refl hww hl),
      (H.rect hw).length hl, (H.rect hw').length hl, ← hdiff]
    unfold w w'
    ring
  rw [layer] at tri
  change d1 _ (J.jet v I w _) ≤ loss v B x T t + _
  rw [d1]
  linarith [loss_gap B x ht htT]

/-- Capacity and pressure imply a proxy controlling losses at all targets. -/
theorem CallBound.cut {s : Finset (PrimeOne K)} {err t : ℝ}
    (cb : CallBound J s I W T err) (H : Local S D J)
    (cp : CutProperty A) (hs : s.Nonempty) (full : ∀ v ∈ s, Full S D v I W)
    (ht : 0 < t) (hle : t ≤ T / weight s) :
    ∃ x : A.L, A.ht x ≤ ↑err ∧
      ∀ v ∈ s, loss v (J.ramp v I W (T / weight s)) x (T / weight s) t ≤ absDeg K * err := by
  let c := weight s
  let D' := T / c
  have hc : 0 < c := weight_pos hs
  have ctp := mul_pos hc ht
  let z := fun v => J.ramp v I W D'
  obtain ⟨x, hx⟩ := cp s z D' (ht.le.trans hle)
      (fun v hv => H.cap_ramp (full v hv) (ht.le.trans hle)) _ ctp
  let d v := loss v (z v) x D' t
  let callP := call 0 (hn (aug (ponWt K) A.R A.h s z 0)) (c * t)
  have cb' : (∑ v ∈ s, ponWt K v * call 0 (z v) t) ≤ callP + err := by
    have : (∑ v ∈ s, ponWt K v * call 0 (z v) (c * t / c)) ≤ callP + err :=
      cb (c * t) ctp.le ((le_div_iff₀' hc).mp hle)
    rwa [mul_div_cancel_left₀ _ hc.ne'] at this
  have hm : A.ht x ≤ ↑(err - ∑ v ∈ s, ponWt K v * d v) := by
    refine hx.trans (WithTop.coe_le_coe.mpr ?_)
    change _ - callP ≤ _
    simp only [d, loss, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [← Finset.sum_mul]
    change _ ≤ err - (_ + c * _)
    linarith
  have hn (v) (_ : v ∈ s) : 0 ≤ ponWt K v * d v :=
    mul_nonneg (ponWt_pos _ _).le (loss_nonneg _ x ht.le hle)
  refine ⟨x, hm.trans (WithTop.coe_le_coe.mpr (sub_le_self _ (Finset.sum_nonneg hn))), ?_⟩
  intro v hv
  have : (↑(0 : ℝ) : WithTop ℝ) ≤ A.ht x := by simpa using A.ht_nonneg x
  have : ponWt K v * d v ≤ err :=
    (Finset.single_le_sum hn hv).trans (sub_nonneg.mp (WithTop.coe_le_coe.mp (this.trans hm)))
  rwa [ponWt, one_div, ← div_eq_inv_mul, div_le_iff₀' (absDeg_pos K)] at this

/-- Extract from call at selected W an approximant for **any**
slightly narrower rectangle, even W itself. -/
theorem CallBound.extract {s : Finset (PrimeOne K)} {err δ : ℝ}
    (cb : CallBound J s I W T err) (H : Local S D J)
    (cp : CutProperty A) (hs : s.Nonempty) (full : ∀ v ∈ s, Full S D v I W)
    (hT : 0 < T) (hw : 0 < w) (hwW : w ≤ W) (hW : W ≤ 2 * w) (hd : 0 < δ) (hd' : δ < 1 / 4) :
    ∃ x : A.L, A.ht x ≤ ↑err ∧
      ∀ v ∈ s, let t := T / weight s * δ
        d1 (A.spec v x t) (J.jet v I w t) ≤ absDeg K * err + t * (W * 2 * δ * I.len) := by
  have wp := hw.trans_le hwW
  let z := 1 - w / W
  have hz : 0 ≤ z := sub_nonneg.mpr ((div_le_one wp).mpr hwW)
  have hle : z + δ + δ < 1 := by
    have : 1 / 2 ≤ w / W := (le_div_iff₀ wp).mpr (by linarith)
    unfold z; linarith
  have td := div_pos hT (weight_pos hs)
  obtain ⟨x, hx, loss⟩ := cb.cut H cp hs full
    (mul_pos td (show 0 < z + δ by positivity))
    (mul_le_of_le_one_right td.le (by linarith))
  refine ⟨x, hx, fun v hv => ?_⟩
  have := H.extract (full v hv) td.le hz hd.le hle x
  rw [show W * (1 - z) = w by simp [z, mul_div_cancel₀ _ wp.ne']] at this
  exact this.trans (add_le_add_left (loss v hv) _)

end OAI.NumberTheory.HeckeWeil.Interp
