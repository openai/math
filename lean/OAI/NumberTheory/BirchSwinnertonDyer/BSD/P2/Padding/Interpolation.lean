module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Artin
import OAI.NumberTheory.BirchSwinnertonDyer.Test

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2


open P1 Interpolation Set

namespace Padding

variable (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]

structure Positive (B : ℝ) (E : Set ℝ) (f P : Gal(K/ℚ) → ℝ → ℝ) : Prop where
  decay : HasDecay B P
  nonneg : 0 ≤ P
  support (g) : tsupport (P g) ⊆ E
  packet : PacketEq K P f

/-- Estimate centered at T. -/
def Bound (η B T : ℝ) (k : ℕ) (M : ℕ → ℝ) (f P : Gal(K/ℚ) → ℝ → ℝ) : Prop :=
  ∀ j, decayNorm B j (shift (-T) P) ≤ M j * Real.exp (η*|T|) * decayNorm η (j+k) f

variable {K} {η B C T : ℝ} {f P : Gal(K/ℚ) → ℝ → ℝ} {k : ℕ} {M : ℕ → ℝ}
  {E : Set ℝ}

private lemma positive (h : Interpolant B E (maxMult K) f P)
    (hη : 0 < η) (hB : 0 < B) (hE : IsClosed E) (hf : HasDecay η f) :
    Positive K B E f P where
  decay := h.decay
  nonneg := h.nonneg
  support g := closure_minimal (fun _ hx => not_not.mp fun hn => hx (h.zero g _ hn)) hE
  packet := (h.jets.artinMatch hB h.decay hη hf).packetEq

variable (K)

theorem interpolate (hη : 0 < η) (hη' : η < 1/2) (hB : 1/2 < B) (hC : 1 ≤ C) :
    ∃ (k : ℕ) (M : ℕ → ℝ), (∀ j, 0 < M j) ∧
      ∀ {E : Set ℝ} {T : ℝ}, IsClosed E → Room E T C →
      ∀ {f : Gal(K/ℚ) → ℝ → ℝ}, HasDecay η f →
        (∃ P, Positive K B E f P ∧ Bound K η B T k M f P) ∧
        (∀ h, HasDecay B h → 0 ≤ h → (∀ g, tsupport (h g) ⊆ E) →
          ∃ P, Positive K B E f P ∧ h ≤ P ∧ Bound K η B T k M (f-h) (P-h)) := by
  have ha := (hη'.trans hB).le
  have hb := hη.trans_le ha
  have hc := zero_lt_one.trans_le hC
  obtain ⟨k,M,hM,h⟩ := padding_artin K hη ha hc
  refine ⟨k,M,hM,?_⟩
  intro E T hE hr f hf
  constructor
  · obtain ⟨P,hP,-,hp⟩ := h hr hf
    exact ⟨P,positive hP hη hb hE hf,hp⟩
  · intro H hd hn hs
    have hd' := hd.mono ha
    obtain ⟨P,hP,-,hp⟩ := h hr (hf.sub hd')
    refine ⟨P+H, positive ?_ hη hb hE hf, le_add_of_nonneg_left hP.nonneg, ?_⟩
    · refine ⟨hP.decay.add hd,add_nonneg hP.nonneg hn,fun g x hx => ?_,?_⟩
      · simp [hP.zero _ _ hx,image_eq_zero_of_notMem_tsupport (mt (@hs g x) hx)]
      · simpa using hP.jets.add JetMatch.refl hη (hP.decay.mono ha) (hf.sub hd') hd' hd'
    · rw [add_sub_cancel_right]
      exact hp

variable {K}

/-- Either chosen mass can subsequently be increased (not tracking bounds anymore). -/
lemma Positive.raise (hP : Positive K B E f P) (hB : 1/2 < B)
    (hC : 1 ≤ C) (hE : IsClosed E) (hr : Room E T C)
    {w c : ℝ} (hw : |w| = 1/2) (hc : P1.mass P w ≤ c) :
    ∃ Q, Positive K B E f Q ∧ P ≤ Q ∧ P1.mass Q w = c := by
  have h₀ : Interpolant B E (maxMult K) (0 : Gal(K/ℚ) → ℝ → ℝ) 0 :=
    ⟨.zero, le_rfl, by simp, .refl⟩
  have hw' := hw.trans_lt hB
  obtain ⟨H,hH,he⟩ := raise_mass (c := c - P1.mass P w) hw'
    (zero_lt_one.trans_le hC) hr h₀ (by rwa [mass_zero, sub_nonneg])
  refine ⟨P + H, ?_, le_add_of_nonneg_right hH.nonneg, ?_⟩
  · have hb := (abs_nonneg _).trans_lt hw'
    have hi : Interpolant B E (maxMult K) P (P+H) := by
      refine ⟨hP.decay.add hH.decay, add_nonneg hP.nonneg hH.nonneg, fun g x hx => ?_, ?_⟩
      · simp [image_eq_zero_of_notMem_tsupport (mt (@hP.support g x) hx), hH.zero g x hx]
      · simpa using JetMatch.refl.add hH.jets hb hP.decay hP.decay hH.decay .zero
    have hp := positive hi hb hb hE hP.decay
    exact ⟨hp.decay, hp.nonneg, hp.support, fun r y hy =>
      (hp.packet r y hy).trans (hP.packet r y hy)⟩
  · rw [hP.decay.mass_add hH.decay hw', he, add_sub_cancel]

lemma Positive.mass_nonneg (hP : Positive K B E f P) (w : ℝ) :
    0 ≤ P1.mass P w := by
  let := Fintype.ofFinite (Gal(K/ℚ))
  rw [P1.mass_def]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ =>
    MeasureTheory.integral_nonneg fun _ => mul_nonneg (Real.exp_pos _).le (hP.nonneg _ _))

lemma Positive.mass_le (hP : Positive K B E f P) (hB : 1/2 < B)
    (h : Bound K η B T k M f P) (w : ℝ) (hw : |w| = 1/2) :
    P1.mass P w ≤ Real.exp (w*T + η*|T|) *
      (M 0 * decayNorm η k f * (2/(B-1/2))) := by
  have hb := sub_pos.mpr hB
  refine (mass_le_center hP.decay (hw.trans_lt hB) T).trans ?_
  rw [hw,Real.exp_add]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (h 0)
    (by positivity)) (Real.exp_pos _).le).trans_eq ?_
  rw [zero_add]
  ring

open Filter Topology

lemma mass_limits (hη : η < 1/2) (hB : 1/2 < B)
    {Q : ℝ → Gal(K/ℚ) → ℝ → ℝ} {S : ℝ → Set ℝ}
    (hq : ∀ T, Positive K B (S T) f (Q T))
    (h : ∀ T, Bound K η B T k M f (Q T)) :
    Tendsto (fun T => P1.mass (Q T) (-(1/2))) atTop (𝓝 0) ∧
    Tendsto (fun T => P1.mass (Q T) (1/2)) atBot (𝓝 0) := by
  have H {w : ℝ} {l : Filter ℝ} (hw : |w| = 1/2)
      (hl : Tendsto (fun T => w*T + η*|T|) l atBot) :
      Tendsto (fun T => P1.mass (Q T) w) l (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
      (fun T => (hq T).mass_nonneg _) (fun T => (hq T).mass_le hB (h T) _ hw)
    simpa using ((Real.tendsto_exp_atBot.comp hl).mul_const
      (M 0 * decayNorm η k f * (2/(B-1/2))))
  constructor
  · refine H (by norm_num) ((tendsto_id.const_mul_atTop_of_neg (sub_neg.mpr hη)).congr' ?_)
    filter_upwards [eventually_ge_atTop 0] with T hT
    rw [id_eq,abs_of_nonneg hT]
    ring
  · refine H (by norm_num) ((tendsto_id.const_mul_atBot (sub_pos.mpr hη)).congr' ?_)
    filter_upwards [eventually_le_atBot 0] with T hT
    rw [id_eq,abs_of_nonpos hT]
    ring

theorem disjoint_supports (n : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (T : ℝ) (left : Fin n → Bool), ∃ E : Fin n → Set ℝ,
      (∀ i, IsClosed (E i)) ∧ (∀ i, Room (E i) T C) ∧
      (∀ i, ∀ x ∈ E i, (if left i then x ≤ T-1 else T+1 ≤ x) ∧ |T|/2+1 ≤ |x|) ∧
      ∀ i j, i ≠ j → ∀ x ∈ E i, ∀ y ∈ E j, 1 ≤ |x-y| := by
  refine ⟨_,Room.bankConst_ge n,fun T left => ⟨fun i => closure (Room.bank T i (left i)),
    fun _ => isClosed_closure, fun i => (Room.room_bank T i _).mono subset_closure le_rfl,
    fun i x hx => ?_,fun i j hij x hx y hy => ?_⟩⟩
  · refine closure_minimal (t := {x | if left i then x ≤ T-1 else T+1 ≤ x} ∩
      {x | |T|/2+1 ≤ |x|}) (fun _ h => Room.bank_near h)
      (IsClosed.inter ?_ (isClosed_le continuous_const continuous_id.abs)) hx
    cases left i
    · exact isClosed_Ici
    · exact isClosed_Iic
  · have h : (x,y) ∈ closure (Room.bank T i (left i) ×ˢ Room.bank T j (left j)) := by
      rw [closure_prod_eq]
      exact ⟨hx,hy⟩
    exact closure_minimal (t := {z : ℝ × ℝ | 1 ≤ |z.1-z.2|})
      (fun _ hz => Room.bank_sep hij hz.1 hz.2)
      (isClosed_le continuous_const (continuous_fst.sub continuous_snd).abs) h

end Padding
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
