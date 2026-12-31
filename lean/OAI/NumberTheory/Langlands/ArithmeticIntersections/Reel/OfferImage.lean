module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Theater.Offer
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Charge
import OAI.NumberTheory.Langlands.BF.JensenBring
import OAI.NumberTheory.Langlands.LMS.Basic
import OAI.NumberTheory.Langlands.BLine.PSHBasic

/-!
# Image tickets

Unused references have to be carried inside the target reference.
Then loss after imaging is bounded by the combined input losses;
the construction uses the same auxiliary row on both inputs,
and the arrow on that padded row.
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel

namespace Theater

open CategoryTheory.Langlands

open BF BLine Jensen MeasureTheory Set Filter

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
variable {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LocalCore C]
  [SemTensor C] [TailTensor C] [LMS.CompletionTheory.{0}]
  {T : Theater K (FB.system C)} {A B : Row (FB C)}
  {r e : FB.system C A} {s f : FB.system C B} {d d' g : ℝ} {μ : Measure ℝ}

lemma debit_bring (a : Wire A B) (h : bring a r s = s)
    (e u : FB.system C A) (f v : FB.system C B) :
    debit s (bring a e f) (bring a u v) ≤ A.dim / B.dim * debit r e u + debit s f v := by
  simp only [debit_eq]
  refine le_trans (gap_anti_right ?_ _) (gap_bring ..)
  rw [bring_sup, h]
  exact sup_le_sup (le_inf (bring_mono a inf_le_left inf_le_left)
    (bring_mono a inf_le_right inf_le_right)) le_rfl

lemma tab_bring [IsFiniteMeasure μ] (a : Wire A B) (h : bring a r s = s)
    (e u : FB.system C A) (f v : FB.system C B) :
    tab μ s (bring a e f) (bring a u v) ≤ A.dim / B.dim * tab μ r e u + tab μ s f v := by
  simp only [tab_def]
  have i := (integrable_debit μ r e u).const_mul (A.dim / B.dim)
  rw [← integral_const_mul, ← integral_add i (integrable_debit ..)]
  exact integral_mono (integrable_debit ..) (i.add (integrable_debit ..))
    fun _ => debit_bring a (by rw [bring_shift, h]) ..

lemma Between.image (he : Between e d) (hf : Between f d') (a : Wire A B) (ga : Bound a g) :
    Between (bring a e f) (max d' (g + d)) := by
  let m := max d' (g + d)
  have hf := hf.weaken (le_max_left d' (g + d))
  refine ⟨hf.1.trans (le_bring ..), (bring_mono a he.2 hf.2).trans ?_⟩
  have k := (bound_iff_bring a (m - d)).mp
    (ga.mono (le_sub_iff_add_le.mpr (le_max_right ..)))
  simpa only [← bring_shift, shift_shift, sub_add_cancel] using shift_mono_left d k

private lemma bound_pad (a : Wire A B) (ga : Bound a g) (D : Row (FB C)) :
    Bound (pad a D) g := by
  rw [bound_iff_bring] at *
  simpa only [bring_mul, (FB.system C).shift_mul, LMS.mul_zero_zero] using
    (FB.system C).mul_mono ga (le_refl (0 : FB.system C D))

variable {u : K → FB.system C A} {v : K → FB.system C B} {a : K → Wire A B}
  {V : Set (BLine K)} {H : Set K} {x : K} {c c' ε δ : ℝ}

lemma Lit.image (h : T.Lit u) (k : T.Lit v) (ha : T.Plays a) (tv : T.Valid) :
    T.Lit (fun z => bring (a z) (u z) (v z)) where
  reg := ha.regOn tv.isOpen (fun _ _ h => MarkOn.reg h) h.reg k.reg
  bounds y hy := by
    obtain ⟨g, ga⟩ := ha.bounded
    obtain ⟨d, b⟩ := h.bounds y hy
    obtain ⟨d', b'⟩ := k.bounds y hy
    refine ⟨max d' (g + d), ?_⟩
    filter_upwards [b, b', (tendsto_pt_cn y).eventually (tv.isOpen.eventually_mem hy)]
      with z h k hz using h.image k (a z) (ga z hz)

lemma Token.image [IsFiniteMeasure μ]
    (h : T.Token V H x μ r e u c ε d) (k : T.Token V H x μ s f v c' δ d')
    (tv : T.Valid) (o : IsOpen V) (sub : V ⊆ T.U)
    (ha : T.Plays a) (ga : ∀ z, pt z ∈ T.U → Bound (a z) g)
    (ax : bring (a x) r s = s) :
    T.Token V H x μ s (bring (a x) e f) (fun z => bring (a z) (u z) (v z))
      (A.dim / B.dim * c + c') (A.dim / B.dim * ε + δ) (max d' (g + d)) := by
  have n := (div_pos A.dim_pos B.dim_pos).le
  obtain ⟨_, p, b, t, l⟩ := h
  obtain ⟨_, p', b', t', l'⟩ := k
  refine ⟨_, (ha.restrictTo tv sub).signedOn o p p',
    fun z hz => (b z hz).image (b' z hz) _ (ga z (sub hz)),
    fun z hz => (gap_bring ..).trans
      (add_le_add (mul_le_mul_of_nonneg_left (t z hz) n) (t' z hz)),
    ((tab_bring _ ax ..).trans (add_le_add (mul_le_mul_of_nonneg_left l n) l')).trans_eq ?_⟩
  rw [mul_add, add_add_add_comm]

lemma Badge.image [IsFiniteMeasure μ] {D}
    (h : T.Badge V H x μ r e u c ε d D) (k : T.Badge V H x μ s f v c' δ d' D)
    (tv : T.Valid) (o : IsOpen V) (sub : V ⊆ T.U)
    (ha : T.Plays a) (ga : ∀ z, pt z ∈ T.U → Bound (a z) g)
    (ax : bring (a x) r s = s) :
    T.Badge V H x μ s (bring (a x) e f) (fun z => bring (a z) (u z) (v z))
      (A.dim / B.dim * c + c') (A.dim / B.dim * ε + δ) (max d' (g + d)) D := by
  simpa only [Badge, bring_mul, Row.dim_mul, mul_div_mul_right _ _ D.dim_pos.ne'] using
    Token.image h k tv o sub (ha.padded_right D)
      (fun z hz => bound_pad _ (ga z hz) _) (by rw [← bring_mul, ax])

variable [IsAlgClosed K] [CompleteSpace K] {W : Set K} {p q : ℝ} {m n : K → ℝ}

lemma TicketOn.image (h : T.TicketOn W x μ r e p u m) (k : T.TicketOn W x μ s f q v n)
    (tv : T.Valid) (ha : T.Plays a) (ax : bring (a x) r s = s) :
    T.TicketOn W x μ s (bring (a x) e f) (A.dim / B.dim * p + q)
      (fun z => bring (a z) (u z) (v z)) ((fun z => A.dim / B.dim * m z) + n) := by
  let r := A.dim / B.dim
  have r0 : 0 < r := div_pos A.dim_pos B.dim_pos
  have b := h.bill.const_mul r0.le
  refine ticket (h.lit.image k.lit ha tv) (b.add k.bill) (fun hp _ w ε he => ?_)
  obtain ⟨g, ga⟩ := ha.bounded
  obtain ⟨_, v, d, d', j⟩ := (h.offer w (div_pos (half_pos he) r0)).pair
    (k.offer w (half_pos he)) tv
  have sum : r * (ε / 2 / r) + ε / 2 = ε := by rw [mul_div_cancel₀ _ r0.ne', add_halves]
  rw [w.cash_add b k.bill, w.cash_mul h.bill r0.le, ← sum]
  refine ⟨_, v, max d' (g + d), fun H a b c g => ?_⟩
  obtain ⟨I, J, h, k⟩ := j H a b c g
  exact ⟨_, (h.expand J).image (k.prepend I) tv v.isOpen v.sub ha ga ax⟩

lemma Valid.repertoire [Rack.NatTransferWorks.{0,0}] (tv : T.Valid) : T.Repertoire where
  pad D ha := ha.padded_right D
  pos ha := ha.positive tv
  bill h := (h.tender.receipt tv).2
  passive w h := h.passive w
  charged ha h k := (ha.charged tv h.tender k).2
  image ha ax h k := h.image k tv ha ax

end Theater

theorem ImageAPI.proved [Rack.NatTransferWorks.{0,0}] : ImageAPI where
  repertoire := Theater.Valid.repertoire

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel
