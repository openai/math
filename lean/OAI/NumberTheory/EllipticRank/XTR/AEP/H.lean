module
public import OAI.NumberTheory.EllipticRank.XTR.AEP.Studio
public import OAI.NumberTheory.EllipticRank.XTR.AEP.Align
public import OAI.NumberTheory.EllipticRank.Oscillator.Clay.Quarry

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Ramp.Quartz
open NSA Growth ScaleSeq Igneous Leaf Radio XTR.AEP
open scoped Rack
set_option synthInstance.maxSize 4096

variable {A : Arena topS} {V : A.Obj} {E : EC.Env}

/-- The parameter q in coding lemmas. -/
@[trop_unfold] abbrev pad := Q 1300000

abbrev Recoder (E : EC.Env) := HPerm (Blob E)
/-- Code (recoder and mask of bits). -/
abbrev Block (E : EC.Env) := Recoder E ×ᵢ MaskBits E

/-- Rate on mask (nats). -/
@[internal] def rate (s : MaskBits E) : ℝˢ :=
  ★[B := aepBatch](s.card * Real.log 2 / B)
@[internal] def pullback (c : Block E) (p : Recoder E) : Block E := ★(pull c p)

@[internal] def ReadyE (E : EC.Env) : Prop :=
  ★[S:=Source E, I:=Button E, B:=aepBatch, q:=pad](Ready S I B q)

lemma ready (E) : ReadyE E := by
  have n : 1000 ≤ pad := by trop
  have s : info (Source E) ≤ pad := by trop [info_stock E]
  have b : pad^20 ≤ aepBatch := by trop
  have k : aepBatch * (info (Source E)/hlog 2) + hsqrt aepBatch ≤ (hcard (Button E) : ℝˢ) := by
    rw [Button, fin_card, wordLength_eq]
    standardize; exact Nat.le_ceil _
  standardize with n s b k; exact ⟨n,s,b,k⟩

@[scoped trop_trigger info] lemma stock (E) :
    0 ≤ info (Source E) ∧ info (Source E) ≺ Q 1200000 :=
  ⟨info_nonneg _, info_stock E⟩

/-- Rate on all bits. -/
@[internal] def width (E : EC.Env) : ℝˢ :=
  hcard (Button E) * hlog 2 / aepBatch

/-- Payload tightly sized to precision. -/
lemma width_close (E) : width E =ₐ[topS.v] info (Source E) := by
  let x := aepBatch * (info (Source E)/hlog 2) + hsqrt aepBatch
  have n : 0 ≤ x := by unfold x; trop [hlog_two]
  let d := (hnceil x : ℝˢ) - x
  have k : 0 ≤ d ∧ d ≤ 1 := by
    generalize hx : x = y at n
    unfold d; rw [hx]
    standardize with n
    exact ⟨sub_nonneg.mpr (Nat.le_ceil _), by linarith [Nat.ceil_lt_add_one n]⟩
  have e : width E =
      info (Source E) + (hsqrt aepBatch + d)*(hlog 2 / aepBatch) := by
    rw [width, Button, fin_card, wordLength_eq]
    have b : (aepBatch : ℝˢ) ≠ 0 := by trop
    have l : hlog 2 ≠ 0 := by trop [hlog_two]
    change (hnceil x : ℝˢ) * _ / _ = _
    unfold d x
    generalize (hnceil _ : ℝˢ) = y
    field_simp; ring
  rw [e]
  trop [hlog_two]

@[scoped trop_trigger width] lemma width_size (E) : width E ≺ Q 1200000 := by
  trop [width_close E]

@[scoped trop_trigger rate] lemma rate_range (s : MaskBits E) :
    0 ≤ rate s ∧ rate s ≤ width E := by
  standardize
  constructor
  · positivity
  · norm_num; gcongr
    simpa using s.card_le_univ

lemma rate_opp (s : MaskBits E) :
    rate (XTR.oppSet s) = width E - rate s := by
  standardize
  have eq : ((s : Set _ )ᶜ).toFinite.toFinset = sᶜ := by ext; simp
  rw [eq,Finset.card_compl, Nat.cast_sub s.card_le_univ, Nat.card_eq_fintype_card]
  norm_num; ring

/-- Fraction of packets moved. -/
@[internal] def moved (p : Recoder E) : ℝˢ :=
  ★[f:= (inferInstance : HFinite (Blob E)), n:= (inferInstance : Nonempty (Blob E))]
    (letI := f; letI := n; miss p id)

/-- Repair-budget support on packets implies tiny moved fraction on lanes. -/
lemma moved_tiny (p g : Recoder E) (s : moved p ≤ hexp (-pad)) :
    topS.Tiny (touched (XTR.relay (g * p * g⁻¹) (n:=replicas))) := by
  have n : 0 ≤ touched (XTR.relay (g * p * g⁻¹) (n:=replicas)) := by
    standardize; positivity
  have k : touched (XTR.relay (g * p * g⁻¹) (n:=replicas)) ≤ replicas * moved p := by
    standardize
    exact lane ..
  have u : hexp (-pad) ≤ (Q 510000000)⁻¹ := by
    have h : hlog (Q 510000000) ≤ pad := by trop
    have p : 0 < Q 510000000 := by trop
    standardize with h p; rw [Real.exp_neg]
    exact inv_anti₀ p ((Real.log_le_iff_le_exp p).mp h)
  trop
