module

public import OAI.NumberTheory.Langlands.Cyc.Contact
public import OAI.NumberTheory.Langlands.Study.StudyWitt
import OAI.NumberTheory.Langlands.Study.StudyWittOps

/-! Regularity of the normalized tag. -/

public section
namespace OAI.NumberTheory.Langlands.Cyc

open BLine hiding Disk
open Filter Study

variable {p : ℕ} [Fact p.Prime] (S : Study (K p)) (V : Set (BLine (K p)))

structure Family (f : K p → K p) : Prop where
  sub : V ⊆ S.region
  reg : S.RegOn V f
  disk : ∀ x ∈ V, ∀ᶠ z in x.cn, Disk (f z)

variable {S V} {f : K p → K p}

lemma Family.of_open (hr : V ⊆ S.region) (hV : IsOpen V) (hf : S.RegOn V f)
    (hd : ∀ z, pt z ∈ V → Disk (f z)) : Family S V f :=
  ⟨hr, hf, fun x hx => (tendsto_pt_cn x).eventually (hV.mem_nhds hx) |>.mono (fun z => hd z)⟩

lemma Family.step (h : Family S V f) (k : ℤ) :
    Family S V (fun z => step k (f z)) := by
  refine ⟨h.sub, ?_, fun x hx => (h.disk x hx).mono (fun _ hz => hz.step _)⟩
  induction k using Int.induction_on with
  | zero => simpa using h.reg
  | succ k ih =>
    rw [add_comm _ 1]
    simp_rw [step_add, step_one]
    exact ih.pow p
  | pred k ih =>
    apply regOn_of_pow h.sub
    convert ih using 1
    funext z
    rw [Pi.pow_apply, ← step_one, ← step_add, add_sub_cancel]

lemma Family.reg_clip (h : Family S V f) :
    S.RegOn V (fun z => (clip (f z)).val) :=
  h.reg.congr h.sub (fun x hx => (h.disk x hx).mono (fun _ hz => hz.clip_val.symm))

lemma Family.reg_E (h : Family S V f) :
    S.WRegOn V (fun z => E (f z)) :=
  RegOn.teichmuller ((regOn_const 1).add h.reg_clip)

lemma Family.reg_geom (h : Family S V f) :
    S.WRegOn V (fun z => geom (f z)) :=
  wRegOn_sum (fun i _ => h.reg_E.pow i)

lemma Family.reg_tail (h : Family S V f) :
    S.WRegOn V (fun z => (tail (f z)).val) := by
  have h₀ : S.WRegOn V (fun z => WittVector.teichmuller p (clip (f z) ^ (p-1))) :=
    RegOn.teichmuller (h.reg_clip.pow (p-1))
  refine (h.reg_geom.sub h₀).div_pow_p h.sub 1 ?_
  intro x hx
  filter_upwards [h.disk x hx] with z hz
  rw [hz.tail_spec, add_sub_cancel_left, pow_one]

lemma Family.reg_B (h : Family S V f) :
    S.WRegOn V (fun z => B (f z)) := by
  refine h.reg_geom.div h.reg_tail h.sub ?_ ?_
  · intro x _
    refine ⟨1, zero_lt_one, Eventually.of_forall fun z => ?_⟩
    exact (unitBall.isUnit_iff.mp ((tail (f z)).isUnit.map WittVector.constantCoeff)).ge
  · exact fun _ _ => Eventually.of_forall fun z => by rw [mul_comm, B_mul]

end OAI.NumberTheory.Langlands.Cyc
