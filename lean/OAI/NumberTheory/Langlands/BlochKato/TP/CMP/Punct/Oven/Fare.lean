module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct.Oven.Box

/-!
# Activation and fork price
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct
namespace Oven

open Studio Filter Function
open scoped Topology Classical

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K] (F : Oven K)
  {A B : Finset ℕ} {i j : ℕ} {c d e : ℕ → Paint K} {a b : ℝ}

open scoped ENNReal

def clawRaw (A : Finset ℕ) (i : ℕ) (d c : ℕ → Paint K) (a) :=
  F.batch fun n => F.fork A i (d n) (c n) a

def claw (A : Finset ℕ) (i : ℕ) (d c : ℕ → Paint K) (a) :=
  F.box (insert i A) (d-c) ⊔ F.nib (insert i A) d A a

theorem claw_pass (h : F.Good (insert i A) d) (c a) :
    F.claw A i d c a = F.steps.pass (F.clawRaw A i d c a) := by
  have e : F.clawRaw A i d c a =
      F.sheet (insert i A) (d-c) ⊔ F.pierce (insert i A) d A a := by
    simp only [clawRaw,F.fork_eq]
    exact (F.batch_sup _ _).symm
  rw [e,sup_comm, F.steps.pass_sup (F.pierce_le.trans h.dom),sup_comm]
  rfl

def Token (A : Finset ℕ) (i : ℕ) (c : ℕ → Paint K) (a : ℝ) : Prop :=
  ∃ g b, a ≤ b ∧ g ≤ F.depth b i ∧
    ∀ᶠ n in F.lateFilter, F.Prong A i (c n) a g

theorem twig_token (t : F.Twig A i c) (a) : F.Token A i c a := by
  obtain ⟨g,hg⟩ := t.test a
  refine ⟨g,max a g,le_max_left ..,?_,hg⟩
  simp [depth,t.ne]

theorem tooth_token (hi : i ∉ A) (a) :
    F.Token A i (F.nail i (F.depth a i)) a :=
  ⟨_,a, le_rfl,le_rfl,.of_forall fun _ => F.pin_prong hi (F.depth_nonneg ..) _⟩

namespace Token

variable {F} (t : F.Token A i c a) (h : F.Good (insert i A) d)
include t

theorem top_raw : F.clawRaw A i d c a ≤ F.sheet (insert i A) d := by
  obtain ⟨_,_,-,-,hg⟩ := t; exact F.batch_mono (hg.mono fun _ k => k.fork_le)

include h in
theorem bot_raw : F.fog (insert i A) d ≤ F.clawRaw A i d c a := by
  obtain ⟨_,b,ab,bg,hg⟩ := t
  exact (F.fog_le b).trans (F.batch_mono
    ((h.ready.and hg).mono fun _ k => k.2.deep k.1 ab bg))

include h in
theorem top : F.claw A i d c a ≤ F.box (insert i A) d := by
  rw [F.claw_pass h]
  exact F.steps.pass_mono t.top_raw

include h in
theorem solid : Solid (F.claw A i d c a) := by
  rw [F.claw_pass h]
  exact F.steps.solid_pass (F.batch_solid _) (t.top_raw.trans h.dom)

theorem tight (hd : F.Good A d) (hi : i ∈ F.I)
    (hw : ∀ᶠ n in F.lateFilter, F.w (d n) i ≤ F.price i (c n)) :
    F.box A d ⊓ F.claw A i d c a ≤ F.nib A d A a := by
  have k := hd.step hi
  rw [F.claw_pass k]
  refine (F.steps.pass_inter k.pad
    (F.sheet_mono (Finset.subset_insert ..) (EventuallyLE.refl ..)) (t.bot_raw k)
    t.top_raw).trans (F.steps.pass_mono ?_)
  obtain ⟨_,_,-,-,hg⟩ := t
  rw [sheet,clawRaw,batch_inf]
  apply F.batch_mono
  filter_upwards [hd.ready,hg,hw] with n g e w
  exact e.tight g hi w

theorem cover (hd : F.Good A d) (hi : i ∈ F.I)
    (hw : ∀ᶠ n in F.lateFilter, F.price i (c n) ≤ F.w (d n) i) :
    F.box (insert i A) d ≤ F.box A d ⊔ F.claw A i d c a := by
  rw [F.claw_pass (hd.step hi), box, box, ← F.steps.pass_sup hd.dom]
  obtain ⟨_,_,-,-,hg⟩ := t
  apply F.steps.pass_mono
  rw [sheet,sheet,clawRaw,batch_sup]
  apply F.batch_mono
  filter_upwards [hd.ready,hg,hw] with n g e w
  exact e.cover g hi w

end Token

namespace Good
variable {F} (hd : F.Good A d)
include hd

/-- Old pockets restrict exactly even after activation. -/
theorem strict (hi : i ∉ A) (hi' : i ∈ F.I) (a) :
    F.box A d ⊓ F.nib (insert i A) d A a = F.nib A d A a := by
  obtain ⟨b,hb⟩ := hd.bounded hi
  have t : F.Token A i (F.nail i (F.depth b i)) a := by
    refine ⟨_,max a b,le_max_left ..,?_,
      .of_forall fun _ => F.pin_prong hi (F.depth_nonneg ..) _⟩
    simp only [depth]; split; exact le_rfl; exact max_le_max (le_max_right ..) le_rfl
  have sub := t.tight hd hi' (hb.mono fun n hn => by
    change _ ≤ F.price i (F.pin i (F.depth b i))
    rwa [pin_price])
  exact le_antisymm ((inf_le_inf le_rfl (show _ ≤ F.claw _ _ _ _ _ from le_sup_right)).trans sub)
    (le_inf F.nib_le
      (F.nib_mono (Finset.subset_insert ..) (EventuallyLE.refl ..) le_rfl le_rfl))

theorem with_perm : F.box (insert F.z A) d = F.box A d := by
  by_cases hz : F.z ∈ A
  · rw [Finset.insert_eq_of_mem hz]
  have k := hd.step F.perm
  refine le_antisymm (k.approx hd.solid.shut ?_) (F.box_widen (Finset.subset_insert ..))
  intro a
  rw [k.nib_insert]
  refine (F.tooth_token hz a).cover hd F.perm ?_
  filter_upwards [hd.permanent hz] with n hw
  change F.price _ (F.pin _ _) ≤ _
  rw [pin_price,depth,ite_eq_left rfl,hw]

end Good

def rate (A B : Finset ℕ) (d : ℕ → Paint K) (a : ℝ) :=
  F.k F.I * (∏ i ∈ B, F.depth a i) * ∏ i ∈ F.I \ A, F.girth d i

theorem rate_congr (p : ∀ i ∉ A, F.girth d i = F.girth e i) :
    F.rate A B d a = F.rate A B e a := by
  unfold rate
  refine congrArg (HMul.hMul _) ?_
  exact Finset.prod_congr rfl (fun i hi => p i (Finset.mem_sdiff.mp hi).2)

theorem rate_insert (hi : i ∈ F.I) (hia : i ∉ A) :
    F.rate A B d a = F.rate (insert i A) B d a * F.girth d i := by
  have eq : F.I \ A = insert i (F.I \ insert i A) := by
    ext j; by_cases j = i <;> simp [*, Finset.mem_sdiff]
  unfold rate
  rw [eq,Finset.prod_insert (by simp)]; ring

private theorem batch_gap (p q : ℕ → Submodule F.E.R F.F.A) :
    Tendsto (fun n => gap (p n) (q n)) F.lateFilter
      (𝓝 (gap (F.batch p) (F.batch q))) := by
  have k := F.T.tendsto_h (Point.Transfer.submoduleStable p)
    (Point.Transfer.submoduleStable q)
  simp only [one_mul] at k
  exact k

variable {F}

private theorem raw_bill (hd : F.Good A d)
    {m : ℝ} {mn : ℕ → ℝ} (ht : Tendsto mn F.lateFilter (𝓝 m))
    (C : ℕ → Set (Paint K)) (hc : ∀ᶠ n in F.lateFilter,
      F.Paid A (C n) (mn n * ∏ i ∈ B, F.depth a i) ∧ F.Anchored A (C n)) :
    gap (F.sheet A d) (F.batch fun n => F.den A (d n) (C n)) =
      ENNReal.ofReal (F.rate A B d a * m) := by
  let q := ∏ i ∈ B, F.depth a i
  have hu : Tendsto (fun n => ∏ i ∈ F.I \ A, F.w (d n) i) F.lateFilter
      (𝓝 (∏ i ∈ F.I \ A, F.girth d i)) :=
    tendsto_finsetProd _ fun _ hi => hd.wide (Finset.mem_sdiff.mp hi).2
  refine tendsto_nhds_unique (F.batch_gap (fun n => F.V A (d n)) _) ?_
  unfold rate
  rw [mul_right_comm _ (∏ i ∈ F.I \ A, _), mul_assoc (F.k _) _ m, mul_comm _ m]
  refine (ENNReal.tendsto_ofReal (((ht.mul_const q).const_mul (F.k _)).mul hu)).congr' ?_
  filter_upwards [hc,hd.ready] with n h k
  exact (h.1.bill k h.2).symm

theorem Good.bill (hd : F.Good A d) (a) :
    gap (F.box A d) (F.nib A d A a) = ENNReal.ofReal (F.rate A A d a) := by
  refine (F.steps.pass_gap hd.pad (F.fog_le a) F.pierce_le).trans ?_
  have p := F.comb_paid A a
  have hc : F.Paid A (F.comb A a) (1 * ∏ i ∈ A, F.depth a i) :=
    by rwa [one_mul]
  have h := raw_bill hd (tendsto_const_nhds (x := 1)) (fun _ => F.comb A a)
    (.of_forall fun _ => ⟨hc,F.comb_anchored _ _⟩)
  rw [mul_one] at h
  exact h

theorem Token.bill (t : F.Token A i c a) (h : F.Good (insert i A) d)
    {m} (ht : F.Price i c m) :
    gap (F.box (insert i A) d) (F.claw A i d c a) =
      ENNReal.ofReal (F.rate (insert i A) A d a * m) := by
  rw [F.claw_pass h]
  refine (F.steps.pass_gap h.pad (t.bot_raw h) t.top_raw).trans ?_
  obtain ⟨_,_,-,-,hg⟩ := t
  exact raw_bill h ht (fun n => insert (c n) (F.comb A a))
    (hg.mono fun _ g => ⟨g.paid,g.anchored⟩)

end Oven
end OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct
