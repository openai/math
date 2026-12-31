module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Scene
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.LawBasic
import OAI.CategoryTheory.Langlands.TensorBiadditivity

/-!
# Unbundled API for probes in directed pricing scenes

`Scene.token` interprets any legal labeled experiment as a probe. This module
develops basic operations, in particular erasure. See also higher-level APIs
for constructing probes modularly.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements

open scoped Ac
open Tensor (Format)
open _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed

variable {C : Ac.{0}} [Tensor C] {good : C → Prop} {H : Type}
variable {A B A' B' : Ports C} {I J L M : Type}

namespace Scene

open Analysis.Langlands CategoryTheory.Langlands

variable [Zero H] (p : Scene C H good)

open Classical in
/-- Interpret an experiment with external labels as a probe. -/
@[no_expose]
def token (A B : Ports C) [Finite I] (F : Format (H × ℝ) I) (s : I → ℝ)
    [Finite L] (f : L → I → Mor A.obj B.obj) : Probe p.data L :=
  if h : Legal good A B F s f then p.ofTrial ⟨A, B, F, s, f, h⟩ else ⊥

variable [Finite I] [Finite J] [Finite L] [Finite M]
variable {F : Format (H × ℝ) I} {G : Format (H × ℝ) J} {s : I → ℝ} {t : J → ℝ}
variable {f : L → I → Mor A.obj B.obj}

theorem token_eq (h : Legal good A B F s f) :
    p.token A B F s f = p.ofTrial ⟨A, B, F, s, f, h⟩ :=
  dite_eq_left h

theorem ofTrial_eq (x : Trial H good L) :
    p.ofTrial x = p.token x.A x.B x.F x.s x.f :=
  (p.token_eq x.legal).symm

theorem price_token (h : Legal good A B F s f) :
    (p.token A B F s f).price = wExtend (p.val A B F s (fun i => ∑ᶠ l, f l i)) := by
  rw [p.token_eq h]
  exact p.price_ofTrial _

theorem pull_token (h : Legal good A B F s f) (r : M → L) :
    (p.token A B F s f).pull r = p.token A B F s (fun m => f (r m)) := by
  rw [p.token_eq h, ← ofTrial_pull]
  exact p.ofTrial_eq _

theorem push_token (h : Legal good A B F s f) (r : L → M) :
    (p.token A B F s f).push r = p.token A B F s (fun m i => gather r (fun l => f l i) m) := by
  rw [p.token_eq h, ← ofTrial_push]
  exact p.ofTrial_eq _

theorem point_token (h : Legal good A B F s f) (l) :
    (p.token A B F s f).point l = wExtend (p.val A B F s (f l)) := by
  rw [Probe.point_eq, p.pull_token h, p.price_token (h.pull (fun _ : Unit => l))]
  simp [finsum_eq_sum_of_fintype]

theorem token_tensor (h : Legal good A B F s f) {g} (k : Legal good A' B' G t g) :
    p.token (A ⊗ₚ A') (B ⊗ₚ B') (F.prod G) (fun i => s i.1 + t i.2)
      (fun l i => f l i.1 ⊗ₐ g l i.2) = p.token A B F s f * p.token A' B' G t g := by
  rw [p.token_eq h, p.token_eq k, ← ofTrial_mul]
  symm
  exact p.ofTrial_eq _

theorem token_one :
    p.token .one .one .triv 0 (fun (_ : L) (_ : Unit) => aid _) = 1 :=
  (p.ofTrial_eq Trial.one).symm.trans p.ofTrial_one

theorem price_token_bg (h : Legal good A B F s f) (x : Trial H good L) :
    (p.token A B F s f * p.ofTrial x).price =
      wExtend (p.val (A ⊗ₚ x.A) (B ⊗ₚ x.B) (F.prod x.F)
        (fun i => s i.1 + x.s i.2) (fun i => ∑ᶠ l, f l i.1 ⊗ₐ x.f l i.2)) := by
  rw [p.token_eq h, ← ofTrial_mul]
  exact p.price_ofTrial _

@[simp]
theorem token_zero (A B : Ports C) (F : Format (H × ℝ) I) (s : I → ℝ) :
    p.token A B F s (L := L) 0 = ⊥ := by
  by_cases h : Legal (L := L) good A B F s 0
  · refine p.probe_ext fun x => ?_
    rw [p.price_token_bg h]
    have a := h.tensor x.legal
    simp
    exact p.law.zero a.source a.target a.scores
  · exact dite_eq_right h

theorem token_shift (h : Legal good A B F s f) (c : ℝ) :
    p.token A B F (fun i => s i + c) f = (p.token A B F s f).shift c := by
  have k : Legal good A B F (fun i => s i + c) f :=
    { h with scores := h.scores.add (.const _) }
  refine p.probe_ext fun x => ?_
  rw [Probe.shift_mul, Probe.price_shift, p.price_token_bg k, p.price_token_bg h]
  convert congrArg wExtend (p.law.shift (h.tensor x.legal).total c) using 1
  · simp_rw [add_right_comm _ c]
  · simp

theorem token_align (h : Legal good A B F s f)
    {a b} (ha : Rewire A A' a) (hb : Rewire B B' b)
    (e : I ≃ J) (he : ∀ x i j, G.eqAt x (e i) (e j) ↔ F.eqAt x i j)
    (hs : ∀ i, t (e i) = s i)
    {g} (hg : ∀ l i, f l i ≫ₐ b.hom = a.hom ≫ₐ g l (e i)) :
    p.token A B F s f = p.token A' B' G t g := by
  have k : Legal good A' B' G t g := by
    refine ⟨(ha.good_iff good).mp h.source, (hb.good_iff good).mp h.target, ?_, ?_⟩
    · refine (h.scores.comp e.symm (B := G) ?_).congr ?_
      · exact fun x => ⟨x, by simp [← he]⟩
      · simp [← hs]
    · intro l j
      obtain ⟨i, rfl⟩ := e.surjective j
      rw [← a.inv_hom_seq (g ..), ← hg]
      exact .seq (.rewire ha.symm) (.seq (h.runs l i) (.rewire hb))
  rw [p.token_eq h, p.token_eq k]
  exact p.ofTrial_align ⟨a, b, ha, hb, e, he, hs, hg⟩

theorem token_rewire (h : Legal good A B F s f)
    {a b} (ha : Rewire A' A a) (hb : Rewire B B' b) :
    p.token A' B' F s (fun l i => a.hom ≫ₐ f l i ≫ₐ b.hom) = p.token A B F s f := by
  symm
  exact p.token_align h ha.symm hb (.refl _) (fun _ _ _ => .rfl) (fun _ => rfl)
    (fun _ _ => (a.inv_hom_seq _).symm)

theorem token_reindex (h : Legal good A B F s f)
    (e : I ≃ J) (he : ∀ x i j, G.eqAt x (e i) (e j) ↔ F.eqAt x i j)
    (hs : ∀ i, t (e i) = s i)
    {g} (hg : ∀ l i, g l (e i) = f l i) :
    p.token A B G t g = p.token A B F s f := by
  symm
  exact p.token_align h (.refl _) (.refl _) e he hs (by simp [hg, IsoA.refl])

theorem token_erase_cost (h : Legal good A B F s f)
    (r : I → Option J) (hr : Erasure F G (fun i => ∃ l, f l i ≠ 0) r)
    (ht : G.LocalSum t) (c : ℝ)
    (hc : ∀ l i, f l i ≠ 0 → ∀ j, r i = some j → t j ≤ s i + c) :
    p.token A B G t (fun l => eraseSum r (f l)) ≤ (p.token A B F s f).shift c := by
  classical
  refine p.le_iff.mpr fun x => ?_
  have k : Legal good A B G t (fun l => eraseSum r (f l)) :=
    ⟨h.source, h.target, ht, fun l => Runs.eraseSum (h.runs l) r⟩
  rw [Probe.shift_mul, Probe.price_shift, p.price_token_bg k, p.price_token_bg h,
    ← wExtend_coe c, ← wExtend_add, wExtend_le]
  let r' (i : I × x.I) := (r i.1).map (fun j => (j, i.2))
  have re (i j) : r' i = some j ↔ r i.1 = some j.1 ∧ i.2 = j.2 := by
    rcases j with ⟨j, b⟩
    simp [r']
  let u (i : I × x.I) := ∑ᶠ l, f l i.1 ⊗ₐ x.f l i.2
  have live (i) (hi : u i ≠ 0) : ∃ l, f l i.1 ≠ 0 := by
    by_contra! hn
    exact hi (by simp [u, hn])

  have eq : (fun j : J × x.I => ∑ᶠ l, eraseSum r (f l) j.1 ⊗ₐ x.f l j.2) =
      eraseSum r' u := by
    funext j
    simp only [eraseSum, finsum_tMap, re]
    rw [flip_finsum, finsum_prod]
    refine finsum_congr fun i => ?_
    rw [finsum_eq_single _ j.2]
    · by_cases hi : r i = some j.1 <;> simp [hi, u]
    · intro b hb; simp [hb]
  rw [eq]
  apply p.law.erase (h.tensor x.legal).total r' _ (k.tensor x.legal).scores
  · intro i hi j hj
    obtain ⟨hi', he⟩ := (re _ _).mp hj
    obtain ⟨l, hl⟩ := live i hi
    rw [he, add_right_comm _ _ c]
    exact add_le_add (hc l _ hl _ hi') le_rfl
  constructor
  · intro i hi he
    obtain ⟨t, ht'⟩ := hr.drop i.1 (live i hi) (by simpa [r'] using he)
    exact ⟨t, fun i' hi' he' => by simp [r', ht' _ (live i' hi') he'.1]⟩
  · intro i i' hi hi' j j' hj hj' t he
    obtain ⟨h₁, h₂⟩ := (re _ _).mp hj
    obtain ⟨h₃, h₄⟩ := (re _ _).mp hj'
    exact ⟨hr.localize _ _ (live i hi) (live i' hi') _ _ h₁ h₃ t he.1,
      by rw [← h₂, ← h₄]; exact he.2⟩

theorem token_erase (h : Legal good A B F s f)
    (r : I → Option J) (hr : Erasure F G (fun i => ∃ l, f l i ≠ 0) r)
    (ht : G.LocalSum t)
    (hc : ∀ l i, f l i ≠ 0 → ∀ j, r i = some j → t j ≤ s i) :
    p.token A B G t (fun l => eraseSum r (f l)) ≤ p.token A B F s f := by
  simpa using p.token_erase_cost h r hr ht 0 (by simpa)

theorem token_relax (h : Legal good A B F s f)
    {G : Format (H × ℝ) I} {t} (ht : G.LocalSum t)
    (he : ∀ i i', (∃ l, f l i ≠ 0) → (∃ l, f l i' ≠ 0) →
      ∀ x, F.eqAt x i i' → G.eqAt x i i')
    (hc : ∀ l i, f l i ≠ 0 → t i ≤ s i) :
    p.token A B G t f ≤ p.token A B F s f := by
  simpa using p.token_erase h some (Erasure.total (q := id) he) ht (by simpa)

theorem token_pad (h : Legal good A B F s f)
    (e : I → J) (inj : Function.Injective e)
    (he : ∀ x i j, G.eqAt x (e i) (e j) ↔ F.eqAt x i j)
    (ht : G.LocalSum t) (hs : ∀ i, t (e i) = s i)
    {g} (hg : ∀ l i, g l (e i) = f l i)
    (hz : ∀ l j, j ∉ Set.range e → g l j = 0) :
    p.token A B G t g = p.token A B F s f := by
  have k : Legal good A B G t g := by
    refine ⟨h.source, h.target, ht, fun l j => ?_⟩
    by_cases hj : j ∈ Set.range e
    · obtain ⟨i, rfl⟩ := hj
      rw [hg]
      exact h.runs l i
    · rw [hz _ j hj]
      exact .zero ..
  refine p.probe_ext fun x => ?_
  rw [p.price_token_bg k, p.price_token_bg h, wExtend_inj]
  refine p.law.pad (h.tensor x.legal).total (fun i => (e i.1, i.2))
    (fun i j a => Prod.ext (inj (congrArg Prod.fst a)) (congrArg (@Prod.snd J x.I) a))
    (by simp [he]) (k.tensor x.legal).scores (by simp [hs]) (by simp [hg]) ?_
  rintro ⟨j, d⟩ hj
  have hj' : j ∉ Set.range e := by
    rintro ⟨i, rfl⟩
    exact hj ⟨(i,d), rfl⟩
  simp [hz _ j hj']

end Scene
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements
