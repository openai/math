module

public import OAI.NumberTheory.BSD.C07.OK.Basic
public import OAI.NumberTheory.BSD.C03.Lit.Power
public import OAI.NumberTheory.BSD.AG.Deck.Defined
public import OAI.NumberTheory.BSD.AG.Metric.SupOrd

public section
noncomputable section

namespace OAI.NumberTheory.BSD.Horiz

-- Avoid trying to infer Kalg scalar action by restriction from ℂ (performance).
attribute [-instance] IntermediateField.instModuleSubtypeMem
  IntermediateField.instSMulSubtypeMem Subsemiring.instModuleSubtypeMem

open Lit Filter RankCircuits.EC

/-- A sequence of sections allowed as a multiplier at width W and static budget b.
Eventually they must be ordinary-level sections at widths K(D)·W,
over a fixed number field. Their suprema must have controlled growth. -/
structure OK (E : Geo) (W : Width) (f : ℕ+ → MarkVal) (b : Budget ⊤) : Prop where
  over_nf : ∃ F : ShaFiniteness.Amb, NumberField F ∧
    ∀ᶠ D in dlarge, DefinedOrd E (K D • W) F (f D)
  bound : Allow (fun D w => supOrd E (K D • W) w (f D)) b

section
variable {E : Geo} {W : Width} {f g : ℕ+ → MarkVal} {b c : Budget ⊤}

lemma OK.mem (h : OK E W f b) :
    ∀ᶠ D in dlarge, f D ∈ sections E false (K D • W) := by
  obtain ⟨_,_,h⟩ := h.over_nf
  exact h.mono fun _ h => h.mem

lemma OK.raw (h : OK E W f b) :
    ∀ᶠ D in dlarge, RawWidth false (K D • W) := by
  obtain ⟨_,_,h⟩ := h.over_nf
  exact h.mono fun _ h => h.raw

lemma OK.mono (h : OK E W f b) (hle : b ≤ c) : OK E W f c :=
  ⟨h.over_nf, h.bound.mono (Budget.le_def.mp hle)⟩

lemma OK.congr (h : OK E W f b) (he : f =ᶠ[dlarge] g) : OK E W g b := by
  obtain ⟨F,hF,hf⟩ := h.over_nf
  refine ⟨⟨F,hF,?_⟩, h.bound.of_le ?_⟩
  · filter_upwards [hf, he] with D hf he
    rwa [← he]
  · filter_upwards [he] with D he w
    rw [he]

end

class OKAPI : Prop where
  rat {E W f b} (h : OK E W f b) : RatBlock W
  herm {E W f b} (h : OK E W f b) : star W = W
  ag {E W f b} (h : OK E W f b) :
    ∀ᶠ D in dlarge, AGWidth false (K D • W)
  ok_zero {E W b} (hw : RatBlock W) (he : star W = W) : OK E W 0 b
  ok_one (E) : OK E 0 1 0
  neg {E W f b} (hf : OK E W f b) :
    OK E W (-f) b
  add {E W f g b} (hf : OK E W f b) (hg : OK E W g b) :
    OK E W (f+g) b
  mul {E W U f g b c} (hf : OK E W f b) (hg : OK E U g c) :
    OK E (W+U) (f*g) (b+c)
  pull {E W f b} (hf : OK E W f b) {A} (ha : AGSubst false false A) :
    OK E (pullW A W) (fun D => pullM A (f D)) b
  ok_const (E) (x : Kalg) :
    OK E 0 (fun _ => algebraMap Kalg MarkVal x) 0
  ok_pluck {E W s} (hw : RawWidth true W) (hs : s ∈ marks E W) :
    OK E W (pluck s) 0
  ok_power {E W s} {r : ℚ} {b : Budget ⊤}
      (hw : RawWidth false W) (hs : s ∈ sections E false W)
      (hr : 0 ≤ r) (hb : ∀ w, supOrd E W w s ≤ Real.exp (b w)) :
    OK E (r • W) (power s r) ((r : ℝ) • b)
  exists_budget {E W s} (hw : RawWidth false W) (hs : s ∈ sections E false W) :
    ∃ b : Budget ⊤, ∀ w, supOrd E W w s ≤ Real.exp (b w)
  split_budget {E W s t} {u v : ℚ} {b : Budget ⊤}
      (hw : RawWidth false W)
      (hs : s ∈ sections E false W) (ht : t ∈ sections E false W)
      (hu : 0 ≤ u) (hv : 0 ≤ v)
      (hbs : ∀ w, supOrd E W w s ≤ Real.exp (b w))
      (hbt : ∀ w, supOrd E W w t ≤ Real.exp (b w)) :
    ∃ f g,
      OK E (v • W) f ((v : ℝ) • b + ((u : ℝ) + (v : ℝ)) • (Real.log 2 • Budget.rat none)) ∧
      OK E (u • W) g ((u : ℝ) • b + ((u : ℝ) + (v : ℝ)) • (Real.log 2 • Budget.rat none)) ∧
      power (s+t) ↑(u+v : ℚ) =ᶠ[dlarge] power s u * f + power t v * g

export OKAPI (ok_zero ok_one ok_const ok_pluck ok_power exists_budget)

namespace OK
export OKAPI (rat herm ag neg add mul pull)

variable [OKAPI]
variable {E : Geo} {W : Width} {f g : ℕ+ → MarkVal} {b : Budget ⊤}

lemma zero {t} (hw : RawWidth t W) : OK E W 0 b :=
  ok_zero hw.toRatBlock hw.herm

lemma sub (hf : OK E W f b) (hg : OK E W g b) : OK E W (f-g) b := by
  rw [sub_eq_add_neg]; exact hf.add hg.neg

lemma smul (hf : OK E W f b) (x : Kalg) : OK E W (x • f) b := by
  have h := (ok_const E x).mul hf
  rw [zero_add, zero_add] at h
  refine h.congr (Eventually.of_forall fun D => ?_)
  exact (Algebra.smul_def x (f D)).symm

lemma pow (hf : OK E W f b) (n : ℕ) : OK E (n • W) (f ^ n) (n • b) := by
  induction n with
  | zero => simpa using ok_one E
  | succ n ih =>
      rw [succ_nsmul, pow_succ, succ_nsmul]
      exact ih.mul hf

variable {ι : Type*} {a : Finset ι} {u : ι → ℕ+ → MarkVal}

lemma sum (hw : RatBlock W) (he : star W = W)
    (hu : ∀ i ∈ a, OK E W (u i) b) :
    OK E W (∑ i ∈ a, u i) b :=
  Finset.sum_induction _ (fun s => OK E W s b) (fun _ _ => add) (ok_zero hw he) hu

lemma prod {v : ι → Width} {d : ι → Budget ⊤}
    (hu : ∀ i ∈ a, OK E (v i) (u i) (d i)) :
    OK E (∑ i ∈ a, v i) (∏ i ∈ a, u i) (∑ i ∈ a, d i) := by
  classical
  induction a using Finset.induction_on with
  | empty => simpa using ok_one E
  | @insert i a hi ih =>
      rw [Finset.sum_insert hi, Finset.prod_insert hi, Finset.sum_insert hi]
      exact (hu i (Finset.mem_insert_self ..)).mul
        (ih (fun j hj => hu j (Finset.mem_insert_of_mem hj)))

end OK

/-- If there is a local budget at q, we can extend to a global one. -/
lemma exists_budget_local [OKAPI] {E : Geo} {W : Width} {s : MarkVal}
    (hw : RawWidth false W) (hs : s ∈ sections E false W)
    {q : Option Nat.Primes} {d : Budget ⊤}
    (hb : ∀ w : World, w.base = q → supOrd E W w s ≤ Real.exp (d w)) :
    ∃ b : Budget ⊤, (∀ w, supOrd E W w s ≤ Real.exp (b w)) ∧
      ∀ w : World, w.base = q → b w = d w := by
  obtain ⟨b,h⟩ := exists_budget hw hs
  refine ⟨b + (d-b) * Budget.rat q, ?_, ?_⟩
  · intro w
    by_cases hw : w.base = q
    · simpa [hw] using hb w hw
    · simpa [hw] using h w
  · intro w hw
    simp [hw]

/-- OK, at some static budget that's zero over q (`none`: no local condition). -/
@[expose]
def OKAt (E : Geo) (q : Option Nat.Primes) (W : Width) (f : ℕ+ → MarkVal) : Prop :=
  ∃ b, OK E W f b ∧ (q ≠ none → ∀ w : World, w.base = q → b w = 0)

variable {E : Geo} {W U : Width} {s : MarkVal} {f g : ℕ+ → MarkVal}
  {q : Option Nat.Primes} {b : Budget ⊤}

lemma OK.okAt (hf : OK E W f b)
    (hb : q ≠ none → ∀ w : World, w.base = q → b w = 0) :
    OKAt E q W f := ⟨_,hf,hb⟩

lemma OK.okAt_none (hf : OK E W f b) :
    OKAt E none W f := hf.okAt (by simp)

lemma OK.okAt_zero (hf : OK E W f 0) :
    OKAt E q W f := hf.okAt (by simp)

lemma OK.okAt_of_nonpos (hf : OK E W f b)
    (hb : q ≠ none → ∀ w : World, w.base = q → b w ≤ 0) :
    OKAt E q W f := by
  refine (hf.mono (le_sup_left : b ≤ b ⊔ 0)).okAt ?_
  intro h w hw
  simpa using hb h w hw

namespace OKAt

lemma gen (hf : OKAt E q W f) : OKAt E none W f := hf.choose_spec.1.okAt_none

lemma congr (hf : OKAt E q W f) (he : f =ᶠ[dlarge] g) : OKAt E q W g := by
  obtain ⟨b,hf,hb⟩ := hf
  exact (hf.congr he).okAt hb

variable [OKAPI]

lemma zero (hw : RatBlock W) (he : star W = W) : OKAt E q W 0 :=
  (ok_zero hw he).okAt_zero

lemma one (E : Geo) : OKAt E q 0 1 := (ok_one E).okAt_zero

lemma add (hf : OKAt E q W f) (hg : OKAt E q W g) : OKAt E q W (f+g) := by
  obtain ⟨b,hf,hb⟩ := hf
  obtain ⟨c,hg,hc⟩ := hg
  refine ((hf.mono le_sup_left).add (hg.mono le_sup_right)).okAt ?_
  intro h w hw
  simp [hb h w hw, hc h w hw]

lemma neg (hf : OKAt E q W f) : OKAt E q W (-f) := by
  obtain ⟨b,hf,hb⟩ := hf
  exact hf.neg.okAt hb

lemma sub (hf : OKAt E q W f) (hg : OKAt E q W g) : OKAt E q W (f-g) := by
  rw [sub_eq_add_neg]; exact hf.add hg.neg

lemma mul (hf : OKAt E q W f) (hg : OKAt E q U g) : OKAt E q (W+U) (f*g) := by
  obtain ⟨b,hf,hb⟩ := hf
  obtain ⟨c,hg,hc⟩ := hg
  refine (hf.mul hg).okAt ?_
  intro h w hw
  simp [hb h w hw, hc h w hw]

lemma pull (hf : OKAt E q W f) {A} (ha : AGSubst false false A) :
    OKAt E q (pullW A W) (fun D => pullM A (f D)) := by
  obtain ⟨b,hf,hb⟩ := hf
  exact (hf.pull ha).okAt hb

end OKAt

variable [OKAPI]

lemma exists_budget_vanishing (hw : RawWidth false W) (hs : s ∈ sections E false W)
    (hsq : q ≠ none → ∀ w : World, w.base = q → supOrd E W w s ≤ 1) :
    ∃ b : Budget ⊤, (∀ w, supOrd E W w s ≤ Real.exp (b w)) ∧
      (q ≠ none → ∀ w : World, w.base = q → b w = 0) := by
  by_cases h : q ≠ none
  · obtain ⟨b,hb,hbq⟩ := exists_budget_local hw hs (q := q) (d := 0)
      (fun w hw => by simpa using hsq h w hw)
    exact ⟨b,hb,fun _ => hbq⟩
  · obtain ⟨b,hb⟩ := exists_budget hw hs
    exact ⟨b,hb,fun h' => (h h').elim⟩

lemma okAt_power (hw : RawWidth false W) (hs : s ∈ sections E false W)
    {r : ℚ} (hr : 0 ≤ r)
    (hsq : q ≠ none → ∀ w : World, w.base = q → supOrd E W w s ≤ 1) :
    OKAt E q (r • W) (power s r) := by
  obtain ⟨b,hb,hbq⟩ := exists_budget_vanishing hw hs hsq
  refine (ok_power hw hs hr hb).okAt ?_
  intro h w hw
  simp [hbq h w hw]

/-- Additive splitting at a generic or q-bound.
This will prove the additive power kernel law. -/
lemma split_power {t : MarkVal} {u v : ℚ}
    (hw : RawWidth false W)
    (hs : s ∈ sections E false W) (ht : t ∈ sections E false W)
    (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hsq : q ≠ none → ∀ w : World, w.base = q → supOrd E W w s ≤ 1)
    (htq : q ≠ none → ∀ w : World, w.base = q → supOrd E W w t ≤ 1) :
    ∃ f g, OKAt E q (v • W) f ∧ OKAt E q (u • W) g ∧
      power (s+t) ↑(u+v : ℚ) =ᶠ[dlarge] power s u * f + power t v * g := by
  obtain ⟨b,hb,hbq⟩ := exists_budget_vanishing hw hs hsq
  obtain ⟨c,hc,hcq⟩ := exists_budget_vanishing hw ht htq
  obtain ⟨f,g,hf,hg,e⟩ := OKAPI.split_budget (b := b ⊔ c) hw hs ht hu hv
    (fun w => (hb w).trans (Real.exp_le_exp.mpr (show b w ≤ b w ⊔ c w from le_sup_left)))
    (fun w => (hc w).trans (Real.exp_le_exp.mpr (show c w ≤ b w ⊔ c w from le_sup_right)))
  refine ⟨f,g,hf.okAt ?_,hg.okAt ?_,e⟩
  all_goals
    intro h w hw
    simp [hw, h, hbq h w hw, hcq h w hw]

end OAI.NumberTheory.BSD.Horiz
