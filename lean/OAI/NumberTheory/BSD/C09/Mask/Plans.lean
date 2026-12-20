module
public import OAI.NumberTheory.BSD.C09.Mask.Portion
public import Mathlib.Order.Filter.Ultrafilter.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Positivity

open scoped NNReal Topology
open Filter

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BSD.C09.Mask

structure Cell where
  x : ℝ≥0
  h : ℝ≥0
  pos : 0 < h

def total (l : List Cell) : ℝ≥0 :=
  (l.map Cell.h).sum

def mass (l : List Cell) (p : Portion) : ℝ≥0 :=
  (l.map fun c => if c.x ∈ p then c.h else 0).sum

@[simp] lemma total_nil : total [] = 0 := rfl

@[simp] lemma total_cons (c : Cell) (l : List Cell) : total (c::l) = c.h + total l := rfl

lemma total_append (l l' : List Cell) : total (l++l') = total l + total l' := by
  simp [total]

@[simp] lemma mass_nil (p : Portion) : mass [] p = 0 := rfl

@[simp] lemma mass_cons (c : Cell) (l : List Cell) (p : Portion) :
    mass (c::l) p = (if c.x ∈ p then c.h else 0) + mass l p := rfl

lemma mass_append (l l' : List Cell) (p : Portion) :
    mass (l++l') p = mass l p + mass l' p := by
  simp [mass]

lemma mass_front_split (l : List Cell) (p : Portion) :
    mass l (.front p.finish) = mass l (.front p.start) + mass l p := by
  induction l with
  | nil => simp
  | cons c l ih =>
    simp only [mass_cons, ih, Portion.mem_iff, Portion.start_front, Portion.finish_front,
      zero_le, true_and]
    rw [add_add_add_comm _ (mass l _)]
    congr 1
    rcases lt_or_ge c.x p.start with hx|hx
    · simp [hx.trans_le p.start_le_finish, hx, hx.not_ge]
    · simp [hx, hx.not_gt]

private lemma front_full {l : List Cell} {a : ℝ≥0} (h : ∀ c ∈ l, c.x < a) :
    mass l (.front a) = total l := by
  unfold mass total
  refine congrArg List.sum <| List.map_congr_left fun c hc => ?_
  simp [Portion.mem_iff, h c hc]

private lemma front_zero {l : List Cell} {a : ℝ≥0} (h : ∀ c ∈ l, a ≤ c.x) :
    mass l (.front a) = 0 := by
  refine List.sum_eq_zero ?_
  intro _ hx
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hx
  simp [Portion.mem_iff, (h c hc).not_gt]

private lemma chunk {s a b : ℝ≥0} (hs : 0 < s) (hab : a ≤ b) :
    ∃ l : List Cell, total l = b-a ∧ ∀ c ∈ l, c.h ≤ s ∧ a ≤ c.x ∧ c.x < b := by
  rcases hab.eq_or_lt with rfl|hab
  · exact ⟨[], by simp⟩
  have ht : 0 < b-a := tsub_pos_of_lt hab
  obtain ⟨n, hn⟩ := exists_nat_gt ((b-a)/s)
  have hn0 : (0 : ℝ≥0) < n := (div_pos ht hs).trans hn
  let c : Cell := ⟨a, (b-a)/n, div_pos ht hn0⟩
  refine ⟨List.replicate n c, ?_, ?_⟩
  · rw [total, List.map_replicate, List.sum_replicate, nsmul_eq_mul]
    exact mul_div_cancel₀ _ hn0.ne'
  · intro d hd
    rw [(List.mem_replicate.mp hd).2]
    exact ⟨(div_le_iff₀ hn0).2 (by rw [mul_comm]; exact (div_le_iff₀ hs).1 hn.le),
      le_rfl, hab⟩

private lemma mesh {s : ℝ≥0} (hs : 0 < s) (S : Finset ℝ≥0) :
    ∃ l : List Cell, total l = S.sup id ∧
      (∀ c ∈ l, c.h ≤ s ∧ c.x < S.sup id) ∧
      ∀ a ∈ S, mass l (.front a) = a := by
  induction S using Finset.induction_on_max with
  | empty =>
    exact ⟨[], rfl, by simp⟩
  | insert b S hb ih =>
    have h : S.sup id ≤ b := Finset.sup_le fun a ha => (hb a ha).le
    rw [Finset.sup_insert, id_eq, sup_eq_left.mpr h]
    obtain ⟨l, hl, vl, ml⟩ := ih
    obtain ⟨r, hr, vr⟩ := chunk hs h
    have htot : total (l++r) = b := by
      rw [total_append, hl, hr, add_tsub_cancel_of_le h]
    have hv (c) (hc : c ∈ l++r) : c.h ≤ s ∧ c.x < b := by
      rcases List.mem_append.mp hc with hc|hc
      · exact ⟨(vl c hc).1, (vl c hc).2.trans_le h⟩
      · exact ⟨(vr c hc).1, (vr c hc).2.2⟩
    refine ⟨l++r, htot, hv, ?_⟩
    intro a ha
    rcases Finset.mem_insert.mp ha with rfl|ha
    · exact (front_full fun c hc => (hv c hc).2).trans htot
    · rw [mass_append, ml a ha, front_zero, add_zero]
      exact fun c hc => (Finset.le_sup (f:=id) ha).trans (vr c hc).2.1

structure Plan where
  n : ℕ
  pos : 0 < n
  cells : List Cell
  small : ∀ c ∈ cells, (c.h : ℝ) ≤ 1 / (n : ℝ)^2

def Plan.err (d : Plan) : ℝ := (1 + (total d.cells : ℝ)) / d.n

lemma Plan.err_nonneg (d : Plan) : 0 ≤ d.err := by unfold err; positivity

def Plan.Exact (d : Plan) (p : Portion) : Prop :=
  mass d.cells p = p.len

abbrev Index := ℕ × Finset ℝ≥0

lemma plan_exists (i : Index) :
    ∃ d : Plan, d.err ≤ 1 / ((i.1 : ℝ) + 1) ∧
      ∀ p : Portion, p.start ∈ i.2 → p.finish ∈ i.2 → d.Exact p := by
  obtain ⟨n, hn⟩ := exists_nat_gt ((1 + ((i.2.sup id : ℝ≥0) : ℝ)) * ((i.1 : ℝ)+1))
  have hn0 : (0 : ℝ) < n := lt_trans (by positivity) hn
  have hn0' : 0 < n := by exact_mod_cast hn0
  obtain ⟨l, hl, vl, ml⟩ := mesh (show (0:ℝ≥0) < 1 / (n : ℝ≥0)^2 by positivity) i.2
  refine ⟨⟨n, hn0', l, fun c hc => ?_⟩, ?_, ?_⟩
  · exact_mod_cast (vl c hc).1
  · unfold Plan.err
    dsimp
    rw [hl]
    rw [div_le_div_iff₀ hn0 (by positivity), one_mul]
    exact hn.le
  · intro p hp hf
    have h := mass_front_split l p
    rw [ml _ hp, ml _ hf, Portion.finish] at h
    exact (add_left_cancel h).symm

def plan (i : Index) : Plan := (plan_exists i).choose

def ultra : Ultrafilter Index := Ultrafilter.of atTop

private lemma eventually_above (i : Index) : ∀ᶠ j in (ultra : Filter Index), i ≤ j :=
  Ultrafilter.of_le _ (eventually_ge_atTop i)

lemma tendsto_fst : Tendsto Prod.fst (ultra : Filter Index) atTop :=
  tendsto_atTop.2 fun n => (eventually_above (n,∅)).mono fun _ h => h.1

lemma tendsto_err : Tendsto (fun i => (plan i).err) (ultra : Filter Index) (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_one_div_add_atTop_nhds_zero_nat.comp tendsto_fst)
    (fun i => (plan i).err_nonneg)
    (fun i => (plan_exists i).choose_spec.1)

lemma eventually_exact (p : Portion) :
    ∀ᶠ i in (ultra : Filter Index), (plan i).Exact p := by
  filter_upwards [eventually_above (0, {p.start, p.finish})] with i hi
  have h : {p.start, p.finish} ⊆ i.2 := hi.2
  exact (plan_exists i).choose_spec.2 p (h (by simp)) (h (by simp))

/-- If a cell's point is selected by the list of portions, choose the
associated target. Use the whole space as target on unselected cells. -/
def target {α : Type*} [Top α] (c : Cell) (P : Tags α) : α :=
  match P with
  | [] => ⊤
  | p :: ps => if c.x ∈ p.1 then p.2 else target c ps

variable {α β : Type*} [Top α] [Top β]

lemma target_on (c : Cell) (P : Tags α) (f : α → β) (h : f ⊤ = ⊤) :
    target c (P.on f) = f (target c P) := by
  induction P with
  | nil => exact h.symm
  | cons p ps ih =>
    by_cases hx : c.x ∈ p.1 <;> simp [target,hx,ih]

lemma target_of_hit {P : Tags α} {c : Cell} (ha : P.Apart) {p : Portion × α}
    (hp : p ∈ P) (hx : c.x ∈ p.1) : target c P = p.2 := by
  induction P with
  | nil => simp at hp
  | cons q qs ih =>
    rw [Tags.apart_cons] at ha
    rw [target]
    rcases List.mem_cons.mp hp with rfl|hp
    · rw [ite_eq_left hx]
    · rw [ite_eq_right ((ha.1 p hp).symm.not_mem hx)]
      exact ih ha.2 hp

lemma target_of_miss {P : Tags α} {c : Cell} (h : ∀ p ∈ P, c.x ∉ p.1) :
    target c P = ⊤ := by
  induction P with
  | nil => rfl
  | cons p ps ih =>
    rw [target, ite_eq_right (h p List.mem_cons_self)]
    exact ih fun _ hp => h _ (List.mem_cons_of_mem _ hp)

lemma target_all {P : Tags α} (c : Cell) {Q : α → Prop} (h : ∀ p ∈ P, Q p.2)
    (h' : Q ⊤) : Q (target c P) := by
  induction P with
  | nil => exact h'
  | cons p ps ih =>
    rw [target]
    split
    · exact h p List.mem_cons_self
    · exact ih fun _ hp => h _ (List.mem_cons_of_mem _ hp)

def charges (l : List Cell) (P : Tags α) : List (ℝ≥0 × α) :=
  l.map fun c => (c.h, target c P)

lemma charges_on (l : List Cell) (P : Tags α) (f : α → β) (h : f ⊤ = ⊤) :
    charges l (P.on f) = (charges l P).map (fun x => (x.1, f x.2)) := by
  simp [charges,target_on _ _ _ h,Function.comp_def]

private lemma charges_cons {p : Portion × α} {P : Tags α} (ha : Tags.Apart (p::P))
    (l : List Cell) (f : α → ℝ) (hf : f ⊤ = 0) :
    ((charges l (p::P)).map fun x => (x.1 : ℝ) * f x.2).sum =
      (mass l p.1 : ℝ) * f p.2 + ((charges l P).map fun x => (x.1 : ℝ) * f x.2).sum := by
  induction l with
  | nil => simp [charges]
  | cons c l ih =>
    simp only [charges,List.map_cons,List.sum_cons] at *
    rw [ih, mass_cons, target]
    by_cases hx : c.x ∈ p.1
    · rw [Tags.apart_cons] at ha
      have hm : target c P = ⊤ := target_of_miss fun q hq => (ha.1 q hq).not_mem hx
      simp [hx,hm,hf,add_mul,add_assoc]
    · simp [hx,add_left_comm]

lemma charge_exact {P : Tags α} {d : Plan} (ha : P.Apart) (hd : ∀ p ∈ P, d.Exact p.1)
    (f : α → ℝ) (hf : f ⊤ = 0) :
    ((charges d.cells P).map fun x => (x.1 : ℝ) * f x.2).sum =
      (P.pen.map fun x => (x.1 : ℝ) * f x.2).sum := by
  induction P with
  | nil =>
    change _ = 0
    refine List.sum_eq_zero ?_
    intro _ hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp hy
    simp [target,hf]
  | cons p ps ih =>
    rw [charges_cons ha _ _ hf, hd p List.mem_cons_self]
    rw [Tags.apart_cons] at ha
    rw [ih ha.2 (fun _ hp => hd _ (List.mem_cons_of_mem _ hp))]
    rfl

/-- Two-mesh comparison. `r i` is a rank with changing mesh `plan i`,
`x` its ultralimit; `y` the desired pressure in the limit system.
`p i z` is the pre-limit comparison pressure at late translation `z`.
No uniformity of lateness is required, since for each `j` (fixed mesh) and
`i` (index) we can take a common sufficiently late translation. -/
lemma compare {Z : Type*} (late : Filter Z) [late.NeBot]
    (C : ℝ) (r : Index → ℝ) (p : Index → Z → ℝ) {x y : ℝ}
    (hr : Tendsto r (ultra : Filter Index) (𝓝 x))
    (hp : ∀ᶠ i in (ultra : Filter Index), ∀ᶠ z in late, |r i - p i z| ≤ C * (plan i).err)
    (hfixed : ∀ᶠ j in (ultra : Filter Index), ∃ a : ℝ, ∃ b : Index → ℝ,
      |a - y| ≤ C * (plan j).err ∧ Tendsto b (ultra : Filter Index) (𝓝 a) ∧
      ∀ᶠ i in (ultra : Filter Index), ∀ᶠ z in late, |b i - p i z| ≤ C * (plan j).err) :
    x = y := by
  have he := tendsto_err.const_mul C
  rw [mul_zero] at he
  suffices |x-y| ≤ 0+0 by simpa [sub_eq_zero] using this
  apply ge_of_tendsto (he.add he)
  filter_upwards [hfixed] with j hj
  obtain ⟨a, b, hay, hb, hb'⟩ := hj
  have hxa : |x - a| ≤ C * (plan j).err := by
    rw [← zero_add (C * _)]
    apply le_of_tendsto_of_tendsto (hr.sub hb).abs (he.add tendsto_const_nhds)
    filter_upwards [hp,hb'] with i hi hi'
    obtain ⟨z,hz,hz'⟩ := (hi.and hi').exists
    rw [abs_sub_comm] at hz'
    exact (abs_sub_le _ (p i z) _).trans (add_le_add hz hz')
  exact (abs_sub_le _ a _).trans (add_le_add hxa hay)

end OAI.NumberTheory.BSD.C09.Mask
