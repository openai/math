module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WrdCtrl
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WW.WrdAct
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.CoeffAPI
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Closed

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Leg

/-!
Leg intervals as words of Tate pairs.

A presentation of some legs by oriented bands can be read as a word tensoring a
dual Tate (left endpoint) and Tate (right endpoint) per interval. We call such
a presentation a `Satin`. The **plan** forgets endpoints but keeps the tree of
pairings and axes.

The balancing lemma (`balance`): two presentations of the same legs yield words
with permuted atoms after padding with some degenerate intervals.
-/

open scoped Classical
open Log _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound
variable {I J : Type}

@[instance_reducible]
def tpair (i : I) (a b : ℝ) : Wrd I :=
  Wrd.ins (.minus Primary.tate) i a * Wrd.ins (.plus Primary.tate) i b

inductive Satin (I : Type)
 | one
 | pair (i : I) (a b : ℝ)
 | mul (s t : Satin I)

namespace Satin

def word : Satin I → Wrd I
 | one => 1
 | pair i a b => tpair i a b
 | mul s t => s.word * t.word

def legs : Satin I → I → Leg
 | one => 0
 | pair i a b => Pi.single i (band a b)
 | mul s t => s.legs + t.legs

def plan : Satin I → Satin I
 | one => one
 | pair i .. => pair i 0 0
 | mul s t => mul s.plan t.plan


def All (p : I → ℝ → ℝ → Prop) : Satin I → Prop
 | one => True
 | pair i a b => p i a b
 | mul s t => All p s ∧ All p t

def pad : Satin I → Satin I
 | one => one
 | pair i _ b => pair i b b
 | mul s t => mul s.pad t.pad

def reaxis (f : I → J) : Satin I → Satin J
 | one => one
 | pair i a b => pair (f i) a b
 | mul s t => mul (s.reaxis f) (t.reaxis f)

variable (s t : Satin I) (i : I) (a b : ℝ)
variable (f : I → J) (p : I → ℝ → ℝ → Prop)

@[simp] theorem word_one : word (I := I) one = 1 := rfl
@[simp] theorem word_pair : (pair i a b).word = tpair i a b := rfl
@[simp] theorem word_mul : (mul s t).word = s.word * t.word := rfl
@[simp] theorem legs_one : legs (I := I) one = 0 := rfl
@[simp] theorem legs_pair : (pair i a b).legs = Pi.single i (band a b) := rfl
@[simp] theorem legs_mul : (mul s t).legs = s.legs + t.legs := rfl
@[simp] theorem plan_one : plan (I := I) one = one := rfl
@[simp] theorem plan_pair : (pair i a b).plan = pair i 0 0 := rfl
@[simp] theorem plan_mul : (mul s t).plan = mul s.plan t.plan := rfl
@[simp] theorem all_one : All p one := trivial
@[simp] theorem all_pair : (pair i a b).All p ↔ p i a b := .rfl
@[simp] theorem all_mul : (mul s t).All p ↔ s.All p ∧ t.All p := .rfl
@[simp] theorem pad_one : pad (I := I) one = one := rfl
@[simp] theorem pad_pair : (pair i a b).pad = pair i b b := rfl
@[simp] theorem pad_mul : (mul s t).pad = mul s.pad t.pad := rfl
@[simp] theorem reaxis_one : reaxis f one = one := rfl
@[simp] theorem reaxis_pair : (pair i a b).reaxis f = pair (f i) a b := rfl
@[simp] theorem reaxis_mul : (mul s t).reaxis f = mul (s.reaxis f) (t.reaxis f) := rfl

@[simp] theorem bare_plan : s.plan.word.bare = s.word.bare := by
  induction s <;> simp_all [tpair]

@[simp] theorem plan_pad : s.pad.plan = s.plan := by induction s <;> simp_all
@[simp] theorem legs_pad : s.pad.legs = 0 := by induction s <;> simp_all
@[simp] theorem diag_pad : s.pad.All (fun _ a b => a = b) := by induction s <;> simp_all

@[simp] theorem bare_pad : s.pad.word.bare = s.word.bare := by
  rw [← bare_plan, plan_pad, bare_plan]

@[simp] theorem length_pad : s.pad.word.length = s.word.length := by
  rw [← WW.length_bare, bare_pad, WW.length_bare]

@[simp] theorem word_reaxis : (s.reaxis f).word = s.word.reaxis f := by
  induction s <;> simp_all [tpair]
@[simp] theorem plan_reaxis : (s.reaxis f).plan = s.plan.reaxis f := by induction s <;> simp_all

instance word_unique : Unique s.word.ι := by
  induction s with
  | one => exact inferInstanceAs (Unique Unit)
  | pair => exact Unique.mk' (Unit × Unit)
  | mul s t _ _ => exact Unique.mk' (s.word.ι × t.word.ι)


theorem count_pad (a : Letter) (i : I) (r : ℝ) :
    (s.word.atoms.count (a,i,r) : ℤ) - s.pad.word.atoms.count (a,i,r) =
      if a = .minus Primary.tate then (s.legs i).jump r else 0 := by
  induction s with
  | one => simp
  | pair j u v =>
    simp [tpair, List.count_cons, Pi.single_apply, eq_comm (a := Letter.minus Primary.tate),
      eq_comm (a := j)]
    by_cases h : a = .minus Primary.tate <;> by_cases h' : i = j <;>
      simp [h,h',jump_band,Finsupp.single_apply]
  | mul s t hs ht =>
    simp
    split_ifs at * <;> omega


theorem balance (h : s.legs = t.legs) :
    (mul s t.pad).word.atoms.Perm (mul t s.pad).word.atoms := by
  apply List.perm_iff_count.mpr
  rintro ⟨a,i,r⟩
  rw [word_mul, WW.atoms_mul, List.count_append, word_mul, WW.atoms_mul, List.count_append]
  have h1 := s.count_pad a i r
  rw [h] at h1
  have h2 := t.count_pad a i r
  omega

section
open scoped Kronecker

variable {R : Type*} [CommSemiring R] (D : (a : Letter) → I × ℝ → Matrix a.ι a.ι R)

theorem trace_act :
    (s.word.act D).trace = (s.word.atoms.map (fun x => (D x.1 x.2).trace)).prod := by
  induction s with
  | one =>
    simp
    change (Fintype.card Unit : R) = 1; simp
  | pair =>
    simp [tpair]
    exact Matrix.trace_kronecker ..
  | mul s t hs ht =>
    simp [← hs, ← ht]
    exact Matrix.trace_kronecker ..

theorem entry_act (i j : s.word.ι) :
    s.word.act D i j = (s.word.act D).trace := by
  simp [Subsingleton.elim i j, Matrix.trace]
  rw [Subsingleton.elim j default]

theorem act_eq (h : s.word.atoms.Perm t.word.atoms) (i j : s.word.ι) (k l : t.word.ι) :
    s.word.act D i j = t.word.act D k l := by
  rw [entry_act, entry_act, trace_act, trace_act]
  exact (h.map _).prod_eq

end

theorem legs_reaxis (hf : Function.Injective f) :
    (s.reaxis f).legs = Function.extend f s.legs 0 := by
  funext j
  by_cases h : ∃ i, f i = j
  · obtain ⟨i,rfl⟩ := h
    rw [hf.extend_apply]
    induction s <;> simp_all [Pi.single_apply,hf.eq_iff]
  · rw [Function.extend_apply' _ _ _ h]
    have hne (i : I) : j ≠ f i := fun he => h ⟨i,he.symm⟩
    induction s <;> simp_all

/-- Suitable for use in a family indexed by α, with light budget or no occurrences. -/
structure Good {α : Type} (b : Budget α) (s : α → Satin I) : Prop where
  plan : (Set.range (fun i => (s i).plan)).Finite
  radius : Lin b.u (fun i => (s i).word.radius)
  light : ¬ b.Light → ∀ i, (s i).word.length = 0

variable {α β : Type} {B : Budget α} {C : Budget β} {S T : α → Satin I}

namespace Good

theorem ctrl (h : Good B S) : WrdCtrl B.u (fun i => (S i).word) :=
  ⟨(h.plan.image (fun s => s.word.bare)).subset (by
      rintro _ ⟨i,rfl⟩; exact ⟨_, ⟨i,rfl⟩, bare_plan _⟩),
   h.radius⟩

theorem one (B : Budget α) : Good B (fun _ => Satin.one (I := I)) :=
  ⟨Set.finite_range_const, Lin.const B.u _, fun _ _ => rfl⟩

theorem const (hb : B.Light) (s : Satin I) : Good B (fun _ => s) :=
  ⟨Set.finite_range_const, Lin.const B.u _, fun h => (h hb).elim⟩

theorem reindex (h : Good B S) (r : β → α) (hr : (B.comp r).LinLe C) :
    Good C (fun j => S (r j)) :=
  ⟨h.plan.subset (Set.range_comp_subset_range r (fun i => (S i).plan)), (h.radius.comp r).mono hr.lin,
    fun hc _ => h.light (fun hb => hc (hb.reindex hr.le)) _⟩

theorem pair_iff (x : I) (a b : α → ℝ) :
    Good B (fun i => pair x (a i) (b i)) ↔
      (Nonempty α → B.Light) ∧ Lin B.u a ∧ Lin B.u b := by
  constructor
  · intro h
    refine ⟨?_, h.radius.of_le' (fun i => ?_), h.radius.of_le' (fun i => ?_)⟩
    · rintro ⟨i⟩
      by_contra h'
      simpa [tpair] using h.light h' i
    · simp [tpair]
    · simp [tpair]
  · rintro ⟨hb,ha,hb'⟩
    exact ⟨Set.finite_range_const, ha.abs.max hb'.abs, fun h i => (h (hb ⟨i⟩)).elim⟩

theorem pair (hb : B.Light) (x : I) {a b : α → ℝ} (ha : Lin B.u a) (hb' : Lin B.u b) :
    Good B (fun i => Satin.pair x (a i) (b i)) :=
  (pair_iff ..).mpr ⟨fun _ => hb, ha, hb'⟩

theorem mul (h : Good B S) (k : Good B T) : Good B (fun i => Satin.mul (S i) (T i)) :=
  ⟨(h.plan.image2 Satin.mul k.plan).subset
      (by rintro _ ⟨i,rfl⟩; exact ⟨_,⟨i,rfl⟩,_,⟨i,rfl⟩,rfl⟩),
   h.radius.max k.radius,
   fun h' i => by simp [h.light h', k.light h']⟩

theorem mul_iff : Good B (fun i => Satin.mul (S i) (T i)) ↔ Good B S ∧ Good B T := by
  refine ⟨fun h => ?_, fun p => p.1.mul p.2⟩
  have hp : (Set.range (fun i => ((S i).plan, (T i).plan))).Finite := by
    apply Set.Finite.of_finite_image (f := Function.uncurry Satin.mul)
    · rw [← Set.range_comp]
      exact h.plan
    · rintro ⟨s,t⟩ _ ⟨s',t'⟩ _ h
      simp only [Function.uncurry, Satin.mul.injEq] at h
      simp [h]
  refine ⟨⟨?_, h.radius.of_le' (fun i => ?_), fun h' i => ?_⟩,
    ⟨?_, h.radius.of_le' (fun i => ?_), fun h' i => ?_⟩⟩
  · simpa [← Set.range_comp, Function.comp_def] using hp.image Prod.fst
  · simp [abs_of_nonneg (WW.radius_nonneg _)]
  · have := h.light h' i; simp at this; exact this.1
  · simpa [← Set.range_comp, Function.comp_def] using hp.image Prod.snd
  · simp [abs_of_nonneg (WW.radius_nonneg _)]
  · have := h.light h' i; simp at this; exact this.2

theorem pad (h : Good B S) : Good B (fun i => (S i).pad) := by
  refine ⟨by simpa using h.plan, h.radius.of_le' (fun i => ?_), by simpa using h.light⟩
  rw [abs_of_nonneg (WW.radius_nonneg _)]
  induction S i with
  | one => exact le_rfl
  | pair => simp [tpair]
  | mul s t hs ht => exact max_le_max hs ht

theorem reaxis (h : Good B S) (f : I → J) : Good B (fun i => (S i).reaxis f) := by
  constructor
  · simpa [← Set.range_comp, Function.comp_def] using h.plan.image (Satin.reaxis f)
  · simpa using h.radius
  · simpa using h.light

end Good

/-- Structural induction on a family with fixed plan. -/
theorem induction_plan (P : (α → Satin I) → Prop)
    (one : P (fun _ => Satin.one))
    (pair : ∀ (x : I) (a b : α → ℝ), P (fun i => Satin.pair x (a i) (b i)))
    (mul : ∀ S T, P S → P T → P (fun i => Satin.mul (S i) (T i)))
    (p : Satin I) (hp : ∀ i, (S i).plan = p) : P S := by
  induction p generalizing S with
  | one =>
    have : S = fun _ => Satin.one := by
      funext i
      specialize hp i
      revert hp; cases S i <;> simp
    simpa only [this] using one
  | pair x a b =>
    have h (i) : ∃ c d, S i = Satin.pair x c d := by
      specialize hp i
      revert hp; cases S i <;> simp; grind
    choose c d hcd using h
    rw [funext hcd]
    exact pair ..
  | mul s t hs ht =>
    have h (i) : ∃ u v, S i = Satin.mul u v ∧ u.plan = s ∧ v.plan = t := by
      specialize hp i
      revert hp; cases S i <;> simp
    choose u v huv using h
    rw [funext fun i => (huv i).1]
    exact mul _ _ (hs fun i => (huv i).2.1) (ht fun i => (huv i).2.2)

end Satin

/-! ### Tate margin -/

variable {x y : Leg}

/-- Margin contributed by the Tate letters presenting a leg, weighted by `k`.
For signed-charge formulas this can also be used with negative inputs `k`. -/
def margin (k : Letter → ℝ) (x : Leg) : ℝ :=
  k (.minus Primary.tate) * ((x.fee - charge x)/2) +
  k (.plus Primary.tate) * ((x.fee + charge x)/2)

@[simp] theorem margin_zero (k : Letter → ℝ) : margin k 0 = 0 := by simp [margin]

open Real

theorem margin_neg (k : Letter → ℝ) (x : Leg) :
    margin k (-x) = margin (fun a => k a.dual) x := by
  simp [margin]; ring

theorem margin_band (k : Letter → ℝ) (a b : ℝ) :
    margin k (band a b) =
    if a = b then 0 else k (.minus Primary.tate)*exp a + k (.plus Primary.tate)*exp b := by
  by_cases h : a = b
  · subst b; simp
  · simp [margin, fee_band, h]; ring

theorem margin_mono {k k' : Letter → ℝ}
    (hm : k (.minus Primary.tate) ≤ k' (.minus Primary.tate))
    (hp : k (.plus Primary.tate) ≤ k' (.plus Primary.tate)) (x : Leg) :
    margin k x ≤ margin k' x := by
  have := abs_le.mp (abs_charge_le x)
  unfold margin
  exact add_le_add (mul_le_mul_of_nonneg_right hm (by linarith))
    (mul_le_mul_of_nonneg_right hp (by linarith))

theorem margin_const (x : Leg) (C : ℝ) : margin (fun _ => C) x = C * x.fee := by
  unfold margin; ring

theorem margin_le (k : Letter → ℝ) (x : Leg) :
    margin k x ≤ max (k (.minus Primary.tate)) (k (.plus Primary.tate)) * x.fee := by
  rw [← margin_const]; exact margin_mono (le_max_left ..) (le_max_right ..) _

variable {k : Letter → ℝ}

theorem margin_nonneg (hk : ∀ a, 0 ≤ k a) (x : Leg) : 0 ≤ margin k x := by
  simpa [margin_const] using margin_mono (k := fun _ => 0) (hk _) (hk _) x

theorem margin_band_le (hk : ∀ a, 0 ≤ k a) (a b : ℝ) :
    margin k (band a b) ≤ k (.minus Primary.tate)*exp a + k (.plus Primary.tate)*exp b := by
  rw [margin_band]
  split
  · exact add_nonneg (mul_nonneg (hk _) (exp_pos _).le) (mul_nonneg (hk _) (exp_pos _).le)
  · exact le_rfl

theorem margin_add (hk : ∀ a, 0 ≤ k a) (x y : Leg) :
    margin k (x+y) ≤ margin k x + margin k y := by
  unfold margin
  rw [map_add]
  have hm := hk (.minus Primary.tate)
  have hp := hk (.plus Primary.tate)
  linear_combination
    ((k (.minus Primary.tate) + k (.plus Primary.tate))/2) * fee_add x y

theorem margin_shift (k : Letter → ℝ) (t : ℝ) (x : Leg) :
    margin k (shift t x) = margin k x * exp t := by
  rw [margin, margin, fee_shift, charge_shift]
  ring

open P2 in
theorem controlled_margin {α : Type} {u : α → ℝ} {x : α → Leg}
    (h : Controlled u x) (k : Letter → ℝ) : ExpLin u (fun i => margin k (x i)) := by
  have f := controlled_fee h
  have c := f.of_le' (fun i => abs_charge_le (x i))
  simp only [margin, div_eq_mul_inv]
  exact .add (.mul (.const ..) ((f.sub c).mul (.const ..)))
    (.mul (.const ..) ((f.add c).mul (.const ..)))

/-! ### Canonical presentation -/

namespace Satin

def byBands (i : I) : List (ℝ × ℝ) → Satin I
 | [] => one
 | p::l => mul (pair i p.1 p.2) (byBands i l)

def axis (i : I) (x : Leg) : Satin I :=
  byBands i x.pieces

variable (i : I) (l : List (ℝ × ℝ))

theorem legs_byBands :
    (byBands i l).legs = Pi.single i (bands l) := by
  induction l <;> simp_all [byBands,Pi.single_add]

theorem all_byBands (p : I → ℝ → ℝ → Prop) :
    (byBands i l).All p ↔ ∀ r ∈ l, p i r.1 r.2 := by
  induction l <;> simp_all [byBands]

theorem plan_byBands :
    (byBands i l).plan = byBands i (List.replicate l.length (0,0)) := by
  induction l <;> simp_all [byBands,List.replicate_succ]

theorem radius_byBands (r : ℝ) (hr : 0 ≤ r)
    (h : ∀ p ∈ l, |p.1| ≤ r ∧ |p.2| ≤ r) :
    (byBands i l).word.radius ≤ r := by
  induction l <;> simp_all [byBands,tpair]

theorem margin_byBands (j : I) (k : Letter → ℝ) :
    (byBands i l).word.margin k j =
      if i = j then
        k (.minus Primary.tate) *
          (((l.map fun p => exp p.1 + exp p.2).sum - charge (bands l))/2) +
        k (.plus Primary.tate) *
          (((l.map fun p => exp p.1 + exp p.2).sum + charge (bands l))/2)
      else 0 := by
  induction l <;> simp_all [byBands,tpair]
  split <;> ring

@[simp] theorem axis_zero : axis i 0 = one := by simp [axis,byBands]

theorem legs_axis (x : Leg) : (axis i x).legs = Pi.single i x := by
  simp [axis, legs_byBands]

theorem nonneg_axis (h : 0 ≤ x) : (axis i x).All (fun _ a b => a ≤ b) := by
  simp only [axis, all_byBands]
  exact fun _ hp => ((pieces_spec hp).2.2.2 h).le

theorem margin_axis (x : Leg) (k : Letter → ℝ) (j : I) :
    (axis i x).word.margin k j = if i = j then margin k x else 0 := by
  simp only [bands_pieces, axis, margin_byBands, fee_pieces, margin]

theorem radius_axis (x : Leg) :
    (axis i x).word.radius ≤ x.rad :=
  radius_byBands i x.pieces _ x.rad_nonneg fun _ hp =>
    ⟨abs_le_rad (pieces_spec hp).1, abs_le_rad (pieces_spec hp).2.1⟩

variable {α : Type} {B : Budget α}

theorem good_axis (x : ClosedLeg B) :
    Good B (fun a => axis i (x a)) := by
  obtain ⟨⟨n,hn⟩,hr⟩ := x.controlled
  refine ⟨?_, hr.of_le' fun a => ?_, fun h a => ?_⟩
  · refine ((Set.finite_Iic n).image (fun m => byBands i (List.replicate m (0,0)))).subset ?_
    rintro _ ⟨a,rfl⟩
    exact ⟨_, hn a, by simp [axis,plan_byBands]⟩
  · rw [abs_of_nonneg (WW.radius_nonneg _)]
    exact radius_axis ..
  · simp [x.light h]

def build (x : I → Leg) : List I → Satin I
 | [] => one
 | i::l => mul (axis i (x i)) (build x l)

variable (u : I → Leg)

theorem legs_build (is : List I) (hn : is.Nodup) :
    (build u is).legs i = if i ∈ is then u i else 0 := by
  induction is with
  | nil => simp [build]
  | cons j is ih =>
    obtain ⟨hj,hn'⟩ := List.nodup_cons.mp hn
    by_cases h : i = j
    · subst j
      simp [build, legs_axis, ih hn', hj]
    · simp [build, legs_axis, ih hn', h]

theorem margin_build (is : List I) (hn : is.Nodup) (k : Letter → ℝ) :
    (build u is).word.margin k i = if i ∈ is then margin k (u i) else 0 := by
  induction is with
  | nil => simp [build]
  | cons j is ih =>
    obtain ⟨hj,hn'⟩ := List.nodup_cons.mp hn
    by_cases h : i = j
    · subst j
      simp [build, margin_axis, ih hn', hj]
    · simp [build, margin_axis, ih hn', h, Ne.symm h]

theorem nonneg_build (is : List I) (h : 0 ≤ u) :
    (build u is).All (fun _ a b => a ≤ b) := by
  induction is with
  | nil => trivial
  | cons j is ih => exact ⟨nonneg_axis _ (h j), ih⟩

theorem good_build (is : List I) (x : I → ClosedLeg B) :
    Good B (fun a => build (fun i => x i a) is) := by
  induction is with
  | nil => exact Good.one _
  | cons j is ih => exact (good_axis _ _).mul ih

variable [Fintype I]

def decode (x : I → Leg) : Satin I :=
  build x Finset.univ.toList

@[simp] theorem legs_decode : (decode u).legs = u := by
  funext i
  rw [decode, legs_build _ _ _ (Finset.nodup_toList _)]
  simp

@[simp] theorem margin_decode (k : Letter → ℝ) :
    (decode u).word.margin k i = margin k (u i) := by
  rw [decode, margin_build _ _ _ (Finset.nodup_toList _)]
  simp

theorem nonneg_decode (h : 0 ≤ u) : (decode u).All (fun _ a b => a ≤ b) :=
  nonneg_build _ _ h

theorem good_decode (x : I → ClosedLeg B) :
    Good B (fun a => decode (fun i => x i a)) :=
  good_build ..

end Satin
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Leg
