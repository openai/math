module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Soft.Kit

/-!
# Ribbons, projections and families

Elementary operations on Darboux slots of `Lexicon`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Soft

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc
open scoped Matrix ComplexConjugate ZoomCalc.Tablet FastAdd

variable [Zoom] {w w' p : ℝ}

/-! ## Support -/

variable {v v' : Ribbon} {a : Mark}

namespace Pad

theorem van (hv : Pad w v) (ha : ¬ Price (-w) a.key.val) : v a = 0 :=
  of_not_not fun h => ha (hv.freq a h)

theorem mono (hv : Pad w v) (he : w ≤ w') : Pad w' v :=
  ⟨hv.lifts, fun a h => (hv.freq a h).mono (neg_le_neg he)⟩

theorem zero : Pad w 0 := ⟨.const _, fun _ h => (h rfl).elim⟩

theorem add (hv : Pad w v) (hv' : Pad w v') : Pad w (v + v') := by
  refine ⟨hv.lifts.add hv'.lifts, fun a h => of_not_not fun ha => h ?_⟩
  rw [Pi.add_apply, hv.van ha, hv'.van ha, zero_add]

theorem neg (hv : Pad w v) : Pad w (-v) :=
  ⟨hv.lifts.neg, fun a h => hv.freq a (neg_ne_zero.mp h)⟩

theorem sub (hv : Pad w v) (hv' : Pad w v') : Pad w (v - v') :=
  sub_eq_add_neg v v' ▸ hv.add hv'.neg

theorem smul (hv : Pad w v) (c : KC) : Pad w (c • v) := by
  refine ⟨(LiftsOn.const c).smul hv.lifts, fun a h => of_not_not fun ha => h ?_⟩
  rw [Pi.smul_apply, hv.van ha, smul_zero]

theorem smulK (hv : Pad w v) (c : K) : Pad w (c • v) := by
  refine ⟨(LiftsOn.const c).smul hv.lifts, fun a h => of_not_not fun ha => h ?_⟩
  rw [Pi.smul_apply, hv.van ha, smul_zero]

theorem bars (hv : Pad w v) (a : Pair) (b : Bool) : Bars w (fun k => v (k, a, b)) :=
  ⟨(LiftsOn.id.pair (.const (a, b))).post hv.lifts, fun _ => hv.freq _⟩

end Pad

/-! ## Discreteness -/

variable {D T : Type} [Reps D T] {U : Set D}
variable {a : D → Mark} in
theorem liftsOn_flip (h : LiftsOn a U) : LiftsOn (fun d => (a d).flip) U :=
  h.fst.pair (h.snd.fst.pair (h.snd.snd.standard Bool.not))

variable {a : D → Mark} in
theorem liftsOn_box (b : Zed) (h : LiftsOn a U) : LiftsOn (fun d => a d ∈ Mark.box b) U :=
  Zed.lifts_le (Zed.lifts_abs h.fst) (.const b)

@[simp] theorem Mark.flip_flip (a : Mark) : a.flip.flip = a := by
  simp [flip, pair, pol, key]

section
variable [Request] [Design] [Forecast] (s : Stage) {i : D → Beat} {a : D → Mark}

theorem liftsOn_pin (hi : LiftsOn i U) (h : LiftsOn a U) :
    LiftsOn (fun d => Pin s (i d) (a d)) U := by
  have hp (j : Pair) := h.snd.fst.eq (.const j)
  have hi0 := hi.fst.eq (.const 0)
  unfold Pin
  refine (h.snd.snd.eq (.const true)).if_then_else (hp 2) (.or (.and ?_ ?_) ?_)
  · exact (hp 3).or ((hp 4).or (hp 5))
  · exact hi0.not.or (h.fst.ne (.const 0))
  · exact (hp 0).and (hi0.and (h.fst.eq (.const (pivot s))))

theorem liftsOn_free (hi : LiftsOn i U) (h : LiftsOn a U) :
    LiftsOn (fun d => Free s (i d) (a d)) U :=
  (liftsOn_pin s hi h).not.and (liftsOn_pin s hi (liftsOn_flip h)).not

end

/-! ## Families

Simple rules, with an `r` prefix when also available in `LiftsOn`.
-/

namespace Rows

variable {A B C R S W : Type} [Reps A R] [Reps B S] [Reps C W] {f g : D → A → B}

section
omit [Zoom]

theorem uncurry (hf : Rows f U) : LiftsOn (fun da => f da.1 da.2) (U ×ˢ Set.univ) := hf

theorem rmono (hf : Rows f U) {V} (hv : V ⊆ U) : Rows f V :=
  hf.mono (Set.prod_mono_left hv)

theorem rcongr (hf : Rows f U) (h : Set.EqOn f g U) : Rows g U :=
  hf.congr fun _ ha => congrFun (h ha.1) _

theorem ofLiftsOn {x : D → B} (h : LiftsOn x U) : Rows (fun d (_ : A) => x d) U :=
  h.comp LiftsOn.id.fst fun _ ha => ha.1

theorem rconst {x : A → B} (h : Lifts x) : Rows (fun _ => x) U :=
  LiftsOn.id.snd.post h

theorem rzero [Zero B] : Rows (fun _ => (0 : A → B)) U :=
  .const _

theorem slice (hf : Rows f U) {d} (hd : d ∈ U) : Lifts (f d) :=
  hf.comp ((LiftsOn.const d).pair .id) fun _ ha => ⟨hd, ha⟩

theorem evalOn (hf : Rows f U) {V : Set C} {d : C → D} {a : C → A}
    (hd : LiftsOn d V) (ha : LiftsOn a V) (h : Set.MapsTo d V U) :
    LiftsOn (fun x => f (d x) (a x)) V :=
  hf.comp (hd.pair ha) fun _ hx => ⟨h hx, trivial⟩

theorem pull (hf : Rows f U) {V : Set C} {d : C → D}
    (hd : LiftsOn d V) (h : Set.MapsTo d V U) :
    Rows (fun x => f (d x)) V :=
  hf.evalOn (ofLiftsOn hd) LiftsOn.id.snd fun _ hx => h hx.1

theorem eval (hf : Rows f U) {a : D → A} (ha : LiftsOn a U) : LiftsOn (fun d => f d (a d)) U :=
  hf.evalOn .id ha fun _ hx => hx

theorem rcomp (hf : Rows f U) {a : D → C → A} (ha : Rows a U) :
    Rows (fun d x => f d (a d x)) U :=
  hf.evalOn LiftsOn.id.fst ha fun _ hx => hx.1

theorem rpost (hf : Rows f U) {c : B → C} (hc : Lifts c) : Rows (fun d x => c (f d x)) U :=
  hf.post hc

theorem rpair (hf : Rows f U) {f' : D → A → C} (hf' : Rows f' U) :
    Rows (fun d a => (f d a, f' d a)) U :=
  hf.pair hf'

theorem rsmul [SMul C B] [SMul W S] [RepsSMul C W B S]
    (hf : Rows f U) {c : D → C} (hc : LiftsOn c U) :
    Rows (fun d => c d • f d) U :=
  (ofLiftsOn hc).smul hf

section
variable [AddCommGroup B] [AddCommGroup S] [RepsGroup B S]

theorem radd (hf : Rows f U) (hg : Rows g U) : Rows (fun d => f d + g d) U :=
  hf.add hg

theorem rsub (hf : Rows f U) (hg : Rows g U) : Rows (fun d => f d - g d) U :=
  hf.sub hg

theorem rneg (hf : Rows f U) : Rows (fun d => -f d) U :=
  hf.neg
end

section
variable {I J : Type}

theorem rapply {f : D → A → I → B} (hf : Rows f U) (i : I) : Rows (fun d a => f d a i) U :=
  hf.apply i

theorem rpi {f : D → A → I → B}
    (h : ∀ i, Rows (fun d a => f d a i) U) : Rows f U :=
  .pi h

theorem rentry {f : D → A → Matrix I J B} (hf : Rows f U) (i : I) (j : J) :
    Rows (fun d a => f d a i j) U :=
  hf.entry i j

theorem rmatrix {f : D → A → Matrix I J B}
    (h : ∀ i j, Rows (fun d a => f d a i j) U) : Rows f U :=
  .matrix h
end

end

theorem rlimit [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
    [AddCommGroup S] [Module ℝ S] [RepsCart B S]
    (h : ∀ p, ∃ g, Rows g U ∧ ∀ d ∈ U, Price p (g d - f d)) :
    Rows f U := by
  refine .limit fun p => ?_
  obtain ⟨g, hg, hp⟩ := h p
  exact ⟨_, hg, fun _ ha => (hp _ ha.1).apply _⟩

end Rows

/-! ## Masks -/

section
variable {P : Mark → Prop}

theorem mask_pos (ha : P a) : mask P v a = v a := ite_eq_left ha
theorem mask_neg_hit (ha : ¬ P a) : mask P v a = 0 := ite_eq_right ha

theorem mask_eq_iff : mask P v = v ↔ ∀ a, ¬ P a → v a = 0 := by
  refine ⟨fun h _ ha => ?_, fun h => funext fun a => ?_⟩
  · rw [← h, mask_neg_hit ha]
  · by_cases ha : P a
    · exact mask_pos ha
    · rw [mask_neg_hit ha, h a ha]

theorem mask_eq_zero_iff : mask P v = 0 ↔ ∀ a, P a → v a = 0 := by
  refine ⟨fun h _ ha => ?_, fun h => funext fun a => ?_⟩
  · rw [← mask_pos (v := v) ha, h, Pi.zero_apply]
  · by_cases ha : P a
    · rw [mask_pos ha]
      exact h a ha
    · exact mask_neg_hit ha

theorem Pad.mask (h : Pad w v) (hP : Lifts P) : Pad w (mask P v) := by
  classical
  refine ⟨hP.if_then_else h.lifts (.const 0), fun a hne => ?_⟩
  by_cases ha : P a
  · exact h.freq a (mask_pos (v := v) ha ▸ hne)
  · exact (hne (mask_neg_hit ha)).elim

theorem Rows.mask {P : D → Mark → Prop} {v : D → Ribbon}
    (h : Rows v U) (hP : Rows P U) : Rows (fun d => mask (P d) (v d)) U := by
  classical
  exact hP.if_then_else h (.const 0)

variable (P)

theorem price_mask (h : Price p v) : Price p (mask P v) := by
  intro a
  by_cases ha : P a
  · rw [mask_pos ha]; exact h a
  · rw [mask_neg_hit ha]; exact .zero

theorem mask_mask (Q : Mark → Prop) (v : Ribbon) :
    mask P (mask Q v) = mask (fun a => P a ∧ Q a) v := by
  funext a
  by_cases h : P a
  · rw [mask_pos h]
    by_cases k : Q a
    · exact (mask_pos k).trans (mask_pos (P := fun a => P a ∧ Q a) ⟨h, k⟩).symm
    · rw [mask_neg_hit k]
      exact (mask_neg_hit fun t => k t.2).symm
  · rw [mask_neg_hit h]
    exact (mask_neg_hit fun t => h t.1).symm

@[simp] theorem mask_zero : mask P 0 = 0 := by
  funext a
  by_cases h : P a <;> simp [mask, h]

theorem mask_neg (v : Ribbon) : mask P (-v) = -mask P v := by
  funext a
  by_cases h : P a <;> simp [mask, h]

theorem mask_add (v v' : Ribbon) : mask P (v + v') = mask P v + mask P v' := by
  funext a
  by_cases h : P a <;> simp [mask, h]

theorem mask_sub (v v' : Ribbon) : mask P (v - v') = mask P v - mask P v' := by
  funext a
  by_cases h : P a <;> simp [mask, h]

theorem mask_smul (c : KC) (v : Ribbon) : mask P (c • v) = c • mask P v := by
  funext a
  by_cases h : P a <;> simp [mask, h]

theorem mask_smulK (c : K) (v : Ribbon) : mask P (c • v) = c • mask P v := by
  funext a
  by_cases h : P a <;> simp [mask, h]

end

/-! ## Pins and projections -/

section
variable [Request] [Design] [Forecast] {s : Stage} {i : Beat}

theorem Pin.not_flip (h : Pin s i a) : ¬ Pin s i a.flip := by
  have aux : (a.pair = 3 ∨ a.pair = 4 ∨ a.pair = 5) ∨ a.pair = 0 → a.pair ≠ 2 := by
    rintro h1 h2
    rw [h2] at h1
    exact (by decide : ¬ (((2 : Pair) = 3 ∨ (2 : Pair) = 4 ∨
      (2 : Pair) = 5) ∨ (2 : Pair) = 0)) h1
  have hpol : a.flip.pol = !a.pol := rfl
  intro g
  unfold Pin at h g
  rw [hpol] at g
  split at h
  · rename_i hp
    rw [hp, ite_eq_right (by decide)] at g
    exact aux (g.imp And.left And.left) h
  · rename_i hp
    rw [ite_eq_left (show (!a.pol) = true by simp [hp])] at g
    exact aux (h.imp And.left And.left) g

variable (s i)

theorem sight_mask : sight s i = mask (fun a => ¬ Pin s i a.flip) := by
  funext v a
  unfold sight pins keep
  rw [Pi.add_apply]
  by_cases h : Pin s i a
  · rw [mask_pos h, mask_neg_hit (P := Free s i) (fun hh => hh.1 h), add_zero]
    exact (mask_pos h.not_flip).symm
  · rw [mask_neg_hit h, zero_add]
    by_cases k : Pin s i a.flip
    · rw [mask_neg_hit (P := Free s i) (fun hh => hh.2 k)]
      exact (mask_neg_hit fun hh => hh k).symm
    · rw [mask_pos (P := Free s i) ⟨h, k⟩]
      exact (mask_pos k).symm

theorem pin_neg : Pin s (-i) = Pin s i := by
  funext a
  simp only [Pin, Prod.fst_neg, ne_eq, neg_eq_zero]

theorem free_neg : Free s (-i) = Free s i := by
  funext a
  rw [Free, pin_neg, Free]

@[simp] theorem free_flip : Free s i a.flip ↔ Free s i a := by
  rw [Free, Free, Mark.flip_flip, and_comm]

@[simp] theorem pins_neg_beat : pins s (-i) = pins s i :=
  congrArg mask (pin_neg s i)

theorem Pad.pins (h : Pad w v) : Pad w (pins s i v) :=
  h.mask (liftsOn_pin s (.const i) .id)

theorem Rows.pins {i : D → Beat} {v : D → Ribbon} (h : Rows v U) (hi : LiftsOn i U) :
    Rows (fun d => pins s (i d) (v d)) U :=
  h.mask (liftsOn_pin s (Rows.ofLiftsOn hi) LiftsOn.id.snd)

theorem price_pins (h : Price p v) : Price p (pins s i v) :=
  price_mask _ h

theorem pins_eq_iff : pins s i v = v ↔ ∀ a, ¬ Pin s i a → v a = 0 :=
  mask_eq_iff

theorem pins_eq_zero_iff : pins s i v = 0 ↔ ∀ a, Pin s i a → v a = 0 :=
  mask_eq_zero_iff

@[simp] theorem pins_zero : pins s i 0 = 0 :=
  mask_zero _

theorem pins_neg (v : Ribbon) : pins s i (-v) = -pins s i v :=
  mask_neg _ _

theorem pins_add (v v' : Ribbon) : pins s i (v + v') = pins s i v + pins s i v' :=
  mask_add _ _ _

theorem pins_sub (v v' : Ribbon) : pins s i (v - v') = pins s i v - pins s i v' :=
  mask_sub _ _ _

theorem pins_smul (c : KC) (v : Ribbon) : pins s i (c • v) = c • pins s i v :=
  mask_smul _ _ _

theorem pins_smulK (c : K) (v : Ribbon) : pins s i (c • v) = c • pins s i v :=
  mask_smulK _ _ _

@[simp] theorem keep_neg_beat : keep s (-i) = keep s i :=
  congrArg mask (free_neg s i)

theorem Pad.keep (h : Pad w v) : Pad w (keep s i v) :=
  h.mask (liftsOn_free s (.const i) .id)

theorem Rows.keep {i : D → Beat} {v : D → Ribbon} (h : Rows v U) (hi : LiftsOn i U) :
    Rows (fun d => keep s (i d) (v d)) U :=
  h.mask (liftsOn_free s (Rows.ofLiftsOn hi) LiftsOn.id.snd)

theorem price_keep (h : Price p v) : Price p (keep s i v) :=
  price_mask _ h

theorem keep_eq_iff : keep s i v = v ↔ ∀ a, ¬ Free s i a → v a = 0 :=
  mask_eq_iff

theorem keep_eq_zero_iff : keep s i v = 0 ↔ ∀ a, Free s i a → v a = 0 :=
  mask_eq_zero_iff

@[simp] theorem keep_zero : keep s i 0 = 0 :=
  mask_zero _

theorem keep_neg (v : Ribbon) : keep s i (-v) = -keep s i v :=
  mask_neg _ _

theorem keep_add (v v' : Ribbon) : keep s i (v + v') = keep s i v + keep s i v' :=
  mask_add _ _ _

theorem keep_sub (v v' : Ribbon) : keep s i (v - v') = keep s i v - keep s i v' :=
  mask_sub _ _ _

theorem keep_smul (c : KC) (v : Ribbon) : keep s i (c • v) = c • keep s i v :=
  mask_smul _ _ _

theorem keep_smulK (c : K) (v : Ribbon) : keep s i (c • v) = c • keep s i v :=
  mask_smulK _ _ _

@[simp] theorem sight_neg_beat : sight s (-i) = sight s i := by
  rw [sight_mask, sight_mask, pin_neg]

theorem Pad.sight (h : Pad w v) : Pad w (sight s i v) :=
  (h.pins s i).add (h.keep s i)

theorem Rows.sight {i : D → Beat} {v : D → Ribbon} (h : Rows v U) (hi : LiftsOn i U) :
    Rows (fun d => sight s (i d) (v d)) U :=
  (h.pins s hi).radd (h.keep s hi)

theorem price_sight (h : Price p v) : Price p (sight s i v) := by
  rw [sight_mask]
  exact price_mask _ h

@[simp] theorem sight_zero : sight s i 0 = 0 := by
  rw [sight_mask, mask_zero]

theorem sight_neg (v : Ribbon) : sight s i (-v) = -sight s i v := by
  rw [sight_mask, mask_neg]

theorem sight_add (v v' : Ribbon) : sight s i (v + v') = sight s i v + sight s i v' := by
  rw [sight_mask, mask_add]

theorem sight_sub (v v' : Ribbon) : sight s i (v - v') = sight s i v - sight s i v' := by
  rw [sight_mask, mask_sub]

theorem sight_smul (c : KC) (v : Ribbon) : sight s i (c • v) = c • sight s i v := by
  rw [sight_mask, mask_smul]

theorem sight_smulK (c : K) (v : Ribbon) : sight s i (c • v) = c • sight s i v := by
  rw [sight_mask, mask_smulK]

@[simp] theorem pins_pins (v : Ribbon) : pins s i (pins s i v) = pins s i v :=
  mask_eq_iff.mpr fun _ ha => mask_neg_hit ha

@[simp] theorem keep_keep (v : Ribbon) : keep s i (keep s i v) = keep s i v :=
  mask_eq_iff.mpr fun _ ha => mask_neg_hit ha

@[simp] theorem pins_keep (v : Ribbon) : pins s i (keep s i v) = 0 :=
  mask_eq_zero_iff.mpr fun _ ha => mask_neg_hit fun h => h.1 ha

@[simp] theorem keep_pins (v : Ribbon) : keep s i (pins s i v) = 0 :=
  mask_eq_zero_iff.mpr fun _ ha => mask_neg_hit ha.1

@[simp] theorem pins_sight (v : Ribbon) : pins s i (sight s i v) = pins s i v := by
  simp [sight, pins_add]

@[simp] theorem sight_pins (v : Ribbon) : sight s i (pins s i v) = pins s i v := by
  simp [sight]

@[simp] theorem keep_sight (v : Ribbon) : keep s i (sight s i v) = keep s i v := by
  simp [sight, keep_add]

@[simp] theorem sight_keep (v : Ribbon) : sight s i (keep s i v) = keep s i v := by
  simp [sight]

@[simp] theorem sight_sight (v : Ribbon) : sight s i (sight s i v) = sight s i v := by
  rw [sight, pins_sight, keep_sight]
  rfl

theorem sight_eq_sight_iff :
    sight s i v = sight s i v' ↔ pins s i v = pins s i v' ∧ keep s i v = keep s i v' :=
  ⟨fun h => ⟨by rw [← pins_sight, h, pins_sight], by rw [← keep_sight, h, keep_sight]⟩,
    fun h => by rw [sight, h.1, h.2, ← sight]⟩

theorem sight_eq_zero_iff : sight s i v = 0 ↔ pins s i v = 0 ∧ keep s i v = 0 := by
  rw [← sight_zero s i, sight_eq_sight_iff, pins_zero, keep_zero, sight_zero]

end

/-! ## Symmetries -/

@[simp] theorem conjR_conjR (v : Ribbon) : conjR (conjR v) = v :=
  funext fun _ => starRingEnd_self_apply _

theorem Pad.conjR (h : Pad w v) : Pad w (conjR v) := by
  refine ⟨h.lifts.conj, fun a hn => of_not_not fun ha => hn ?_⟩
  rw [Soft.conjR, h.van ha, map_zero]

theorem Rows.conjR {v : D → Ribbon} (h : Rows v U) : Rows (fun d => conjR (v d)) U :=
  h.conj

theorem price_conjR (h : Price p v) : Price p (conjR v) :=
  fun a => (h.apply a).conj

@[simp] theorem conjR_zero : conjR 0 = 0 := by
  funext a
  simp [conjR]

theorem conjR_neg (v : Ribbon) : conjR (-v) = -conjR v := by
  funext a
  simp [conjR]

theorem conjR_add (v v' : Ribbon) : conjR (v + v') = conjR v + conjR v' := by
  funext a
  simp [conjR]

theorem conjR_sub (v v' : Ribbon) : conjR (v - v') = conjR v - conjR v' := by
  funext a
  simp [conjR]

theorem conjR_smul (c : KC) (v : Ribbon) : conjR (c • v) = conj c • conjR v := by
  funext a
  simp [conjR]

theorem conjR_smulK (c : K) (v : Ribbon) : conjR (c • v) = c • conjR v := by
  funext a
  simp [conjR, KC.smul_def]

@[simp] theorem revR_revR (v : Ribbon) : revR (revR v) = v := by
  funext a
  by_cases h : a.key.val < 0 <;> simp [revR, h]

theorem liftsOn_neg_key {a : D → Mark} (h : LiftsOn a U) :
    LiftsOn (fun d => (a d).key.val < 0) U :=
  Zed.lifts_lt h.fst (.const 0)

theorem Pad.revR (h : Pad w v) : Pad w (revR v) := by
  refine ⟨(liftsOn_neg_key .id).if_then_else h.lifts.neg h.lifts, ?_⟩
  exact fun a hn => of_not_not fun ha => hn (by simp [Soft.revR, h.van ha])

theorem Rows.revR {v : D → Ribbon} (h : Rows v U) : Rows (fun d => revR (v d)) U :=
  (liftsOn_neg_key LiftsOn.id.snd).if_then_else h.neg h

theorem price_revR (h : Price p v) : Price p (revR v) := by
  intro a
  unfold revR
  split
  · exact (h.apply a).neg
  · exact h a

@[simp] theorem revR_zero : revR 0 = 0 := by
  funext a
  by_cases h : a.key.val < 0 <;> simp [revR, h]

theorem revR_neg (v : Ribbon) : revR (-v) = -revR v := by
  funext a
  by_cases h : a.key.val < 0 <;> simp [revR, h]

theorem revR_add (v v' : Ribbon) : revR (v + v') = revR v + revR v' := by
  funext a
  by_cases h : a.key.val < 0 <;> simp [revR, h, add_comm]

theorem revR_sub (v v' : Ribbon) : revR (v - v') = revR v - revR v' := by
  funext a
  by_cases h : a.key.val < 0 <;> simp [revR, h, add_comm, sub_eq_add_neg]

theorem revR_smul (c : KC) (v : Ribbon) : revR (c • v) = c • revR v := by
  funext a
  by_cases h : a.key.val < 0 <;> simp [revR, h]

theorem revR_smulK (c : K) (v : Ribbon) : revR (c • v) = c • revR v := by
  funext a
  by_cases h : a.key.val < 0 <;> simp [revR, h]

@[simp] theorem Mark.key_flip : a.flip.key = a.key := rfl
@[simp] theorem Mark.pol_flip : a.flip.pol = !a.pol := rfl

@[simp] theorem spin_spin (v : Ribbon) : spin (spin v) = -v := by
  funext a
  cases h : a.pol <;> simp [spin, h]

theorem liftsOn_pol {a : D → Mark} (h : LiftsOn a U) : LiftsOn (fun d => (a d).pol = true) U :=
  h.snd.snd.eq (.const true)

theorem Pad.spin (h : Pad w v) : Pad w (spin v) := by
  have hl : Lifts (fun a : Mark => v a.flip) :=
    (liftsOn_flip .id).post h.lifts
  refine ⟨(liftsOn_pol .id).if_then_else hl.neg hl, fun a hn => of_not_not fun ha => hn ?_⟩
  simp [Soft.spin, h.van (a := a.flip) ha]

theorem Rows.spin {v : D → Ribbon} (h : Rows v U) : Rows (fun d => spin (v d)) U := by
  have hl : Rows (fun d (a : Mark) => v d a.flip) U :=
    h.rcomp (liftsOn_flip LiftsOn.id.snd)
  exact (liftsOn_pol LiftsOn.id.snd).if_then_else hl.neg hl

theorem price_spin (h : Price p v) : Price p (spin v) := by
  intro a
  unfold spin
  split
  · exact (h.apply a.flip).neg
  · exact h _

@[simp] theorem spin_zero : spin 0 = 0 := by
  funext a
  cases h : a.pol <;> simp [spin, h]

theorem spin_neg (v : Ribbon) : spin (-v) = -spin v := by
  funext a
  cases h : a.pol <;> simp [spin, h]

theorem spin_add (v v' : Ribbon) : spin (v + v') = spin v + spin v' := by
  funext a
  cases h : a.pol <;> simp [spin, h, add_comm]

theorem spin_sub (v v' : Ribbon) : spin (v - v') = spin v - spin v' := by
  funext a
  cases h : a.pol <;> simp [spin, h, add_comm, sub_eq_add_neg]

theorem spin_smul (c : KC) (v : Ribbon) : spin (c • v) = c • spin v := by
  funext a
  cases h : a.pol <;> simp [spin, h]

theorem spin_smulK (c : K) (v : Ribbon) : spin (c • v) = c • spin v := by
  funext a
  cases h : a.pol <;> simp [spin, h]

theorem conjR_revR (v : Ribbon) : conjR (revR v) = revR (conjR v) := by
  funext a
  by_cases h : a.key.val < 0 <;> simp [revR, conjR, h]

theorem spin_revR (v : Ribbon) : spin (revR v) = revR (spin v) := by
  funext a
  by_cases h : a.key.val < 0 <;> cases g : a.pol <;> simp [spin, revR, h, g]

theorem spin_conjR (v : Ribbon) : spin (conjR v) = conjR (spin v) := by
  funext a
  cases g : a.pol <;> simp [spin, conjR, g]

theorem mask_spin (P : Mark → Prop) (v : Ribbon) :
    mask P (spin v) = spin (mask (fun a => P a.flip) v) := by
  classical
  have h (a : Mark) :
      mask (fun a => P a.flip) v a.flip = if P a then v a.flip else 0 := by
    unfold mask
    simp only [Mark.flip_flip]
  funext a
  rw [spin, h]
  by_cases k : P a <;> simp [mask, spin, k]

theorem mask_conjR (P : Mark → Prop) (v : Ribbon) : mask P (conjR v) = conjR (mask P v) := by
  funext a
  by_cases h : P a <;> simp [mask, conjR, h]

theorem mask_revR (P : Mark → Prop) (v : Ribbon) : mask P (revR v) = revR (mask P v) := by
  funext a
  by_cases h : P a <;> simp [mask, revR, h]

section
variable [Request] [Design] [Forecast] (s : Stage) (i : Beat)

theorem pins_conjR (v : Ribbon) : pins s i (conjR v) = conjR (pins s i v) :=
  mask_conjR _ _

theorem pins_revR (v : Ribbon) : pins s i (revR v) = revR (pins s i v) :=
  mask_revR _ _

theorem keep_conjR (v : Ribbon) : keep s i (conjR v) = conjR (keep s i v) :=
  mask_conjR _ _

theorem keep_revR (v : Ribbon) : keep s i (revR v) = revR (keep s i v) :=
  mask_revR _ _

theorem sight_conjR (v : Ribbon) : sight s i (conjR v) = conjR (sight s i v) := by
  rw [sight_mask, mask_conjR]

theorem sight_revR (v : Ribbon) : sight s i (revR v) = revR (sight s i v) := by
  rw [sight_mask, mask_revR]

theorem keep_spin (v : Ribbon) : keep s i (spin v) = spin (keep s i v) := by
  rw [keep, mask_spin, show (fun a : Mark => Free s i a.flip) = _ from
    funext (fun _ => propext (free_flip s i))]

theorem pins_spin (v : Ribbon) : pins s i (spin v) = spin (v - sight s i v) := by
  rw [pins, mask_spin, sight_mask]
  refine congrArg spin (funext fun a => ?_)
  rw [Pi.sub_apply]
  by_cases h : Pin s i a.flip
  · rw [mask_pos, mask_neg_hit, sub_zero]
    · exact fun hh => hh h
    · exact h
  · rw [mask_neg_hit, mask_pos, sub_self]
    · exact h
    · exact h

theorem sight_spin (v : Ribbon) : sight s i (spin v) = spin (v - pins s i v) := by
  have h := pins_spin s i (spin v)
  replace h := congrArg spin h
  rw [spin_spin, spin_spin, pins_neg, spin_neg, neg_sub] at h
  rw [spin_sub, sub_eq_add_neg, h, add_sub_cancel]

end

/-! ## Padded ribbons -/

theorem Pad.padded (h : Pad w v) : Padded v := ⟨_, h⟩

namespace Padded

theorem common (h : Padded v) (h' : Padded v') : ∃ w, Pad w v ∧ Pad w v' := by
  obtain ⟨w, h⟩ := h
  obtain ⟨w', h'⟩ := h'
  exact ⟨max w w', h.mono (le_max_left ..), h'.mono (le_max_right ..)⟩

theorem zero : Padded 0 := ⟨0, .zero⟩

theorem add (h : Padded v) (h' : Padded v') : Padded (v + v') :=
  let ⟨_, g, g'⟩ := common h h'
  (g.add g').padded

theorem sub (h : Padded v) (h' : Padded v') : Padded (v - v') :=
  let ⟨_, g, g'⟩ := common h h'
  (g.sub g').padded

theorem neg (h : Padded v) : Padded (-v) :=
  let ⟨_, g⟩ := h
  g.neg.padded

theorem smul (h : Padded v) (c : KC) : Padded (c • v) :=
  let ⟨_, g⟩ := h
  (g.smul c).padded

theorem smulK (h : Padded v) (c : K) : Padded (c • v) :=
  let ⟨_, g⟩ := h
  (g.smulK c).padded

theorem mask (h : Padded v) {P : Mark → Prop} (hP : Lifts P) : Padded (mask P v) :=
  let ⟨_, g⟩ := h
  (g.mask hP).padded

theorem spin (h : Padded v) : Padded (spin v) :=
  let ⟨_, g⟩ := h
  g.spin.padded

theorem revR (h : Padded v) : Padded (revR v) :=
  let ⟨_, g⟩ := h
  g.revR.padded

theorem conjR (h : Padded v) : Padded (conjR v) :=
  let ⟨_, g⟩ := h
  g.conjR.padded

variable [Request] [Design] [Forecast] (s : Stage) (i : Beat)

theorem pins (h : Padded v) : Padded (pins s i v) :=
  let ⟨_, g⟩ := h
  (g.pins s i).padded

theorem keep (h : Padded v) : Padded (keep s i v) :=
  let ⟨_, g⟩ := h
  (g.keep s i).padded

theorem sight (h : Padded v) : Padded (sight s i v) :=
  let ⟨_, g⟩ := h
  (g.sight s i).padded

end Padded

/-! ## Single slot -/

theorem liftsOn_single {a : D → Mark} {z : D → KC}
    (ha : LiftsOn a U) (hz : LiftsOn z U) :
    Rows (fun d => (Pi.single (a d) (z d) : Ribbon)) U := by
  have hp := (show LiftsOn (fun p : D × Mark => p.2) (U ×ˢ Set.univ) from
      LiftsOn.id.snd).eq (Rows.ofLiftsOn ha)
  exact (hp.if_then_else (Rows.ofLiftsOn hz) (.const 0)).congr fun _ _ => (Pi.single_apply ..).symm

theorem pad_single (ha : Price (-w) a.key.val) (z : KC) : Pad w (Pi.single a z) := by
  refine ⟨?_, fun b hn => ?_⟩
  · exact (liftsOn_single (D := Mark) (.const a) (.const z)).eval .id
  · by_cases he : b = a
    · exact he ▸ ha
    · exact (hn (Pi.single_eq_of_ne he _)).elim

/-! ## Input closure rules -/

variable [Request] [Design] [Forecast] {s : Stage} {i : Beat}

@[simp] theorem tick_neg : Tick s (-i) ↔ Tick s i := by
  simp [Tick, Stage.Allows]

namespace WarpIn

theorem zero (hi : Tick s i) : WarpIn s i 0 where
  tick := hi
  pad := .zero
  pins := by rw [pins_zero]

theorem add (h : WarpIn s i v) (h' : WarpIn s i v') : WarpIn s i (v + v') where
  tick := h.tick
  pad := h.pad.add h'.pad
  pins := by rw [pins_add, h.pins, h'.pins]

theorem neg (h : WarpIn s i v) : WarpIn s i (-v) where
  tick := h.tick
  pad := h.pad.neg
  pins := by rw [pins_neg, h.pins]

theorem sub (h : WarpIn s i v) (h' : WarpIn s i v') : WarpIn s i (v - v') :=
  sub_eq_add_neg v v' ▸ h.add h'.neg

theorem smul (h : WarpIn s i v) (c : KC) : WarpIn s i (c • v) where
  tick := h.tick
  pad := h.pad.smul c
  pins := by rw [pins_smul, h.pins]

theorem smulK (h : WarpIn s i v) (c : K) : WarpIn s i (c • v) where
  tick := h.tick
  pad := h.pad.smulK c
  pins := by rw [pins_smulK, h.pins]

theorem revR (h : WarpIn s i v) : WarpIn s (-i) (revR v) where
  tick := tick_neg.mpr h.tick
  pad := h.pad.revR
  pins := by rw [pins_neg_beat, pins_revR, h.pins]

theorem conjR (h : WarpIn s i v) : WarpIn s (-i) (conjR v) where
  tick := tick_neg.mpr h.tick
  pad := h.pad.conjR
  pins := by rw [pins_neg_beat, pins_conjR, h.pins]

end WarpIn

namespace TestIn

theorem zero (hi : Tick s i) (hi' : i.2 = 0) : TestIn s i 0 where
  pad := .zero
  free := by rw [keep_zero]
  tick := hi
  static := hi'

theorem add (h : TestIn s i v) (h' : TestIn s i v') : TestIn s i (v + v') where
  pad := h.pad.add h'.pad
  free := by rw [keep_add, h.free, h'.free]
  tick := h.tick
  static := h.static

theorem neg (h : TestIn s i v) : TestIn s i (-v) where
  pad := h.pad.neg
  free := by rw [keep_neg, h.free]
  tick := h.tick
  static := h.static

theorem sub (h : TestIn s i v) (h' : TestIn s i v') : TestIn s i (v - v') :=
  sub_eq_add_neg v v' ▸ h.add h'.neg

theorem smul (h : TestIn s i v) (c : KC) : TestIn s i (c • v) where
  pad := h.pad.smul c
  free := by rw [keep_smul, h.free]
  tick := h.tick
  static := h.static

theorem smulK (h : TestIn s i v) (c : K) : TestIn s i (c • v) where
  pad := h.pad.smulK c
  free := by rw [keep_smulK, h.free]
  tick := h.tick
  static := h.static

theorem revR (h : TestIn s i v) : TestIn s (-i) (revR v) where
  pad := h.pad.revR
  free := by rw [keep_neg_beat, keep_revR, h.free]
  tick := tick_neg.mpr h.tick
  static := by simp [h.static]

theorem conjR (h : TestIn s i v) : TestIn s (-i) (conjR v) where
  pad := h.pad.conjR
  free := by rw [keep_neg_beat, keep_conjR, h.free]
  tick := tick_neg.mpr h.tick
  static := by simp [h.static]

end TestIn

namespace HighNote

theorem zero : HighNote s i 0 where
  pad := .zero
  free := by rw [keep_zero]
  high := fun _ _ => rfl

theorem add (h : HighNote s i v) (h' : HighNote s i v') : HighNote s i (v + v') where
  pad := h.pad.add h'.pad
  free := by rw [keep_add, h.free, h'.free]
  high := fun a ha => by simp [h.high a ha, h'.high a ha]

theorem neg (h : HighNote s i v) : HighNote s i (-v) where
  pad := h.pad.neg
  free := by rw [keep_neg, h.free]
  high := fun a ha => by simp [h.high a ha]

theorem sub (h : HighNote s i v) (h' : HighNote s i v') : HighNote s i (v - v') :=
  sub_eq_add_neg v v' ▸ h.add h'.neg

theorem smul (h : HighNote s i v) (c : KC) : HighNote s i (c • v) where
  pad := h.pad.smul c
  free := by rw [keep_smul, h.free]
  high := fun a ha => by simp [h.high a ha]

theorem smulK (h : HighNote s i v) (c : K) : HighNote s i (c • v) where
  pad := h.pad.smulK c
  free := by rw [keep_smulK, h.free]
  high := fun a ha => by simp [h.high a ha]

theorem revR (h : HighNote s i v) : HighNote s (-i) (revR v) where
  pad := h.pad.revR
  free := by rw [keep_neg_beat, keep_revR, h.free]
  high := fun a ha => by simp [Soft.revR, h.high a ha]

theorem conjR (h : HighNote s i v) : HighNote s (-i) (conjR v) where
  pad := h.pad.conjR
  free := by rw [keep_neg_beat, keep_conjR, h.free]
  high := fun a ha => by simp [Soft.conjR, h.high a ha]

end HighNote

namespace NeedleIn

theorem zero (hi : Tick s i) (hi' : i.2 = 0) : NeedleIn s i 0 where
  toHighNote := .zero
  tick := hi
  static := hi'

theorem add (h : NeedleIn s i v) (h' : NeedleIn s i v') : NeedleIn s i (v + v') where
  toHighNote := h.toHighNote.add h'.toHighNote
  tick := h.tick
  static := h.static

theorem neg (h : NeedleIn s i v) : NeedleIn s i (-v) where
  toHighNote := h.toHighNote.neg
  tick := h.tick
  static := h.static

theorem sub (h : NeedleIn s i v) (h' : NeedleIn s i v') : NeedleIn s i (v - v') :=
  sub_eq_add_neg v v' ▸ h.add h'.neg

theorem smul (h : NeedleIn s i v) (c : KC) : NeedleIn s i (c • v) where
  toHighNote := h.toHighNote.smul c
  tick := h.tick
  static := h.static

theorem smulK (h : NeedleIn s i v) (c : K) : NeedleIn s i (c • v) where
  toHighNote := h.toHighNote.smulK c
  tick := h.tick
  static := h.static

theorem revR (h : NeedleIn s i v) : NeedleIn s (-i) (revR v) where
  toHighNote := h.toHighNote.revR
  tick := tick_neg.mpr h.tick
  static := by simp [h.static]

theorem conjR (h : NeedleIn s i v) : NeedleIn s (-i) (conjR v) where
  toHighNote := h.toHighNote.conjR
  tick := tick_neg.mpr h.tick
  static := by simp [h.static]

end NeedleIn

namespace AwakeData

theorem zero : AwakeData s w 0 where
  pad := .zero
  reality := by rw [conjR_zero]
  reversible := by rw [revR_zero]
  sighted := by rw [sight_zero]

theorem add (h : AwakeData s w v) (h' : AwakeData s w v') : AwakeData s w (v + v') where
  pad := h.pad.add h'.pad
  reality := by rw [conjR_add, h.reality, h'.reality]
  reversible := by rw [revR_add, h.reversible, h'.reversible]
  sighted := by rw [sight_add, h.sighted, h'.sighted]

theorem neg (h : AwakeData s w v) : AwakeData s w (-v) where
  pad := h.pad.neg
  reality := by rw [conjR_neg, h.reality]
  reversible := by rw [revR_neg, h.reversible]
  sighted := by rw [sight_neg, h.sighted]

theorem sub (h : AwakeData s w v) (h' : AwakeData s w v') : AwakeData s w (v - v') :=
  sub_eq_add_neg v v' ▸ h.add h'.neg

theorem smulK (h : AwakeData s w v) (c : K) : AwakeData s w (c • v) where
  pad := h.pad.smulK c
  reality := by rw [conjR_smulK, h.reality]
  reversible := by rw [revR_smulK, h.reversible]
  sighted := by rw [sight_smulK, h.sighted]

end AwakeData

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Soft
