module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BRawCore

/-!
# Algebra with clocks

Continuing `Core`, this is elementary algebra of mean and projections for
the WKB construction (ADS bchirp, breact). In particular, `Clocks.proj a`
is how we handle profiles living at a particular frequency scale.

We need linearity, fixing constants, and walking from a cut (`Set.Iio a`)
to the next (`Set.Iic a`). Fubini isn't needed for this: all lemmas here
are unconditional on regularity. In particular `Clocks.before` over a set
is defined by *ordered* means, fastest first. Even without regularity,
we get the full decomposition into scale components.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext

set_option autoImplicit false

@[expose] public section

noncomputable section

open ZoomCalc

variable {X Y B C : Type}

section
variable {Θ : Type}

@[simp] theorem freeze_inert (f : X → B) (θ : Θ) :
    freeze (inert f) θ = f := rfl

@[simp] theorem freeze_zero [Zero B] (θ : Θ) :
    freeze (0 : Θ × X → B) θ = 0 := rfl

@[simp] theorem inert_zero [Zero B] :
    inert (θ := Θ) (0 : X → B) = 0 := rfl

theorem freeze_add [Add B] (f g : Θ × X → B) (θ : Θ) :
    freeze (f + g) θ = freeze f θ + freeze g θ := rfl

theorem inert_add [Add B] (f g : X → B) :
    inert (θ := Θ) (f + g) = inert f + inert g := rfl

theorem freeze_sub [Sub B] (f g : Θ × X → B) (θ : Θ) :
    freeze (f - g) θ = freeze f θ - freeze g θ := rfl

theorem inert_sub [Sub B] (f g : X → B) :
    inert (θ := Θ) (f - g) = inert f - inert g := rfl

theorem freeze_sum [AddCommMonoid B] {I : Type*} (s : Finset I) (f : I → Θ × X → B) (θ : Θ) :
    freeze (∑ j ∈ s, f j) θ = ∑ j ∈ s, freeze (f j) θ := by
  funext x
  simp only [freeze, Finset.sum_apply]

theorem inert_sum [AddCommMonoid B] {I : Type*} (s : Finset I) (f : I → X → B) :
    inert (θ := Θ) (∑ j ∈ s, f j) = ∑ j ∈ s, inert (f j) := by
  funext x
  simp only [inert, Finset.sum_apply]
end

variable [Zoom]

namespace Clock

/-! ## One-clock operations -/

variable {i : Type} [Finite i]
variable [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
variable [AddCommGroup C] [Module K C] [Prices C] [Arcs C] [Cart C]

local notation "P" => Clock i × X → B

@[simp] theorem mean_inert (f : X → B) :
    mean (i := i) (inert f) = f :=
  funext fun x => unitZ_const (A := Clock i) (f x)

theorem mean_congr {f : P} {g : Clock i × Y → B} {x : X} {y : Y}
    (h : ∀ t, f (t, x) = g (t, y)) :
    mean f x = mean g y :=
  integralZ_congr' fun t _ => h t

theorem mean_add (f g : P) : mean (f + g) = mean f + mean g :=
  funext fun _ => integralZ_add _ _ _

theorem mean_smul (c : K) (f : P) : mean (c • f) = c • mean f :=
  funext fun _ => integralZ_smul _ _ _

def meanLinear : (Clock i × X → B) →ₗ[K] (X → B) where
  toFun := mean
  map_add' := mean_add
  map_smul' := mean_smul

@[simp] theorem mean_zero : mean (0 : P) = 0 := mean_inert 0

theorem mean_sub (f g : P) : mean (f - g) = mean f - mean g :=
  map_sub meanLinear f g

theorem mean_neg (f : P) : mean (-f) = - mean f :=
  map_neg meanLinear f

theorem mean_sum {I : Type*} (s : Finset I) (f : I → P) :
    mean (∑ j ∈ s, f j) = ∑ j ∈ s, mean (f j) :=
  map_sum meanLinear f s

theorem mean_map (l : X → B →ₗ[K] C) (f : P) (x : X) :
    mean (fun z => l z.2 (f z)) x = l x (mean f x) :=
  (map_integralZ unitZ (fun t => f (t, x)) (l x)).symm

@[simp] theorem osc_inert (f : X → B) :
    osc (i := i) (inert f) = 0 := by
  rw [osc, mean_inert, sub_self]

@[simp] theorem osc_zero : osc (0 : P) = 0 := osc_inert 0

@[simp] theorem mean_osc (f : P) : mean (osc f) = 0 := by
  rw [osc, mean_sub, mean_inert, sub_self]

theorem osc_add (f g : P) : osc (f + g) = osc f + osc g := by
  rw [osc, osc, osc, mean_add, inert_add, add_sub_add_comm]

theorem osc_sub (f g : P) : osc (f - g) = osc f - osc g := by
  rw [osc, osc, osc, mean_sub, inert_sub, sub_sub_sub_comm]

theorem osc_of_mean_zero {f : P} (h : mean f = 0) : osc f = f := by
  rw [osc, h, inert_zero, sub_zero]

@[simp] theorem osc_osc (f : P) : osc (osc f) = osc f :=
  osc_of_mean_zero (mean_osc f)

end Clock

namespace Clocks

open Set
open Function (update)

variable {α : Type} {ι : α → Type}
local notation "P" => Clocks ι × X → B

/-! ## Independence of some clocks -/

section

variable [DecidableEq α]
variable {a b : α} {s t : Set α} {f g : Clocks ι × X → B}

theorem skip_iff_freeze :
    Skip a f ↔ ∀ θ t, freeze f (update θ a t) = freeze f θ :=
  ⟨fun h θ t => funext (h θ t), fun h θ t => congrFun (h θ t)⟩

theorem Skip.freeze (h : Skip a f) (θ : Clocks ι) (t : Clock (ι a)) :
    freeze f (update θ a t) = freeze f θ :=
  skip_iff_freeze.mp h θ t

theorem Skip.post {D : Type} (h : Skip a f) (k : X → B → D) :
    Skip a (fun z => k z.2 (f z)) := fun _ _ _ => congrArg _ (h ..)

theorem Skip.add [Add B] (hf : Skip a f) (hg : Skip a g) :
    Skip a (f + g) := fun _ _ _ => congrArg₂ (· + ·) (hf ..) (hg ..)

theorem Skip.sub [Sub B] (hf : Skip a f) (hg : Skip a g) :
    Skip a (f - g) := fun _ _ _ => congrArg₂ (· - ·) (hf ..) (hg ..)

theorem Skip.mul [Mul B] (hf : Skip a f) (hg : Skip a g) :
    Skip a (f * g) := fun _ _ _ => congrArg₂ (· * ·) (hf ..) (hg ..)

theorem Skip.neg [Neg B] (hf : Skip a f) :
    Skip a (-f) := hf.post (fun _ => Neg.neg)

theorem Free.add [Add B] (hf : Free s f) (hg : Free s g) :
    Free s (f + g) := fun a ha => (hf a ha).add (hg a ha)

theorem Free.sub [Sub B] (hf : Free s f) (hg : Free s g) :
    Free s (f - g) := fun a ha => (hf a ha).sub (hg a ha)

theorem Free.mul [Mul B] (hf : Free s f) (hg : Free s g) :
    Free s (f * g) := fun a ha => (hf a ha).mul (hg a ha)

theorem Free.neg [Neg B] (hf : Free s f) :
    Free s (-f) := fun a ha => (hf a ha).neg

theorem Free.post (hf : Free s f) (k : X → B → C) :
    Free s (fun z => k z.2 (f z)) := fun a ha => (hf a ha).post k

theorem Free.mono (hf : Free t f) (h : s ⊆ t) :
    Free s f := fun _ ha => hf _ (h ha)

@[simp] theorem free_empty : Free ∅ f := fun _ ha => ha.elim

theorem free_insert : Free (insert a s) f ↔ Skip a f ∧ Free s f :=
  Set.forall_mem_insert

theorem free_union : Free (s ∪ t) f ↔ Free s f ∧ Free t f :=
  ⟨fun h => ⟨h.mono subset_union_left, h.mono subset_union_right⟩,
   fun h a ha => ha.elim (h.1 a) (h.2 a)⟩

theorem Free.eq [Finite α] (hf : Free s f) {θ θ' : Clocks ι}
    (h : ∀ b ∉ s, θ b = θ' b) :
    freeze f θ = freeze f θ' := by
  have hs := s.toFinite
  induction s, hs using Set.Finite.induction_on generalizing θ with
  | empty =>
    have he : θ = θ' := funext fun b => h b (notMem_empty _)
    rw [he]
  | @insert a s _ _ ih =>
    rcases free_insert.mp hf with ⟨ha, hs⟩
    rw [← ha.freeze θ (θ' a)]
    refine ih hs (fun b hb => ?_)
    obtain rfl | hne := eq_or_ne b a
    · exact Function.update_self ..
    rw [Function.update_of_ne hne]
    exact h _ (fun h' => h'.elim hne hb)

theorem Free.freeze_eq [Finite α] (hf : Free univ f) (θ θ' : Clocks ι) :
    freeze f θ = freeze f θ' :=
  hf.eq fun _ h => (h (mem_univ _)).elim

theorem Free.inert_freeze [Finite α] (hf : Free univ f) (θ : Clocks ι) :
    inert (freeze f θ) = f :=
  funext fun _ => congrFun (hf.freeze_eq _ _) _

@[simp] theorem skip_inert (k : X → B) : Skip a (inert k : P) :=
  fun _ _ _ => rfl

@[simp] theorem free_inert (k : X → B) : Free s (inert k : P) :=
  fun _ _ => skip_inert k

@[simp] theorem Skip.zero [Zero B] : Skip a (0 : P) := skip_inert 0
@[simp] theorem Free.zero [Zero B] : Free s (0 : P) := free_inert 0

theorem Free.sum [AddCommMonoid B] {I : Type*} {t : Finset I} {k : I → P}
    (hk : ∀ j ∈ t, Free s (k j)) :
    Free s (∑ j ∈ t, k j) :=
  Finset.sum_induction k (Free s) (fun _ _ => Free.add) Free.zero hk

/-! ## Focus at one axis -/

@[simp] theorem focus_inert (a : α) (k : X → B) (θ : Clocks ι) :
    focus a (inert k) θ = inert k := rfl

@[simp] theorem focus_zero [Zero B] (a : α) (θ : Clocks ι) :
    focus a (0 : P) θ = 0 := rfl

theorem focus_add [Add B] (a : α) (f g : P) (θ : Clocks ι) :
    focus a (f + g) θ = focus a f θ + focus a g θ := rfl

theorem focus_sub [Sub B] (a : α) (f g : P) (θ : Clocks ι) :
    focus a (f - g) θ = focus a f θ - focus a g θ := rfl

@[simp] theorem focus_self (a : α) (f : P) (θ : Clocks ι) (x : X) :
    focus a f θ (θ a, x) = f (θ, x) := by
  simp only [focus, Function.update_eq_self]

theorem focus_ext (h : ∀ θ, focus a f θ = focus a g θ) :
    f = g := by
  funext ⟨θ, x⟩
  rw [← focus_self a f, h, focus_self]

@[simp] theorem focus_update (a : α) (f : P) (θ : Clocks ι) (t : Clock (ι a)) :
    focus a f (update θ a t) = focus a f θ := by
  funext z
  simp only [focus, Function.update_idem]

theorem Skip.focus (hf : Skip b f) (a : α) (θ : Clocks ι) (t : Clock (ι b)) :
    focus a f (update θ b t) = focus a f θ := by
  obtain rfl | hne := eq_or_ne b a
  · exact focus_update ..
  funext z
  simp only [Clocks.focus, Function.update_comm hne]
  exact hf ..

theorem skip_iff_focus :
    Skip a f ↔ ∀ θ, focus a f θ = inert (freeze f θ) :=
  ⟨fun h _ => funext fun _ => h .., fun h θ t x => congrFun (h θ) (t, x)⟩

theorem freeze_focus (a : α) (f : P) (θ : Clocks ι) (t : Clock (ι a)) :
    freeze (focus a f θ) t = freeze f (update θ a t) := rfl

variable {op : Clocks ι → (Clock (ι a) × X → B) → Clock (ι a) × Y → C}

theorem focus_act (hop : ∀ θ t, op (update θ a t) = op θ) (f : P) (θ : Clocks ι) :
    focus a (act a op f) θ = op θ (focus a f θ) := by
  funext ⟨t, y⟩
  change op _ (focus a f (update θ a t)) (update θ a t a, y) = _
  rw [hop, focus_update, Function.update_self]

theorem Skip.act (hf : Skip b f) (hne : b ≠ a)
    (hop : ∀ θ t, op (update θ b t) = op θ) :
    Skip b (act a op f) := by
  intro θ t y
  simp only [Clocks.act, hop, hf.focus, Function.update_of_ne hne.symm]

end

/-! ## Mean over one clock -/

variable [LinearOrder α] [∀ a, Finite (ι a)]
variable [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
variable [AddCommGroup C] [Module K C] [Prices C] [Arcs C] [Cart C]
variable {a b : α} {s t : Set α} {f g : Clocks ι × X → B}

@[simp] theorem mean_inert (a : α) (k : X → B) :
    mean a (inert k : P) = inert k :=
  funext fun z => congrFun (Clock.mean_inert (i := ι a) k) z.2

theorem mean_add (a : α) (f g : P) :
    mean a (f + g) = mean a f + mean a g :=
  funext fun z => congrFun (Clock.mean_add (focus a f z.1) (focus a g z.1)) z.2

theorem mean_smul (a : α) (c : K) (f : P) :
    mean a (c • f) = c • mean a f :=
  funext fun z => congrFun (Clock.mean_smul c (focus a f z.1)) z.2

def meanLinear (a : α) : (Clocks ι × X → B) →ₗ[K] (Clocks ι × X → B) where
  toFun := mean a
  map_add' := mean_add a
  map_smul' := mean_smul a

@[simp] theorem mean_zero (a : α) : mean a (0 : P) = 0 := mean_inert a 0

theorem mean_sub (a : α) (f g : P) :
    mean a (f - g) = mean a f - mean a g :=
  map_sub (meanLinear a) f g

theorem mean_neg (a : α) (f : P) :
    mean a (-f) = - mean a f :=
  map_neg (meanLinear a) f

theorem mean_sum {I : Type*} (a : α) (r : Finset I) (f : I → P) :
    mean a (∑ j ∈ r, f j) = ∑ j ∈ r, mean a (f j) :=
  map_sum (meanLinear a) f r

theorem skip_mean (a : α) (f : P) : Skip a (mean a f) := by
  intro θ t x
  simp only [mean, focus_update]

theorem Skip.mean (hf : Skip b f) (a : α) : Skip b (mean a f) := by
  intro θ t x
  simp only [Clocks.mean, hf.focus]

theorem Free.mean (hf : Free s f) (a : α) : Free s (mean a f) :=
  fun _ hb => (hf _ hb).mean _

theorem focus_mean (a : α) (f : P) (θ : Clocks ι) :
    focus a (mean a f) θ = inert (Clock.mean (focus a f θ)) :=
  skip_iff_focus.mp (skip_mean a f) θ

theorem mean_focus (a : α) (f : P) (θ : Clocks ι) :
    Clock.mean (focus a f θ) = freeze (mean a f) θ := rfl

theorem Skip.mean_eq (hf : Skip a f) : Clocks.mean a f = f := by
  funext ⟨θ, x⟩
  simp only [Clocks.mean, skip_iff_focus.mp hf, Clock.mean_inert]
  rfl

theorem mean_eq_iff : mean a f = f ↔ Skip a f :=
  ⟨fun h => h ▸ skip_mean a f, Skip.mean_eq⟩

@[simp] theorem mean_mean (a : α) (f : P) :
    mean a (mean a f) = mean a f :=
  (skip_mean a f).mean_eq

theorem mean_map_congr {f : P} {k : Clocks ι × Y → C} {θ : Clocks ι} {x : X} {y : Y}
    (l : B →ₗ[K] C)
    (h : ∀ t, k (update θ a t, y) = l (f (update θ a t, x))) :
    mean a k (θ, y) = l (mean a f (θ, x)) := by
  unfold mean Clock.mean
  rw [map_integralZ]
  exact integralZ_congr' fun t _ => h t

theorem mean_map {l : Clocks ι × X → B →ₗ[K] C}
    (hl : Skip a l) (f : P) :
    mean a (fun z => l z (f z)) = fun z => l z (mean a f z) := by
  funext ⟨θ, x⟩
  exact mean_map_congr _ (fun t => by rw [hl θ t x])

theorem mean_congr {f : P} {k : Clocks ι × Y → B} {θ : Clocks ι} {x : X} {y : Y}
    (h : ∀ t, k (update θ a t, y) = f (update θ a t, x)) :
    mean a k (θ, y) = mean a f (θ, x) :=
  mean_map_congr LinearMap.id h

/-! ## Fields on one scale -/

theorem Only.mean_focus (hf : Only a f) (θ : Clocks ι) :
    Clock.mean (focus a f θ) = 0 := by
  rw [Clocks.mean_focus, hf.mean_zero, freeze_zero]

theorem only_iff :
    Only a f ↔ Free (Iio a) f ∧ ∀ θ, Clock.mean (focus a f θ) = 0 :=
  ⟨fun h => ⟨h.free, h.mean_focus⟩,
    fun h => ⟨h.1, funext fun z => congrFun (h.2 z.1) z.2⟩⟩

@[simp] theorem Only.zero : Only a (0 : P) :=
  ⟨.zero, Clocks.mean_zero _⟩

theorem Only.add (hf : Only a f) (hg : Only a g) : Only a (f + g) :=
  ⟨hf.free.add hg.free, by rw [mean_add, hf.mean_zero, hg.mean_zero, add_zero]⟩

theorem Only.sub (hf : Only a f) (hg : Only a g) : Only a (f - g) :=
  ⟨hf.free.sub hg.free, by rw [mean_sub, hf.mean_zero, hg.mean_zero, sub_zero]⟩

theorem Only.neg (hf : Only a f) : Only a (-f) :=
  ⟨hf.free.neg, by rw [mean_neg, hf.mean_zero, neg_zero]⟩

theorem Only.sum {I : Type*} {r : Finset I} {k : I → P}
    (hk : ∀ j ∈ r, Only a (k j)) :
    Only a (∑ j ∈ r, k j) :=
  Finset.sum_induction k (Only a) (fun _ _ => Only.add) Only.zero hk

theorem Only.map (hf : Only a f) {l : Clocks ι × X → B →ₗ[K] C}
    (hl : Free (Iic a) l) :
    Only a (fun z => l z (f z)) := by
  constructor
  · intro b hb θ t x
    simp only [hl b (le_of_lt hb) θ t x, hf.free b hb θ t x]
  · rw [mean_map (hl a le_rfl), hf.mean_zero]
    funext z
    exact map_zero (l z)

/-! ## Prefix means -/

section
variable [Finite α]

@[simp] theorem before_empty (f : P) : before ∅ f = f := fold_empty ..

@[simp] theorem before_singleton (a : α) (f : P) :
    before {a} f = mean a f :=
  fold_singleton ..

theorem before_insert (f : P) (h : s ⊆ Iio a) :
    before (insert a s) f = mean a (before s f) :=
  fold_insert _ _ h

theorem before_Iic (a : α) (f : P) :
    before (Iic a) f = mean a (before (Iio a) f) :=
  fold_Iic ..

theorem Skip.before (hf : Skip a f) (s : Set α) : Skip a (before s f) := by
  induction s using setInduction with
  | empty => rwa [before_empty]
  | insertMax b s h ih => rw [before_insert _ h]; exact ih.mean b

theorem Free.before (hf : Free t f) (s : Set α) :
    Free t (before s f) :=
  fun a ha => (hf a ha).before _

theorem free_before (s : Set α) (f : P) : Free s (before s f) := by
  induction s using setInduction with
  | empty => exact free_empty
  | insertMax a s h ih =>
    rw [before_insert _ h, free_insert]
    exact ⟨skip_mean _ _, ih.mean _⟩

theorem Free.before_eq (hf : Free s f) : Clocks.before s f = f := by
  induction s using setInduction with
  | empty => exact before_empty _
  | insertMax a s h ih =>
    rcases free_insert.mp hf with ⟨ha, hs⟩
    rw [before_insert _ h, ih hs, ha.mean_eq]

theorem before_eq_iff : before s f = f ↔ Free s f :=
  ⟨fun h => h ▸ free_before s f, Free.before_eq⟩

@[simp] theorem before_inert (s : Set α) (k : X → B) :
    before s (inert k : P) = inert k :=
  (free_inert k).before_eq

@[simp] theorem before_zero (s : Set α) : before s (0 : P) = 0 :=
  Free.zero.before_eq

theorem before_add (s : Set α) (f g : P) :
    before s (f + g) = before s f + before s g := by
  induction s using setInduction with
  | empty => simp only [before_empty]
  | insertMax a s h ih => simp only [before_insert _ h, ih, mean_add]

theorem before_smul (s : Set α) (c : K) (f : P) :
    before s (c • f) = c • before s f := by
  induction s using setInduction with
  | empty => simp only [before_empty]
  | insertMax a s h ih => simp only [before_insert _ h, ih, mean_smul]

def beforeLinear (s : Set α) : (Clocks ι × X → B) →ₗ[K] (Clocks ι × X → B) where
  toFun := before s
  map_add' := before_add s
  map_smul' := before_smul s

theorem before_sub (s : Set α) (f g : P) :
    before s (f - g) = before s f - before s g :=
  map_sub (beforeLinear s) f g

theorem before_neg (s : Set α) (f : P) :
    before s (-f) = - before s f :=
  map_neg (beforeLinear s) f

theorem before_sum {I : Type*} (s : Set α) (r : Finset I) (f : I → P) :
    before s (∑ j ∈ r, f j) = ∑ j ∈ r, before s (f j) :=
  map_sum (beforeLinear s) f r

theorem before_map_congr {f : P} {k : Clocks ι × Y → C}
    {θ : Clocks ι} {x : X} {y : Y} (l : B →ₗ[K] C)
    (h : ∀ θ' : Clocks ι, (∀ b ∉ s, θ' b = θ b) → k (θ', y) = l (f (θ', x))) :
    before s k (θ, y) = l (before s f (θ, x)) := by
  induction s using setInduction generalizing θ with
  | empty =>
    rw [before_empty, before_empty]
    exact h θ (fun _ _ => rfl)
  | insertMax a s hs ih =>
    rw [before_insert _ hs, before_insert _ hs]
    refine mean_map_congr l fun t => ih (fun θ' hh => h _ fun b hb => ?_)
    have hne : b ≠ a := fun e => hb (Or.inl e)
    have hbs : b ∉ s := fun h => hb (Or.inr h)
    rw [hh b hbs, Function.update_of_ne hne]

theorem before_congr {f : P} {k : Clocks ι × Y → B} {θ : Clocks ι} {x : X} {y : Y}
    (h : ∀ θ' : Clocks ι, (∀ b ∉ s, θ' b = θ b) → k (θ', y) = f (θ', x)) :
    before s k (θ, y) = before s f (θ, x) :=
  before_map_congr LinearMap.id h

theorem before_map {l : Clocks ι × X → B →ₗ[K] C}
    (hl : Free s l) (f : P) :
    before s (fun z => l z (f z)) = fun z => l z (before s f z) := by
  funext ⟨θ, x⟩
  apply before_map_congr
  intro θ' hh
  have e : l (θ', x) = l (θ, x) := congrFun (hl.eq hh) x
  rw [e]

theorem before_gap (hs : IsLowerSet s) (h : s ⊆ t) (f : P) :
    before t f = before (t \ s) (before s f) := by
  have he : ∀ a ∈ s, ∀ b ∈ t \ s, a < b :=
    fun _ ha _ hb => lt_of_not_ge fun h => hb.2 (hs h ha)
  simpa only [before, union_sdiff_cancel h] using (fold_union mean f he)

theorem before_before_right (h : t ⊆ s) (f : P) :
    before t (before s f) = before s f :=
  ((free_before _ _).mono h).before_eq

theorem before_before_left (hs : IsLowerSet s) (h : s ⊆ t) (f : P) :
    before t (before s f) = before t f := by
  rw [before_gap hs h, before_before_right Subset.rfl, ← before_gap hs h]

@[simp] theorem before_before (s : Set α) (f : P) :
    before s (before s f) = before s f :=
  before_before_right Subset.rfl _

/-! ## Scale projections -/

theorem proj_eq (a : α) (f : P) :
    proj a f = before (Iio a) f - before (Iic a) f := by
  rw [before_Iic]
  rfl

theorem before_add_proj (a : α) (f : P) :
    before (Iic a) f + proj a f = before (Iio a) f := by
  rw [proj_eq, add_sub_cancel]

theorem only_proj (a : α) (f : P) : Only a (proj a f) := by
  have hf := free_before (Iio a) f
  rw [proj_eq, before_Iic]
  exact ⟨hf.sub (hf.mean a), by rw [mean_sub, mean_mean, sub_self]⟩

theorem Skip.proj (hf : Skip b f) (a : α) : Skip b (proj a f) := by
  rw [proj_eq]
  exact (hf.before _).sub (hf.before _)

theorem Free.proj (hf : Free s f) (a : α) : Free s (proj a f) :=
  fun _ hb => (hf _ hb).proj _

theorem focus_proj (a : α) (f : P) (θ : Clocks ι) :
    focus a (proj a f) θ = Clock.osc (focus a (before (Iio a) f) θ) := by
  rw [proj_eq, before_Iic, focus_sub, focus_mean]
  rfl

theorem Skip.proj_eq_zero (hf : Skip a f) : Clocks.proj a f = 0 := by
  rw [proj_eq, before_Iic, (hf.before _).mean_eq, sub_self]

@[simp] theorem proj_inert (a : α) (k : X → B) :
    proj a (inert k : P) = 0 :=
  (skip_inert k).proj_eq_zero

@[simp] theorem proj_zero (a : α) : proj a (0 : P) = 0 :=
  Skip.zero.proj_eq_zero

theorem Only.proj_eq (hf : Only a f) : proj a f = f := by
  rw [Clocks.proj_eq, before_Iic, hf.free.before_eq, hf.mean_zero, sub_zero]

theorem proj_eq_iff : proj a f = f ↔ Only a f :=
  ⟨fun h => h ▸ only_proj a f, Only.proj_eq⟩

@[simp] theorem proj_proj (a : α) (f : P) : proj a (proj a f) = proj a f :=
  (only_proj a f).proj_eq

theorem proj_add (a : α) (f g : P) : proj a (f + g) = proj a f + proj a g := by
  simp only [proj_eq, before_add]
  rw [add_sub_add_comm]

theorem proj_smul (a : α) (c : K) (f : P) : proj a (c • f) = c • proj a f := by
  simp only [proj_eq, before_smul, smul_sub]

def projLinear (a : α) : (Clocks ι × X → B) →ₗ[K] (Clocks ι × X → B) where
  toFun := proj a
  map_add' := proj_add _
  map_smul' := proj_smul _

theorem proj_sub (a : α) (f g : P) :
    proj a (f - g) = proj a f - proj a g :=
  map_sub (projLinear a) f g

theorem proj_neg (a : α) (f : P) : proj a (-f) = - proj a f :=
  map_neg (projLinear a) f

theorem proj_sum {I : Type*} (a : α) (r : Finset I) (f : I → P) :
    proj a (∑ j ∈ r, f j) = ∑ j ∈ r, proj a (f j) :=
  map_sum (projLinear a) f r

theorem proj_map_congr {f : P} {k : Clocks ι × Y → C}
    {θ : Clocks ι} {x : X} {y : Y} (l : B →ₗ[K] C)
    (h : ∀ θ' : Clocks ι, (∀ b > a, θ' b = θ b) → k (θ', y) = l (f (θ', x))) :
    proj a k (θ, y) = l (proj a f (θ, x)) := by
  simp only [proj_eq, Pi.sub_apply, map_sub]
  exact congrArg₂ (· - ·)
    (before_map_congr l fun _ he => h _ fun _ hb => he _ (not_lt_of_ge hb.le))
    (before_map_congr l fun _ he => h _ fun _ hb => he _ (not_le_of_gt hb))

theorem proj_congr {f : P} {k : Clocks ι × Y → B} {θ : Clocks ι} {x : X} {y : Y}
    (h : ∀ θ' : Clocks ι, (∀ b > a, θ' b = θ b) → k (θ', y) = f (θ', x)) :
    proj a k (θ, y) = proj a f (θ, x) :=
  proj_map_congr LinearMap.id h

theorem proj_map {l : Clocks ι × X → B →ₗ[K] C}
    (hl : Free (Iic a) l) (f : P) :
    proj a (fun z => l z (f z)) = fun z => l z (proj a f z) := by
  simp only [proj_eq, before_map hl, before_map (hl.mono Iio_subset_Iic_self)]
  funext z
  exact (map_sub ..).symm

theorem proj_before_eq_zero (f : P) (ha : a ∈ s) : proj a (before s f) = 0 :=
  (free_before s f a ha).proj_eq_zero

theorem proj_before_eq (f : P) (hs : IsLowerSet s) (ha : a ∉ s) :
    proj a (before s f) = proj a f := by
  have h : s ⊆ Iio a :=
    fun _ hb => lt_of_not_ge fun h => ha (hs h hb)
  simp only [proj_eq, before_before_left hs h,
    before_before_left hs (h.trans Iio_subset_Iic_self)]

theorem Only.before_eq_zero (hf : Only a f) (hs : IsLowerSet s) (ha : a ∈ s) :
    before s f = 0 := by
  have h : Iic a ⊆ s := fun _ hb => hs hb ha
  rw [before_gap (isLowerSet_Iic a) h, before_Iic, hf.free.before_eq,
    hf.mean_zero, before_zero]

theorem Only.before_eq (hf : Only a f) (hs : IsLowerSet s) (ha : a ∉ s) :
    before s f = f := by
  have h : s ⊆ Iio a :=
    fun _ hb => lt_of_not_ge fun h => ha (hs h hb)
  exact (hf.free.mono h).before_eq

theorem proj_before (f : P) (a : α) (hs : IsLowerSet s) :
    proj a (before s f) = before s (proj a f) := by
  by_cases ha : a ∈ s
  · rw [proj_before_eq_zero _ ha, (only_proj ..).before_eq_zero hs ha]
  · rw [proj_before_eq _ hs ha, (only_proj ..).before_eq hs ha]

theorem Only.proj_eq_zero (hf : Only b f) (hne : a ≠ b) :
    proj a f = 0 := by
  rcases lt_or_gt_of_ne hne with h | h
  · exact (hf.free a h).proj_eq_zero
  · rw [Clocks.proj_eq, before_Iic, hf.before_eq_zero (isLowerSet_Iio a) h,
      Clocks.mean_zero, sub_zero]

theorem proj_proj_of_ne (hne : a ≠ b) (f : P) :
    proj a (proj b f) = 0 :=
  (only_proj ..).proj_eq_zero hne

/-! ## Scale decomposition -/

theorem free_iff_proj_eq_zero (hs : IsLowerSet s) :
    Free s f ↔ ∀ a ∈ s, proj a f = 0 := by
  refine ⟨fun hf a ha => (hf a ha).proj_eq_zero, ?_⟩
  induction s, hs using cutInduction with
  | empty => exact fun _ => free_empty
  | step a ih =>
    intro h
    have hf := ih (fun b hb => h b (le_of_lt hb))
    rw [← before_eq_iff]
    have e := h a le_rfl
    rw [proj_eq, hf.before_eq, sub_eq_zero] at e
    exact e.symm

/-- A useful way of proving two fields equal. -/
theorem proj_ext (h : ∀ a, proj a f = proj a g)
    (hb : before univ f = before univ g) : f = g := by
  have hf : Free univ (f - g) := by
    rw [free_iff_proj_eq_zero isLowerSet_univ]
    intro a _
    rw [proj_sub, h, sub_self]
  rw [← sub_eq_zero, ← hf.before_eq, before_sub, hb, sub_self]

theorem before_add_sum (hs : IsLowerSet s) (f : P) :
    before s f + ∑ a ∈ s.toFinite.toFinset, proj a f = f := by
  induction s, hs using cutInduction with
  | empty => simp
  | step a ih =>
    have he : (Iic a).toFinite.toFinset = insert a (Iio a).toFinite.toFinset := by
      rw [← Iio_insert]
      exact Set.Finite.toFinset_insert _
    rw [he, Finset.sum_insert (by simp), ← add_assoc, before_add_proj, ih]

end

/-- Full decomposition by scales. -/
theorem decomp [Fintype α] (f : P) :
    before univ f + ∑ a, proj a f = f := by
  simpa only [Set.Finite.toFinset_univ] using before_add_sum isLowerSet_univ f

theorem proj_sum_only [Fintype α] {k : α → P}
    (hk : ∀ b, Only b (k b)) (a : α) :
    proj a (∑ b, k b) = k a := by
  rw [proj_sum, Finset.sum_eq_single_of_mem a (Finset.mem_univ _), (hk a).proj_eq]
  exact fun b _ hne => (hk b).proj_eq_zero hne.symm

theorem before_sum_only [Fintype α] {k : α → P} (hk : ∀ b, Only b (k b)) :
    before univ (∑ b, k b) = 0 := by
  rw [before_sum]
  exact Finset.sum_eq_zero fun b _ => (hk b).before_eq_zero isLowerSet_univ (mem_univ _)

/-! ## Matrix fields -/

variable {m n : Type} [Finite m] [Finite n]

theorem mean_apply_apply (a : α) (f : Clocks ι × X → Matrix m n B)
    (z : Clocks ι × X) (i : m) (j : n) :
    mean a f z i j = mean a (fun w => f w i j) z :=
  (mean_map_congr (f := f) (θ := z.1) (x := z.2) (y := z.2)
    (Matrix.entryLinearMap K B i j) (fun _ => rfl)).symm

variable [Finite α]

theorem before_apply_apply (s : Set α) (f : Clocks ι × X → Matrix m n B)
    (z : Clocks ι × X) (i : m) (j : n) :
    before s f z i j = before s (fun w => f w i j) z :=
  (before_map_congr (f := f) (θ := z.1) (x := z.2) (y := z.2)
    (Matrix.entryLinearMap K B i j) (fun _ _ => rfl)).symm

theorem proj_apply_apply (a : α) (f : Clocks ι × X → Matrix m n B)
    (z : Clocks ι × X) (i : m) (j : n) :
    proj a f z i j = proj a (fun w => f w i j) z :=
  (proj_map_congr (f := f) (θ := z.1) (x := z.2) (y := z.2)
    (Matrix.entryLinearMap K B i j) (fun _ _ => rfl)).symm

theorem only_matrix {f : Clocks ι × X → Matrix m n B} :
    Only a f ↔ ∀ i j, Only a (fun z => f z i j) := by
  simp only [← proj_eq_iff]
  constructor
  · intro h i j
    funext z
    rw [← proj_apply_apply, h]
  · intro h
    funext z
    ext i j
    rw [proj_apply_apply, h i j]

end Clocks

theorem Clock.mean_apply_apply {m n i : Type} [Finite m] [Finite n] [Finite i]
    [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
    (f : Clock i × X → Matrix m n B) (x : X) (j : m) (k : n) :
    mean f x j k = mean (fun z => f z j k) x :=
  (mean_map (fun _ => Matrix.entryLinearMap K B j k) f x).symm

/-! ## Multiplication by slower profiles -/

namespace Clocks
variable {α : Type} {ι : α → Type}
variable [LinearOrder α] [Finite α] [∀ a, Finite (ι a)]
variable [Ring B] [Algebra K B] [Prices B] [Arcs B] [Cart B]
variable {f g : Clocks ι × X → B} {a : α} {s : Set α}

theorem before_mul_free (hg : Free s g) :
    before s (f * g) = before s f * g :=
  before_map (hg.post (fun _ => LinearMap.mulRight K)) f

theorem before_free_mul (hf : Free s f) :
    before s (f * g) = f * before s g :=
  before_map (hf.post (fun _ => LinearMap.mulLeft K)) g

theorem proj_mul_free (hg : Free (Set.Iic a) g) :
    proj a (f * g) = proj a f * g :=
  proj_map (hg.post (fun _ => LinearMap.mulRight K)) f

theorem proj_free_mul (hf : Free (Set.Iic a) f) :
    proj a (f * g) = f * proj a g :=
  proj_map (hf.post (fun _ => LinearMap.mulLeft K)) g

omit [Finite α] in
theorem Only.mul_free (hf : Only a f) (hg : Free (Set.Iic a) g) :
    Only a (f * g) :=
  hf.map (hg.post (fun _ => LinearMap.mulRight K))

omit [Finite α] in
theorem Free.mul_only (hf : Free (Set.Iic a) f) (hg : Only a g) :
    Only a (f * g) :=
  hg.map (hf.post (fun _ => LinearMap.mulLeft K))

end Clocks

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext
