module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct.Screen

/-!
# Moving support

Regions for real observables on support screens, and endomorphisms
preserving cuts (or one-sided support conditions). A thin strip lemma
deduces inclusion in a shut submodule given inclusion up to an error
in a strip approaching a boundary from below. No metric estimates.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct

section Regions

variable {Ω : Type}

/-- At or above threshold. -/
def high (f : Ω → ℝ) (a : ℝ) := {p | a ≤ f p}

/-- Below threshold. -/
def low (f : Ω → ℝ) (a : ℝ) := {p | f p < a}

/-- Interval with endpoints. -/
abbrev strip (f : Ω → ℝ) (a b : ℝ) := high f a ∩ low f b

/-- Interval with width. -/
abbrev window (f : Ω → ℝ) (a r : ℝ) := strip f a (a+r)

variable {f g : Ω → ℝ} {a b : ℝ} {p : Ω}

@[simp] theorem mem_high : p ∈ high f a ↔ a ≤ f p := Iff.rfl

@[simp] theorem mem_low : p ∈ low f a ↔ f p < a := Iff.rfl

@[simp] theorem compl_high (f : Ω → ℝ) (a) : (high f a)ᶜ = low f a := by ext; simp

@[simp] theorem compl_low (f : Ω → ℝ) (a) : (low f a)ᶜ = high f a := by ext; simp

theorem high_mono (h : a ≤ b) : high f b ⊆ high f a := fun _ hp => h.trans hp

theorem low_mono (h : a ≤ b) : low f a ⊆ low f b := fun _ hp => LT.lt.trans_le hp h

theorem high_add (f g : Ω → ℝ) (a) :
    high (f+g) a = ⋂ t : ℝ, high f t ∪ high g (a-t) := by
  ext p
  simp only [mem_high, Pi.add_apply, Set.mem_iInter, Set.mem_union]
  constructor
  · intro h t
    exact or_iff_not_imp_left.mpr (fun ht => by linarith)
  · intro h
    by_contra! hl
    obtain ⟨t, ht, ht'⟩ := exists_between (show f p < a - g p by linarith)
    rcases h t with h|h <;> linarith

theorem closed_high [TopologicalSpace Ω] (hf : Continuous f) (a) :
    IsClosed (high f a) := isClosed_le continuous_const hf

end Regions

namespace Screen

variable {E : Point} {X : Type} [AddCommGroup X] [Module E.R X] {Ω : Type} [TopologicalSpace Ω]
  (D : Screen E X Ω)
  {f g : Ω → ℝ} {s t : Set Ω} {x : X} {a b r : ℝ}

namespace On

variable {D}

theorem left (h : D.On x (s ∩ t)) : D.On x s := h.mono Set.inter_subset_left

theorem right (h : D.On x (s ∩ t)) : D.On x t := h.mono Set.inter_subset_right

theorem hi (h : D.On x (high f b)) (hab : a ≤ b) : D.On x (high f a) :=
  h.mono (high_mono hab)

theorem lo (h : D.On x (low f a)) (hab : a ≤ b) : D.On x (low f b) :=
  h.mono (low_mono hab)

theorem expand {u : ℝ} (h : D.On x (strip f a b)) {v : ℝ} (hu : u ≤ a) (hv : b ≤ v) :
    D.On x (strip f u v) := (h.left.hi hu).inter (h.right.lo hv)

theorem widen {r' : ℝ} (h : D.On x (window f a r)) (hle : r ≤ r') :
    D.On x (window f a r') := h.expand le_rfl (by gcongr)

theorem slice (h : D.On x s) (f a r) : D.On (D.slice f a r x) s := h.cut _

theorem below (h : D.On x s) (f a) : D.On (D.below f a x) s := h.cut _

end On

theorem on_slice (f a r x) : D.On (D.slice f a r x) (window f a r) := D.on_cut ..

theorem on_below (f a x) : D.On (D.below f a x) (low f a) := D.on_cut ..

/-- Leakage in a shrinking strip vanishes at the limit. -/
theorem thin [Loc E X] {p q : Submodule E.R X}
    (hp : Shut p) (hq : Solid q) (hf : Continuous f) (b : ℝ)
    (h : ∀ a < b, x ∈ p ⊔ (q ⊓ D.part (strip f a b))) : x ∈ p := by
  let u (a : Set.Iio b) := q ⊓ D.part (strip f a.val b)
  have hu (a) : Solid (u a) := hq.inf (D.shut_part _)
  let j : Set.Iio b := ⟨b-1, sub_lt_self b one_pos⟩
  have hd : Directed (· ≥ ·) u := Antitone.directed_ge (fun _ _ hab =>
    inf_le_inf_left _ (D.part_mono (Set.inter_subset_inter_left _ (high_mono hab))))
  have z : ⨅ a, u a = ⊥ := by
    refine bot_unique (fun y hy => ?_)
    rw [Submodule.mem_iInf] at hy
    have hu' (a) := D.mem_part.mp (hy a).2
    exact ((D.on_ge hf b (fun a ha => (hu' ⟨a, ha⟩).left)).inter (hu' j).right).zero
      (fun _ hp => not_lt.mpr (show b ≤ _ from hp.1) hp.2)
  rw [← sup_bot_eq p, ← z, sup_iInf_of_solid hp u (fun a => (hu a).shut) ⟨j,hu j⟩ hd,
    Submodule.mem_iInf]
  exact fun a => h a.1 a.2

/-- An endomorphism keeps a region. -/
def Keeps (F : Module.End E.R X) (s : Set Ω) : Prop := ∀ ⦃x⦄, D.On x s → D.On (F x) s

/-- Commutation with a support cut. -/
structure Honors (F : Module.End E.R X) (s : Set Ω) : Prop where
  mask : D.Mask s
  cut (x : X) : F (D.cut s x) = D.cut s (F x)

variable {F : Module.End E.R X}

theorem keeps_empty : D.Keeps F ∅ := fun x hx => by simp [D.on_empty.mp hx]

theorem keeps_univ : D.Keeps F Set.univ := fun _ _ => D.on_univ _

theorem keeps_iInter {ι : Type} {s : ι → Set Ω} (hs : ∀ i, IsClosed (s i))
    (h : ∀ i, D.Keeps F (s i)) : D.Keeps F (⋂ i, s i) := by
  intro x
  simp only [D.on_iInter hs]
  exact fun hx i => h i (hx i)

theorem keeps_union (m : D.Mask s) (hs : D.Keeps F s) (ht : D.Keeps F t) :
    D.Keeps F (s ∪ t) := by
  intro x
  simp only [← D.mem_part, m.part_union]
  intro hh
  obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp hh
  rw [map_add]
  exact Submodule.add_mem_sup (hs (D.mem_part.mp hx)).mem (ht (D.mem_part.mp hy)).mem

theorem honors (m : D.Mask s) (hs : D.Keeps F s) (hsc : D.Keeps F sᶜ) :
    D.Honors F s := by
  refine ⟨m, fun x => ?_⟩
  have hg := hsc (D.on_cut sᶜ x)
  have z : D.cut s (F (D.cut sᶜ x)) = 0 := hg.cut_zero (fun _ => id)
  rw [m.cut_compl, map_sub, map_sub, (hs (D.on_cut _ x)).eq] at z
  exact (sub_eq_zero.mp z).symm

namespace Honors

variable {D}

theorem keeps (h : D.Honors F s) : D.Keeps F s :=
  fun _ hx => by rw [On, ← h.cut, hx.eq]

theorem compl (h : D.Honors F s) : D.Honors F sᶜ :=
  ⟨h.mask.compl, fun x => by rw [h.mask.cut_compl, h.mask.cut_compl, map_sub, h.cut]⟩

theorem inter (hs : D.Honors F s) (ht : D.Honors F t) : D.Honors F (s ∩ t) :=
  ⟨hs.mask.inter ht.mask, fun x => by rw [cut_inter, cut_inter, hs.cut, ht.cut]⟩

end Honors

theorem honors_univ : D.Honors F Set.univ :=
  ⟨D.mask_open isOpen_univ, fun _ => by rw [D.top]; rfl⟩

theorem honors_empty : D.Honors F ∅ := by simpa using (D.honors_univ (F := F)).compl

theorem honors_fin_all {ι : Type*} {u : Finset ι} {P : ι → Ω → Prop}
    (h : ∀ i ∈ u, D.Honors F {a | P i a}) :
    D.Honors F {a | ∀ i ∈ u, P i a} := by
  classical
  induction u using Finset.induction_on with
  | empty => simpa using D.honors_univ (F := F)
  | @insert i u _ ih =>
    simp only [Finset.forall_mem_insert, Set.ofPred_and] at *
    exact h.1.inter (ih h.2)

/-- Triangular in a real observable. -/
structure Ascends (F : Module.End E.R X) (f : Ω → ℝ) : Prop where
  cont : Continuous f
  keeps (a : ℝ) : D.Keeps F (high f a)

/-- Spectator observable: commutation with cuts. -/
structure Watches (F : Module.End E.R X) (f : Ω → ℝ) : Prop where
  cont : Continuous f
  hi (a : ℝ) : D.Honors F (high f a)

theorem watches_of_low (hf : Continuous f)
    (h : ∀ a, D.Honors F (low f a)) : D.Watches F f :=
  ⟨hf, fun a => (compl_low f a) ▸ (h a).compl⟩

theorem watches_cut (hf : Continuous f) (s) : D.Watches (D.cut s) f :=
  ⟨hf, fun a => ⟨D.mask_ge hf a, D.cut_cut _ _⟩⟩

theorem watches_zero : D.Watches F 0 := by
  refine ⟨continuous_const, fun a => ?_⟩
  by_cases h : a ≤ 0
  · rw [show high (0 : Ω → ℝ) a = Set.univ by ext; simp [h]]
    exact D.honors_univ
  · rw [show high (0 : Ω → ℝ) a = ∅ by ext; simp [h]]
    exact D.honors_empty

variable {D}
theorem Ascends.on (h : D.Ascends F f) (hx : D.On x (high f a)) :
    D.On (F x) (high f a) := h.keeps a hx

theorem Ascends.add (hf : D.Ascends F f) (hg : D.Ascends F g) :
    D.Ascends F (f+g) := by
  refine ⟨hf.cont.add hg.cont, fun a => ?_⟩
  rw [high_add]
  exact D.keeps_iInter (fun _ => (closed_high hf.cont _).union (closed_high hg.cont _))
    (fun _ => D.keeps_union (D.mask_ge hf.cont _) (hf.keeps _) (hg.keeps _))

namespace Watches

theorem lo (h : D.Watches F f) (a) : D.Honors F (low f a) :=
  (compl_high f a) ▸ (h.hi a).compl

theorem interval (h : D.Watches F f) (a b) : D.Honors F (strip f a b) :=
  (h.hi a).inter (h.lo b)

theorem up (h : D.Watches F f) : D.Ascends F f :=
  ⟨h.cont, fun a => (h.hi a).keeps⟩

theorem down (h : D.Watches F f) : D.Ascends F (-f) := by
  refine ⟨h.cont.neg, fun a x hx => D.on_ge h.cont.neg a ?_⟩
  intro u hu
  have hm : D.On x (low f (-u)) :=
    hx.mono (fun p hp => by change f p < -u; linarith [show a ≤ -f p from hp])
  exact ((h.lo _).keeps hm).mono (fun p hp => by change u ≤ -f p; linarith [mem_low.mp hp])

theorem on (h : D.Watches F f) (hx : D.On x (strip f a b)) :
    D.On (F x) (strip f a b) := (h.interval _ _).keeps hx

theorem slice (h : D.Watches F f) (a r x) : F (D.slice f a r x) = D.slice f a r (F x) :=
  (h.interval _ _).cut _

theorem comp {G : Module.End E.R X} (h : D.Watches F f) (hg : D.Watches G f) :
    D.Watches (F * G) f :=
  ⟨h.cont, fun a => ⟨(h.hi a).mask, fun x =>
    by change F (G _) = _; rw [(hg.hi a).cut, (h.hi a).cut]; rfl⟩⟩

end Watches

variable (D)

/-- Support cover by solids. -/
def Covered : Prop := ∀ x, ∃ s, D.On x s ∧ Solid (D.part s)

section
variable [Loc E X] {D}

theorem Covered.watches (hc : D.Covered) (hf : D.Ascends F f) (hd : D.Ascends F (-f)) :
    D.Watches F f := by
  refine ⟨hf.cont, fun b => D.honors (D.mask_ge hf.cont b) (hf.keeps b) ?_⟩
  rw [compl_high]
  intro x hx
  obtain ⟨s, hs, hq⟩ := hc x
  rw [← D.mem_part, ← Submodule.mem_comap]
  apply D.thin ((D.shut_part _).comap _) hq hf.cont b
  intro a ha
  rw [← (show D.Mask (high f a) from D.mask_ge hf.cont a).split x, add_comm, compl_high]
  apply Submodule.add_mem_sup
  · have hh : D.On (D.cut (low f a) x) (high (-f) (-a)) :=
      (D.on_cut ..).mono (fun p hp => neg_le_neg (mem_low.mp hp).le)
    exact ((hd.on hh).mono (t := low f b) (fun p hp =>
      (neg_le_neg_iff.mp (show -a ≤ - f p from hp)).trans_lt ha)).mem
  · exact ⟨(hs.cut _).mem, ((D.on_cut ..).inter (hx.cut _)).mem⟩

theorem Covered.add (hc : D.Covered) (hf : D.Watches F f) (hg : D.Watches F g) :
    D.Watches F (f+g) :=
  hc.watches (hf.up.add hg.up) (by rw [neg_add]; exact hf.down.add hg.down)

theorem Covered.sum (hc : D.Covered) {ι : Type*} {l : Finset ι}
    {u : ι → Ω → ℝ} (h : ∀ i ∈ l, D.Watches F (u i)) :
    D.Watches F (∑ i ∈ l, u i) := by
  classical
  induction l using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact D.watches_zero
  | @insert i l hi ih =>
    rw [Finset.forall_mem_insert] at h
    rw [Finset.sum_insert hi]
    exact hc.add h.1 (ih h.2)

end

theorem mask_high (hf : Continuous f) (a) : D.Mask (high f a) := D.mask_ge hf a

theorem mask_low (hf : Continuous f) (a) : D.Mask (low f a) := D.mask_lt hf a

theorem mask_strip (hf : Continuous f) (a b) : D.Mask (strip f a b) := D.mask_Ico hf a b

theorem split (hf : Continuous f) (a x) :
    D.cut (low f a) x + D.cut (high f a) x = x := by
  rw [← compl_low]; exact (D.mask_low hf a).split x

theorem above (hf : Continuous f) (a x) :
    D.On (x - D.below f a x) (high f a) := by
  rw [← compl_low]
  rw [show D.below f a = D.cut (low f a) from rfl, ← (D.mask_low hf a).cut_compl]
  exact D.on_cut ..

variable {D}

theorem On.below_eq (h : D.On x (low f a)) : D.below f a x = x := h

theorem On.below_zero (h : D.On x (high f a)) : D.below f a x = 0 :=
  h.cut_zero (by change high f a ⊆ (low f a)ᶜ; simp)

theorem On.slice_eq (h : D.On x (window f a r)) : D.slice f a r x = x := h

theorem On.boxed (h : D.On x (strip f a b)) : D.Boxed x f := ⟨a,b,h⟩

theorem On.smul (h : D.On x s) (r : E.R) : D.On (r • x) s :=
  D.mem_part.mp ((D.part s).smul_mem r h.mem)

end Screen
end OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct
