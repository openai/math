module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rec.Reactor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SumFrame
import Mathlib.Tactic.Abel


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits
open BSD.P3.Paired

namespace BSD.P4.Rec

variable {C : Type*} [Category C] [Preadditive C]
  {D : Type*} [Category D] [Preadditive D]

variable {R : Stack C} {r : Reactor R}

/-- Input to vertical elimination. `C`'s lane and term coordinates are provided.
`seg` presents the Betti term as the sum of sections at a fixed stage and
the port. `rep` presents the quotient term by representatives: the port
and residues at that same stage. Transitioning and commuting with the differential
are expressed stage-wise. The top hypotheses say that the residue map on the newly
added part is an isomorphism, with inverse represented by `lift`.
-/
structure Vertical (r : Reactor R) where
  start : ℝ
  base_le : R.base ≤ start
  B : ℤ → C
  P : ℤ → C
  dB (i : ℤ) : B i ⟶ B (i + 1)
  dB_sq i : dB i ≫ dB (i + 1) = 0
  X : ℝ → ℤ → C
  inc (s : ℝ) (i : ℤ) : X s i ⟶ B i
  F (s : ℝ) (i : ℤ) : X s i ⟶ (R.slot s).term i
  step {s t} (hs : start ≤ s) (h : s ≤ t) i :
    ∃ u : X s i ⟶ X t i, u ≫ inc t i = inc s i ∧ u ≫ F t i = F s i ≫ R.slide s t i
  chain {s} (hs : start ≤ s) i :
    ∃ t, s + R.gain ≤ t ∧ ∃ g : X s i ⟶ X t (i + 1),
      g ≫ inc t _ = inc s i ≫ dB i ∧ g ≫ F t _ = F s i ≫ r.jump s t i
  seg (i : ℤ) : SumFrame (X start i) (P i) (B i)
  seg_inc i : (seg i).inl = inc start i
  slot : Slots C
  rep (i : ℤ) : SumFrame (P i) ((R.slot start).term i) (slot.term i)
  lift (s : ℝ) (i : ℤ) : (R.slot s).term i ⟶ X s i
  lift_low s i : R.slide start s i ≫ lift s i = 0
  top_right {s} (hs : start ≤ s) i :
    (𝟙 _ - lift s i ≫ F s i) ≫ R.slide s start i ≫ R.slide start s i =
      𝟙 _ - lift s i ≫ F s i
  top_left {s} (hs : start ≤ s) i :
    ∃ u : X s i ⟶ X start i,
      (𝟙 _ - F s i ≫ lift s i) ≫ inc s i = u ≫ inc start i ∧
      (𝟙 _ - F s i ≫ lift s i) ≫ F s i = u ≫ F start i ≫ R.slide start s i

namespace Vertical

attribute [reassoc] lift_low top_right dB_sq

variable (V : Vertical r)

def qB (i : ℤ) : V.B i ⟶ V.slot.term i :=
  (V.seg i).snd ≫ (V.rep i).inl -
    (V.seg i).fst ≫ V.F V.start i ≫ (V.rep i).inr

def qR (s : ℝ) (i : ℤ) : (R.slot s).term i ⟶ V.slot.term i :=
  (𝟙 _ - V.lift s i ≫ V.F s i) ≫ R.slide s V.start i ≫ (V.rep i).inr -
    V.lift s i ≫ V.inc s i ≫ V.qB i

@[reassoc]
lemma inr_qB (i : ℤ) : (V.seg i).inr ≫ V.qB i = (V.rep i).inl := by simp [qB]

@[reassoc]
lemma qB_fst (i : ℤ) : V.qB i ≫ (V.rep i).fst = (V.seg i).snd := by simp [qB]

@[reassoc]
lemma inc_qB (i : ℤ) :
    V.inc V.start i ≫ V.qB i = -(V.F V.start i ≫ (V.rep i).inr) := by
  simp [qB, ← V.seg_inc]

@[reassoc]
lemma qR_low {s} (h : s ≤ V.start) (i : ℤ) :
    V.qR s i = R.slide s V.start i ≫ (V.rep i).inr := by
  have : V.lift s i = 0 := by
    rw [← Category.id_comp (V.lift s i), ← R.slide_ret h, Category.assoc, lift_low, comp_zero]
  simp [qR, this]

@[reassoc]
lemma qR_start (i : ℤ) : V.qR V.start i = (V.rep i).inr := by
  simp [V.qR_low le_rfl]

@[reassoc]
lemma base_qR {s} (hs : V.start ≤ s) (i : ℤ) :
    R.slide V.start s i ≫ V.qR s i = (V.rep i).inr := by
  simp [qR, V.lift_low_assoc, R.slide_ret_assoc hs]

@[reassoc]
lemma F_qR {s} (hs : V.start ≤ s) (i : ℤ) :
    V.F s i ≫ V.qR s i = -(V.inc s i ≫ V.qB i) := by
  obtain ⟨u, hu, hu'⟩ := V.top_left hs i
  have h : (𝟙 _ - V.F s i ≫ V.lift s i) ≫ V.inc s i ≫ V.qB i =
      -(V.F s i ≫ (𝟙 _ - V.lift s i ≫ V.F s i) ≫ R.slide s V.start i ≫ (V.rep i).inr) := by
    have hc : V.F s i ≫ (𝟙 _ - V.lift s i ≫ V.F s i) =
        u ≫ V.F V.start i ≫ R.slide V.start s i := by rw [← hu']; simp
    rw [reassoc_of% hu, inc_qB, reassoc_of% hc, R.slide_ret_assoc hs,
      Preadditive.comp_neg]
  rw [qR, Preadditive.comp_sub, sub_eq_iff_eq_add]
  rw [← neg_inj, ← h]
  simp
  abel

lemma gen {s} (hs : V.start ≤ s) {i : ℤ} {A : C} {f g : (R.slot s).term i ⟶ A}
    (hf : V.F s i ≫ f = V.F s i ≫ g)
    (hb : R.slide V.start s i ≫ f = R.slide V.start s i ≫ g) :
    f = g := by
  have hh : (𝟙 _ - V.lift s i ≫ V.F s i) ≫ f = (𝟙 _ - V.lift s i ≫ V.F s i) ≫ g := by
    rw [← V.top_right hs i]
    simp only [Category.assoc, hb]
  simpa [hf] using hh

@[reassoc]
lemma slide_qR {s t} (h : s ≤ t) (i : ℤ) :
    R.slide s t i ≫ V.qR t i = V.qR s i := by
  obtain hs|hs := le_total V.start s
  · apply V.gen hs
    · obtain ⟨u,hu,hu'⟩ := V.step hs h i
      rw [← Category.assoc, ← hu', Category.assoc, V.F_qR (hs.trans h),
        Preadditive.comp_neg, ← Category.assoc, hu, V.F_qR hs]
    · rw [R.slide_comp_assoc ((min_le_left ..).trans hs), V.base_qR (hs.trans h), V.base_qR hs]
  rw [V.qR_low hs]
  obtain ht|ht := le_total V.start t
  · rw [← V.base_qR ht, R.slide_comp_assoc ((min_le_left ..).trans hs)]
  · rw [V.qR_low ht, R.slide_comp_assoc ((min_le_left ..).trans h)]

lemma ext {i : ℤ} {A : C} {f g : V.slot.term i ⟶ A}
    (hb : V.qB i ≫ f = V.qB i ≫ g)
    (hr : V.qR V.start i ≫ f = V.qR V.start i ≫ g) :
    f = g := by
  apply (V.rep i).hom_ext'
  · rw [← V.inr_qB, Category.assoc, Category.assoc, hb]
  · rwa [← qR_start]

/-- Universal property at any stage. -/
def descend {i : ℤ} {A : C} (s : ℝ) (f : V.B i ⟶ A) (g : (R.slot s).term i ⟶ A) :
    V.slot.term i ⟶ A :=
  (V.rep i).bin.desc ((V.seg i).inr ≫ f) (R.slide V.start s i ≫ g)

@[reassoc]
lemma qB_descend {i : ℤ} {A : C} {s} (hs : V.start ≤ s)
    (f : V.B i ⟶ A) (g : (R.slot s).term i ⟶ A)
    (h : V.F s i ≫ g = -(V.inc s i ≫ f)) :
    V.qB i ≫ V.descend s f g = f := by
  apply (V.seg i).hom_ext'
  · obtain ⟨u,hu,hu'⟩ := V.step le_rfl hs i
    rw [V.seg_inc, inc_qB_assoc, descend]
    simp [← reassoc_of% hu', h, reassoc_of% hu]
  · rw [V.inr_qB_assoc, descend, SumFrame.inl_desc]

@[reassoc]
lemma qR_descend {i : ℤ} {A : C} {s} (hs : V.start ≤ s)
    (f : V.B i ⟶ A) (g : (R.slot s).term i ⟶ A)
    (h : V.F s i ≫ g = -(V.inc s i ≫ f)) :
    V.qR s i ≫ V.descend s f g = g := by
  apply V.gen hs
  · rw [V.F_qR_assoc hs]
    simp [V.qB_descend hs f g h, h]
  · rw [V.base_qR_assoc hs, descend, SumFrame.inr_desc]

/-- Induced map from the residue term at `s` after the differential. -/
def dq (s : ℝ) (i : ℤ) : (R.slot s).term i ⟶ V.slot.term (i + 1) :=
  r.jump s (s + R.gain) i ≫ V.qR _ _

@[reassoc]
lemma dq_eq {s t} (hs : R.base ≤ s) (h : s + R.gain ≤ t) (i : ℤ) :
    r.jump s t i ≫ V.qR _ _ = V.dq s i := by
  rw [dq, ← V.slide_qR h, r.jump_slide_assoc hs le_rfl]

@[reassoc]
lemma slide_dq {s t} (hs : R.base ≤ s) (h : s ≤ t) (i : ℤ) :
    R.slide s t i ≫ V.dq t i = V.dq s i := by
  rw [dq, r.slide_jump_assoc ((min_le_left ..).trans h)]
  exact V.dq_eq hs (by gcongr) i

lemma F_dq {s} (hs : V.start ≤ s) (i : ℤ) :
    V.F s i ≫ V.dq s i = -(V.inc s i ≫ V.dB i ≫ V.qB (i + 1)) := by
  obtain ⟨t,ht,u,hu,hu'⟩ := V.chain hs i
  have heu := hs.trans ((le_add_of_nonneg_right R.gain_nonneg).trans ht)
  rw [← V.dq_eq (V.base_le.trans hs) ht, ← reassoc_of% hu', V.F_qR heu,
      Preadditive.comp_neg, reassoc_of% hu]

def d (i : ℤ) : V.slot.term i ⟶ V.slot.term (i + 1) :=
  V.descend V.start (V.dB i ≫ V.qB _) (V.dq V.start i)

@[reassoc]
lemma qB_d (i : ℤ) : V.qB i ≫ V.d i = V.dB i ≫ V.qB (i + 1) :=
  V.qB_descend le_rfl _ _ (V.F_dq le_rfl i)

@[reassoc]
lemma qR_d {s} (hs : V.start ≤ s) (i : ℤ) :
    V.qR s i ≫ V.d i = V.dq s i := by
  have : V.d i = V.descend s (V.dB i ≫ V.qB _) (V.dq s i) := by
    simp [d, descend, V.slide_dq V.base_le hs]
  rw [this]
  exact V.qR_descend hs _ _ (V.F_dq hs i)

@[reassoc]
lemma qR_d_at {s t} (hs : R.base ≤ s) (h : s + R.gain ≤ t) (i : ℤ) :
    V.qR s i ≫ V.d i = r.jump s t i ≫ V.qR _ _ := by
  rw [V.dq_eq hs h, ← V.slide_qR (le_max_left s V.start), Category.assoc,
      V.qR_d (le_max_right ..), V.slide_dq hs (le_max_left ..)]

@[reassoc]
lemma port_d (i : ℤ) :
    (V.rep i).inl ≫ V.d i ≫ (V.rep (i+1)).fst =
    (V.seg i).inr ≫ V.dB i ≫ (V.seg (i+1)).snd := by
  rw [← V.inr_qB, Category.assoc, qB_d_assoc, qB_fst]

@[reassoc]
lemma sq (i : ℤ) : V.d i ≫ V.d (i+1) = 0 := by
  apply V.ext
  · rw [qB_d_assoc, qB_d, dB_sq_assoc, comp_zero, zero_comp]
  · rw [V.qR_d_assoc le_rfl, dq, Category.assoc,
        V.qR_d (le_add_of_nonneg_right R.gain_nonneg), dq,
        r.jump_jump_assoc V.base_le le_rfl, comp_zero, zero_comp]

lemma pad (h : V.dB 0 = 0) : V.d 0 = 0 := by
  apply V.ext
  · rw [qB_d, h, zero_comp, comp_zero]
  · rw [V.qR_d le_rfl, dq, Reactor.jump, r.pad, comp_zero, zero_comp, comp_zero]

@[instance_reducible]
def pair : Pair C ℤ := V.slot.pair V.d V.sq

lemma pair_d (i : ℤ) : V.pair.blocks.d V.slot.sum i = V.d i := Slots.pair_d ..

/-! ### Preservation under additive functors -/

variable (G : C ⥤ D) [G.Additive]

@[instance_reducible]
def image : Vertical (r.image G) where
  start := V.start
  base_le := V.base_le
  B i := G.obj (V.B i)
  P i := G.obj (V.P i)
  dB i := G.map (V.dB i)
  dB_sq i := by simpa using! congrArg G.map (V.dB_sq i)
  X s i := G.obj (V.X s i)
  inc s i := G.map (V.inc s i)
  F s i := G.map (V.F s i)
  step hs h i := by
    obtain ⟨u,hu,hu'⟩ := V.step hs h i
    refine ⟨G.map u, ?_, ?_⟩
    · simpa using! congrArg G.map hu
    · simpa [Stack.map_slide] using! congrArg G.map hu'
  chain hs i := by
    obtain ⟨t,ht,u,hu,hu'⟩ := V.chain hs i
    refine ⟨t,ht,G.map u, ?_, ?_⟩
    · simpa using! congrArg G.map hu
    · simpa [Reactor.map_jump] using! congrArg G.map hu'
  seg i := (V.seg i).image G
  seg_inc i := congrArg G.map (V.seg_inc i)
  slot := V.slot.image G
  rep i := (V.rep i).image G
  lift s i := G.map (V.lift s i)
  lift_low s i := by simpa [Stack.map_slide] using! congrArg G.map (V.lift_low s i)
  top_right hs i := by simpa [Stack.map_slide] using! congrArg G.map (V.top_right hs i)
  top_left hs i := by
    obtain ⟨u,hu,hu'⟩ := V.top_left hs i
    exact ⟨G.map u, by simpa using! congrArg G.map hu,
      by simpa [Stack.map_slide] using! congrArg G.map hu'⟩

lemma map_qB (i : ℤ) : G.map (V.qB i) = (V.image G).qB i := by
  simp only [qB, G.map_sub, G.map_comp]
  rfl

lemma map_qR (s : ℝ) (i : ℤ) : G.map (V.qR s i) = (V.image G).qR s i := by
  simp only [qR, G.map_sub, G.map_comp, G.map_id, Stack.map_slide, map_qB]
  rfl

lemma map_d (i : ℤ) : G.map (V.d i) = (V.image G).d i := by
  simp only [d, descend, dq, BinSum.image_desc, G.map_comp, map_qB, map_qR,
    Reactor.map_jump, Stack.map_slide]
  rfl

lemma map_blocks : V.pair.blocks.map G = (V.image G).pair.blocks := by
  apply Blocks.ext_d (V.image G).slot.sum
  intro i
  exact ((V.pair.blocks.map_d G V.slot.sum i).symm.trans
    (congrArg G.map (V.pair_d i))).trans
    ((V.map_d G i).trans ((V.image G).pair_d i).symm)

end Vertical

end BSD.P4.Rec

end OAI.NumberTheory.BirchSwinnertonDyer
