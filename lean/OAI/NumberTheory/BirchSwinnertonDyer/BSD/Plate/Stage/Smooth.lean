module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Extend
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage.StageLC
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage.SmoothSeed
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage.Record

/-!
# Smooth periods with supports

* `Stage.perK` from `dRK` cohomology to `KCo` cohomology.
* `Stage.perCompact` for compact supports.
* `Stage.periodK` (`periodCompact`) on representatives.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage

open Function Set _root_.Topology Topology Filter Sing

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  (A : Stage X) (B : Stage Y)
  {f : X → Y}
  {F F' L : Filter X} {G : Filter Y} {U : Filter (X × Y)}

private def P : SmoothPeriod := Classical.choice exists_smoothPeriod

/-- Smooth period map with supports. -/
def perK (F : Filter X) : (A.dRK F).H.Hom (KCo F ℂ).H := P.map A F

lemma perK_linear (F : Filter X) : (A.perK F).Linear ℂ :=
  P.linear A F

@[simp] lemma perK_smul (F : Filter X) (z : ℂ) (a) :
    A.perK F (z • a) = z • A.perK F a :=
  A.perK_linear F z a

/-- Smooth period map with compact supports. -/
abbrev perCompact : A.dRCompact.H.Hom (CompactBetti X ℂ) :=
  A.perK (cocompact X)

lemma perCompact_linear : A.perCompact.Linear ℂ := A.perK_linear _
lemma perCompact_bijective : Bijective A.perCompact := P.compact A

lemma perK_pull (hf : A.Smooth B f) (ht : Tendsto f F G) (a) :
    A.perK F ((A.dRKPull B hf ht).H a) =
      (kPull hf.continuous ht ℂ).H (B.perK G a) :=
  P.pull A B hf ht a

lemma perK_incl (h : F' ≤ F) (a) :
    A.perK F' ((A.dRKIncl h).H a) =
      (kIncl h ℂ).H (A.perK F a) := by
  rw [← kPull_id_eq, ← dRKPull_id_eq]
  exact A.perK_pull ..

lemma kι_perK (F : Filter X) (a) :
    (kι F ℂ).H (A.perK F a) = A.per ((A.dRKι F).H a) :=
  P.forget A F a

lemma kι_perCompact (a) :
    (kι _ ℂ).H (A.perCompact a) = A.per ((A.dRKι _).H a) :=
  A.kι_perK _ a

lemma kRel_perK (hf : A.Smooth B f) (h : 𝓟 (range f) ≤ G) (a) :
    (kRel hf.continuous h ℂ).H (B.perK G a) = A.perRel B hf ((A.dRKRel B hf h).H a) :=
  P.rel A B hf h a

lemma perK_full (h : F = ⊥) (a) :
    A.perK F ((A.dRKFull h).H a) = (kFull h ℂ).H (A.per a) := by
  apply (kι_QI h ℂ).1
  rw [kι_perK,kι_kFull_H]
  induction a using DG.H_induction; rw [DG.Hom.H_cl, DG.Hom.H_cl]; rfl

lemma perCompact_full [CompactSpace X] (a) :
    A.perCompact (A.dRCompactFull.H a) = (compactFull X ℂ).H (A.per a) :=
  A.perK_full _ a

lemma perK_cup (h : L ≤ F ⊔ F') (a b) :
    A.perK L ((A.dRKCup h).H a b) = (kCup h ℂ).H (A.perK F a) (A.perK F' b) :=
  P.cup A h a b

lemma perK_right (F : Filter X) (a b) :
    A.perK F ((A.dRKRight F).H a b) = (kRight F ℂ).H (A.perK F a) (A.per b) := by
  simp [dRKRight,perK_cup,perK_full]
  rw [← kRightWith_kι_H,kι_kFull_H]

lemma perK_left (F : Filter X) (a b) :
    A.perK F ((A.dRKLeft F).H a b) = (kLeft F ℂ).H (A.per a) (A.perK F b) := by
  simp [dRKLeft,perK_cup,perK_full]
  rw [← kLeftWith_kι_H,kι_kFull_H]

lemma perK_outer (h : U ≤ F.coprod G) (a b) :
    (A.prod B).perK U ((A.dRKOuter B h).H a b) =
      (kOuter h ℂ).H (A.perK F a) (B.perK G b) := by
  simp [dRKOuter,perK_cup,perK_pull,kOuter,kOuterWith_eq_H]

lemma perCompact_outer (a b) :
    (A.prod B).perCompact ((A.dRCompactOuter B).H a b) =
      (compactOuter X Y ℂ).H (A.perCompact a) (B.perCompact b) :=
  A.perK_outer B _ a b

/-- Smooth closed with supports. -/
structure HoldsK (F : Filter X) (a : A.Form) : Prop where
  holds : A.Holds a
  supp : F ≤ outside (A.supp a)

abbrev HoldsCompact := A.HoldsK (cocompact X)

variable {a b : A.Form}

lemma holdsK_val {x : A.dRK F} (h : (A.dRK F).Cycle x) :
    A.HoldsK F x.val.val :=
  ⟨A.holds_val ((A.dRKι F).cycle h),A.mem_dRKSub_iff.mp x.2⟩

lemma holdsK_in {s : Set X} :
    A.HoldsK (outside s) a ↔ A.Holds a ∧ A.supp a ⊆ s :=
  ⟨fun h => ⟨h.holds,outside_le_outside.mp h.supp⟩,
   fun h => ⟨h.1,outside_le_outside.mpr h.2⟩⟩

lemma holdsCompact_iff :
    A.HoldsCompact a ↔ A.Holds a ∧ IsCompact (A.supp a) :=
  ⟨fun h => ⟨h.holds,A.mem_dRKSub_compact.mp
      ((A.mem_dRKSub_iff (a := h.holds.form)).mpr h.supp)⟩,
   fun h => ⟨h.1,compact_le_outside h.2⟩⟩

variable {A B}

lemma Holds.full (ha : A.Holds a) (h : F = ⊥) : A.HoldsK F a :=
  ⟨ha, h ▸ bot_le⟩

lemma Holds.fullCompact [CompactSpace X] (ha : A.Holds a) : A.HoldsCompact a :=
  ha.full cocompact_eq_bot

lemma Holds.supported (ha : A.Holds a) : A.HoldsK (outside (A.supp a)) a :=
  ⟨ha, le_rfl⟩

lemma Holds.holdsCompact (ha : A.Holds a) (hc : IsCompact (A.supp a)) :
    A.HoldsCompact a :=
  ⟨ha, compact_le_outside hc⟩

lemma Test.holdsCompact (ha : A.Test a) (da : A.d a = 0) : A.HoldsCompact a :=
  A.holdsK_val (ha.cycle da)

namespace HoldsK

lemma good (ha : A.HoldsK F a) (x) : A.Good a x := ha.holds.good x
lemma d (ha : A.HoldsK F a) : A.d a = 0 := ha.holds.d

lemma eventually (ha : A.HoldsK F a) : ∀ᶠ x in F, x ∉ A.supp a :=
  le_outside.mp ha.supp

lemma subset {s : Set X} (ha : A.HoldsK (outside s) a) : A.supp a ⊆ s :=
  outside_le_outside.mp ha.supp

lemma compact (ha : A.HoldsCompact a) : IsCompact (A.supp a) :=
  (A.holdsCompact_iff.mp ha).2

lemma test (ha : A.HoldsCompact a) : A.Test a :=
  ⟨ha.good,ha.compact⟩

@[expose] def form (ha : A.HoldsK F a) : A.dRK F :=
  ⟨ha.holds.form,A.mem_dRKSub_iff.mpr ha.supp⟩

@[simp] lemma form_val (ha : A.HoldsK F a) : ha.form.val = ha.holds.form := rfl

lemma cycle (ha : A.HoldsK F a) : (A.dRK F).Cycle ha.form :=
  A.dRK_cycle.mpr ha.d

lemma mono (ha : A.HoldsK F a) (h : F' ≤ F) : A.HoldsK F' a :=
  ⟨ha.holds,h.trans ha.supp⟩

lemma pull {b : B.Form} (hb : B.HoldsK G b) (hf : A.Smooth B f) (ht : Tendsto f F G) :
    A.HoldsK F (A.pull B f b) :=
  A.holdsK_val ((A.dRKPull B hf ht).cycle hb.cycle)

lemma add (ha : A.HoldsK F a) (hb : A.HoldsK F b) : A.HoldsK F (a+b) :=
  A.holdsK_val (ha.cycle.add hb.cycle)

lemma neg (ha : A.HoldsK F a) : A.HoldsK F (-a) :=
  A.holdsK_val ha.cycle.neg

lemma sub (ha : A.HoldsK F a) (hb : A.HoldsK F b) : A.HoldsK F (a-b) :=
  A.holdsK_val (ha.cycle.sub hb.cycle)

lemma smul (ha : A.HoldsK F a) (z : ℂ) : A.HoldsK F (z • a) :=
  A.holdsK_val (ha.cycle.smul z)

lemma part (ha : A.HoldsK F a) (i) : A.HoldsK F (A.part i a) :=
  A.holdsK_val (ha.cycle.part i)

lemma mul (ha : A.HoldsK F a) (hb : A.HoldsK F' b) (h : L ≤ F ⊔ F') :
    A.HoldsK L (a*b) :=
  A.holdsK_val ((A.dRKCup h).cycle ha.cycle hb.cycle)

lemma mul_right (ha : A.HoldsK F a) (hb : A.Holds b) : A.HoldsK F (a*b) :=
  ha.mul (hb.full rfl) le_sup_left

lemma mul_left (hb : A.HoldsK F b) (ha : A.Holds a) : A.HoldsK F (a*b) :=
  (ha.full rfl).mul hb le_sup_right

end HoldsK

variable (A B)

@[simp] lemma holdsK_zero (F : Filter X) : A.HoldsK F 0 :=
  A.holdsK_val (DG.cycle_zero _)

lemma holdsK_sum {ι : Type*} {s : Finset ι} {g : ι → A.Form} (h : ∀ i ∈ s, A.HoldsK F (g i)) :
    A.HoldsK F (∑ i ∈ s, g i) :=
  Finset.sum_induction g _ (fun _ _ => HoldsK.add) (A.holdsK_zero F) h

lemma holdsK_d (ha : ∀ x, A.Good a x) (h : F ≤ outside (A.supp a)) :
    A.HoldsK F (A.d a) :=
  A.holdsK_val ((A.dRK F).cycle_d ⟨⟨a,ha⟩,A.mem_dRKSub_iff.mpr h⟩)

lemma holdsCompact_d (ha : A.Test a) : A.HoldsCompact (A.d a) :=
  A.holdsK_d ha.good (compact_le_outside ha.compact)

-- As `record` in [Record](Record.lean).
private lemma exists_periodK (F : Filter X) :
    ∃ p : A.Form →ₗ[ℂ] (KCo F ℂ).H, ∀ (x : A.dRK F) (h : (A.dRK F).Cycle x),
      p x.val.val = A.perK F ((A.dRK F).cl x h) := by
  let i : (A.dRK F).cycles.dg →ₗ[ℂ] A.Form :=
    ⟨⟨fun x => x.val.val.val, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  obtain ⟨g,hg⟩ := i.exists_leftInverse_of_injective <|
    LinearMap.ker_eq_bot.mpr (fun _ _ h => Subtype.ext (A.dRK_ext h))
  refine ⟨(A.perK_linear F).map.comp (((A.dRK F).classMap_linear ℂ).map.comp g), fun x h => ?_⟩
  exact congrArg (fun a => A.perK F ((A.dRK F).classMap a)) (DFunLike.congr_fun hg ⟨x,h⟩)

/-- Period with supports on representatives. Arbitrary linear extension beyond HoldsK. -/
def periodK (F : Filter X) : A.Form →ₗ[ℂ] (KCo F ℂ).H :=
  (A.exists_periodK F).choose

abbrev periodCompact : A.Form →ₗ[ℂ] CompactBetti X ℂ :=
  A.periodK (cocompact X)

lemma periodK_val {x : A.dRK F} (h : (A.dRK F).Cycle x) :
    A.periodK F x.val.val = A.perK F ((A.dRK F).cl x h) :=
  (A.exists_periodK F).choose_spec x h

lemma periodK_cl (ha : A.HoldsK F a) :
    A.periodK F a = A.perK F ((A.dRK F).cl ha.form ha.cycle) :=
  A.periodK_val ha.cycle

lemma periodK_deg (ha : A.HoldsK F a) {i} (hd : A.Deg i a) :
    (KCo F ℂ).H.Deg i (A.periodK F a) := by
  rw [A.periodK_cl ha]
  exact (A.perK F).deg₀ ((A.dRK_deg.mpr hd).cl ha.cycle)

lemma periodK_part (ha : A.HoldsK F a) (i) :
    A.periodK F (A.part i a) = (KCo F ℂ).H.part i (A.periodK F a) := by
  rw [A.periodK_cl ha, DG.Hom.part_apply₀, DG.part_cl]
  exact A.periodK_val (ha.cycle.part i)

lemma periodK_d (ha : ∀ x, A.Good a x) (h : F ≤ outside (A.supp a)) :
    A.periodK F (A.d a) = 0 :=
  (A.periodK_val ((A.dRK F).cycle_d ⟨⟨a,ha⟩,A.mem_dRKSub_iff.mpr h⟩)).trans (by simp)

lemma periodK_pull {b : B.Form} (hb : B.HoldsK G b) (hf : A.Smooth B f) (ht : Tendsto f F G) :
    A.periodK F (A.pull B f b) = (kPull hf.continuous ht ℂ).H (B.periodK G b) := by
  rw [B.periodK_cl hb, ← A.perK_pull B hf, DG.Hom.H_cl]
  rw [←periodK_val]
  rfl

lemma kIncl_periodK (ha : A.HoldsK F a) (h : F' ≤ F) :
    (kIncl h ℂ).H (A.periodK F a) = A.periodK F' a := by
  rw [A.periodK_cl ha, ← perK_incl, DG.Hom.H_cl]
  exact (A.periodK_val _).symm

lemma kRel_periodK {b : B.Form} (hb : B.HoldsK G b)
    (hf : A.Smooth B f) (h : 𝓟 (range f) ≤ G) :
    (kRel hf.continuous h ℂ).H (B.periodK G b) = A.perRel B hf
      ((A.dRRel B hf).cl (hb.holds.form,0) ((A.dRKRel B hf h).cycle hb.cycle)) := by
  rw [B.periodK_cl hb, kRel_perK, DG.Hom.H_cl]
  rfl

lemma periodK_mul (ha : A.HoldsK F a) (hb : A.HoldsK F' b) (h : L ≤ F ⊔ F') :
    A.periodK L (a*b) = (kCup h ℂ).H (A.periodK F a) (A.periodK F' b) := by
  rw [A.periodK_cl ha,A.periodK_cl hb, ← perK_cup, DG.Pair.H_cl]
  rw [←periodK_val]
  rfl

lemma periodCompact_val {x : A.dRCompact} (h : A.dRCompact.Cycle x) :
    A.periodCompact x.val.val = A.perCompact (A.dRCompact.cl x h) :=
  A.periodK_val h

lemma periodCompact_cl (ha : A.HoldsCompact a) :
    A.periodCompact a = A.perCompact (A.dRCompact.cl ha.form ha.cycle) :=
  A.periodCompact_val ha.cycle

lemma periodCompact_deg (ha : A.HoldsCompact a) {i} (hd : A.Deg i a) :
    (CompactBetti X ℂ).Deg i (A.periodCompact a) :=
  A.periodK_deg ha hd

lemma periodCompact_part (ha : A.HoldsCompact a) (i) :
    A.periodCompact (A.part i a) = (CompactBetti X ℂ).part i (A.periodCompact a) :=
  A.periodK_part ha i

lemma periodCompact_d (ha : A.Test a) : A.periodCompact (A.d a) = 0 :=
  A.periodK_d ha.good (compact_le_outside ha.compact)

lemma periodCompact_eq_zero_iff (ha : A.HoldsCompact a) :
    A.periodCompact a = 0 ↔ ∃ b, A.Test b ∧ A.d b = a := by
  rw [A.periodCompact_cl ha, ← map_zero A.perCompact, A.perCompact_bijective.1.eq_iff, DG.cl_eq_zero]
  exact ⟨fun ⟨x,e⟩ => ⟨_, A.dRCompact_test x, congrArg (fun y => y.val.val) e⟩,
    fun ⟨_,h,e⟩ => ⟨h.form,A.dRK_ext e⟩⟩

lemma periodCompact_rep (x : CompactBetti X ℂ) :
    ∃ a, A.HoldsCompact a ∧ A.periodCompact a = x := by
  obtain ⟨x,rfl⟩ := A.perCompact_bijective.2 x
  obtain ⟨_,h,rfl⟩ := A.dRCompact.exists_cl x
  exact ⟨_,A.holdsK_val h,A.periodCompact_val h⟩

lemma periodCompact_rep_deg {x : CompactBetti X ℂ} {i} (hd : (CompactBetti X ℂ).Deg i x) :
    ∃ a, A.HoldsCompact a ∧ A.Deg i a ∧ A.periodCompact a = x := by
  obtain ⟨x,rfl⟩ := A.perCompact_bijective.2 x
  obtain ⟨_,h,d,rfl⟩ := (A.perCompact.deg_of₀ A.perCompact_bijective.1 hd).exists_cl
  exact ⟨_,A.holdsK_val h,A.dRK_deg.mp d,A.periodCompact_val h⟩

/-! ### Extension by zero -/

/-- Pulling a compact representative supported in the range and then
pushing forward its compact period recovers the period. -/
private lemma excise_period {b : B.Form} (hb : B.HoldsCompact b)
    (hf : A.Smooth B f) (he : IsOpenEmbedding f) (h : B.supp b ⊆ range f) :
    A.HoldsCompact (A.pull B f b) ∧
    bCompactPush he ℂ (A.periodCompact (A.pull B f b)) = B.periodCompact b ∧
    (compactInside he ℂ).H (A.periodCompact (A.pull B f b)) =
      B.periodK (outside (range f)) b := by
  have := B.metrizableSpace
  have hs : IsCompact (f ⁻¹' B.supp b) := by
    rw [he.isInducing.isCompact_iff, image_preimage_eq_of_subset h]
    exact hb.compact
  have hy := hb.holds.supported
  have hx := hy.pull hf (tendsto_outside.mpr subset_rfl)
  refine ⟨hx.mono (compact_le_outside hs), ?_, ?_⟩
  · rw [periodCompact,periodCompact, ← A.kIncl_periodK hx (compact_le_outside hs),
      A.periodK_pull B hy hf (tendsto_outside.mpr subset_rfl),
      ← B.kIncl_periodK hy (compact_le_outside hb.compact)]
    exact bCompactPush_excise he hb.compact h hs subset_rfl _
  · rw [periodCompact, ← A.kIncl_periodK hx (compact_le_outside hs),
      A.periodK_pull B hy hf (tendsto_outside.mpr subset_rfl),
      ← B.kIncl_periodK hy (outside_le_outside.mpr h)]
    exact compactInside_excise he h hs subset_rfl _

lemma holdsCompact_pull {b : B.Form} (hb : B.HoldsCompact b)
    (hf : A.Smooth B f) (he : IsOpenEmbedding f) (h : B.supp b ⊆ range f) :
    A.HoldsCompact (A.pull B f b) :=
  (A.excise_period B hb hf he h).1

lemma bCompactPush_periodCompact_pull {b : B.Form} (hb : B.HoldsCompact b)
    (hf : A.Smooth B f) (he : IsOpenEmbedding f) (h : B.supp b ⊆ range f) :
    bCompactPush he ℂ (A.periodCompact (A.pull B f b)) = B.periodCompact b :=
  (A.excise_period B hb hf he h).2.1

lemma compactInside_periodCompact_pull {b : B.Form} (hb : B.HoldsCompact b)
    (hf : A.Smooth B f) (he : IsOpenEmbedding f) (h : B.supp b ⊆ range f) :
    (compactInside he ℂ).H (A.periodCompact (A.pull B f b)) =
      B.periodK (outside (range f)) b :=
  (A.excise_period B hb hf he h).2.2

namespace Window

variable {A B} (w : A.Window B f)

lemma push_holdsCompact (ha : A.HoldsCompact a) :
    B.HoldsCompact (w.push a) :=
  B.holdsK_val (w.dRPush.cycle ha.cycle)

lemma inside_holdsK (ha : A.HoldsCompact a) :
    B.HoldsK (outside (range f)) (w.push a) :=
  B.holdsK_val (w.dRInside.cycle ha.cycle)

lemma periodCompact_push (ha : A.HoldsCompact a) :
    B.periodCompact (w.push a) = bCompactPush w.openEmbedding ℂ (A.periodCompact a) := by
  rw [← A.bCompactPush_periodCompact_pull B (w.push_holdsCompact ha)
    w.smooth w.openEmbedding (w.inside_holdsK ha).subset, w.pull_push]

lemma periodK_inside (ha : A.HoldsCompact a) :
    B.periodK (outside (range f)) (w.push a) =
      (compactInside w.openEmbedding ℂ).H (A.periodCompact a) := by
  rw [← A.compactInside_periodCompact_pull B (w.push_holdsCompact ha)
    w.smooth w.openEmbedding (w.inside_holdsK ha).subset, w.pull_push]

lemma perCompact_push (x) :
    B.perCompact (w.dRPush.H x) = bCompactPush w.openEmbedding ℂ (A.perCompact x) := by
  obtain ⟨_,h,rfl⟩ := A.dRCompact.exists_cl x
  rw [DG.Hom.H_cl, ← periodCompact_val, ← periodCompact_val]
  exact w.periodCompact_push (A.holdsK_val h)

lemma perK_inside (x) :
    B.perK (outside (range f)) (w.dRInside.H x) =
      (compactInside w.openEmbedding ℂ).H (A.perCompact x) := by
  obtain ⟨_,h,rfl⟩ := A.dRCompact.exists_cl x
  rw [DG.Hom.H_cl, ← periodK_val, ← periodCompact_val]
  exact w.periodK_inside (A.holdsK_val h)

end Window

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage
