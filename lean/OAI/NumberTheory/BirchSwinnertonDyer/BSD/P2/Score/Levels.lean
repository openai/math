module
import Mathlib.Topology.Order.AtTopBotIxx
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.FlagsCore

/-! One-sided limits of level functions. Lattice operations on scores.
Mapping scores; restrictions and grades. -/
@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Set Topology
open Filter hiding map_iSup map_bot map_top

namespace BSD.P2.Score
open SharedCat

variable {L K : Type*} [CompleteLattice L] [CompleteLattice K]
variable (f g : Score L)

section Limits
variable [MetricSpace L] [LengthLattice L] [CompleteSpace L]

theorem tendsto_level_atTop : Tendsto f.level atTop (𝓝 ⊥) := by
  rw [← f.separates]
  exact tendsto_atTop_iInf f.antitone

theorem tendsto_level_atBot : Tendsto f.level atBot (𝓝 ⊤) := by
  rw [← f.exhaustive]
  exact tendsto_atBot_iSup f.antitone


theorem tendsto_nhdsLT_of_antitone {u : ℝ → L} (hu : Antitone u) (a : ℝ) :
    Tendsto u (𝓝[<] a) (𝓝 (⨅ b < a, u b)) := by
  rw [← map_coe_Iio_atTop a, tendsto_map'_iff]
  have h : Antitone (fun b : Iio a => u b) := fun _ _ h => hu h
  simpa only [iInf_subtype] using! tendsto_atTop_iInf h

theorem tendsto_nhdsGT_of_antitone {u : ℝ → L} (hu : Antitone u) (a : ℝ) :
    Tendsto u (𝓝[>] a) (𝓝 (⨆ b > a, u b)) := by
  rw [← map_coe_Ioi_atBot a, tendsto_map'_iff]
  have h : Antitone (fun b : Ioi a => u b) := fun _ _ h => hu h
  simpa only [iSup_subtype] using! tendsto_atBot_iSup h

theorem tendsto_level_left (a) : Tendsto f.level (𝓝[<] a) (𝓝 (f.level a)) := by
  rw [f.left a]
  exact tendsto_nhdsLT_of_antitone f.antitone a

theorem tendsto_level_right (a) : Tendsto f.level (𝓝[>] a) (𝓝 (f.strict a)) :=
  tendsto_nhdsGT_of_antitone f.antitone a

theorem tendsto_strict_left (a) : Tendsto f.strict (𝓝[<] a) (𝓝 (f.level a)) := by
  rw [level_eq_iInf_strict]
  exact tendsto_nhdsLT_of_antitone f.antitone_strict a

theorem tendsto_strict_right (a) : Tendsto f.strict (𝓝[>] a) (𝓝 (f.strict a)) := by
  rw [f.right a]
  exact tendsto_nhdsGT_of_antitone f.antitone_strict a


theorem tendsto_strict_atTop : Tendsto f.strict atTop (𝓝 ⊥) := by
  rw [← f.separates_strict]
  exact tendsto_atTop_iInf f.antitone_strict

theorem tendsto_strict_atBot : Tendsto f.strict atBot (𝓝 ⊤) := by
  rw [← f.exhaustive_strict]
  exact tendsto_atBot_iSup f.antitone_strict

theorem continuousAt_level_iff (a) : ContinuousAt f.level a ↔ f.level a = f.strict a := by
  rw [continuousAt_iff_continuous_left'_right']
  exact ⟨fun h => tendsto_nhds_unique h.2 (f.tendsto_level_right a),
    fun h => ⟨f.tendsto_level_left a, by
      rw [ContinuousWithinAt, h]
      exact f.tendsto_level_right a⟩⟩

end Limits

structure Valid (u : ℝ → L) : Prop where
  left (a) : u a = ⨅ b < a, u b
  exhaustive : ⨆ a, u a = ⊤
  separates : ⨅ a, u a = ⊥

def ofValid (u : ℝ → L) (h : Valid u) : Score L :=
  ⟨u,h.left,h.exhaustive,h.separates⟩

theorem valid_of_limits [MetricSpace L] [LengthLattice L] [CompleteSpace L]
    {u : ℝ → L} (hu : Antitone u) (hl : ∀ a, Tendsto u (𝓝[<] a) (𝓝 (u a)))
    (he : Tendsto u atBot (𝓝 ⊤)) (hs : Tendsto u atTop (𝓝 ⊥)) : Valid u where
  left a := tendsto_nhds_unique (hl a) (tendsto_nhdsLT_of_antitone hu a)
  exhaustive := tendsto_nhds_unique (tendsto_atBot_iSup hu) he
  separates := tendsto_nhds_unique (tendsto_atTop_iInf hu) hs


/-- Typeclass asserting the existence of a complete gap structure.
We give order-theoretic operations (e.g. addition) using only this Prop,
so that they agree definitionally across changes of structure.
In practice assume the usual `[MetricSpace L] [LengthLattice L] [CompleteSpace L]`. -/
class HasGap (L : Type*) [CompleteLattice L] : Prop where
  get' : ∃ (_ : MetricSpace L) (_ : LengthLattice L), CompleteSpace L

theorem gap (L : Type*) [CompleteLattice L] [HasGap L] :
    ∃ (_ : MetricSpace L) (_ : LengthLattice L), CompleteSpace L := HasGap.get'

instance (priority := 100) [MetricSpace L] [LengthLattice L] [CompleteSpace L] : HasGap L :=
  ⟨inferInstance, inferInstance, inferInstance⟩

instance [HasGap L] : HasGap Lᵒᵈ := by
  obtain ⟨_,_,_⟩ := gap L
  infer_instance

instance [HasGap L] (x : L) : HasGap (Iic x) := by
  obtain ⟨_,_,_⟩ := gap L
  infer_instance

instance [HasGap L] (x y : L) [Fact (x ≤ y)] : HasGap (Icc x y) := by
  obtain ⟨_,_,_⟩ := gap L
  infer_instance


/-- Maps of ambient lattices suitable for taking images of scores.
Use `IsMap.of_continuous` in the gap setting. -/
structure IsMap (φ : L → K) : Prop where
  mono : Monotone φ
  bot : φ ⊥ = ⊥
  top : φ ⊤ = ⊤
  valid (f : Score L) : Valid (fun a => φ (f.level a))
  strict (f : Score L) (a : ℝ) : φ (f.strict a) = ⨆ b > a, φ (f.level b)

def map (φ : L → K) (h : IsMap φ) : Score K := ofValid _ (h.valid f)

@[simp] theorem level_map (φ : L → K) (h : IsMap φ) (a) :
    (f.map φ h).level a = φ (f.level a) := rfl

@[simp] theorem strict_map (φ : L → K) (h : IsMap φ) (a) :
    (f.map φ h).strict a = φ (f.strict a) := (h.strict f a).symm

theorem IsMap.of_continuous
    [MetricSpace L] [LengthLattice L] [CompleteSpace L]
    [MetricSpace K] [LengthLattice K] [CompleteSpace K]
    {φ : L → K} (hm : Monotone φ) (hc : Continuous φ)
    (hb : φ ⊥ = ⊥) (ht : φ ⊤ = ⊤) : IsMap φ where
  mono := hm
  bot := hb
  top := ht
  valid f := valid_of_limits (hm.comp_antitone f.antitone)
    (fun a => (hc.tendsto _).comp (f.tendsto_level_left a))
    (ht ▸ (hc.tendsto _).comp f.tendsto_level_atBot)
    (hb ▸ (hc.tendsto _).comp f.tendsto_level_atTop)

  strict f a := tendsto_nhds_unique ((hc.tendsto _).comp (f.tendsto_level_right a))
    (tendsto_nhdsGT_of_antitone (hm.comp_antitone f.antitone) a)

theorem IsMap.of_completeLatticeHom {F : Type*} [FunLike F L K]
    [CompleteLatticeHomClass F L K] (φ : F) : IsMap φ where
  mono := OrderHomClass.monotone φ
  bot := map_bot φ
  top := map_top φ
  valid f := {
    left := by
      intro a
      rw [f.left, map_iInf]
      simp_rw [map_iInf]
    exhaustive := by rw [← map_iSup, exhaustive, map_top]
    separates := by rw [← map_iInf, separates, map_bot]
  }
  strict f a := by simp only [Score.strict, map_iSup]

theorem IsMap.of_orderIso (φ : L ≃o K) : IsMap φ :=
  of_completeLatticeHom φ


section
variable (φ : L → K) (h : IsMap φ)

@[gcongr] theorem map_mono {f g : Score L} (hfg : f ≤ g) :
    f.map φ h ≤ g.map φ h := fun _ => h.mono (hfg _)

@[simp] theorem map_const (c) : (const c).map φ h = const c :=
  ext fun _ => by
    rw [level_map, level_const, level_const]
    split
    · exact h.top
    · exact h.bot

@[simp] theorem map_zero : (0 : Score L).map φ h = 0 := map_const ..

@[simp] theorem map_relabel (e) : (f.relabel e).map φ h = (f.map φ h).relabel e := rfl

@[simp] theorem map_shift (c) : (f.shift c).map φ h = (f.map φ h).shift c := rfl

@[simp] theorem map_scale (c) : (f.scale c).map φ h = (f.map φ h).scale c := by
  unfold scale
  split
  · rfl
  · exact map_zero ..

theorem Bounded.map {f : Score L} (hf : f.Bounded) {φ : L → K} (h : IsMap φ) :
    (f.map φ h).Bounded :=
  let ⟨a,b,ha,hb⟩ := hf
  ⟨a,b,by simpa using map_mono φ h ha, by simpa using map_mono φ h hb⟩

theorem IsMap.comp {J : Type*} [CompleteLattice J] {ψ : K → J} {φ : L → K}
    (hψ : IsMap ψ) (hφ : IsMap φ) : IsMap (ψ ∘ φ) where
  mono := hψ.mono.comp hφ.mono
  bot := by simp [hφ.bot,hψ.bot]
  top := by simp [hφ.top,hψ.top]
  valid f := hψ.valid (f.map φ hφ)
  strict f a := by simpa only [strict_map, level_map, Function.comp_apply] using hψ.strict (f.map φ hφ) a
end


def restrictMap (x u : L) : Iic x := ⟨u ⊓ x, inf_le_right⟩

@[simp] theorem coe_restrictMap (x u : L) : (restrictMap x u : L) = u ⊓ x := rfl

theorem isMap_restrict [HasGap L] (x : L) : IsMap (restrictMap x) := by
  obtain ⟨_,_,_⟩ := gap L
  refine IsMap.of_continuous ?_ ?_ (Subtype.ext ?_) (Subtype.ext ?_)
  · intro u v h; change u ⊓ x ≤ v ⊓ x; gcongr
  · exact (continuous_id'.inf continuous_const).subtype_mk _
  · exact bot_inf_eq _
  · exact top_inf_eq _

def restrict [HasGap L] (x : L) : Score (Iic x) := f.map _ (isMap_restrict x)

@[simp] theorem level_restrict [HasGap L] (x a) :
    (f.restrict x).level a = restrictMap x (f.level a) := rfl

@[simp] theorem strict_restrict [HasGap L] (x a) :
    (f.restrict x).strict a = restrictMap x (f.strict a) := strict_map ..

section Grade
variable (x y : L) [Fact (x ≤ y)]

def gradeMap (u : L) : Icc x y :=
  ⟨(u ⊓ y) ⊔ x, le_sup_right, sup_le inf_le_right Fact.out⟩

@[simp] theorem coe_gradeMap (u) : (gradeMap x y u : L) = (u ⊓ y) ⊔ x := rfl


variable [HasGap L]

theorem isMap_grade : IsMap (gradeMap x y) := by
  obtain ⟨_,_,_⟩ := gap L
  have hxy : x ≤ y := Fact.out
  refine IsMap.of_continuous ?_ ?_ (Subtype.ext ?_) (Subtype.ext ?_)
  · intro u v h; change u ⊓ y ⊔ x ≤ v ⊓ y ⊔ x; gcongr
  · exact ((continuous_id'.inf continuous_const).sup continuous_const).subtype_mk _
  · simp
  · simp [hxy]

def grade : Score (Icc x y) := f.map _ (isMap_grade x y)

@[simp] theorem level_grade (a) : (f.grade x y).level a = gradeMap x y (f.level a) := rfl

@[simp] theorem strict_grade (a) : (f.grade x y).strict a = gradeMap x y (f.strict a) :=
  strict_map ..

end Grade

variable [HasGap L]

instance : Min (Score L) := ⟨fun f g => ofValid (fun a => f.level a ⊓ g.level a) (by
  obtain ⟨_,_,_⟩ := gap L
  apply valid_of_limits
  · exact fun _ _ h => inf_le_inf (f.antitone h) (g.antitone h)
  · exact fun a => (f.tendsto_level_left a).inf_nhds (g.tendsto_level_left a)
  · simpa using f.tendsto_level_atBot.inf_nhds g.tendsto_level_atBot
  · simpa using f.tendsto_level_atTop.inf_nhds g.tendsto_level_atTop)⟩


instance : Max (Score L) := ⟨fun f g => ofValid (fun a => f.level a ⊔ g.level a) (by
  obtain ⟨_,_,_⟩ := gap L
  apply valid_of_limits
  · exact fun _ _ h => sup_le_sup (f.antitone h) (g.antitone h)
  · exact fun a => (f.tendsto_level_left a).sup_nhds (g.tendsto_level_left a)
  · simpa using f.tendsto_level_atBot.sup_nhds g.tendsto_level_atBot
  · simpa using f.tendsto_level_atTop.sup_nhds g.tendsto_level_atTop)⟩

instance : Lattice (Score L) :=
  level_injective.lattice level Iff.rfl Iff.rfl (fun _ _ => rfl) (fun _ _ => rfl)

@[simp] theorem level_inf (a) : (f ⊓ g).level a = f.level a ⊓ g.level a := rfl
@[simp] theorem level_sup (a) : (f ⊔ g).level a = f.level a ⊔ g.level a := rfl

@[simp] theorem strict_inf (a) : (f ⊓ g).strict a = f.strict a ⊓ g.strict a := by
  obtain ⟨_,_,_⟩ := gap L
  exact tendsto_nhds_unique ((f ⊓ g).tendsto_level_right a)
    ((f.tendsto_level_right a).inf_nhds (g.tendsto_level_right a))

@[simp] theorem strict_sup (a) : (f ⊔ g).strict a = f.strict a ⊔ g.strict a := by
  obtain ⟨_,_,_⟩ := gap L
  exact tendsto_nhds_unique ((f ⊔ g).tendsto_level_right a)
    ((f.tendsto_level_right a).sup_nhds (g.tendsto_level_right a))


@[simp] theorem op_inf : (f ⊓ g).op = f.op ⊔ g.op :=
  ext fun _ => by rw [level_op, strict_inf]; rfl

@[simp] theorem op_sup : (f ⊔ g).op = f.op ⊓ g.op :=
  ext fun _ => by rw [level_op, strict_sup]; rfl

@[simp] theorem shift_inf (c) : (f ⊓ g).shift c = f.shift c ⊓ g.shift c := rfl
@[simp] theorem shift_sup (c) : (f ⊔ g).shift c = f.shift c ⊔ g.shift c := rfl

@[simp] theorem scale_inf (c) : (f ⊓ g).scale c = f.scale c ⊓ g.scale c := by
  unfold scale
  split
  · rfl
  · rw [inf_idem]

@[simp] theorem scale_sup (c) : (f ⊔ g).scale c = f.scale c ⊔ g.scale c := by
  unfold scale
  split
  · rfl
  · rw [sup_idem]

variable {f g}
theorem Bounded.inf (hf : f.Bounded) (hg : g.Bounded) : (f ⊓ g).Bounded :=
  let ⟨a,b,ha,hb⟩ := hf
  let ⟨c,_,hc,_⟩ := hg
  ⟨min a c, b, le_inf ((const_mono (min_le_left ..)).trans ha)
    ((const_mono (min_le_right ..)).trans hc), inf_le_left.trans hb⟩

theorem Bounded.sup (hf : f.Bounded) (hg : g.Bounded) : (f ⊔ g).Bounded :=
  let ⟨a,b,ha,hb⟩ := hf
  let ⟨_,d,_,hd⟩ := hg
  ⟨a,max b d,ha.trans le_sup_left,sup_le (hb.trans (const_mono (le_max_left ..)))
    (hd.trans (const_mono (le_max_right ..)))⟩

end BSD.P2.Score

end OAI.NumberTheory.BirchSwinnertonDyer
