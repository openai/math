module

public import OAI.NumberTheory.BSD.C09.Star.Probe
public import OAI.NumberTheory.BSD.C09.Star.Defs
public import OAI.NumberTheory.BSD.C03.TensorMaps
public import OAI.NumberTheory.BSD.C03.Grid.Bundle
import OAI.NumberTheory.BSD.C03.Slope.Generate
import OAI.NumberTheory.BSD.C03.Slope.Crop
import OAI.NumberTheory.BSD.C03.Slope.Law
import OAI.NumberTheory.BSD.Cat.Grid.Complete
import OAI.NumberTheory.BSD.Cat.IsoCut
import OAI.NumberTheory.BSD.Cat.Neutral.ClosureN
import OAI.NumberTheory.BSD.Prob.Degree.Limits
import OAI.NumberTheory.BSD.C09.Wave.ProfileExtra

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C09.Star

open Filter Topology HeckeWeil.AR AC ShaFiniteness Stage Obj

variable {A : AC} [A.Tensor] {B C D : A.Bundle}

theorem frame [A.Ambient] (B C : A.Bundle) :
    Frame (B.rect C) B.D C.D (B ⊗ᵦ C).D :=
  ⟨B.closed_D, C.closed_D, (B ⊗ᵦ C).closed_D, B.grid C, B.cellConv C⟩

section Insert

variable (e : C ⊗ᵦ D ≅ᵦ B) (X : D.Cut)

def ins (Y : C.Cut) : B.Cut := e.fiber.hom.map (Y.cross X)

theorem ins_cont : Continuous (ins e X) :=
  e.fiber.hom.continuous_map.comp (Cut.continuous_cross continuous_id continuous_const)

theorem ins_mono : Monotone (ins e X) :=
  fun _ _ h => e.fiber.hom.map_mono (Cut.cross_mono h le_rfl)

theorem ins_iInf {α : Sort*} (Y : α → C.Cut) :
    ins e X (⨅ a, Y a) = ⨅ a, ins e X (Y a) := by
  simp only [ins, Cut.iInf_cross, ← e.fiber.symm_hom_comap_eq, Hom.comap_iInf]

variable {X} {a u : C.Cut}

theorem ins_good (hx : D.Good X) (ha : C.Good a) : B.Good (ins e X a) :=
  (ha.cross hx).map e.hom

variable [A.Ambient]

theorem ins_clear (hx : D.Clear X) (ha : C.Clear a) : B.Clear (ins e X a) :=
  (ha.cross hx).map e.hom ((ha.cross hx).neutral.iso e)

theorem ins_paid (hx : D.Good X) (ha : C.Good a) (hu : C.Good u) (le : a ≤ u)
    {H : B.Cut} (h : ins e X a ≤ H) (t : ℝ) :
    Paid B.D (ins e X u) H t
      (D.rank * C.D.callBetween a u t + C.rank * D.D.callBetween X ⊤ 0) := by
  apply Paid.of_interval (ins_good e hx ha) (ins_mono e X le) h
  have h := e.crops_map.callBetween (ha.cross hx) (u.cross X) t
  rw [sub_zero] at h
  exact h.symm.le.trans ((frame C D).cross ha hu hx le t)

end Insert

section Whisker

def extend (e : C ⊗ᵦ D ≅ᵦ B) (E : A.Bundle) :
    C ⊗ᵦ (D ⊗ᵦ E) ≅ᵦ B ⊗ᵦ E :=
  (Bundle.assoc C D E).symm.trans (e.tens (.refl E))

theorem extend_ins (e : C ⊗ᵦ D ≅ᵦ B) (E : A.Bundle) (X : D.Cut) (Y : C.Cut) :
    ins (extend e E) (X ⊗ₛ ⊤) Y = ins e X Y ⊗ₛ ⊤ := by
  rw [← Cut.cross_bot, ins, extend,
    Bundle.Iso.trans_fiber, Bundle.Iso.symm_fiber, Bundle.assoc_fiber, Bundle.Iso.tens_fiber,
    Bundle.Iso.refl_fiber, Iso.trans_hom, Hom.comp_map, map_assoc_symm_cross,
    Cut.cross_bot, Iso.tens_hom, Iso.refl_hom, Hom.map_tens, Hom.id_map]
  rfl

end Whisker

variable {G : PhaseGroup} {T : Kernel A G} {ι : Type}

theorem good_whisker (s : Spokes T B ι) (hs : s.Good) (E : A.Bundle) :
    (s.whisker E).Good := by
  intro i
  obtain ⟨v, Q, e, X, hx, h⟩ := hs i
  refine ⟨v, Q ⊗ᵦ E, extend e E, X ⊗ₛ ⊤, hx.tens E.good_top, fun P => ?_⟩
  rw [Spokes.whisker_arm, h]
  exact (extend_ins ..).symm

theorem clear_whisker [A.Ambient] (s : Spokes T B ι) (hs : s.Clear)
    {E : A.Bundle} (hE : E.Neutral) : (s.whisker E).Clear := by
  intro i
  obtain ⟨v, Q, e, X, hx, h⟩ := hs i
  refine ⟨v, Q ⊗ᵦ E, extend e E, X ⊗ₛ ⊤, hx.tens hE.clear_top, fun P => ?_⟩
  rw [Spokes.whisker_arm, h]
  exact (extend_ins ..).symm

theorem good_last (v : ℝ) {X : B.Cut} (hx : B.Good X) :
    (Spokes.last T B v X).Good :=
  fun _ => ⟨v, B, Bundle.braid .., X, hx, fun _ => (map_braid_cross ..).symm⟩

theorem clear_last (v : ℝ) {X : B.Cut} (hx : B.Clear X) :
    (Spokes.last T B v X).Clear :=
  fun _ => ⟨v, B, Bundle.braid .., X, hx, fun _ => (map_braid_cross ..).symm⟩

/-- A display witnessing the `Good` hypothesis for one arm. -/
structure Display (s : Spokes T B ι) (i : ι) where
  v : ℝ
  Q : A.Bundle
  e : T.tape v ⊗ᵦ Q ≅ᵦ B
  X : Q.Cut
  good : Q.Good X
  arm (P) : s.arm i P = ins e X (T.K v P)

namespace Display

variable {s : Spokes T B ι} {i : ι} (d : Display s i)

def Clear : Prop := d.Q.Clear d.X

def toll : ℝ := (T.tape d.v).rank * d.Q.D.callBetween d.X ⊤ 0

theorem toll_nonneg : 0 ≤ d.toll :=
  mul_nonneg (T.tape d.v).rank_nonneg (d.Q.D.callBetween_nonneg d.good le_top 0)

theorem toll_zero (h : d.Clear) : d.toll = 0 := by
  change d.Q.Clear d.X at h
  have n := d.Q.neutral_D.mpr h.neutral
  rw [toll, n.callBetween le_top d.good d.Q.good_top h.price_zero n.top]
  simp

def restoreErr (p q : Profile G) (u : ℝ) : ℝ :=
  d.Q.rank * (T.tape d.v).D.callBetween (T.K d.v p) (T.K d.v q) (-u)

/-- Rotation to display center and leaf next to one another. -/
def rot (w : ℝ) : (T.tape w ⊗ᵦ T.tape d.v) ⊗ᵦ d.Q ≅ᵦ B ⊗ᵦ T.tape w :=
  (Bundle.assoc ..).trans ((Bundle.braid ..).trans (d.e.tens (.refl _)))

theorem rot_cross (w : ℝ) (U : (T.tape w).Cut) (P : Profile G) :
    ins (d.rot w) d.X (U.cross (T.K d.v P)) = (s.arm i P).cross U := by
  rw [ins, d.arm, rot, Bundle.Iso.trans_fiber, Bundle.Iso.trans_fiber,
    Bundle.assoc_fiber, Bundle.braid_fiber, Bundle.Iso.tens_fiber, Bundle.Iso.refl_fiber,
    Iso.trans_hom, Iso.trans_hom, Hom.comp_map, Hom.comp_map, map_assoc_cross, map_braid_cross,
    Iso.tens_hom, Hom.map_cross_of_surjective d.e.fiber.surjective (Iso.surjective _),
    Iso.refl_hom, Hom.id_map]
  rfl

theorem diag (w : ℝ) (P : Profile G) :
    s.diag w i P = ins (d.rot w) d.X (T.diag w T d.v P) := by
  simp only [Spokes.diag, Kernel.diag, ins_iInf, rot_cross]

variable [T.Sound]

include d

theorem tendsto_diag (w : ℝ) {P : Profile G} {Q : ℕ → Profile G}
    (hl : ∀ n, (Q n).Lsc) (hm : Monotone Q)
    (ht : ∀ z, Tendsto (fun n => Q n z) atTop (𝓝 (P z))) :
    Tendsto (fun n => s.diag w i (Q n)) atTop (𝓝 (s.diag w i P)) := by
  obtain ⟨_,_,_,h⟩ := T.exists_good
  simp_rw [d.diag]
  exact ((ins_cont ..).tendsto _).comp
    (h.toBase.tendsto_diag h.toBase w d.v hl hm ht)

variable [A.Ambient] [DiagTheory]
  {p q : Profile G}

theorem good_arm (hp : T.cost.Regular p) : B.Good (s.arm i p) := by
  rw [d.arm]
  exact ins_good _ d.good (good_K _ hp)

theorem good_diag (w : ℝ) (P : Profile G) :
    (B ⊗ᵦ T.tape w).Good (s.diag w i P) := by
  obtain ⟨_,_,_,h⟩ := T.exists_good
  rw [d.diag]
  exact ins_good _ d.good (h.clear_diag h w d.v P).good

theorem clear_diag (hc : d.Clear) (w : ℝ) (P : Profile G) :
    (B ⊗ᵦ T.tape w).Clear (s.diag w i P) := by
  obtain ⟨_,_,_,h⟩ := T.exists_good
  rw [d.diag]
  exact ins_clear _ hc (h.clear_diag h w d.v P)

theorem paid_diag (w : ℝ)
    (hp : T.cost.Regular p) (hqp : q.Inside p)
    {z : Z G} {F : Profile G} (hf : T.cost.Regular F) (ht : F.Thin z hqp.threshold) :
    Paid (B ⊗ᵦ T.tape w).D ((s.arm i (p.tr z)).cross (T.K w F))
      (s.diag w i q) (-F.comass) ((T.tape w).rank * d.toll) := by
  obtain ⟨_,_,_,h⟩ := T.exists_good
  rw [d.diag, ← d.rot_cross]
  have hu := (good_K w hf).cross (good_K d.v ((cost_good T).regular_tr hp z))
  have hd := (h.clear_diag h w d.v q).good
  have pay := ins_paid (d.rot w) d.good (hu.inf hd) hu inf_le_left
    (ins_mono _ _ inf_le_right) (-F.comass)
  rw [h.callBetween_diag h w d.v hqp hp hf ht, mul_zero, zero_add,
    Bundle.rank_tens, mul_assoc] at pay
  exact pay

theorem paid_arm [KernelCrossAPI] [ScaleAPI]
    (hp : T.cost.Regular p) (hq : T.cost.Regular q) (hqp : q ≤ p) (z : Z G) (u : ℝ) :
    Paid B.D (s.arm i (q.tr z)) (s.arm i (p.tr z)) (-(u * z.freq))
      (z.freq * d.restoreErr p q u + d.toll) := by
  rw [d.arm, d.arm, restoreErr, mul_left_comm,
    ← call_tr d.v hp hq hqp z, mul_neg, mul_comm z.freq u]
  exact ins_paid d.e d.good (good_K _ ((cost_good T).regular_tr hp z))
    (good_K _ ((cost_good T).regular_tr hq z))
    (T.K_anti _ (Profile.tr_mono z hqp)) le_rfl _

omit d [DiagTheory] in
private theorem shrink {L : Type*} [RankLat L] {D : Degree L} (hc : D.Closed)
    {a : L} (ha : D.reg a) {x : ℕ → L} (hle : ∀ n, a ≤ x n)
    (ht : Tendsto (fun n => len (x n)) atTop (𝓝 (len a))) (s : ℝ) :
    Tendsto (fun n => D.callBetween a (x n) s) atTop (𝓝 0) := by
  apply tendsto_order.mpr
  refine ⟨fun _ h => .of_forall fun n =>
    h.trans_le (D.callBetween_nonneg ha (hle n) _), fun b hb => ?_⟩
  obtain ⟨t,hts,hb⟩ := ((eventually_ge_atTop s).and
    ((hc.tendsto_callBetween ha le_top).eventually_lt_const hb)).exists
  have h := (((ht.sub_const (len a)).const_mul (t - s)).const_add (D.callBetween a ⊤ t))
  rw [sub_self, mul_zero, add_zero] at h
  filter_upwards [h.eventually_lt_const hb] with n hn
  have hs := shift ha (hle n) t (sub_nonneg.mpr hts)
  rw [sub_sub_cancel] at hs
  exact lt_of_le_of_lt (hs.trans (add_le_add
    (D.callBetween_mono ha (hle n) le_top t) le_rfl)) hn

theorem tendsto_restore (hp : T.cost.Regular p)
    {q : ℕ → Profile G} (le : ∀ n, q n ≤ p)
    (ht : ∀ z, Tendsto (fun n => q n z) atTop (𝓝 (p z))) (u : ℝ) :
    Tendsto (fun n => d.restoreErr p (q n) u) atTop (𝓝 0) := by
  unfold restoreErr
  rw [← mul_zero d.Q.rank]
  refine Tendsto.const_mul _ (shrink (T.tape d.v).closed_D (good_K d.v hp)
    (fun n => T.K_anti _ (le n)) ?_ _)
  simp_rw [T.rank_K]
  exact ((Profile.tendsto_mass (Profile.tendsto_of_dominated p (.of_forall le) ht)).const_sub d.v).max
    tendsto_const_nhds

end Display
end OAI.NumberTheory.BSD.C09.Star
