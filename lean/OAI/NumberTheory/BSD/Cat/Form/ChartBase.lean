module

public import OAI.NumberTheory.BSD.C09.Chart.Defs
import OAI.NumberTheory.BSD.Cat.Exact

@[expose] public section
noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.ShaFiniteness Stage Obj Function
open scoped ENNReal

namespace OAI.NumberTheory.BSD.Chart

lemma graphOn_top {G : Stage} {X Y : G.Obj} (f : X ⟶ₒ Y) :
    f.graphOn ⊤ = f.graph := by
  ext
  simp

variable {G : Stage} [G.Full] {P : Palette G}

section
variable (D : Chart P) (x y : P.Expr)

/-- The graph is regular. -/
def Rational (f : P.obj x ⟶ₒ P.obj y) : Prop :=
  (D.paired x y).reg f.graph

/-- A pole budget. -/
def Paid (f : P.obj x ⟶ₒ P.obj y) (k : ℝ) : Prop :=
  (D.d x).extd ⊤ ≤ (D.paired x y).extd f.graph + k

/-- Pole on a regular input cut; use only when both terms regular. -/
def poleOn (f : P.obj x ⟶ₒ P.obj y) (U : (P.obj x).Cut) : ℝ :=
  (D.d x).d U - (D.paired x y).d (f.graphOn U)

open Classical in
/-- Pole degree, infinite off rational maps. -/
def pole (f : P.obj x ⟶ₒ P.obj y) : ℝ≥0∞ :=
  if D.Rational x y f then
    ENNReal.ofReal ((D.d x).d ⊤ - (D.paired x y).d f.graph)
  else ∞

structure SatMono (f : P.obj x ⟶ₒ P.obj y) : Prop where
  integral : D.Integral x y f
  injective : Injective f
  eq : (D.d x).extd ⊤ = (D.d y).extd f.range

structure StrictEpi (f : P.obj x ⟶ₒ P.obj y) : Prop where
  integral : D.Integral x y f
  surjective : Surjective f
  eq : (D.d x).extd ⊤ = (D.d x).extd f.ker + (D.d y).extd ⊤

structure Isom (e : P.obj x ≅ₒ P.obj y) : Prop where
  hom : D.Integral x y e.hom
  symm_hom : D.Integral y x e.symm.hom

/-! ### Two-block rules -/

lemma paired_swap (R : (P.obj x ×ₒ P.obj y).Cut) :
    (D.paired y x).extd ((prodComm ..).cut R) = (D.paired x y).extd R := by
  have h := D.swap x y ((P.pairIso x y).symm.cut R)
  rw [Palette.swapIso, Iso.trans_cut, Iso.trans_cut, Iso.cut_symm_cut] at h
  exact h

lemma extd_pair_top :
    (D.d (P.pair x y)).extd ⊤ = (D.d x).extd ⊤ + (D.d y).extd ⊤ := by
  rw [← D.add]
  simp [Palette.pairCut]

lemma d_pair_top :
    (D.d (P.pair x y)).d ⊤ = (D.d x).d ⊤ + (D.d y).d ⊤ := by
  simpa only [Degree.extd_top, ← WithBot.coe_add, WithBot.coe_eq_coe] using D.extd_pair_top x y

/-- Intersect with a cylinder at the first coordinate. -/
lemma slice_fst (R : (P.obj x ×ₒ P.obj y).Cut) (U : (P.obj x).Cut) :
    (D.paired x y).extd R + (D.d x).extd U ≤
      (D.paired x y).extd (R ⊓ U.prod ⊤) + (D.d x).extd (U ⊔ (fst ..).map R) := by
  have e : R ⊔ U.prod ⊤ = (U ⊔ (fst ..).map R).prod ⊤ := by
    rw [sup_comm, Cut.prod, Hom.comap_top, inf_top_eq, Cut.prod, Hom.comap_top,
        inf_top_eq, Hom.comap_sup_map]
  have h := (D.paired x y).supermod_extd R (U.prod ⊤)
  rw [e, D.paired_prod, D.paired_prod, ← add_assoc, ← add_assoc] at h
  exact WithBot.le_of_add_le_add_right (by simp) h

lemma slice_snd (R : (P.obj x ×ₒ P.obj y).Cut) (V : (P.obj y).Cut) :
    (D.paired x y).extd R + (D.d y).extd V ≤
      (D.paired x y).extd (R ⊓ Cut.prod ⊤ V) + (D.d y).extd (V ⊔ (snd ..).map R) := by
  have e : R ⊔ Cut.prod ⊤ V = Cut.prod ⊤ (V ⊔ (snd ..).map R) := by
    rw [sup_comm, Cut.prod, Hom.comap_top, top_inf_eq, Cut.prod, Hom.comap_top,
        top_inf_eq, Hom.comap_sup_map]
  have h := (D.paired x y).supermod_extd R (Cut.prod ⊤ V)
  rw [e, D.paired_prod, D.paired_prod,
      add_left_comm, add_left_comm ((D.paired x y).extd (_ ⊓ _))] at h
  exact WithBot.le_of_add_le_add_left (by simp) h

lemma split_fst (R : (P.obj x ×ₒ P.obj y).Cut) :
    (D.paired x y).extd R ≤
      (D.d x).extd ((fst ..).map R) + (D.d y).extd ((inr ..).comap R) := by
  have e : R ⊓ Cut.prod ⊥ ⊤ = Cut.prod ⊥ ((inr ..).comap R) := by
    ext ⟨a,b⟩
    by_cases ha : a = 0 <;> simp [ha]
  have h := D.slice_fst x y R ⊥
  rwa [e, D.paired_prod, Degree.extd_bot, bot_sup_eq, add_zero, zero_add, add_comm] at h

lemma split_snd (R : (P.obj x ×ₒ P.obj y).Cut) :
    (D.paired x y).extd R ≤
      (D.d x).extd ((inl ..).comap R) + (D.d y).extd ((snd ..).map R) := by
  have e : R ⊓ Cut.prod ⊤ ⊥ = Cut.prod ((inl ..).comap R) ⊥ := by
    ext ⟨a,b⟩
    by_cases hb : b = 0 <;> simp [hb]
  have h := D.slice_snd x y R ⊥
  rwa [e, D.paired_prod, Degree.extd_bot, bot_sup_eq, add_zero, add_zero] at h

variable (f : P.obj x ⟶ₒ P.obj y)

lemma extd_graphOn_le (U : (P.obj x).Cut) :
    (D.paired x y).extd (f.graphOn U) ≤ (D.d x).extd U := by
  have e : (inr ..).comap (f.graphOn U) = ⊥ := by ext; simp [eq_comm]
  have h := D.split_fst x y (f.graphOn U)
  rwa [Hom.fst_map_graphOn, e, Degree.extd_bot, add_zero] at h

lemma extd_graph_le :
    (D.paired x y).extd f.graph ≤ (D.d x).extd ⊤ := by
  rw [← graphOn_top]
  exact D.extd_graphOn_le _ _ _ _

lemma cross_graphOn (U W : (P.obj x).Cut) :
    (D.paired x y).extd (f.graphOn U) + (D.d x).extd W ≤
      (D.paired x y).extd (f.graphOn (U ⊓ W)) + (D.d x).extd (W ⊔ U) := by
  have e : f.graphOn U ⊓ W.prod ⊤ = f.graphOn (U ⊓ W) := by
    ext
    simp
    tauto
  simpa only [e, Hom.fst_map_graphOn] using D.slice_fst x y (f.graphOn U) W

lemma rebate_graphOn (U : (P.obj x).Cut) (V : (P.obj y).Cut) :
    (D.paired x y).extd (f.graphOn U) + (D.d y).extd V ≤
      (D.paired x y).extd (f.graphOn (U ⊓ f.comap V)) + (D.d y).extd (V ⊔ f.map U) := by
  have e : f.graphOn U ⊓ Cut.prod ⊤ V = f.graphOn (U ⊓ f.comap V) := by
    ext ⟨a,b⟩
    by_cases h : f a = b
    · subst b; simp
    · simp [h]
  simpa only [e, Hom.snd_map_graphOn] using D.slice_snd x y (f.graphOn U) V

/-! ### Basic translations -/

lemma integral_iff_le :
    D.Integral x y f ↔ (D.d x).extd ⊤ ≤ (D.paired x y).extd f.graph :=
  ⟨fun h => le_of_eq h.symm, le_antisymm (D.extd_graph_le x y f)⟩

@[simp] lemma integral_id : D.Integral x x (P.obj x).id :=
  D.diag x

@[simp] lemma integral_zero : D.Integral x y 0 := by
  have e : (0 : P.obj x ⟶ₒ P.obj y).graph = Cut.prod ⊤ ⊥ := by ext; simp [eq_comm]
  rw [Integral, e, D.paired_prod, Degree.extd_bot, add_zero]

@[simp] lemma paid_zero_iff : D.Paid x y f 0 ↔ D.Integral x y f := by
  rw [Paid, WithBot.coe_zero, add_zero, integral_iff_le]

lemma paid_iff (k : ℝ) :
    D.Paid x y f k ↔ D.Rational x y f ∧ D.poleOn x y f ⊤ ≤ k := by
  rw [Paid, Degree.extd_top, Rational, poleOn, graphOn_top]
  by_cases h : (D.paired x y).reg f.graph
  · rw [Degree.extd_eq _ h, ← WithBot.coe_add, WithBot.coe_le_coe, sub_le_iff_le_add',
        and_iff_right h]
  · rw [Degree.extd_not _ h]
    simp [h]

@[simp] lemma pole_ne_top : D.pole x y f ≠ ∞ ↔ D.Rational x y f := by
  by_cases h : D.Rational x y f <;> simp [pole, h]

@[simp] lemma pole_eq_top : D.pole x y f = ∞ ↔ ¬D.Rational x y f := by
  rw [← pole_ne_top, not_ne_iff]

lemma pole_le_ofReal {k : ℝ} (hk : 0 ≤ k) :
    D.pole x y f ≤ ENNReal.ofReal k ↔ D.Paid x y f k := by
  rw [pole, D.paid_iff, poleOn, graphOn_top]
  split
  · rename_i h; rw [ENNReal.ofReal_le_ofReal_iff hk, and_iff_right h]
  · rename_i h; simp [h]

@[simp] lemma pole_eq_zero : D.pole x y f = 0 ↔ D.Integral x y f := by
  simpa using D.pole_le_ofReal x y f (le_refl 0)

end

variable {D : Chart P} {x y : P.Expr} {f : P.obj x ⟶ₒ P.obj y}
  {U W : (P.obj x).Cut} {V : (P.obj y).Cut} {k l : ℝ}

lemma Integral.extd_graph (hf : D.Integral x y f) :
    (D.paired x y).extd f.graph = (D.d x).extd ⊤ :=
  hf

lemma Integral.paid (hf : D.Integral x y f) : D.Paid x y f 0 :=
  (D.paid_zero_iff ..).mpr hf

lemma Paid.integral (hf : D.Paid x y f 0) : D.Integral x y f :=
  (D.paid_zero_iff ..).mp hf

lemma Integral.pole_eq_zero (hf : D.Integral x y f) : D.pole x y f = 0 :=
  (D.pole_eq_zero ..).mpr hf

lemma Paid.rational (hf : D.Paid x y f k) : D.Rational x y f :=
  ((D.paid_iff ..).mp hf).1

lemma Integral.rational (hf : D.Integral x y f) : D.Rational x y f :=
  hf.paid.rational

lemma Rational.paidOn (hf : D.Rational x y f) : D.Paid x y f (D.poleOn x y f ⊤) :=
  (D.paid_iff ..).mpr ⟨hf, le_rfl⟩

lemma Paid.mono (hf : D.Paid x y f k) (h : k ≤ l) : D.Paid x y f l :=
  le_trans hf (add_le_add le_rfl (WithBot.coe_le_coe.mpr h))

lemma Paid.nonneg (hf : D.Paid x y f k) : 0 ≤ k := by
  rw [← WithBot.coe_le_coe, WithBot.coe_zero]
  apply WithBot.le_of_add_le_add_left (x := (D.d x).extd ⊤) (by simp)
  rw [add_zero]
  exact le_trans hf (add_le_add (D.extd_graph_le ..) le_rfl)

lemma Paid.pole_le (hf : D.Paid x y f k) : D.pole x y f ≤ ENNReal.ofReal k :=
  (D.pole_le_ofReal x y f hf.nonneg).mpr hf

lemma Rational.pole_ne_top (hf : D.Rational x y f) : D.pole x y f ≠ ∞ :=
  (D.pole_ne_top ..).mpr hf

lemma Rational.pole_eq (hf : D.Rational x y f) :
    D.pole x y f = ENNReal.ofReal (D.poleOn x y f ⊤) := by
  rw [pole, ite_eq_left hf, poleOn, graphOn_top]

lemma Rational.poleOn_top (hf : D.Rational x y f) :
    D.poleOn x y f ⊤ = (D.pole x y f).toReal := by
  rw [hf.pole_eq, ENNReal.toReal_ofReal hf.paidOn.nonneg]

lemma Rational.paid (hf : D.Rational x y f) :
    D.Paid x y f (D.pole x y f).toReal :=
  hf.paidOn.mono hf.poleOn_top.le

/-! ### Restriction, images, rebate -/

lemma Paid.extd_graphOn (hf : D.Paid x y f k) (U : (P.obj x).Cut) :
    (D.d x).extd U ≤ (D.paired x y).extd (f.graphOn U) + k := by
  have h := D.cross_graphOn x y f ⊤ U
  rw [graphOn_top, top_inf_eq, sup_top_eq] at h
  apply WithBot.le_of_add_le_add_left (x := (D.d x).extd ⊤) (by simp)
  refine le_trans (add_le_add hf le_rfl) ?_
  rw [add_right_comm, ← add_assoc ((D.d x).extd ⊤),
    add_comm ((D.d x).extd ⊤)]
  exact add_le_add h le_rfl

lemma Paid.rebate_extd (hf : D.Paid x y f k) (U : (P.obj x).Cut) (V : (P.obj y).Cut) :
    (D.d x).extd U + (D.d y).extd V ≤
      (D.d x).extd (U ⊓ f.comap V) + (D.d y).extd (V ⊔ f.map U) + k := by
  refine le_trans (add_le_add (hf.extd_graphOn U) le_rfl) ?_
  rw [add_right_comm]
  exact add_le_add ((D.rebate_graphOn ..).trans
    (add_le_add (D.extd_graphOn_le ..) le_rfl)) le_rfl

lemma Paid.map_extd (hf : D.Paid x y f k) (U : (P.obj x).Cut) :
    (D.d x).extd U ≤ (D.d x).extd (U ⊓ f.ker) + (D.d y).extd (f.map U) + k := by
  simpa using hf.rebate_extd U ⊥

namespace Rational
variable (hf : D.Rational x y f)
include hf

lemma reg_graph : (D.paired x y).reg f.graph := hf

lemma reg_graphOn_iff : (D.paired x y).reg (f.graphOn U) ↔ (D.d x).reg U := by
  rw [← Degree.extd_ne_bot, ← Degree.extd_ne_bot]
  exact ⟨(ne_bot_of_le_ne_bot · (D.extd_graphOn_le ..)),
    fun h => (WithBot.add_ne_bot.mp (ne_bot_of_le_ne_bot h (hf.paid.extd_graphOn U))).1⟩

lemma reg_graphOn (hu : (D.d x).reg U) : (D.paired x y).reg (f.graphOn U) :=
  hf.reg_graphOn_iff.mpr hu

lemma reg_map (hu : (D.d x).reg U) : (D.d y).reg (f.map U) := by
  have h := ne_bot_of_le_ne_bot ((D.d x).extd_ne_bot.mpr hu) (hf.paid.map_extd U)
  simp only [WithBot.add_ne_bot, Degree.extd_ne_bot] at h
  exact h.1.2

lemma reg_comap (hv : (D.d y).reg V) : (D.d x).reg (f.comap V) := by
  have h := ne_bot_of_le_ne_bot (by simp [hv]) (hf.paid.rebate_extd ⊤ V)
  simp only [WithBot.add_ne_bot, Degree.extd_ne_bot, top_inf_eq] at h
  exact h.1.1

lemma reg_ker : (D.d x).reg f.ker := hf.reg_comap (D.d y).reg_bot

lemma reg_range : (D.d y).reg f.range := hf.reg_map (D.d x).reg_top

lemma poleOn_nonneg (hu : (D.d x).reg U) : 0 ≤ D.poleOn x y f U := by
  have h := D.extd_graphOn_le x y f U
  rw [Degree.extd_eq _ (hf.reg_graphOn hu), Degree.extd_eq _ hu, WithBot.coe_le_coe] at h
  exact sub_nonneg.mpr h

lemma poleOn_mono (hu : (D.d x).reg U) (hw : (D.d x).reg W) (hle : U ≤ W) :
    D.poleOn x y f U ≤ D.poleOn x y f W := by
  have h := D.cross_graphOn x y f W U
  rw [inf_eq_right.mpr hle, sup_eq_right.mpr hle,
      Degree.extd_eq _ hu, Degree.extd_eq _ hw,
      Degree.extd_eq _ (hf.reg_graphOn hu), Degree.extd_eq _ (hf.reg_graphOn hw),
      ← WithBot.coe_add, ← WithBot.coe_add, WithBot.coe_le_coe] at h
  unfold poleOn
  linarith only [h]

lemma rebate (hu : (D.d x).reg U) (hv : (D.d y).reg V) :
    (D.d x).d U - D.poleOn x y f U + (D.d y).d V ≤
      (D.d x).d (U ⊓ f.comap V) - D.poleOn x y f (U ⊓ f.comap V) +
        (D.d y).d (V ⊔ f.map U) := by
  have h := D.rebate_graphOn x y f U V
  rw [Degree.extd_eq _ hv,
      Degree.extd_eq _ ((D.d y).reg_sup hv (hf.reg_map hu)),
      Degree.extd_eq _ (hf.reg_graphOn hu),
      Degree.extd_eq _ (hf.reg_graphOn ((D.d x).reg_inf hu (hf.reg_comap hv))),
      ← WithBot.coe_add, ← WithBot.coe_add, WithBot.coe_le_coe] at h
  simpa only [poleOn, sub_sub_cancel] using h

end Rational

lemma Paid.poleOn_le (hf : D.Paid x y f k) (hu : (D.d x).reg U) :
    D.poleOn x y f U ≤ k :=
  (hf.rational.poleOn_mono hu (D.d x).reg_top le_top).trans ((D.paid_iff ..).mp hf).2

namespace Integral
variable (hf : D.Integral x y f)
include hf

lemma reg_map (hu : (D.d x).reg U) : (D.d y).reg (f.map U) :=
  hf.rational.reg_map hu

lemma reg_comap (hv : (D.d y).reg V) : (D.d x).reg (f.comap V) :=
  hf.rational.reg_comap hv

lemma reg_ker : (D.d x).reg f.ker := hf.rational.reg_ker

lemma reg_range : (D.d y).reg f.range := hf.rational.reg_range

lemma extd_graphOn (U : (P.obj x).Cut) :
    (D.paired x y).extd (f.graphOn U) = (D.d x).extd U := by
  apply le_antisymm (D.extd_graphOn_le ..)
  simpa only [WithBot.coe_zero, add_zero] using hf.paid.extd_graphOn U

lemma diamond (U : (P.obj x).Cut) (V : (P.obj y).Cut) :
    (D.d x).extd U + (D.d y).extd V ≤
      (D.d x).extd (U ⊓ f.comap V) + (D.d y).extd (V ⊔ f.map U) := by
  simpa only [WithBot.coe_zero, add_zero] using hf.paid.rebate_extd U V

lemma le_ker_add (U : (P.obj x).Cut) :
    (D.d x).extd U ≤ (D.d x).extd (U ⊓ f.ker) + (D.d y).extd (f.map U) := by
  simpa only [WithBot.coe_zero, add_zero] using hf.paid.map_extd U

lemma le_ker_range :
    (D.d x).extd ⊤ ≤ (D.d x).extd f.ker + (D.d y).extd f.range := by
  simpa only [top_inf_eq, Hom.map_top] using hf.le_ker_add ⊤

lemma le_map (hi : Injective f) (U : (P.obj x).Cut) :
    (D.d x).extd U ≤ (D.d y).extd (f.map U) := by
  simpa [Hom.ker_eq_bot.mpr hi] using hf.le_ker_add U

lemma le_range (hi : Injective f) :
    (D.d x).extd ⊤ ≤ (D.d y).extd f.range :=
  hf.le_map hi ⊤

lemma comap_le (hs : Surjective f) (V : (P.obj y).Cut) :
    (D.d x).extd (f.comap V) ≤ (D.d x).extd f.ker + (D.d y).extd V := by
  have hle : f.ker ≤ f.comap V := f.comap_mono bot_le
  simpa only [inf_eq_right.mpr hle, Hom.map_comap_of_surjective hs] using hf.le_ker_add (f.comap V)

end Integral

/-! ### Saturated monos and strict epis -/

lemma SatMono.extd_map (hf : D.SatMono x y f) (U : (P.obj x).Cut) :
    (D.d y).extd (f.map U) = (D.d x).extd U := by
  refine le_antisymm ?_ (hf.integral.le_map hf.injective U)
  apply WithBot.le_of_add_le_add_left (x := (D.d x).extd ⊤) (by simp)
  refine (hf.integral.diamond ..).trans ?_
  rw [top_inf_eq, Hom.comap_map_of_injective hf.injective, sup_eq_right.mpr (f.map_mono le_top),
      Hom.map_top, ← hf.eq, add_comm]

lemma SatMono.reg_map (hf : D.SatMono x y f) :
    (D.d y).reg (f.map U) ↔ (D.d x).reg U := by
  rw [← Degree.extd_ne_bot, hf.extd_map, Degree.extd_ne_bot]

open HeckeWeil.AR in
lemma d_congr {L M : Type*} [RankLat L] [RankLat M]
    {A : Degree L} {B : Degree M} {u : L} {v : M}
    (h : A.extd u = B.extd v) : A.d u = B.d v := by
  have hr : A.reg u ↔ B.reg v := by rw [← A.extd_ne_bot, ← B.extd_ne_bot, h]
  by_cases hu : A.reg u
  · rwa [A.extd_eq hu, B.extd_eq (hr.mp hu), WithBot.coe_eq_coe] at h
  · rw [A.d_eq_zero hu, B.d_eq_zero (hr.not.mp hu)]

lemma SatMono.d_map (hf : D.SatMono x y f) (U : (P.obj x).Cut) :
    (D.d y).d (f.map U) = (D.d x).d U :=
  d_congr (hf.extd_map U)

lemma SatMono.d_eq (hf : D.SatMono x y f) :
    (D.d x).d ⊤ = (D.d y).d f.range :=
  d_congr hf.eq

lemma Integral.satMono (hf : D.Integral x y f) (hi : Injective f)
    (hle : (D.d y).extd f.range ≤ (D.d x).extd ⊤) : D.SatMono x y f :=
  ⟨hf, hi, le_antisymm (hf.le_range hi) hle⟩

lemma Integral.satMono_of_le (hf : D.Integral x y f) (hi : Injective f)
    (hle : (D.d y).d f.range ≤ (D.d x).d ⊤) : D.SatMono x y f :=
  hf.satMono hi (by rwa [Degree.extd_eq _ hf.reg_range, Degree.extd_top, WithBot.coe_le_coe])

lemma StrictEpi.extd_comap (hf : D.StrictEpi x y f) (V : (P.obj y).Cut) :
    (D.d x).extd (f.comap V) = (D.d x).extd f.ker + (D.d y).extd V := by
  refine le_antisymm (hf.integral.comap_le hf.surjective V) ?_
  apply WithBot.le_of_add_le_add_right (z := (D.d y).extd ⊤) (by simp)
  rw [add_right_comm, ← hf.eq]
  simpa only [top_inf_eq, Hom.map_top, Hom.range_eq_top.mpr hf.surjective, sup_top_eq]
    using hf.integral.diamond ⊤ V

lemma StrictEpi.reg_comap (hf : D.StrictEpi x y f) :
    (D.d x).reg (f.comap V) ↔ (D.d y).reg V := by
  rw [← Degree.extd_ne_bot, hf.extd_comap, WithBot.add_ne_bot,
      Degree.extd_ne_bot, Degree.extd_ne_bot, and_iff_right hf.integral.reg_ker]

lemma StrictEpi.d_comap (hf : D.StrictEpi x y f) (hv : (D.d y).reg V) :
    (D.d x).d (f.comap V) = (D.d x).d f.ker + (D.d y).d V := by
  have h := hf.extd_comap V
  rwa [Degree.extd_eq _ (hf.integral.reg_comap hv), Degree.extd_eq _ hv,
      Degree.extd_eq _ hf.integral.reg_ker, ← WithBot.coe_add, WithBot.coe_eq_coe] at h

lemma StrictEpi.d_eq (hf : D.StrictEpi x y f) :
    (D.d x).d ⊤ = (D.d x).d f.ker + (D.d y).d ⊤ := by
  simpa using hf.d_comap (D.d y).reg_top

lemma Integral.strictEpi (hf : D.Integral x y f) (hs : Surjective f)
    (hle : (D.d x).extd f.ker + (D.d y).extd ⊤ ≤ (D.d x).extd ⊤) : D.StrictEpi x y f :=
  ⟨hf, hs, le_antisymm
    (by simpa only [Hom.range_eq_top.mpr hs] using hf.le_ker_range) hle⟩

lemma Integral.strictEpi_of_le (hf : D.Integral x y f) (hs : Surjective f)
    (hle : (D.d x).d f.ker + (D.d y).d ⊤ ≤ (D.d x).d ⊤) : D.StrictEpi x y f :=
  hf.strictEpi hs (by
    rwa [Degree.extd_eq _ hf.reg_ker, Degree.extd_top, Degree.extd_top,
        ← WithBot.coe_add, WithBot.coe_le_coe])

/-! ### Inverses -/

lemma extd_graph_symm (D : Chart P) (x y : P.Expr) (e : P.obj x ≅ₒ P.obj y) :
    (D.paired y x).extd e.symm.hom.graph = (D.paired x y).extd e.hom.graph := by
  rw [← D.paired_swap x y]
  congr 1
  ext ⟨a,b⟩
  rw [Iso.mem_cut]
  simp only [Hom.mem_graph, Iso.hom_apply, prodComm_symm, prodComm_apply]
  exact (e.injective.eq_iff).symm.trans (by rw [e.apply_symm_apply]; exact eq_comm)

variable {e : P.obj x ≅ₒ P.obj y}

lemma Rational.symm (he : D.Rational x y e.hom) :
    D.Rational y x e.symm.hom := by
  rw [Rational, ← Degree.extd_ne_bot, D.extd_graph_symm, Degree.extd_ne_bot]
  exact he

lemma Rational.pole_symm (he : D.Rational x y e.hom) :
    (D.pole y x e.symm.hom).toReal =
      (D.pole x y e.hom).toReal + ((D.d y).d ⊤ - (D.d x).d ⊤) := by
  rw [← he.symm.poleOn_top, ← he.poleOn_top, poleOn, poleOn, graphOn_top, graphOn_top,
      d_congr (D.extd_graph_symm x y e)]
  abel

lemma Paid.symm (he : D.Paid x y e.hom k) :
    D.Paid y x e.symm.hom (k + ((D.d y).d ⊤ - (D.d x).d ⊤)) :=
  he.rational.symm.paid.mono (by
    rw [he.rational.pole_symm, ← he.rational.poleOn_top]
    exact add_le_add (he.poleOn_le (D.d x).reg_top) le_rfl)

lemma Integral.extd_top_le (he : D.Integral x y e.hom) :
    (D.d x).extd ⊤ ≤ (D.d y).extd ⊤ := by
  simpa only [Iso.range_hom] using he.le_range e.injective

lemma Integral.top_le (he : D.Integral x y e.hom) :
    (D.d x).d ⊤ ≤ (D.d y).d ⊤ := by
  simpa using he.extd_top_le

lemma Integral.isom (he : D.Integral x y e.hom)
    (hle : (D.d y).extd ⊤ ≤ (D.d x).extd ⊤) : D.Isom x y e := by
  refine ⟨he, ?_⟩
  rwa [integral_iff_le, extd_graph_symm, he.extd_graph]

lemma Integral.isom_of_le (he : D.Integral x y e.hom)
    (hle : (D.d y).d ⊤ ≤ (D.d x).d ⊤) : D.Isom x y e :=
  he.isom (by simpa)

lemma SatMono.isom (he : D.SatMono x y e.hom) : D.Isom x y e :=
  he.integral.isom (by rw [he.eq, e.range_hom])

lemma StrictEpi.isom (he : D.StrictEpi x y e.hom) : D.Isom x y e :=
  he.integral.isom (by rw [he.eq, e.ker_hom, Degree.extd_bot, zero_add])

namespace Isom
variable (he : D.Isom x y e)
include he

lemma symm : D.Isom y x e.symm :=
  ⟨he.symm_hom, by rw [Iso.symm_symm]; exact he.hom⟩

lemma extd_top : (D.d x).extd ⊤ = (D.d y).extd ⊤ :=
  le_antisymm he.hom.extd_top_le he.symm_hom.extd_top_le

lemma d_top : (D.d x).d ⊤ = (D.d y).d ⊤ :=
  d_congr he.extd_top

lemma satMono : D.SatMono x y e.hom :=
  ⟨he.hom, e.injective, by rw [e.range_hom]; exact he.extd_top⟩

lemma strictEpi : D.StrictEpi x y e.hom :=
  ⟨he.hom, e.surjective, by rw [e.ker_hom, Degree.extd_bot, zero_add]; exact he.extd_top⟩

lemma extd_cut (U : (P.obj x).Cut) : (D.d y).extd (e.cut U) = (D.d x).extd U :=
  he.satMono.extd_map U

lemma reg_cut : (D.d y).reg (e.cut U) ↔ (D.d x).reg U :=
  he.satMono.reg_map

lemma d_cut (U : (P.obj x).Cut) : (D.d y).d (e.cut U) = (D.d x).d U :=
  d_congr (he.extd_cut U)

lemma pull : (D.d y).pull e = D.d x :=
  Degree.extd_ext _ _ he.extd_cut

end Isom

section
variable (D : Chart P) (x : P.Expr)

@[simp] lemma isom_refl : D.Isom x x (.refl _) :=
  ⟨D.integral_id x, by simp⟩

@[simp] lemma satMono_id : D.SatMono x x (P.obj x).id :=
  (D.isom_refl x).satMono

@[simp] lemma strictEpi_id : D.StrictEpi x x (P.obj x).id :=
  (D.isom_refl x).strictEpi

end
end OAI.NumberTheory.BSD.Chart
