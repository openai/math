module

public import OAI.NumberTheory.BSD.Cat.Form.ChartOps
public import OAI.NumberTheory.BSD.C09.Chart.PaletteAPI
import OAI.NumberTheory.BSD.Cat.Exact

/-!
# Graph rules: stabilization and cancellation

Saturated monos and strict epis have exact cancellation of prices
(`paid_comp`). This allows passage to regular subquotients without
increase of price. Also shuffle gives exact biproduct pricing.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.ShaFiniteness Stage Obj Function
open scoped ENNReal

namespace OAI.NumberTheory.BSD

variable {G : Stage}

namespace Palette

variable (P : Palette G) (x y x' y' z : P.Expr)

lemma pack_eq_zero (a b) :
    P.pack x y a b = 0 ↔ a = 0 ∧ b = 0 := by
  rw [← P.pack_zero x y, pack_eq_pack]

section
variable (f : P.obj x ⟶ₒ P.obj x') (g : P.obj y ⟶ₒ P.obj y')

lemma pairMap_comap_pairCut (U V) :
    (P.pairMap x y x' y' f g).comap (P.pairCut x' y' U V) =
      P.pairCut x y (f.comap U) (g.comap V) := by
  ext
  simp [pairMap_apply]

lemma pairMap_map_pairCut (U V) :
    (P.pairMap x y x' y' f g).map (P.pairCut x y U V) =
      P.pairCut x' y' (f.map U) (g.map V) := by
  apply le_antisymm
  · rw [Hom.gc, pairMap_comap_pairCut]
    exact P.pairCut_mono x y (f.gc.le_u_l U) (g.gc.le_u_l V)
  · intro p
    induction p using P.pairInduction with
    | mk a b =>
      rw [mem_pairCut, fst_pack, snd_pack, Hom.mem_map, Hom.mem_map, Hom.mem_map]
      rintro ⟨⟨a,ha,rfl⟩, ⟨b,hb,rfl⟩⟩
      exact ⟨P.pack x y a b, by simp [ha,hb], by simp⟩

lemma pairMap_ker :
    (P.pairMap x y x' y' f g).ker = P.pairCut x y f.ker g.ker := by
  simpa using P.pairMap_comap_pairCut x y x' y' f g ⊥ ⊥

lemma pairMap_range :
    (P.pairMap x y x' y' f g).range = P.pairCut x' y' f.range g.range := by
  simpa using P.pairMap_map_pairCut x y x' y' f g ⊤ ⊤

variable {f g}

lemma pairMap_injective (hf : Injective f) (hg : Injective g) :
    Injective (P.pairMap x y x' y' f g) := by
  rw [← Hom.ker_eq_bot, pairMap_ker, Hom.ker_eq_bot.mpr hf, Hom.ker_eq_bot.mpr hg, pairCut_bot]

lemma pairMap_surjective (hf : Surjective f) (hg : Surjective g) :
    Surjective (P.pairMap x y x' y' f g) := by
  rw [← Hom.range_eq_top, pairMap_range, Hom.range_eq_top.mpr hf,
      Hom.range_eq_top.mpr hg, pairCut_top]

end

section
variable (f : P.obj x ⟶ₒ P.obj y) (g : P.obj y ⟶ₒ P.obj z)

lemma pairMap_comap_graph :
    (P.pairMap x z y z f (P.obj z).id).comap (P.graph y z g) =
      P.graph x z (g.comp f) := by
  ext
  simp [pairMap_apply]

lemma pairMap_map_graph :
    (P.pairMap x y x z (P.obj x).id g).map (P.graph x y f) =
      P.graph x z (g.comp f) := by
  apply le_antisymm
  · rw [Hom.map_le]
    intro p
    simp [pairMap_apply]
    exact fun h => congrArg g h
  · intro p
    induction p using P.pairInduction with
    | mk a c =>
      rw [mem_graph, fst_pack, snd_pack, Hom.comp_apply, Hom.mem_map]
      rintro rfl
      exact ⟨P.pack x y a (f a), by simp, by simp⟩

end

def shuffleIso :
    P.obj (P.pair (P.pair x y) (P.pair x' y')) ≅ₒ
    P.obj (P.pair (P.pair x x') (P.pair y y')) :=
  (P.assocIso x y _).trans <|
  (P.pairIsoMap _ _ _ _ (.refl _)
    ((P.assocIso y x' y').symm.trans <|
      (P.pairIsoMap _ _ _ _ (P.swapIso y x') (.refl _)).trans
        (P.assocIso x' y y'))).trans
  (P.assocIso x x' _).symm

@[simp] lemma shuffleIso_pack (a b c d) :
    P.shuffleIso x y x' y' (P.pack _ _ (P.pack _ _ a b) (P.pack _ _ c d)) =
      P.pack _ _ (P.pack _ _ a c) (P.pack _ _ b d) := by
  simp [shuffleIso]

@[simp] lemma shuffleIso_symm :
    (P.shuffleIso x y x' y').symm = P.shuffleIso x x' y y' := by
  ext p
  induction p using P.pairInduction with
  | mk p q =>
    induction p using P.pairInduction
    induction q using P.pairInduction
    apply (P.shuffleIso x y x' y').injective
    simp

lemma shuffleIso_cut_graph (f g) :
    (P.shuffleIso x y x' y').cut (P.graph _ _ (P.pairMap x y x' y' f g)) =
      P.pairCut _ _ (P.graph x x' f) (P.graph y y' g) := by
  ext p
  induction p using P.pairInduction with
  | mk p q =>
    induction p using P.pairInduction
    induction q using P.pairInduction
    simp [Iso.mem_cut]

end Palette

namespace Chart

variable [G.Full] {P : Palette G}

section
variable (D : Chart P) (x y z : P.Expr)

lemma extd_palette_graph (f : P.obj x ⟶ₒ P.obj y) :
    (D.d (P.pair x y)).extd (P.graph x y f) = (D.paired x y).extd f.graph :=
  rfl

@[simp] lemma satMono_inl : D.SatMono x (P.pair x y) (P.inl x y) :=
  (D.integral_inl x y).satMono_of_split (D.integral_fst x y) (by ext; simp)

@[simp] lemma satMono_inr : D.SatMono y (P.pair x y) (P.inr x y) :=
  (D.integral_inr x y).satMono_of_split (D.integral_snd x y) (by ext; simp)

@[simp] lemma strictEpi_fst : D.StrictEpi (P.pair x y) x (P.fst x y) :=
  (D.integral_fst x y).strictEpi_of_split (D.integral_inl x y) (by ext; simp)

@[simp] lemma strictEpi_snd : D.StrictEpi (P.pair x y) y (P.snd x y) :=
  (D.integral_snd x y).strictEpi_of_split (D.integral_inr x y) (by ext; simp)

lemma integral_into (f : P.obj z ⟶ₒ P.obj (P.pair x y)) :
    D.Integral z (P.pair x y) f ↔
      D.Integral z x ((P.fst x y).comp f) ∧ D.Integral z y ((P.snd x y).comp f) :=
  ⟨fun h => ⟨(D.integral_fst x y).comp h, (D.integral_snd x y).comp h⟩,
   fun ⟨h,k⟩ => by simpa only [P.lift_eta] using h.lift k⟩

lemma integral_out (f : P.obj (P.pair x y) ⟶ₒ P.obj z) :
    D.Integral (P.pair x y) z f ↔
      D.Integral x z (f.comp (P.inl x y)) ∧ D.Integral y z (f.comp (P.inr x y)) :=
  ⟨fun h => ⟨h.comp (D.integral_inl x y), h.comp (D.integral_inr x y)⟩,
   fun ⟨h,k⟩ => by simpa only [P.desc_eta] using h.desc k⟩

@[simp] lemma isom_swap :
    D.Isom (P.pair x y) (P.pair y x) (P.swapIso x y) := by
  apply Integral.isom
  · rw [show (P.swapIso x y).hom = P.lift y x (P.snd x y) (P.fst x y) by
      ext p
      induction p using P.pairInduction
      simp]
    exact (D.integral_snd x y).lift (D.integral_fst x y)
  · simp only [D.extd_pair_top]
    exact (add_comm ..).le

@[simp] lemma isom_assoc :
    D.Isom (P.pair (P.pair x y) z) (P.pair x (P.pair y z)) (P.assocIso x y z) := by
  apply Integral.isom
  · rw [show (P.assocIso x y z).hom =
        P.lift x (P.pair y z) ((P.fst x y).comp (P.fst _ z))
          (P.lift y z ((P.snd x y).comp (P.fst _ z)) (P.snd _ z)) by
      ext p
      induction p using P.pairInduction with
      | mk p c =>
        induction p using P.pairInduction
        simp]
    have h := D.integral_fst (P.pair x y) z
    exact ((D.integral_fst x y).comp h).lift
      (((D.integral_snd x y).comp h).lift (D.integral_snd _ z))
  · simp only [D.extd_pair_top, add_assoc, le_refl]

end

variable {D : Chart P} {x y z x' y' : P.Expr}

/-! ### Stabilization -/

section
variable {f : P.obj x ⟶ₒ P.obj x'} {g : P.obj y ⟶ₒ P.obj y'}

lemma SatMono.pairMap (hf : D.SatMono x x' f) (hg : D.SatMono y y' g) :
    D.SatMono (P.pair x y) (P.pair x' y') (P.pairMap x y x' y' f g) where
  integral := hf.integral.pairMap hg.integral
  injective := P.pairMap_injective x y x' y' hf.injective hg.injective
  eq := by rw [P.pairMap_range, D.add, D.extd_pair_top, hf.eq, hg.eq]

lemma StrictEpi.pairMap (hf : D.StrictEpi x x' f) (hg : D.StrictEpi y y' g) :
    D.StrictEpi (P.pair x y) (P.pair x' y') (P.pairMap x y x' y' f g) where
  integral := hf.integral.pairMap hg.integral
  surjective := P.pairMap_surjective x y x' y' hf.surjective hg.surjective
  eq := by rw [P.pairMap_ker, D.add, D.extd_pair_top, D.extd_pair_top,
               hf.eq, hg.eq, add_add_add_comm]

lemma Isom.pairIsoMap {f : P.obj x ≅ₒ P.obj x'} {g : P.obj y ≅ₒ P.obj y'}
    (hf : D.Isom x x' f) (hg : D.Isom y y' g) :
    D.Isom (P.pair x y) (P.pair x' y') (P.pairIsoMap x y x' y' f g) := by
  constructor
  · rw [Palette.pairIsoMap_hom]
    exact hf.hom.pairMap hg.hom
  · rw [Palette.pairIsoMap_symm, Palette.pairIsoMap_hom]
    exact hf.symm_hom.pairMap hg.symm_hom

end

/-! ### Cancellation -/

section
variable {f : P.obj x ⟶ₒ P.obj y} {g : P.obj y ⟶ₒ P.obj z} {k : ℝ}

namespace SatMono
variable (hg : D.SatMono y z g)
include hg

lemma extd_graph_comp :
    (D.paired x z).extd (g.comp f).graph = (D.paired x y).extd f.graph := by
  rw [← D.extd_palette_graph, ← D.extd_palette_graph, ← P.pairMap_map_graph]
  exact ((D.satMono_id x).pairMap hg).extd_map _

lemma paid_comp :
    D.Paid x z (g.comp f) k ↔ D.Paid x y f k := by
  rw [Paid, Paid, hg.extd_graph_comp]

lemma pole_comp :
    D.pole x z (g.comp f) = D.pole x y f :=
  pole_eq_pole (fun _ => hg.paid_comp)

lemma integral_comp :
    D.Integral x z (g.comp f) ↔ D.Integral x y f := by
  rw [Integral, Integral, hg.extd_graph_comp]

lemma rational_comp :
    D.Rational x z (g.comp f) ↔ D.Rational x y f := by
  rw [← D.pole_ne_top, hg.pole_comp, D.pole_ne_top]

lemma satMono_comp :
    D.SatMono x z (g.comp f) ↔ D.SatMono x y f :=
  ⟨fun h => h.of_comp hg.integral (hg.integral_comp.mp h.integral), hg.comp⟩

end SatMono

namespace StrictEpi
variable (hf : D.StrictEpi x y f)
include hf

lemma extd_graph_comp :
    (D.paired x z).extd (g.comp f).graph =
      (D.d x).extd f.ker + (D.paired y z).extd g.graph := by
  rw [← D.extd_palette_graph, ← D.extd_palette_graph, ← P.pairMap_comap_graph,
    (hf.pairMap (D.strictEpi_id z)).extd_comap, P.pairMap_ker, D.add,
    Hom.ker_id, Degree.extd_bot, add_zero]

lemma paid_comp :
    D.Paid x z (g.comp f) k ↔ D.Paid y z g k := by
  rw [Paid, Paid, hf.extd_graph_comp, hf.eq, add_assoc]
  exact WithBot.add_le_add_iff_left ((D.d x).extd_ne_bot.mpr hf.integral.reg_ker)

lemma pole_comp :
    D.pole x z (g.comp f) = D.pole y z g :=
  pole_eq_pole (fun _ => hf.paid_comp)

lemma integral_comp :
    D.Integral x z (g.comp f) ↔ D.Integral y z g := by
  rw [← D.pole_eq_zero, hf.pole_comp, D.pole_eq_zero]

lemma rational_comp :
    D.Rational x z (g.comp f) ↔ D.Rational y z g := by
  rw [← D.pole_ne_top, hf.pole_comp, D.pole_ne_top]

lemma strictEpi_comp :
    D.StrictEpi x z (g.comp f) ↔ D.StrictEpi y z g :=
  ⟨fun h => h.of_comp (hf.integral_comp.mp h.integral) hf.integral, fun hg => hg.comp hf⟩

end StrictEpi
end

/-! ### Shuffle -/

section
variable (D : Chart P) (x y x' y' : P.Expr)

@[simp] lemma isom_shuffle :
    D.Isom (P.pair (P.pair x y) (P.pair x' y')) (P.pair (P.pair x x') (P.pair y y'))
      (P.shuffleIso x y x' y') := by
  unfold Palette.shuffleIso
  apply Isom.trans (D.isom_assoc ..)
  apply Isom.trans _ (D.isom_assoc x x' _).symm
  apply (D.isom_refl x).pairIsoMap
  exact (D.isom_assoc y x' y').symm.trans
    (((D.isom_swap y x').pairIsoMap (D.isom_refl y')).trans (D.isom_assoc x' y y'))

variable (f : P.obj x ⟶ₒ P.obj x') (g : P.obj y ⟶ₒ P.obj y')

lemma extd_graph_pairMap :
    (D.paired (P.pair x y) (P.pair x' y')).extd (P.pairMap x y x' y' f g).graph =
      (D.paired x x').extd f.graph + (D.paired y y').extd g.graph := by
  rw [← D.extd_palette_graph, ← (D.isom_shuffle x y x' y').extd_cut,
      P.shuffleIso_cut_graph, D.add, D.extd_palette_graph, D.extd_palette_graph]

@[simp] lemma rational_pairMap :
    D.Rational (P.pair x y) (P.pair x' y') (P.pairMap x y x' y' f g) ↔
      D.Rational x x' f ∧ D.Rational y y' g := by
  simp only [Rational, ← Degree.extd_ne_bot, D.extd_graph_pairMap, WithBot.add_ne_bot]

@[simp] lemma pole_pairMap :
    D.pole (P.pair x y) (P.pair x' y') (P.pairMap x y x' y' f g) =
      D.pole x x' f + D.pole y y' g := by
  by_cases h : D.Rational (P.pair x y) (P.pair x' y') (P.pairMap x y x' y' f g)
  · obtain ⟨hf,hg⟩ := (D.rational_pairMap ..).mp h
    have hd := D.extd_graph_pairMap x y x' y' f g
    rw [Degree.extd_eq _ h.reg_graph, Degree.extd_eq _ hf.reg_graph,
      Degree.extd_eq _ hg.reg_graph, ← WithBot.coe_add, WithBot.coe_eq_coe] at hd
    rw [h.pole_eq, hf.pole_eq, hg.pole_eq, ← ENNReal.ofReal_add hf.paidOn.nonneg hg.paidOn.nonneg]
    simp only [poleOn, graphOn_top, hd, D.d_pair_top]
    rw [sub_add_sub_comm]
  · rw [(D.pole_eq_top ..).mpr h]
    rw [D.rational_pairMap, not_and_or] at h
    rcases h with h | h
    · rw [(D.pole_eq_top ..).mpr h, top_add]
    · rw [(D.pole_eq_top ..).mpr h, add_top]

@[simp] lemma integral_pairMap :
    D.Integral (P.pair x y) (P.pair x' y') (P.pairMap x y x' y' f g) ↔
      D.Integral x x' f ∧ D.Integral y y' g := by
  rw [← D.pole_eq_zero, D.pole_pairMap, add_eq_zero, D.pole_eq_zero, D.pole_eq_zero]

end

/-! ### Further calculational lemmas -/

lemma SatMono.split {f : P.obj x ⟶ₒ P.obj y} {g : P.obj y ⟶ₒ P.obj z}
    (hf : D.SatMono x y f) (hg : D.Integral y z g) (he : f.range = g.ker)
    (U : (P.obj y).Cut) :
    (D.d y).extd U ≤ (D.d x).extd (f.comap U) + (D.d z).extd (g.map U) := by
  rw [← hf.extd_map, Hom.map_comap, he, inf_comm]
  exact hg.le_ker_add U

section
variable {f g : P.obj x ⟶ₒ P.obj y} {k : ℝ}

-- `refine h.congr ?_` can help if the arrow in h isn't syntactically
-- the goal arrow (`exact h` may unfold degrees during unification).
lemma Integral.congr (hf : D.Integral x y f) (he : f = g) : D.Integral x y g :=
  he ▸ hf

lemma Paid.congr (hf : D.Paid x y f k) (he : f = g) : D.Paid x y g k :=
  he ▸ hf

lemma Rational.congr (hf : D.Rational x y f) (he : f = g) : D.Rational x y g :=
  he ▸ hf

lemma SatMono.congr (hf : D.SatMono x y f) (he : f = g) : D.SatMono x y g :=
  he ▸ hf

lemma StrictEpi.congr (hf : D.StrictEpi x y f) (he : f = g) : D.StrictEpi x y g :=
  he ▸ hf

lemma Isom.congr {i j : P.obj x ≅ₒ P.obj y} (hi : D.Isom x y i) (he : i = j) :
    D.Isom x y j :=
  he ▸ hi

end
end Chart
end OAI.NumberTheory.BSD
