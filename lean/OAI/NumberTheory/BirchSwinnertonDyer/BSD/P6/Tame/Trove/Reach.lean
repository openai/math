module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ChipAligned
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.BacklotAccess
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.Negative

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Wax
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Tame.Trove.Port
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.SheetsImpl.SheetsImpl
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.RegImage.Root

/-!
# Reach: integrity of traced symbols

We obtain the integrality certificate for the transfers
used in Waterline. Use as input tropical vanishing
for the units, pairwise.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P6.Tame.Trove
open _root_.CategoryTheory CategoryTheory AlgebraicGeometry Common Plate Spray PathMark Waterline Esis Garden
open scoped Analytic
open Comb (G)

variable {Y : QP ℚ} {E : EC ℚ}

/-- Tropical vanishing at all points. -/
def Arid (a b : Y ⟶ G) : Prop :=
  ∀ V : ValuationSubring ℂ, ∀ i k, Sees V i → Sees V k →
    ∀ y, det i k (pointVal a y,pointVal b y) = 0

private lemma scan {V : ValuationSubring ℂ} {i : Eye ℂ} (h : Sees V i)
    (z : ℂˣ) {x : ℂˣ} {m : ℤ} (e : V.valuation x = V.valuation z ^ m) :
    (i x).toAdd = m * (i z).toAdd := by
  have o : V.valuation ((x / z^m : ℂˣ) : ℂ) = 1 := by
    rw [Units.val_div_eq_div_val,Units.val_zpow_eq_zpow_val,map_div₀,map_zpow₀,
      ← e,div_self ((map_ne_zero _).mpr x.ne_zero)]
  have p := h (x / z^m) ((V.valuation_le_one_iff _).mp o.le)
    ((V.valuation_le_one_iff _).mp (by rw [map_inv₀,o,inv_one]))
  rw [map_div,div_eq_one,map_zpow] at p
  simp [p]

lemma arid_of_cyclic {a b : Y ⟶ G}
    (h : ∀ (V : ValuationSubring ℂ) y,
      ∃ c, c ≠ 0 ∧ ∃ r s : ℤ,
        V.valuation (pointVal a y) = c^r ∧ V.valuation (pointVal b y) = c^s) : Arid a b := by
  intro V i k I K y
  obtain ⟨c,n,r,s,e,f⟩ := h V y
  obtain ⟨z,rfl⟩ := V.valuation_surjective c
  let t := Units.mk0 z (fun h => n (by rw [h,map_zero]))
  simp only [det]
  rw [scan I t e,scan K t f,scan K t e,scan I t f]
  ring

theorem Arid.transfer {g : Y ⟶ E.qp} {a b} (h : Arid a b)
    (C : Crossing g) (dim : Y.Dim 1) :
    Relic (C.transfer (symbol a b)) := by
  have : IsOpenImmersion C.i.hom.scheme.left :=
    (QP.PB.flip C.square).prop _ (inferInstanceAs (IsOpenImmersion E.sap.ι.hom.scheme.left))
  have : ConnectedSpace (E.sap.obj.space.pt here) := by
    have : PathConnectedSpace (E.sap.obj.space.pt here) := RegImage.pool_paths ..
    infer_instance
  have d := E.qp_dim.of_etale E.sap.ι
  obtain ⟨U,X,j,t,m,sq,j',dom,con,et,fin,light⟩ :=
    Pin.exists_finite_open (v := here) C.p C.finite (dim.of_etale C.i) d inferInstance
  have cov : m.IsEtCover := by constructor <;> assumption
  refine ⟨U,X,j,m,(t ≫ C.i) ≫ a,(t ≫ C.i) ≫ b,j',con,cov,?_,?_⟩
  · obtain ⟨D,s⟩ := cov.exists_framer here
    refine ⟨1,D,s,?_⟩
    rw [Crossing.transfer,LinearMap.comp_apply,VB.K.pull_transfer C.p (SheetsImpl.tests d sq light D s),
      one_smul, ← pull_symbol]
    exact Finset.sum_congr rfl fun _ _ => by
      rw [VB.K.pull_pull,VB.K.pull_pull,Category.assoc]
  · intro _ V _ i k I K y
    exact finsum_eq_zero_of_forall_eq_zero (fun x => h V i k I K ((t ≫ C.i).pt here x))


variable {ι : Type*} [Fintype ι]

def stack (a : ι → (Y ⟶ G)) : Y ⟶ G :=
  (key_product Finset.univ a).choose

lemma key_stack (a : ι → (Y ⟶ G)) :
    key (stack a) = ∑ i, key (a i) :=
  (key_product Finset.univ a).choose_spec.2

lemma val_stack (a : ι → (Y ⟶ G)) (y) : hereval (stack a) y = ∏ i, hereval (a i) y :=
  (key_product Finset.univ a).choose_spec.1 _

theorem Arid.stack {a : ι → (Y ⟶ G)} {b} (h : ∀ i, Arid (a i) b) :
    Arid (Trove.stack a) b := by
  intro V k l K L y
  have e : pointVal (Trove.stack a) y = ∏ i, pointVal (a i) y := by
    apply Units.ext
    simp
    exact val_stack a y
  rw [e]
  simp [det,map_prod,Finset.sum_mul, ← Finset.sum_sub_distrib]
  exact Finset.sum_eq_zero fun i _ => h i V k l K L y

variable {D : ℕ} [Tall D]
variable {d : Book.Deck (vine D 0) (book D 0 here)}
variable {a : ι → (vine D 0 ⟶ G)} {b : vine D 0 ⟶ G}

theorem center_stack (h : ∀ i, Center d (a i)) : Center d (stack a) := by
  intro x
  simp_rw [val_stack]
  rw [Finset.prod_comm]
  exact Finset.prod_eq_one fun i _ => h i x


end BSD.P6.Tame.Trove

/-! ## The integral image

For joint usage of Relic across linear combinations,
we take the image of the **span** of Relics. This whole image
satisfies BK. Here we use that every basin class has a Chip,
from Backlot giving membership in RegImage.
-/

namespace BSD.P6.Tame.Trove
open Common Plate PathMark Waterline RegImage
open scoped Analytic

def nutritious (E : EC ℚ) : Submodule ℚ (Hold (E.qp.cordOne.twist 2)) :=
  (Submodule.span ℚ {c | Relic c}).map (basin E 1)

variable {E : EC ℚ}

lemma Relic.mem_nutritious {c} (h : Relic (E := E) c) :
    basin E 1 c ∈ nutritious E :=
  ⟨_,Submodule.subset_span h,rfl⟩

lemma nutritious_backlot : nutritious E ≤ backlot E 2 := by
  rw [backlot_eq]
  rintro _ ⟨c,_,rfl⟩
  exact mem_backyard_succ.mpr ⟨_,basin_read c⟩


theorem nutritious_align {ξ} (h : ξ ∈ nutritious E) :
    ∃ s, (E.coordinates 1).Aligned ξ s ∧ s.BK := by
  obtain ⟨c,h,rfl⟩ := h
  induction h using Submodule.span_induction with
  | mem c h =>
    change Relic c at h
    obtain ⟨C,e⟩ := chip_of_mem (by decide : 0 < 1)
      (backlot_le_reg E 2 le_rfl (nutritious_backlot h.mem_nutritious))
    exact ⟨_,e ▸ Cord.Coordinates.aligned_mark _ C, h.bk C e⟩
  | zero =>
    rw [map_zero]
    refine ⟨P4.Symbol.loop _ 0,(Cord.Coordinates.aligned_zero (E.qp.cordOne_negative 2 le_rfl)).mpr ?_,P4.Symbol.BK.loop _ _⟩
    exact ⟨0, by simp, rfl⟩
  | add _ _ _ _ ha hb =>
    obtain ⟨a,ma,ka⟩ := ha
    obtain ⟨b,mb,kb⟩ := hb
    rw [map_add]
    exact ⟨_,ma.add mb,ka.add kb⟩
  | smul q _ _ ha =>
    obtain ⟨a,ma,ka⟩ := ha
    rw [map_smul]
    exact ⟨_,ma.smul _,ka.smul q⟩

theorem nutritious_bk {ξ s} (h : ξ ∈ nutritious E)
    (k : (E.coordinates 1).Aligned ξ s) : s.BK := by
  obtain ⟨t,a,b⟩ := nutritious_align h
  have u := k.add (a.smul (-1))
  rw [neg_one_smul,add_neg_cancel,neg_one_smul,← sub_eq_add_neg] at u
  obtain ⟨_,_,e⟩ := (Cord.Coordinates.aligned_zero
    (E.qp.cordOne_negative 2 le_rfl)).mp u
  rw [← sub_add_cancel s t, ← e]
  exact (P4.Symbol.BK.loop _ _).add b

end BSD.P6.Tame.Trove

end OAI.NumberTheory.BirchSwinnertonDyer
