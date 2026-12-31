module

public import OAI.NumberTheory.Langlands.CutLimit
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Cut.CutAddRank

/-!
# Continuity of relation operations
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Langlands

open Set _root_.Filter
open scoped Topology
variable {S : RankPP Mat}
variable {α : Type*} {l : Filter α} {f g : α → Cut S} {X Y : Cut S}

namespace Cut

private theorem dist_unary {F : Cut S → Cut S}
    (H : ∀ x y, (F x).gap (F y) ≤ x.gap y) (x y : Cut S) :
    dist (F x) (F y) ≤ dist x y :=
  add_le_add (H x y) (H y x)

private theorem dist_binary {F : Cut S → Cut S → Cut S}
    (H : ∀ x x' y y', (F x y).gap (F x' y') ≤ x.gap x' + y.gap y') (x x' y y' : Cut S) :
    dist (F x y) (F x' y') ≤ dist x x' + dist y y' := by
  rw [dist_eq_gap x, dist_eq_gap y, add_add_add_comm]
  exact add_le_add (H ..) (H ..)

private theorem cont_unary {F : Cut S → Cut S}
    (H : ∀ x y, dist (F x) (F y) ≤ dist x y) : Continuous F :=
  (LipschitzWith.of_dist_le_mul (K := 1) (by simpa using H)).continuous

private theorem cont_binary (F : Cut S → Cut S → Cut S)
    (H : ∀ x x' y y', dist (F x y) (F x' y') ≤ dist x x' + dist y y') :
    Continuous (fun p : Cut S × Cut S => F p.1 p.2) := by
  apply LipschitzWith.continuous (K := 2)
  apply LipschitzWith.of_dist_le_mul
  intro p q
  refine (H ..).trans ?_
  rw [Prod.dist_eq]; simp only [NNReal.coe_ofNat, two_mul]
  exact add_le_add (le_max_left ..) (le_max_right ..)

theorem dist_dom_le (X Y : Cut S) : dist X.dom Y.dom ≤ dist X Y :=
  dist_unary (F := dom) gap_dom X Y

theorem dist_ran_le (X Y : Cut S) : dist X.ran Y.ran ≤ dist X Y :=
  dist_unary (F := ran) gap_ran X Y

theorem dist_ker_le (X Y : Cut S) : dist X.ker Y.ker ≤ dist X Y :=
  dist_unary (F := ker) gap_ker X Y

theorem dist_mulVal_le (X Y : Cut S) : dist X.mulVal Y.mulVal ≤ dist X Y :=
  dist_unary (F := mulVal) gap_mulVal X Y

@[simp] theorem dist_rev (X Y : Cut S) : dist X.rev Y.rev = dist X Y := by
  rw [dist_eq_gap, gap_rev, gap_rev]; rfl

@[simp] theorem dist_neg (X Y : Cut S) : dist (-X) (-Y) = dist X Y := by
  rw [dist_eq_gap, gap_neg, gap_neg]; rfl

@[simp] theorem dist_diag (X Y : Cut S) : dist X.diag Y.diag = dist X Y := by
  rw [dist_eq_gap, gap_diag, gap_diag]; rfl

@[simp] theorem dist_prod (X X' Y Y' : Cut S) :
    dist (X.prod Y) (X'.prod Y') = dist X X' + dist Y Y' := by
  rw [dist_eq_gap, gap_prod, gap_prod, add_add_add_comm]; rfl

theorem dist_seq_le (X X' Y Y' : Cut S) :
    dist (X ≫ₖ Y) (X' ≫ₖ Y') ≤ dist X X' + dist Y Y' :=
  dist_binary (F := seq) gap_seq X X' Y Y'

theorem dist_image_le (R R' X X' : Cut S) :
    dist (R.image X) (R'.image X') ≤ dist R R' + dist X X' :=
  dist_binary (F := image) gap_image R R' X X'

theorem dist_add_le (X X' Y Y' : Cut S) :
    dist (X + Y) (X' + Y') ≤ dist X X' + dist Y Y' :=
  dist_binary (F := (· + ·)) gap_add X X' Y Y'

theorem dist_sub_le (X X' Y Y' : Cut S) :
    dist (X - Y) (X' - Y') ≤ dist X X' + dist Y Y' :=
  dist_binary (F := (· - ·)) gap_sub X X' Y Y'

theorem dist_sup_le (X X' Y Y' : Cut S) :
    dist (X ⊔ Y) (X' ⊔ Y') ≤ dist X X' + dist Y Y' :=
  dist_binary (F := (· ⊔ ·)) Cut.gap_sup X X' Y Y'

theorem dist_inf_le (X X' Y Y' : Cut S) :
    dist (X ⊓ Y) (X' ⊓ Y') ≤ dist X X' + dist Y Y' :=
  dist_binary (F := (· ⊓ ·)) Cut.gap_inf X X' Y Y'

instance : ContinuousAdd (Cut S) := ⟨cont_binary _ dist_add_le⟩
instance : ContinuousSub (Cut S) := ⟨cont_binary _ dist_sub_le⟩
instance : ContinuousNeg (Cut S) := ⟨cont_unary (fun x y => (dist_neg x y).le)⟩

theorem continuous_dom : Continuous (dom (S := S.toPP)) :=
  cont_unary dist_dom_le

theorem continuous_ran : Continuous (ran (S := S.toPP)) :=
  cont_unary dist_ran_le

theorem continuous_ker : Continuous (ker (S := S.toPP)) :=
  cont_unary dist_ker_le

theorem continuous_mulVal : Continuous (mulVal (S := S.toPP)) :=
  cont_unary dist_mulVal_le

theorem continuous_rev : Continuous (rev (S := S.toPP)) :=
  cont_unary (fun _ _ => (dist_rev ..).le)

theorem continuous_diag : Continuous (diag (S := S.toPP)) :=
  cont_unary (fun _ _ => (dist_diag ..).le)

theorem continuous_prod : Continuous (fun p : Cut S × Cut S => prod p.1 p.2) :=
  cont_binary prod (fun _ _ _ _ => (dist_prod ..).le)

theorem continuous_seq : Continuous (fun p : Cut S × Cut S => seq p.1 p.2) :=
  cont_binary seq dist_seq_le

theorem continuous_image : Continuous (fun p : Cut S × Cut S => image p.1 p.2) :=
  cont_binary image dist_image_le

end Cut

theorem _root_.OAI.NumberTheory.Langlands.Filter.Tendsto.cut_dom (h : Tendsto f l (𝓝 X)) :
    Tendsto (fun a => (f a).dom) l (𝓝 X.dom) :=
  (Cut.continuous_dom.tendsto X).comp h

theorem _root_.OAI.NumberTheory.Langlands.Filter.Tendsto.cut_ran (h : Tendsto f l (𝓝 X)) :
    Tendsto (fun a => (f a).ran) l (𝓝 X.ran) :=
  (Cut.continuous_ran.tendsto X).comp h

theorem _root_.OAI.NumberTheory.Langlands.Filter.Tendsto.cut_ker (h : Tendsto f l (𝓝 X)) :
    Tendsto (fun a => (f a).ker) l (𝓝 X.ker) :=
  (Cut.continuous_ker.tendsto X).comp h

theorem _root_.OAI.NumberTheory.Langlands.Filter.Tendsto.cut_mulVal (h : Tendsto f l (𝓝 X)) :
    Tendsto (fun a => (f a).mulVal) l (𝓝 X.mulVal) :=
  (Cut.continuous_mulVal.tendsto X).comp h

theorem _root_.OAI.NumberTheory.Langlands.Filter.Tendsto.cut_rev (h : Tendsto f l (𝓝 X)) :
    Tendsto (fun a => (f a).rev) l (𝓝 X.rev) :=
  (Cut.continuous_rev.tendsto X).comp h

theorem _root_.OAI.NumberTheory.Langlands.Filter.Tendsto.cut_diag (h : Tendsto f l (𝓝 X)) :
    Tendsto (fun a => (f a).diag) l (𝓝 X.diag) :=
  (Cut.continuous_diag.tendsto X).comp h

theorem _root_.OAI.NumberTheory.Langlands.Filter.Tendsto.cut_prod (h : Tendsto f l (𝓝 X)) (k : Tendsto g l (𝓝 Y)) :
    Tendsto (fun a => (f a).prod (g a)) l (𝓝 (X.prod Y)) := by
  have e := (Cut.continuous_prod.tendsto (X, Y)).comp (h.prodMk_nhds k)
  exact e

theorem _root_.OAI.NumberTheory.Langlands.Filter.Tendsto.cut_seq (h : Tendsto f l (𝓝 X)) (k : Tendsto g l (𝓝 Y)) :
    Tendsto (fun a => (f a).seq (g a)) l (𝓝 (X.seq Y)) := by
  have e := (Cut.continuous_seq.tendsto (X, Y)).comp (h.prodMk_nhds k)
  exact e

theorem _root_.OAI.NumberTheory.Langlands.Filter.Tendsto.cut_image (h : Tendsto f l (𝓝 X)) (k : Tendsto g l (𝓝 Y)) :
    Tendsto (fun a => (f a).image (g a)) l (𝓝 (X.image Y)) := by
  have e := (Cut.continuous_image.tendsto (X, Y)).comp (h.prodMk_nhds k)
  exact e

namespace Ivl

theorem injective_ident {T : PP Mat} : Function.Injective (ident (S := T)) := by
  intro I J h
  apply Ivl.ext
  · simpa only [ker_ident] using congrArg Cut.ker h
  · simpa only [dom_ident] using congrArg Cut.dom h

/-- The ℓ¹ metric on endpoints, via identity relations. -/
instance : MetricSpace (Ivl S) :=
  MetricSpace.induced ident injective_ident inferInstance

@[simp] theorem dist_ident (I J : Ivl S) : dist I.ident J.ident = dist I J := rfl

theorem isometry_ident : Isometry (ident (S := S.toPP)) :=
  Isometry.of_dist_eq dist_ident

theorem dist_eq (I J : Ivl S) : dist I J = dist I.lo J.lo + dist I.hi J.hi := by
  rw [← dist_ident, Cut.dist_eq_gap, gap_ident, gap_ident, add_add_add_comm]; rfl

end Ivl

variable {i : α → Ivl S} {I : Ivl S}

theorem _root_.OAI.NumberTheory.Langlands.Filter.Tendsto.ivl_ident (h : Tendsto i l (𝓝 I)) :
    Tendsto (fun a => (i a).ident) l (𝓝 I.ident) :=
  (Ivl.isometry_ident.continuous.tendsto I).comp h

theorem _root_.OAI.NumberTheory.Langlands.Filter.Tendsto.ivl_lo (h : Tendsto i l (𝓝 I)) :
    Tendsto (fun a => (i a).lo) l (𝓝 I.lo) := by
  simpa only [Ivl.ker_ident] using h.ivl_ident.cut_ker

theorem _root_.OAI.NumberTheory.Langlands.Filter.Tendsto.ivl_hi (h : Tendsto i l (𝓝 I)) :
    Tendsto (fun a => (i a).hi) l (𝓝 I.hi) := by
  simpa only [Ivl.dom_ident] using h.ivl_ident.cut_dom

theorem Ivl.tendsto (h : Tendsto (fun a => (i a).lo) l (𝓝 I.lo))
    (k : Tendsto (fun a => (i a).hi) l (𝓝 I.hi)) : Tendsto i l (𝓝 I) := by
  rw [tendsto_iff_dist_tendsto_zero] at *
  simpa only [Ivl.dist_eq, zero_add] using h.add k

theorem _root_.OAI.NumberTheory.Langlands.Filter.Tendsto.ivl_size (h : Tendsto i l (𝓝 I)) (k : Tendsto f l (𝓝 X)) :
    Tendsto (fun a => (i a).size (f a)) l (𝓝 (I.size X)) :=
  k.cut_rk.sub h.ivl_lo.cut_rk

theorem _root_.OAI.NumberTheory.Langlands.Filter.Tendsto.ivl_rk (h : Tendsto i l (𝓝 I)) :
    Tendsto (fun a => (i a).rk) l (𝓝 I.rk) :=
  h.ivl_size h.ivl_hi

theorem _root_.OAI.NumberTheory.Langlands.Filter.Tendsto.ivl_clamp (h : Tendsto i l (𝓝 I)) (k : Tendsto f l (𝓝 X)) :
    Tendsto (fun a => (i a).clamp (f a)) l (𝓝 (I.clamp X)) :=
  (k.inf_nhds h.ivl_hi).sup_nhds h.ivl_lo

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
