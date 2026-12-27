module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Total
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Geometry.Mass
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Window
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.NetSlot

/-!
# Window geometry on a strip

Take a pair of charts. Intersect a strip (exponent of one coordinate in [s,t)) with
a window (total exponent in [a,b)). We have a projection `tile` in Laurent matrices.
Its rank is density times the product of widths; it's supported in a finite box of cells.

We compare the image rank with finite boxes.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Energy

open _root_.CategoryTheory CategoryTheory BSD.SharedCat FM
open BSD.P3.Radial Filter

variable {C : Type*} [Category* C] [Abelian C] [Length C] [Length.Complete C]
  {X : C} {G : Grid (End X)}

/-- Cut at total exponent < b. -/
def trim (P : G.Pair) (b : ℝ) : Series Bool X →ₗ[R C] Series Bool X :=
  (1 - P.high b).act

/-- Projection to the intersection of strip and window. -/
def tile (P : G.Pair) (i : Bool) (s t a b : ℝ) : LM Bool (End X) :=
  (1 - P.high b) * (P.high a * P.strip i s t)

section
variable (P : G.Pair) (i : Bool) (s t a b : ℝ)

lemma trim_cut : trim P b = (P.geo.cut (high total b)ᶜ).act := by
  rw [trim, P.high_eq, Geometry.cut_compl]

private def region (i : Bool) (s t a b : ℝ) : Zone Bool :=
  (high total b)ᶜ ⊓ (high total a ⊓ slab (ax i) s t)

private lemma tile_cut : tile P i s t a b = P.geo.cut (region i s t a b) := by
  simp only [tile, P.high_eq, P.strip_eq, region, Geometry.cut_inf, Geometry.cut_compl]

private lemma region_band :
    region i s t a b = slab (ax i) s t ⊓ slab total a b := by
  apply SetLike.ext; intro x
  simp [region, Set.mem_Ico]
  tauto

variable (x : Series Bool X)

lemma high_fix : (P.high a).act x = x ↔ P.geo.Depth x a := by
  rw [P.high_eq, Geometry.depth_iff]

lemma depth_high : P.geo.Depth ((P.high a).act x) a := by
  rw [P.high_eq]
  exact P.geo.depth_cut x a

lemma trim_zero : trim P b x = 0 ↔ P.geo.Depth x b := by
  rw [trim, LM.act_sub, LM.act_one, sub_eq_zero, eq_comm, high_fix]

lemma depth_sub_trim : P.geo.Depth (x - trim P b x) b := by
  rw [trim, LM.act_sub, LM.act_one, sub_sub_cancel]
  apply depth_high

lemma trim_trim : trim P b (trim P b x) = trim P b x := by
  rw [trim_cut, ← LM.act_mul, Geometry.cut_idem]

lemma strip_trim :
    (P.strip i s t).act (trim P b x) = trim P b ((P.strip i s t).act x) := by
  rw [P.strip_eq, trim_cut, ← LM.act_mul, (P.geo.commute _ _).eq, LM.act_mul]

variable {P a x}

lemma depth_trim (h : P.geo.Depth x a) : P.geo.Depth (trim P b x) a := by
  rw [trim_cut]
  exact h.cut _

end

section
variable {P : G.Pair} {i : Bool} {s t a b : ℝ} {x : Series Bool X}

lemma tile_diff (h : a ≤ b) :
    tile P i s t a b = (P.high a - P.high b) * P.strip i s t := by
  unfold tile
  rw [← mul_assoc, sub_mul, one_mul]
  have e : P.high b * P.high a = P.high b := by
    rw [P.high_eq, P.high_eq]
    exact P.geo.cut_mul_of_le (fun _ hx => h.trans hx)
  rw [e]

lemma diff_eq (h : P.geo.Depth x a) :
    (P.high a - P.high b).act x = trim P b x := by
  rw [trim, LM.act_sub, LM.act_sub, LM.act_one, (high_fix ..).mpr h]

lemma tile_fix :
    (tile P i s t a b).act x = x ↔
      P.geo.Depth x a ∧ (P.strip i s t).act x = x ∧ trim P b x = x := by
  rw [tile_cut, P.strip_eq, trim_cut, ← P.geo.zone, ← P.geo.zone, ← P.geo.zone]
  simp only [region, Zone.mem_inf, eventually_and, mem_high, Geometry.Depth]
  tauto

lemma mem_tile :
    x ∈ LinearMap.range (tile P i s t a b).act ↔
      P.geo.Depth x a ∧ (P.strip i s t).act x = x ∧ trim P b x = x := by
  rw [← tile_fix, tile_cut, P.geo.mem_cut_range, P.geo.zone]

lemma mem_step :
    x ∈ LinearMap.range (P.high a * P.strip i s t).act ↔
      P.geo.Depth x a ∧ (P.strip i s t).act x = x := by
  rw [P.high_eq, P.strip_eq, ← P.geo.cut_inf]
  rw [← P.geo.zone, P.geo.mem_cut_range]
  simp only [Zone.mem_inf, mem_high, eventually_and, Geometry.Depth]

lemma rank_tile (hw : s ≤ t) (h : a ≤ b) :
    RankEq (tile P i s t a b).act (density len P * (t - s) * (b - a)) := by
  rw [tile_cut, region_band, ← P.geo.density_eq P P.scale_track]
  exact P.geo.rank_band_of_le _ hw h

lemma cropped_tile (P : G.Pair) (i : Bool) (s t a b : ℝ) :
    ∃ S : Finset (Cell Bool), ∀ T : Finset (Cell Bool), S ⊆ T →
      LM.crop T * tile P i s t a b = tile P i s t a b ∧
      tile P i s t a b * LM.crop T = tile P i s t a b := by
  rw [tile_cut, region_band]
  obtain ⟨S, h⟩ := cells_finset P.geo.pos (bdd_band i s t a b)
  refine ⟨S, fun T ht => ?_⟩
  have k := h.trans (Finset.coe_subset.mpr ht)
  exact ⟨P.geo.crop_cut k, P.geo.cut_crop k⟩

end

/-! ## Window map in a finite box -/

variable {P : G.Pair} {r a b : ℝ} {x : Series Bool X}

section

lemma filtered_depth {m : LM Bool (End X)} (h : Loss P m 0) (hx : P.geo.Depth x a) :
    P.geo.Depth (m.act x) a := by
  simpa using h.depth hx

variable (U : Slot P r)

lemma depth_rep (hx : P.geo.Depth x a) : P.geo.Depth (U.rep.act x) a :=
  filtered_depth (U.filtered _ _) hx

omit [Length C] [Length.Complete C] in
lemma rep_strip (x) : (P.strip false 0 r).act (U.rep.act x) = U.rep.act x := by
  rw [← LM.act_mul, U.rep_range]

omit [Length C] [Length.Complete C] in
lemma rep_fix (hx : (P.strip false 0 r).act x = x) : U.rep.act x = x := by
  rw [← hx, ← LM.act_mul, U.rep_fix]

lemma tile_rep_trim (b) (hx : P.geo.Depth x a) :
    let y := trim P b (U.rep.act x)
    (tile P false 0 r a b).act y = y :=
  tile_fix.mpr ⟨depth_trim b (depth_rep U hx), by rw [strip_trim, rep_strip], trim_trim ..⟩

end

variable {J : Type} {s : J → ℝ} (V : ∀ j, Slot P (s j))

omit [Length C] [Length.Complete C] in
lemma image_eq (a b x j) :
    imageWindow V a b x j = trim P b ((V j).rep.act ((P.high a).act x)) := rfl

lemma image_of_depth (b j) (hx : P.geo.Depth x a) :
    imageWindow V a b x j = trim P b ((V j).rep.act x) := by
  rw [image_eq, (high_fix ..).mpr hx]

lemma tile_image (a b x j) :
    (tile P false 0 (s j) a b).act (imageWindow V a b x j) = imageWindow V a b x j :=
  tile_rep_trim _ _ (depth_high P a x)

lemma range_from_tile (U : Slot P r) (hp : ∀ j, (V j).Restricts U) :
    LinearMap.range (imageWindow V a b) =
      LinearMap.range (imageWindow V a b ∘ₗ (tile P false 0 r a b).act) := by
  apply le_antisymm _ (LinearMap.range_comp_le_range ..)
  rintro _ ⟨x, rfl⟩
  let z := U.rep.act ((P.high a).act x)
  have fix : (tile P false 0 r a b).act (trim P b z) = trim P b z :=
    tile_rep_trim _ _ (depth_high ..)
  refine ⟨trim P b z, ?_⟩
  rw [LinearMap.comp_apply, fix]
  funext j
  have h := depth_rep (V j) (depth_sub_trim P b z)
  rw [← trim_zero, map_sub, map_sub, sub_eq_zero] at h
  rw [image_of_depth V b j (tile_fix.mp fix).1, ← h, image_eq]
  unfold z
  rw [← LM.act_mul, hp j]

private def component (r a b : ℝ) (j : J) : LM Bool (End X) :=
  (P.high a - P.high b) * (V j).rep * tile P false 0 r a b

private def cropped (r a b : ℝ) (S : Finset (Cell Bool)) : Matrix (J × S) S (End X) :=
  LM.stack (component V r a b) S S

private lemma component_eq (a b j x) :
    (component V r a b j).act x =
      imageWindow V a b ((tile P false 0 r a b).act x) j := by
  have h : P.geo.Depth ((tile P false 0 r a b).act x) a := (mem_tile.mp ⟨x, rfl⟩).1
  rw [image_of_depth _ b j h, component, LM.act_mul, LM.act_mul, diff_eq (depth_rep _ h)]

private lemma range_component (U : Slot P r) (hp : ∀ j, (V j).Restricts U) :
    LinearMap.range (imageWindow V a b) =
      LinearMap.range (LinearMap.pi (fun j => (component V r a b j).act)) := by
  rw [range_from_tile _ U hp]
  congr 1
  apply LinearMap.ext
  intro x
  funext j
  exact (component_eq ..).symm

variable [Fintype J]

private lemma cropped_component (r a b) :
    ∃ S : Finset (Cell Bool), ∀ T : Finset (Cell Bool), S ⊆ T → ∀ j,
      LM.crop T * component V r a b j * LM.crop T = component V r a b j := by
  classical
  obtain ⟨S, hs⟩ := cropped_tile P false 0 r a b
  choose R hR using fun j => cropped_tile P false 0 (s j) a b
  refine ⟨S ∪ Finset.univ.biUnion R, fun T hT j => ?_⟩
  obtain ⟨hl, hr⟩ := Finset.union_subset_iff.mp hT
  have he : R j ⊆ T := fun _ hx => hr (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hx⟩)
  have ht : tile P false 0 (s j) a b * component V r a b j =
      component V r a b j := by
    apply LM.act_ext
    intro x
    rw [LM.act_mul, component_eq, tile_image V]
  have hc : component V r a b j * LM.crop T = component V r a b j := by
    rw [component, mul_assoc, (hs _ hl).2]
  rw [mul_assoc, hc, ← ht, ← mul_assoc, (hR j _ he).1]

private lemma rank_family (U : Slot P r) (hp : ∀ j, (V j).Restricts U) (a b : ℝ) :
    RankEq (imageWindow V a b) (⨆ S, matrixRank len (cropped V r a b S)) ∧
      ∃ S, matrixRank len (cropped V r a b S) = ⨆ T, matrixRank len (cropped V r a b T) := by
  obtain ⟨S, hS⟩ := cropped_component V r a b
  have hr := LM.rankEq_of_stack _ _ _ (hS S le_rfl)
  have hr' := LM.rankEq_stack_sup _ _ (hS S le_rfl)
  exact ⟨hr'.of_range_eq (range_component V U hp).symm, S, hr.unique hr'⟩

lemma nice_imageWindow (U : Slot P r) (hp : ∀ j, (V j).Restricts U) (a b : ℝ) :
    Nice C (LinearMap.range (imageWindow V a b)) :=
  (rank_family V U hp a b).1.nice

lemma rank_full {p : Nat.Primes} {U : Slot P r} (D : Paint p U) (h : a ≤ b) :
    RankEq (imageWindow D.slot a b) (⨆ S, matrixRank len (D.window a b S)) ∧
      ∃ S, matrixRank len (D.window a b S) = ⨆ T, matrixRank len (D.window a b T) := by
  have e (S) : D.window a b S = cropped D.slot r a b S := by
    ext jm n
    rw [cropped, LM.stack, Matrix.of_apply, component, tile_diff h]
    rfl
  simp only [e]
  exact rank_family D.slot U D.split.projects a b

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Energy
