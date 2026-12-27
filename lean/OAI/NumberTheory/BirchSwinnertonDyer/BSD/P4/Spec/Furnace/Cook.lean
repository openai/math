module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Calibration
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Thermo.Heat

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Furnace.Mirror
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Furnace.Charge

/-!
# Seasoning the canonical calibration
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Furnace

open _root_.CategoryTheory CategoryTheory P3.Raw P3.Spec BSD.Bound Wide
open BSDSpec Ports Thermo

/-- Test parameter for rows. -/
def drag (r : ℝ) (n : ℤ) : ℝ := |r| + lg n
def ratio (r : ℝ) (n : ℤ) : ℝ := 2 * n / Real.exp r
def load (r : ℝ) (n : ℤ) : ℝ := drag r n + ratio r n

lemma drag_nonneg (r n) : 0 ≤ drag r n :=
  add_nonneg (abs_nonneg _) (ell_nonneg _)
lemma ratio_nonneg (r) {n} (h : 0 ≤ n) : 0 ≤ ratio r n := by unfold ratio; positivity

section Param
variable {J : Type} (r : J → ℝ) (n : J → ℤ)
local notation "u" => (fun j => drag (r j) (n j))
local notation "v" => (fun j => load (r j) (n j))

lemma drag_r : Lin u r :=
  (Lin.refl _).of_le' (fun _ => le_add_of_nonneg_right (ell_nonneg _))

lemma drag_n : ExpLin u (fun j => n j) :=
  (Lin.refl _).of_le' (fun _ => by rw [abs_of_nonneg (ell_nonneg _)]; exact le_add_of_nonneg_left (abs_nonneg _))

variable (h : ∀ j, 0 ≤ n j)
include h

lemma drag_load : Lin v u :=
  (Lin.refl _).of_le' (fun j => by
    rw [abs_of_nonneg (drag_nonneg ..)]
    exact le_add_of_nonneg_right (ratio_nonneg _ (h j)))

lemma load_len :
    Poly v (fun j => max ((n j : ℝ) - (-n j : ℤ)) 0 / Real.exp (r j)) :=
  (Poly.refl _).of_le' (fun j => by
    have : 0 ≤ (n j : ℝ) := by exact_mod_cast h j
    rw [Int.cast_neg,sub_neg_eq_add,max_eq_left (by positivity),← two_mul,abs_of_nonneg (by positivity)]
    exact le_add_of_nonneg_left (drag_nonneg ..))

end Param

variable (B : Basin) (S : Finset Nat.Primes) (I : Finset ℝ) (live : ↑I ⊆ B.model.axes)
    (X : menu.Entries S) (a : Ports.Test)

lemma coords {J : Type} {u r : J → ℝ} (hr : Lin u r) :
    Band.Coords.Tame B.toContext.tame u (fun j => hearthCoords B S X a (r j)) :=
  ((((quay B X.obj a).tame.reindex (fun _ => ())).mono (.const ..)).frame hr.poly).coords.band (.const ..)

variable (ha : (lookout B I live).fits a)

local notation "v" => Scene.arch (scene S)
local notation "N" => lookout B I live
local notation "stock" => inventory B S _ (scene_opens S)
local notation "A" => book B I live S
local notation "ρ" => Isobar.star S live (Lookout.shape N a ha)
local notation "D" => Sheet.base B.toContext
local notation "F" => sheet B.toContext live

def Warmth (q q' : ℕ) (n : ℤ) (d : History.Page I) (le : (N).base ≤ d) (r : ℝ) :=
  let R := (stock).L X a r v
  ∃ H, Lit N (scene S) A ((N).shape a ha) (menu.systemOf X) R
      ((entry B S I live).enter X a ha r v) (-n) n d le H ∧
    (∀ i j, R.d j ∈ Set.Ico (-n) n → Soft q (drag r n) (H.row i j)) ∧
    (∀ i j, R.d j ∈ Set.Ico (-n) n → Soft q' (load r n) (H.column i j))

lemma promote {J : Type} {u w : J → ℝ} (h : Poly w u) :
    (Log.Budget.basic u).Le (.basic w) :=
  ⟨h,.const _ (scale 0 / scale 0),.const _ (scale 0 / scale 0)⟩

lemma rise {d : History.Page I} (le : (N).base ≤ d) : D ≤ F d := by
  rw [←sheet_base B I live]
  exact sheet_mono _ _ le

lemma stew {Y : Ribbon} (stone : Hearthstone B.toContext (ρ).val (v).val Y)
    {J : Type} (r : J → ℝ) (n : J → ℤ) (d : J → History.Page I)
    (le : ∀ j, (N).base ≤ d j)
    (views : ∀ j, Preheat Y (ρ).val (v).val (F (d j)) (n j)) :
    ∃ q q', ∀ j, Warmth B S I live X a ha q q' (n j) (d j) (le j) (r j) := by
  have tall j := (views j).tall
  have hr := drag_r r n
  have m := drag_n r n
  have z := coords B S X a hr
  obtain ⟨fast,f,g,hf,hg,use⟩ :=
    fuel (ρ).valid stone (fun j => rise B I live (le j)) views m
  obtain ⟨q,hq⟩ :=
    row D ρ X.obj hr (neg m).moderate m.moderate z fast hg
  have dom := drag_load r n tall
  have m' := dom.trans (show Lin _ _ from m)
  obtain ⟨q',hq'⟩ :=
    column D ρ X.obj (dom.trans hr) (neg m').moderate (ExpLin.moderate m') (z.mono dom.poly)
      (fast.mono (promote dom.poly)) (hf.mono dom.poly) (load_len r n tall)
  refine ⟨q,q',fun j => ⟨_, lit B S I live X a ha (r j) _ _ _ _ _ (use j).1 _ (use j).2, hq j, hq' j⟩⟩

structure Meal (Y : Ribbon) where
  n : ℤ
  d : History.Page I
  le : (N).base ≤ d
  r : ℝ
  pre : Preheat Y (ρ).val (v).val (F d) n

lemma fed {Y : Ribbon} (stone : Hearthstone B.toContext (ρ).val (v).val Y) :
    ∃ q q', ∀ j : Meal B S I live a ha Y,
      Warmth B S I live X a ha q q' j.n j.d j.le j.r :=
  stew B S I live X a ha stone Meal.r Meal.n Meal.d Meal.le Meal.pre

public lemma cooked : (entry B S I live).Seasoned := by
  intro X a ha w h
  obtain ⟨m₀,p⟩ := prepare ((Isobar.star S live ((N).shape a ha)).valid) (v).val
  refine ⟨m₀,fun m hm => ?_⟩
  obtain ⟨Y,n₀,stone,g⟩ := p m hm
  obtain ⟨q,q',z⟩ := fed B S I live X a ha stone
  exact ⟨n₀,q,q',fun n hn d hd le r =>
    z ⟨n,d,le,r,g n hn _ (mirror h hd) (rise B I live le)⟩⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Furnace
