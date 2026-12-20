module
public import OAI.NumberTheory.BSD.RADCOM.EC.Local.Rows
public import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.JetGeneric
public import OAI.NumberTheory.BSD.RADCOM.C03.SpecArrow.Operations
public import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Sum
public import OAI.NumberTheory.BSD.RADCOM.C03.Lit.Good
public import OAI.NumberTheory.BSD.RADCOM.C03.Lit.BudgetLocal
public import OAI.NumberTheory.BSD.RADCOM.C03.Lit.Part
public import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Reduction
public import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Shift
public import OAI.NumberTheory.BSD.RADCOM.C03.Lit.PatchOps

/-!
# Local jet cuts at good places

At fixed good p, prescribe p for the adaptation of rows.
This gives **exact** compatibility of the packet kernel with
specialization, thanks to the local splitting.
-/

set_option maxHeartbeats 80000

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.JetProof

open Mold Budget Sheet

/-! ## Patch helpers -/
namespace Rules
open Filter Coh Sheet Arr

variable (W : Coh) [W.Coords] {r : RP} {h : ℝ} (p : 0 ≤ h)
  {S T : Zone r} {c : ℝ} {X Y Z : Mold} {A : X.Mat Y}

include p

open Mold.Mat (local_zero)

lemma comp_le_left {B : Y.Mat Z} (hb : B.Local T c) (ha : A.Local S 0)
    (ht : T ≤ S) :
    W.patch T h c B ⊚ W.patch S h 0 A = W.patch T h c (B.comp A) := by
  rwₒ [W.patch_comp_zero p hb (ha.shrink ht), W.patch_shrink_zero p ha ht,
    ← comp_assoc, W.patch_project p]

lemma comp_le_right {B : Y.Mat Z} (hb : B.Local S c) (ha : A.Local T 0)
    (ht : T ≤ S) :
    W.patch S h c B ⊚ W.patch T h 0 A = W.patch T h c (B.comp A) := by
  rwₒ [W.patch_comp_zero p (hb.shrink ht) ha, W.patch_shrink' p hb ht,
    comp_assoc, ← W.patch_shrink_zero p ha le_rfl]

lemma zero₀ (h0 : (0 : X.Mat Y).Local S 0) :
    W.patch S h 0 (0 : X.Mat Y) =
      ((W.place r).red h (W.lit.obj X)).zero
        ((W.place r).red h (W.lit.obj Y)) := by
  rw [W.patch_zero _ p _ h0.src h0.tgt h0.grade, Place.shift_zero]

lemma sum {ι : Type} (s : Finset ι) {A : ι → X.Mat Y}
    (h0 : (0 : X.Mat Y).Local S 0) (ha : ∀ i, (A i).Local S 0) :
    (∑ i ∈ s, A i).Local S 0 ∧ W.patch S h 0 (∑ i ∈ s, A i) =
      ((W.place r).red h (W.lit.obj X)).sum
        ((W.place r).red h (W.lit.obj Y)) s (fun i => W.patch S h 0 (A i)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Ob.sum_empty]
    exact ⟨h0, zero₀ W p h0⟩
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Ob.sum_insert hi (W.patch_zero_on ..),
      W.patch_add p (ha i) ih.1, ih.2, and_iff_left rfl]
    exact (ha i).add ih.1

lemma split {B : Y.Mat X}
    (hb : B.Local (⊤ : Zone r) 0) (ha : A.Local S 0)
    (e : ∀ᶠ D in divFilter, B D * A D = X.id D) :
    W.patch (⊤ : Zone r) h 0 B ⊚ W.patch S h 0 A =
      W.project S ((W.place r).red h (W.lit.obj X)) := by
  rw [comp_le_right W p hb ha le_top,
    W.patch_same p ((hb.shrink le_top).comp0 ha) (B := X.id) e, W.patch_id _ p ha.src]

lemma annihilate {B : Y.Mat Z}
    (hb : B.Local (⊤ : Zone r) 0) (ha : A.Local S 0)
    (e : ∀ᶠ D in divFilter, B D * A D = 0) :
    W.patch (⊤ : Zone r) h 0 B ⊚ W.patch S h 0 A =
      ((W.place r).red h (W.lit.obj X)).zero
        ((W.place r).red h (W.lit.obj Z)) := by
  have h0 : (0 : X.Mat Z).Local S 0 :=
    local_zero ha.src hb.tgt (ha.grade.trans hb.grade)
  rw [comp_le_right W p hb ha le_top,
    W.patch_same p ((hb.shrink le_top).comp0 ha) (B := 0) e, zero₀ W p h0]

end Rules

/-! ## Local jets -/

open Filter Sheet Arr Coh Mold Budget

variable (W : Coh) [W.Coords] {E : Curve} (t : ℝ)
  {w b : ℝ} {p : Nat.Primes} {F : NF} {P : E.Point KB} {h : ℝ}

/-- Tagged jet kernel specialized at p. -/
abbrev bud (w : ℝ) (p : Nat.Primes) (h : ℝ) (P : E.Point KB) (b : ℝ) : W.C.Cut :=
  (W.place p).spec h (W.unary t w) (W.jet E t w P b)

def seedling (w : ℝ) (p : Nat.Primes) (h : ℝ) (F : NF) (P : E.Point KB) (b : ℝ) : W.C.Arr :=
  W.patch (⊤ : Zone p) h 0 (E.jetMat F {p} w P b) ⊚
    (W.place p).redArr h (untag W t w)

local notation "v" => W.place p
local notation "A" => W.unary t w
local notation "φ" => seedling W t w p h F P b
local notation "u" => Place.redArr (W.place p) h (untag W t w)

@[wt] theorem src_seedling : (φ).src = (v).red h A := by unfold seedling; wt
@[wt] theorem tgt_seedling : (φ).tgt = (v).red h (plane W b) := by unfold seedling plane; wt

lemma seedling_inv : φ ⊚ (u).inv = W.patch (⊤ : Zone p) h 0 (E.jetMat F {p} w P b) := by
  rwₒ [seedling, comp_assoc, Iso.comp_inv, comp_id]

lemma local_mat : (E.jetMat F {p} w P b).Local (⊤ : Zone p) 0 :=
  ⟨good (based_mat.mono le_top), fun _ _ => low_mat _ _ _ _⟩

section

lemma epi_seedling (hp : E.Good p) (hh : 0 ≤ h) (hb : b ≤ w) : (φ).Epi := by
  have ha : (back F {p} P hb).Local (⊤ : Zone p) 0 :=
    ⟨back_good .., fun _ _ => low_back _ _ _ hb hp (by simp) _⟩
  have e := Rules.split W hh (local_mat (P := P) (F := F)) ha (by
    filter_upwards with D; rw [cancel, id_unary])
  rw [W.project_top ((v).local_red hh _), ← seedling_inv W t] at e
  rwₒ [comp_assoc] at e
  rw [← tgt_seedling W (F := F) (P := P) t] at e
  exact epi_of_right_inv e

variable [JetRowThm]

lemma specializes (hh : 0 ≤ h) (hP : P ∈ E.rational F) :
    (v).Specializes h A (plane W b) (sprout W t F {p} w P b) φ :=
  (W.specializes_patch_zero hh (global_mat hP {p} w b) local_mat).comp
    ((v).specializes_arr hh (W.bundle_unary ..) (plane_bundle ..) (by wt))
    (W.extended p)

/-- Exact kernel description on every good period. -/
theorem bud_ker (hp : E.Good p) (hh : 0 ≤ h) (hP : P ∈ E.rational F) (hb : b ≤ w) :
    bud W t w p h P b = (φ).ker := by
  rw [bud, ← ker_sprout W t {p} hP hb, Arr.ker,
    (specializes W t hh hP).spec_comap_of_epi (W.extended _) (epi_seedling W t hp hh hb) bot_le,
    (v).spec_bot hh (plane_bundle ..)]
  rfl

lemma down_seedling (hP : P ∈ E.rational F) {k : ℝ} (hk : 0 ≤ k) (hkh : k ≤ h) :
    seedling W t w p k F P b ⊚ (v).down h k A =
      (v).down h k (plane W b) ⊚ φ :=
  (specializes W t (hk.trans hkh) hP).down (specializes W t hk hP) (W.extended _) hkh

end

section
variable [JetRowThm]

lemma dom_jet : (v).Dom A (W.jet E t w P b) :=
  (W.extended _).dom ⟨W.bundle_unary .., (reg_jet ..).le⟩

lemma bud_le (hh : 0 ≤ h) : bud W t w p h P b ≤ ((v).red h A).full :=
  (dom_jet ..).spec_le hh

lemma bud_anti (hh : 0 ≤ h) : Antitone (bud W t w p h P) :=
  fun _ _ hbc => (dom_jet ..).mono hh (dom_jet ..) (jet_anti W t w P hbc)

lemma bud_bot (hh : 0 ≤ h) (hb : w ≤ b) : bud W t w p h P b = ⊥ := by
  rw [bud, jet_bot _ _ _ hb, (v).spec_bot hh (W.bundle_unary ..)]

lemma bud_full (hh : 0 ≤ h) (hb : b ≤ 0) :
    bud W t w p h P b = ((v).red h A).full := by
  rw [bud, jet_full _ _ _ _ hb, (v).spec_full hh (W.bundle_unary ..)]

lemma bud_down {k : ℝ} (hk : 0 ≤ k) (hkh : k ≤ h) :
    ((v).down h k A).map (bud W t w p h P b) = bud W t w p k P b :=
  (dom_jet ..).down_spec hk hkh

lemma charge_bud (hh : 0 ≤ h) :
    W.charge (bud W t w p h P b) = h * max (w - max b 0) 0 := by
  rw [bud, (dom_jet ..).charge_spec hh, length_jet, W.place_weight, one_mul]

end

/-! ## Local matrix criteria -/

open Topology
section
variable {r : RP} {s : Sector F r} {c : ℝ}

lemma low_zone {f : ℕ → Set KB} (hf : Based F f) (hl : Low s.lift c f) :
    ∀ x ∈ s.zone, Low x c f :=
  fun _ hx => hl.same hf (Ground.same_coe.mpr
    ((AV.restr_lift _).trans (AV.mem_zone.mp hx).symm))

lemma low_of_limit {x : Abs r} {f : ℕ → Set KB} {g : ℕ → ℝ}
    (ht : Tendsto (fun D => g D / dsq D) divFilter (𝓝 c))
    (hb : ∀ᶠ D in divFilter, ∀ y ∈ f D, x.abs y ≤ Real.exp (g D)) :
    Low x c f := by
  intro ε he
  filter_upwards [hb, ht.eventually (gt_mem_nhds (lt_add_of_pos_right c he)), eventually_dsq_pos]
    with D hd hc hp y hy
  exact (hd y hy).trans (Real.exp_le_exp.mpr ((div_lt_iff₀' hp).mp hc).le)

variable {M : (Mold.unary w).Mat (.unary b)}

lemma local_of_low (hm : Based F (entries M)) (hl : Low s.lift c (entries M)) :
    M.Local s.zone c :=
  ⟨good (hm.mono le_top), low_zone hm hl⟩

lemma local_of_one
    (hk : ∀ᶠ D in divFilter, ∀ i j, M D i j ∈ F ∧ s.lift.abs (M D i j) ≤ 1) :
    Based F (entries M) ∧ M.Local s.zone 0 := by
  have hm : Based F (entries M) :=
    based_nf.mpr (hk.mono fun _ h' => entries_subset.mpr (fun i j => (h' i j).1))
  exact ⟨hm, local_of_low hm (low_of_one (hk.mono fun _ h' i j => (h' i j).2))⟩
end

lemma project_seedling (hh : 0 ≤ h) (S : Zone p) :
    φ ⊚ W.project S ((v).red h A) =
      W.patch S h 0 (E.jetMat F {p} w P b) ⊚ u := by
  rw [← W.project_natural S ((v).local_red hh _) ((v).local_red hh (plane W b)) (by wt)]
  rwₒ [seedling, ← comp_assoc, ← W.patch_shrink_zero hh local_mat le_top]

lemma post_seedling (hh : 0 ≤ h) {S : Zone p} {Z : Mold}
    {M : (Mold.unary b).Mat Z} (hM : M.Local S 0) :
    W.patch S h 0 M ⊚ φ =
      W.patch S h 0 (M.comp (E.jetMat F {p} w P b)) ⊚ u := by
  rwₒ [seedling, ← comp_assoc, Rules.comp_le_left W hh hM local_mat le_top]

/-! ## Contact rule -/

section
variable [RowContact] (s : Sector F p) {Q : E.Point KB} {c : ℝ}
local notation "L" => E.contact (AV.lift s) (P-Q)

private lemma contact_mat (hp : E.Good p) (hP : P ∈ E.rational F) (hQ : Q ∈ E.rational F)
    (hb : 0 ≤ b) (hc : 0 ≤ c) (hw : b + c ≤ w) :
    ∃ M : (Mold.unary (b+c)).Mat (.unary b), M.Local s.zone 0 ∧
      ∀ x ∈ s.zone, Low x (0 - c * L)
        (entries (E.jetMat F {p} w P b - M.comp (E.jetMat F {p} w Q (b+c)))) := by
  have le : b ≤ b + c := le_add_of_nonneg_right hc
  choose M hF hs he using fun D => RowContact.prefix_approx E hP hQ hp
    (Finset.mem_singleton_self p) s.lift (size_le (le.trans hw) D) (size_le hw D)
  change (Mold.unary (b+c)).Mat (.unary b) at M
  obtain ⟨hm, hM⟩ := local_of_one (s := s) (M := M)
    (Eventually.of_forall fun D i j => ⟨hF D i j, hs D i j⟩)
  refine ⟨M, hM, low_zone (ent_sub based_mat (hm.mmul based_mat)) ?_⟩
  apply low_of_limit (g := fun D => -L * ((usize (b+c) D + 1 - usize b D : ℕ) : ℝ)) _
  · filter_upwards with D
    rw [forall_mem_entries]
    exact he D
  · have ht := (((size_limit (hb.trans le)).add (tendsto_dsq.const_div_atTop 1)).sub
      (size_limit hb)).const_mul (-L)
    rw [add_zero, add_sub_cancel_left, neg_mul, mul_comm _ c] at ht
    rw [zero_sub]
    refine ht.congr fun D => ?_
    rw [Nat.cast_sub ((size_le le D).trans (Nat.le_succ _)), Nat.cast_succ,
      ← add_div, ← sub_div, ← mul_div_assoc]

theorem contact [JetRowThm]
    (hp : E.Good p) (hP : P ∈ E.rational F) (hQ : Q ∈ E.rational F) (hc : 0 ≤ c) :
    W.part s.zone ((v).red (c*L) A) (bud W t w p (c*L) Q (b+c)) ≤
      bud W t w p (c*L) P b := by
  have hd := mul_nonneg hc (E.contact_nonneg s.lift (P-Q))
  rcases le_total b 0 with hb|hb
  · rw [bud_full _ _ hd hb]
    exact W.part_le_full ..
  rcases le_total w (b+c) with hw|hw
  · rw [bud_bot _ _ hd hw, W.part_bot]
    exact bot_le
  rw [bud_ker W t hp hd hQ hw, bud_ker W t hp hd hP
    ((le_add_of_nonneg_right hc).trans hw), Coh.part]
  obtain ⟨M, hM, hk⟩ := contact_mat s hp hP hQ hb hc hw
  rwₒ [Arr.map_le_iff_le_comap, ← ker_comp, project_seedling _ _ hd,
    W.patch_congr hd (local_mat.shrink le_top) hk,
    ← post_seedling _ _ hd hM]
  exact ker_le_ker_comp ..
end

end OAI.NumberTheory.BSD.RADCOM.JetProof
