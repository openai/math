module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.ArcBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.ChargeDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Gate
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SimpleScore.Spec
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.ChargePatch
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.Binary
import OAI.NumberTheory.BirchSwinnertonDyer.FMSubobject
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Coprm
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Saturation

/-!
# Local reduction lemmas

`Arc.spec` and `undoTag`: estimates on specializations at depth,
respectively from an arc estimate and from an absorption estimate.
-/

/-!
# An approximate opposite

Take a patch modification of a marker bundle `V` by a nonpositive generic charge
score `q`. Or more generally, an intersection of coprime patch modifications
including this patch. On the depth-`D` reduction of the modified bundle,
we produce an approximate opposite to the specialized charge. This means:
their sum has all values between 0 and `D`. The opposite is specified using
only the levels (grid) and the inclusion of modified into original marker.
This construction will allow us to undo charging.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

noncomputable section

universe u

open _root_.CategoryTheory CategoryTheory
open BSD.SharedCat BSD.P2 BSD.P2.H BSD.P2.SimpleScore

namespace BSD.FullSha.Undo

variable {A : Arith.{u}} {V : A.C}

/-- On the modified marker bundle, the depth score with selected levels
from the negatives of a grid for `q`. -/
def tail (v : Shift A) (B : Subobject V) (q : SimpleScore (Cut V)) : SimpleScore (Subobject (B : A.C)) :=
  atoms (insert 0 q.grid) (fun r => -r) (fun r => ((v (-r)).down V).pull B.arrow) <| by
    apply top_unique
    apply le_trans _ (Finset.le_sup (b := 0) (Finset.mem_insert_self ..))
    simp

lemma tail_le_iff {v : Shift A} {B : Subobject V} {q : SimpleScore (Cut V)}
    {l : ℝ} {U : Subobject (B : A.C)} :
    (tail v B q).level l ≤ U ↔
      ∀ r ∈ insert 0 q.grid, l ≤ -r → ((v (-r)).down V).pull B.arrow ≤ U :=
  level_atoms_le_iff

lemma tail_le (v : Shift A) (B : Subobject V) (q : SimpleScore (Cut V)) (l : ℝ) :
    (tail v B q).level l ≤ ((v l).down V).pull B.arrow :=
  tail_le_iff.mpr fun _ _ h =>
    Subobject.pull_mono _ (Depth.down_mono (v.monotone h) _)

open CategoryTheory.Limits

private lemma push_pull (B U : Subobject V) :
    (U.pull B.arrow).push B.arrow = B ⊓ U := by
  rw [Subobject.push_pull, imageSubobject_mono, Subobject.mk_arrow]

private lemma reduce_inf_bot {d : Depth A} {B U W : Subobject V}
    (h : (B ⊓ U) ⊓ (d.onSub B ⊔ W) ≤ d.onSub B) :
    (U.pull B.arrow).push (d.π _) ⊓ (W.pull B.arrow).push (d.π _) = ⊥ := by
  rw [← Subobject.push_inf_pull, Subobject.pull_push, Subobject.push_eq_bot_iff, d.kernel_π,
    ← Subobject.push_le_push_iff B.arrow, Subobject.push_inf, Subobject.push_sup, push_pull,
    push_pull]
  exact le_trans (inf_le_inf le_rfl (sup_le_sup le_rfl inf_le_right)) h

/-- Model for filling arguments at a given depth `d`: `B ≤ P`, with
a depth `e` independent from `d` bringing `P` inside `B`. -/
private lemma inter_onSub {d e : Depth A} {B P : Subobject V}
    (he : e.Coprm d) (hep : e.onSub P ≤ B) :
    B ⊓ d.onSub P ≤ d.onSub B := by
  rw [← he.onSub_sup (B ⊓ _)]
  refine sup_le (le_trans (e.onSub_mono inf_le_right) ?_) (d.onSub_mono inf_le_left)
  rw [← Depth.add_onSub, add_comm, Depth.add_onSub]
  exact d.onSub_mono hep

variable [Bundle V] {q : SimpleScore (Cut V)}

private lemma cut_patch (v : Shift A) (hq : q.Rational) (r : ℝ) :
    v.patch q ≤ v.patch q ⊓ H.sat (q.level r) ⊔ (v (-r)).down V := by
  rw [v.patch_le]
  intro t
  rcases le_total r t with h | h
  · refine le_sup_of_le_left (le_inf (v.onSub_le_patch ..)
      ((Depth.onSub_le ..).trans ((hq t).sat_mono (hq r) (q.antitone h))))
  · exact le_sup_of_le_right ((Depth.onSub_le_down ..).trans
      (Depth.down_mono (v.monotone (neg_le_neg h)) _))

private lemma upper_aux {L : Type*} [Lattice L] [IsModularLattice L]
    {T U W : L}
    (hc : T ≤ T ⊓ U ⊔ W) (hs : U ⊓ W ≤ T) :
    U ⊓ (T ⊔ W) ≤ T := by
  refine le_trans (inf_le_inf le_rfl (sup_le hc le_sup_right)) ?_
  rw [inf_comm, sup_inf_assoc_of_le _ inf_le_right, inf_comm W U]
  exact sup_le inf_le_left hs

private lemma patch_cap (v : Shift A) (hq : q.Rational) (r : ℝ) (d : Depth A) :
    H.sat (q.level r) ⊓ (d.onSub (v.patch q) ⊔ d.onSub ((v (-r)).down V))
      ≤ d.onSub (v.patch q) := by
  apply upper_aux
  · apply (d.onSub_mono (cut_patch v hq r)).trans
    rw [d.onSub_sup, d.onSub_inf]
    exact sup_le_sup (inf_le_inf le_rfl (d.onSub_le _)) le_rfl
  · rw [inf_comm, ← Depth.add_down, ← Depth.onSub_of_saturated _ _ (hq r).saturated,
      Depth.add_onSub]
    exact d.onSub_mono (v.onSub_le_patch q r)

variable {v : Shift A} {B : Subobject V}

private lemma upper (hq : q.Rational) (hq0 : q ≤ 0)
    {D : ℝ} (hD : 0 ≤ D) (hB : B ≤ v.patch q)
    {e : Depth A} (he : e.Coprm (v D)) (hep : e.onSub (v.patch q) ≤ B) :
    ((q.sat hq).pull B.arrow).push ((v D).π _) +
      (tail v B q).push ((v D).π _) ≤ SimpleScore.const D := by
  rw [SimpleScore.add_le_iff']
  intro r l
  rw [level_const]
  split_ifs with h
  · exact le_top
  rw [level_push, level_pull, level_sat, level_push]
  rcases le_or_gt r 0 with hr | hr
  · have hw : (v l).down V ≤ (v D).onSub ((v (-r)).down V) := by
      rw [← Depth.add_down, ← v.map_add (neg_nonneg.mpr hr) hD]
      exact Depth.down_mono (v.monotone (by linarith)) _
    apply le_trans (inf_le_inf le_rfl (Subobject.push_mono _ (tail_le ..)))
    rw [le_bot_iff]
    refine reduce_inf_bot (le_trans (le_inf (inf_le_left.trans inf_le_left) ?_)
      (inter_onSub he hep))
    exact le_trans (inf_le_inf inf_le_right (sup_le_sup (Depth.onSub_mono _ hB) hw))
      (patch_cap v hq r (v D))
  · have hr' := hq0 r
    rw [level_zero, _root_.ite_eq_right hr.not_ge, le_bot_iff] at hr'
    rw [hr', H.sat_bot, Subobject.pull_bot, Subobject.kernel_eq_bot_iff.mpr inferInstance]
    simp

omit [Bundle V] in
private lemma onSub_sup_le {ι : Type*} {s : Finset ι} {p : ι → Subobject V}
    {e : Depth A} {U : Subobject V} (h : ∀ i ∈ s, e.onSub (p i) ≤ U) :
    e.onSub (s.sup p) ≤ U := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s _ ih =>
    rw [Finset.sup_insert, e.onSub_sup]
    exact sup_le (h i (Finset.mem_insert_self ..))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

private lemma fills {d : Depth A} (hB : B ≤ v.patch q)
    {e : Depth A} (he : e.Coprm d) (hep : e.onSub (v.patch q) ≤ B)
    (T : Subobject (d.red (B : A.C)))
    (h : ∀ r ∈ q.grid,
      ((H.sat (q.level r)).pull B.arrow).push (d.π _) ⊓
      (((v (-r)).down V).pull B.arrow).push (d.π _) ≤ T) :
    T = ⊤ := by
  rw [eq_top_iff, ← Subobject.pull_le_pull_iff (d.π _), Subobject.pull_top,
    ← Subobject.push_le_push_iff B.arrow, Subobject.push_arrow_top]
  refine le_trans (he.onSub_sup B).ge (sup_le (le_trans (e.onSub_mono hB) ?_) ?_)
  · rw [v.patch_def]
    apply onSub_sup_le
    intro r hr
    have hbp := (e.onSub_mono (v.onSub_le_patch q r)).trans hep
    apply le_trans _ (Subobject.push_mono _ (Subobject.pull_mono _ (h r hr)))
    rw [Subobject.pull_inf, Subobject.push_inf]
    apply le_inf
    · apply le_trans _ (Subobject.push_mono _ (Subobject.le_pull_push ..))
      rw [push_pull]
      exact le_inf hbp ((e.onSub_le _).trans (Depth.onSub_le ..))
    · apply le_trans _ (Subobject.push_mono _ (Subobject.le_pull_push ..))
      rw [push_pull]
      exact le_inf hbp ((e.onSub_le _).trans (Depth.onSub_le_down ..))
  · have hker := Subobject.kernel_le_pull (d.π _) T
    rw [d.kernel_π] at hker
    exact Subobject.push_mono _ hker

private lemma lower (hq : q.Rational)
    {d : Depth A} (hB : B ≤ v.patch q)
    {e : Depth A} (he : e.Coprm d) (hep : e.onSub (v.patch q) ≤ B) :
    0 ≤ ((q.sat hq).pull B.arrow).push (d.π _) + (tail v B q).push (d.π _) := by
  rw [SimpleScore.zero_eq, const_le_iff]
  apply fills hB he hep
  intro r hr
  apply le_trans _ (inf_le_level_add (show (0 : ℝ) ≤ r + (-r) by simp))
  rw [level_push, level_pull, level_sat, level_push]
  exact inf_le_inf le_rfl (Subobject.push_mono _
    (tail_le_iff.mp le_rfl r (Finset.mem_insert_of_mem hr) le_rfl))

/-- On reducing the modified bundle, the specialized charge score and
the depth score approximately cancel, to within the reduction duration. -/
theorem tail_bound {ι : Type*} [Fintype ι] (R : Region A ι)
    (Q : ι → SimpleScore (Cut V)) (hB : B = R.modify Q)
    (i : ι) (hq : (Q i).Rational) (hq0 : Q i ≤ 0)
    {D : ℝ} (hD : 0 ≤ D) :
    (((Q i).sat hq).pull B.arrow).push ((R.shift i D).π _) +
      (tail (R.shift i) B (Q i)).push ((R.shift i D).π _) ∈
      Set.Icc 0 (SimpleScore.const D) := by
  subst B
  obtain ⟨e, he, hep⟩ := R.local_modify Q i
  have h := R.modify_le_patch Q i
  exact ⟨lower hq h (he D) hep, upper hq hq0 hD h (he D) hep⟩

private lemma inv_scale {L : Type*} [Lattice L] [BoundedOrder L]
    (f : SimpleScore L) {a : ℝ} (ha : 0 < a) : (f.scale a).scale a⁻¹ = f :=
  SimpleScore.ext fun _ => by
    rw [level_scale _ (inv_pos.mpr ha), level_scale _ ha, div_inv_eq_mul,
      mul_div_cancel_right₀ _ ha.ne']

theorem tail_scale_bound {ι : Type*} [Fintype ι] (R : Region A ι)
    (Q : ι → SimpleScore (Cut V)) {a : ℝ} (ha : 0 < a)
    (hB : B = R.modify (fun i => (Q i).scale a))
    (i : ι) (hq : (Q i).Rational) (hq0 : Q i ≤ 0)
    {D : ℝ} (hD : 0 ≤ D) :
    (((Q i).sat hq).pull B.arrow).push ((R.shift i D).π _) +
      ((tail (R.shift i) B ((Q i).scale a)).scale a⁻¹).push ((R.shift i D).π _) ∈
      Set.Icc 0 (SimpleScore.const (D / a)) := by
  have h := tail_bound R (fun i => (Q i).scale a) hB i (hq.scale a)
    ((scale_mono a hq0).trans (zero_scale _).le) hD
  rw [sat_scale hq, pull_scale, push_scale] at h
  have hl := scale_mono a⁻¹ h.1
  have hr := scale_mono a⁻¹ h.2
  rw [zero_scale, scale_add, inv_scale _ ha] at hl
  rw [scale_add, inv_scale _ ha, scale_const (inv_pos.mpr ha).le, ← div_eq_inv_mul] at hr
  rw [push_scale]
  exact ⟨hl,hr⟩

omit [Bundle V] in
private lemma tail_shape (v : Shift A) (B : Subobject V)
    (q : SimpleScore (Cut V)) (l : ℝ) :
    (tail v B q).level l = ⊥ ∨ ∃ d : Depth A, (tail v B q).level l = (d.down V).pull B.arrow := by
  let s := (insert 0 q.grid).filter (l ≤ - ·)
  by_cases hs : s.Nonempty
  · have hr := Finset.mem_filter.mp (s.max'_mem hs)
    refine Or.inr ⟨v (-s.max' hs), le_antisymm (tail_le_iff.mpr fun t ht hlt => ?_)
      (tail_le_iff.mp le_rfl _ hr.1 hr.2)⟩
    apply Subobject.pull_mono
    apply Depth.down_mono (v.monotone (neg_le_neg ?_))
    exact Finset.le_max' s t (Finset.mem_filter.mpr ⟨ht,hlt⟩)
  · exact Or.inl <| bot_unique (tail_le_iff.mpr fun t ht hlt =>
      (hs ⟨t,Finset.mem_filter.mpr ⟨ht,hlt⟩⟩).elim)

open CategoryTheory.MonoidalCategory

variable {M : A.C} [Bundle M]

omit [Bundle V] in
private lemma band_cyl (d : Depth A) :
    ((d.down V).pull B.arrow).tensor (⊤ : Subobject M) =
      (d.down (V ⊗ M)).pull (B.arrow ▷ M) := by
  rw [Subobject.tensor_top, Subobject.fmap_pull, ← d.kernel_π V,
    Subobject.fmap_kernel, ← d.kernel_π_whiskerRight V M]
  rfl

omit [Bundle V] in
/-- The depth score cylinder is invariant under any gate on the modified
marker compatible with one on the original. -/
theorem tail_cyl_move (a : ℝ) {F : Gate V M} {f : Gate (B : A.C) M}
    (h : Gate.Hom B.arrow f F) :
    (((tail v B q).scale a) ⊠ᵢ 0).move f = ((tail v B q).scale a) ⊠ᵢ 0 := by
  have h0 : ((tail v B q) ⊠ᵢ 0).move f = (tail v B q) ⊠ᵢ 0 := by
    ext l : 1
    rw [level_move, level_boxInt_zero]
    rcases tail_shape v B q l with hz | ⟨d,hd⟩
    · simp [hz]
    · rw [hd, band_cyl, Subobject.push_iso, ← Subobject.pull_comp,
        show f.inv ≫ B.arrow ▷ M = _ from h.symm, Subobject.pull_comp]
      rw [← Iso.symm_inv F.symm, ← Subobject.push_iso, d.push_down_of_epi]
  rw [← zero_scale a, ← scale_boxInt, move_scale, h0]

end BSD.FullSha.Undo
end
public section
noncomputable section

universe u

open _root_.CategoryTheory CategoryTheory CategoryTheory.MonoidalCategory
open BSD.SharedCat BSD.P2 BSD.P2.H BSD.P2.SimpleScore

namespace BSD.FullSha

variable {k : Knob} {A : Arith.{u}}

section

variable {R : A.C} [Bundle R] {f g : SimpleScore (Cut R)} (d : Depth A)
private def ri {X Y : A.C} (e : X ≅ Y) : d.red X ≅ d.red Y := d.R.mapIso e

private lemma spec_slide (hf : f.Rational) {R' : A.C} [Bundle R'] (e : R ≅ R') :
    (e ▶ₐ f).spec d (hf.slideIso e) = (f.spec d hf).move (ri d e) :=
  spec_slideIso d hf e

private lemma spec_eq (h : f = g) (hf : f.Rational) (hg : g.Rational) :
    f.spec d hf = g.spec d hg := by
  cases h; rfl

private lemma spec_unitor (hf : f.Rational) :
    f.spec d hf =
      ((0 ⊠ₐ f).spec d (rational_zero.tensor hf)).move (ri d (λ_ R)) := by
  rw [← spec_slide]
  exact spec_eq _ (tensor_leftUnit f).symm _ _

theorem spec_d₁_as_box (hf : f.Rational) (hg : g.Rational) :
    (f.spec d hf).d₁ (g.spec d hg) =
      ((0 : SimpleScore (Subobject (d.red (𝟙_ A.C)))).box f hf).d₁
        ((0 : SimpleScore (Subobject (d.red (𝟙_ A.C)))).box g hg) := by
  rw [spec_unitor d hf, spec_unitor d hg, d₁_move_torsion,
    ← d₁_move_torsion _ _ (d.redLeft _ R),
    spec_tensor_left d rational_zero hf, spec_tensor_left d rational_zero hg, spec_zero]

/-- Arc estimate on specializing generic scores. -/
theorem Arc.spec {s : Stage k} {v : Shift A} {κ : ℝ} (h : Arc s v κ f g)
    (hf : f.Rational) (hg : g.Rational) {D : ℝ} (hD : 0 < D) (hd : D ≤ 2 * κ) :
    (f.spec (v D) hf).d₁ (g.spec (v D) hg) ≤
      (v D).cost * (20 * s.arcErr + s.arcRate * D / κ) := by
  rw [spec_d₁_as_box]
  exact (h.rough hf hg hD hd ((v D).kills_red _) 0).trans_eq (by
    rw [Depth.deg_red, mass_unit, one_mul])

end

private lemma cancel {C : A.C} [Torsion C] (e : C ≅ C)
    (q y z : SimpleScore (Subobject C)) (hz : z.move e = z) :
    y.d₁ (y.move e) ≤ q.d₁ (q.move e) + 2 * y.d₁ (q + z) := by
  have h : (q + z).d₁ ((q + z).move e) ≤ q.d₁ (q.move e) := by
    rw [move_add, hz]
    exact d₁_add ..
  have hb := d₁_triangle y (q + z) (y.move e)
  have hc := d₁_triangle (q + z) ((q + z).move e) (y.move e)
  rw [d₁_move_torsion, d₁_comm (q + z) y] at hc
  linarith

variable {V B M : A.C} [Bundle B] [Bundle M]

/-- Absolute displacement contracts passing from a gate to its restriction
and then specializing. -/
theorem gate_restrict_d₁ (j : B ⟶ V) [Mono j]
    {f : Gate B M} {F : Gate V M} (h : Gate.Hom j f F)
    {Q : SimpleScore (Cut V)} {Y : SimpleScore (Cut M)}
    (hQ : Q.Rational) (hY : Y.Rational) (d : Depth A) :
    (((Q.pullCut j) ⊠ₐ Y).spec d ((hQ.pullCut j).tensor hY)).d₁
      ((f ▶ₐ (Q.pullCut j ⊠ₐ Y)).spec d (((hQ.pullCut j).tensor hY).slideIso f)) ≤
    d.cost * (Q ⊠ₐ Y).d₁ (F ▶ₐ (Q ⊠ₐ Y)) := by
  apply (d₁_spec_le ..).trans
  apply mul_le_mul_of_nonneg_left _ d.cost_nonneg
  have h0 : Q.pullCut j ⊠ₐ Y = (Q ⊠ₐ Y).pullCut (j ▷ M) := by
    have : Mono (j ⊗ₘ 𝟙 M) := by rw [tensorHom_id]; infer_instance
    have ht := pullCut_tensor_scores (k := Q) (l := Y) j (𝟙 M)
    rw [SimpleScore.pullCut_id] at ht
    rw [← ht]
    ext t : 1
    rw [level_pullCut, level_pullCut, tensorHom_id]
  have h1 : f ▶ₐ ((Q ⊠ₐ Y).pullCut (j ▷ M)) = (F ▶ₐ (Q ⊠ₐ Y)).pullCut (j ▷ M) := by
    rw [slideIso_eq_pull, slideIso_eq_pull]
    ext t : 1
    rw [level_pullCut, level_pullCut, level_pullCut, level_pullCut, ← H.pullCut_comp,
      ← H.pullCut_comp, show f.inv ≫ j ▷ M = j ▷ M ≫ F.inv from h.symm]
  rw [h0, h1]
  exact d₁_pull_le _ _ _

/-- Precise cost of approximately cancelling a charged cylinder. -/
theorem d₁_residual {Q : SimpleScore (Cut B)} {Y : SimpleScore (Cut M)}
    (hQ : Q.Rational) (hY : Y.Rational) (d : Depth A)
    (z : SimpleScore (Subobject B)) :
    ((Y.cylR B).spec d (hY.cylR B)).d₁
      ((Q ⊠ₐ Y).spec d (hQ.tensor hY) + (z ⊠ᵢ 0).reduce d) =
      mass M * SimpleScore.d₁ 0 (Q.spec d hQ + z.reduce d) := by
  rw [spec_eq d (zero_tensor B Y).symm _ (rational_zero.tensor hY),
    ← d₁_move_torsion _ _ (d.redLeft B M),
    spec_tensor_left d rational_zero hY, spec_zero, move_add,
    spec_tensor_left d hQ hY, reduce_boxInt_left,
    box_add_cyl, d₁_box_right]

omit [Bundle B] in
private lemma d₁_bot_le {x : SimpleScore (Subobject B)} [Torsion B] {c : ℝ}
    (h : x ∈ Set.Icc 0 (SimpleScore.const c)) :
    SimpleScore.d₁ 0 x ≤ c * deg B := by
  rw [d₁_trace, inf_eq_left.mpr h.1, sup_eq_right.mpr h.1, trace_zero, sub_zero]
  apply (trace_mono h.2).trans_eq
  rw [trace_const]
  change c * subdeg (⊤ : Subobject B) = _
  rw [subdeg_top]

/-- Comparing the charged displacement with uncharged displacement at depth,
assuming an approximately opposite integral flag `z` out of the new marker.
This estimate also works with a rank-deficient embedding. -/
theorem undoTag_aux (j : B ⟶ V) [Mono j]
    {f : Gate B M} {F : Gate V M} (h : Gate.Hom j f F)
    {Q : SimpleScore (Cut V)} {Y : SimpleScore (Cut M)}
    (hQ : Q.Rational) (hY : Y.Rational) (d : Depth A)
    (z : SimpleScore (Subobject B)) (hz : (z ⊠ᵢ 0).move f = z ⊠ᵢ 0)
    (c : ℝ)
    (ho : (Q.pullCut j).spec d (hQ.pullCut j) + z.reduce d ∈
      Set.Icc 0 (SimpleScore.const c)) :
    ((Y.cylR B).spec d (hY.cylR B)).d₁
      ((f ▶ₐ Y.cylR B).spec d ((hY.cylR B).slideIso f)) ≤
        d.cost * ((Q ⊠ₐ Y).d₁ (F ▶ₐ (Q ⊠ₐ Y)) + 2 * mass B * mass M * c) := by
  have hz' : ((z ⊠ᵢ 0).reduce d).move (ri d f) = (z ⊠ᵢ 0).reduce d :=
    (reduce_move d f).symm.trans (congrArg (reduce d) hz)
  rw [spec_slide d (hY.cylR _)]
  apply (cancel _ ((Q.pullCut j ⊠ₐ Y).spec d ((hQ.pullCut j).tensor hY)) _ _ hz').trans
  rw [← spec_slide, d₁_residual (hQ.pullCut j) hY, mul_add]
  refine add_le_add (gate_restrict_d₁ _ h hQ hY d) ?_
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (d₁_bot_le ho) (mass_nonneg M)) (by norm_num)).trans_eq ?_
  rw [Depth.deg_red]
  ring

/-- Undoing the tag. After the charged marker modification, the gate's effect
on the mask `Y` at depth `D` is bounded by its effect generically on the
score from that place's charge and `Y` together -- up to a relative error twice
`D/a`, where `a` is the modification strength. No bound on the score ranges or
on the number of steps is needed.

The gate only has to be defined both before and after modification. In particular,
this applies if it preserves the marker charges (see `Region.liftGate`). -/
theorem undoTag [Bundle V] (hV : mass V = 1) (hM : mass M = 1)
    {ι : Type*} [Fintype ι] (R : Region A ι)
    (Q : ι → SimpleScore (Cut V))
    {a : ℝ} (ha : 0 < a)
    {S : Subobject V} (hS : S = R.modify (fun i => (Q i).scale a))
    {f : Gate (S : A.C) M} {F : Gate V M} (h : Gate.Hom S.arrow f F)
    (i : ι) (hq : (Q i).Rational) (hq0 : Q i ≤ 0)
    {D : ℝ} (hD : 0 ≤ D)
    {Y : SimpleScore (Cut M)} (hY : Y.Rational) :
    let d := R.shift i D
    let X := (S : A.C)
    ((Y.cylR X).spec d (hY.cylR _)).d₁
      ((f ▶ₐ Y.cylR X).spec d ((hY.cylR _).slideIso f)) ≤
        d.cost * ((Q i ⊠ₐ Y).d₁ (F ▶ₐ (Q i ⊠ₐ Y)) + 2 * (D / a)) := by
  have hmass : mass (S : A.C) = 1 := by
    rw [← size_liftCut, hS, R.liftCut_modify, size_top, len_generic, hV]
  dsimp only
  refine (undoTag_aux S.arrow h hq hY (R.shift i D)
    ((Undo.tail (R.shift i) S ((Q i).scale a)).scale a⁻¹)
    (Undo.tail_cyl_move _ h) (D/a) ?_).trans_eq (by rw [hmass, hM, mul_one, mul_one])
  rw [SimpleScore.spec, sat_pullCut _ hq]
  exact Undo.tail_scale_bound R Q ha hS i hq hq0 hD

end BSD.FullSha

end
end
end OAI.NumberTheory.BirchSwinnertonDyer
