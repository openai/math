module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bundles.ALimit.Exact
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Carries
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bundles.ALimit.Receipt.Attain
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Shift

/-!
# Arithmetic category limit: depths
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bundles.ALimit

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open SharedCat P2.H
open _root_.CategoryTheory CategoryTheory Limits MonoidalCategory
open Filter Topology

universe v
variable {I : Type v} {A : I → Arith.{v}} {u : Ultrafilter I}

variable {d e : ∀ i, Depth (A i)}

/-- Costs bounded along the ultrafilter. -/
def CostBound (u : Ultrafilter I) (d : ∀ i, Depth (A i)) : Prop :=
  ∃ M, ∀ᶠ i in u, (d i).cost ≤ M

lemma CostBound.of_tendsto {a : ℝ} (h : Tendsto (fun i => (d i).cost) u (𝓝 a)) :
    CostBound u d :=
  ⟨a + 1, h.eventually (ge_mem_nhds (lt_add_one _))⟩

lemma CostBound.zero : CostBound (A := A) u (fun _ => 0) :=
  ⟨0, by simp⟩

lemma CostBound.add (hd : CostBound u d) (he : CostBound u e) :
    CostBound u (fun i => d i + e i) := by
  obtain ⟨m,h⟩ := hd
  obtain ⟨n,k⟩ := he
  refine ⟨m+n, ?_⟩
  filter_upwards [h,k] with i hi ki
  rw [Depth.cost_add]
  exact add_le_add hi ki

lemma CostBound.mono (he : CostBound u e) (h : ∀ᶠ i in u, d i ≤ e i) :
    CostBound u d := by
  obtain ⟨n,k⟩ := he
  exact ⟨n, (h.and k).mono fun _ h => (Depth.cost_mono h.1).trans h.2⟩

namespace CostBound

section
variable {B : Arith} (D : Depth B)

private def linverse : B.C := D.functor.objPreimage (𝟙_ B.C)

private def linverseIso : linverse D ⊗ D.obj ≅ 𝟙_ B.C :=
  D.functor.objObjPreimageIso (𝟙_ B.C)

private lemma mass_linverse : mass (linverse D) = 1 := by
  rw [← D.mass_tensor_obj, mass_iso (linverseIso D), mass_unit]

private lemma linverse_bundle : Bundle (linverse D) := by
  have b := Bundle.of_mono (linverseIso D).hom inferInstance
  refine bundle_iff_hom.mpr fun X hX f => D.functor.map_injective ?_
  rw [D.functor.map_zero]
  have h : Torsion (X ⊗ D.obj) := by rw [← mass_eq_zero, D.mass_tensor_obj]; exact mass_eq_zero.mpr hX
  exact b.eq_zero_of_torsion h _

attribute [local instance] linverse_bundle

private def downIso : (D.down (linverse D) : B.C) ≅ 𝟙_ _ :=
  (asIso (D.lift (linverse D))).symm ≪≫ linverseIso D

private lemma linverse_h0 {m : ℝ} (h : D.cost ≤ m) :
    H0 (linverse D) (-m) = 0 := by
  rw [← add_sub_cancel_right (-m) D.cost, ← D.H0_down (linverse D), H0_iso (downIso D), H0_neutral,
    max_eq_right (show -m + D.cost ≤ 0 by linarith), zero_mul]

private lemma linverse_h1 : H1 (linverse D) 0 = 0 := by
  rw [← sub_self D.cost, ← D.H1_down (linverse D), H1_iso (downIso D), H1_neutral _ D.cost_nonneg]
  exact (sub_self _).symm

private lemma obj_h0 : H0 D.obj 0 = 0 := by
  rw [Depth.obj, ← D.down_unit, D.H0_down (𝟙_ _), H0_neutral,
    max_eq_right (sub_nonpos.mpr D.cost_nonneg), zero_mul]

private lemma obj_h1 {m : ℝ} (h : D.cost ≤ m) : H1 D.obj m = 0 := by
  rw [Depth.obj, ← D.down_unit, D.H1_down (𝟙_ _), H1_neutral _ (sub_nonneg.mpr h)]

end

/-- Depth line family. -/
@[instance_reducible] def line (hd : CostBound u d) : Fam A u where
  rep i := (d i).obj
  bundle _ := inferInstance
  bound := ⟨1, .of_forall fun _ => (Depth.mass_obj _).le⟩
  h0 := .of_zero 0 (by simp [obj_h0])
  h1 := by
    obtain ⟨m,h⟩ := hd
    exact .of_zero m (tendsto_const_nhds.congr' (h.mono fun i hi => (obj_h1 (d i) hi).symm))

private def dual (hd : CostBound u d) : Fam A u where
  rep i := linverse (d i)
  bundle _ := linverse_bundle _
  bound := ⟨1, .of_forall fun _ => (mass_linverse _).le⟩
  h0 := by
    obtain ⟨m,h⟩ := hd
    exact .of_zero (-m) (tendsto_const_nhds.congr' (h.mono fun i hi => (linverse_h0 (d i) hi).symm))
  h1 := .of_zero 0 (by simp [linverse_h1])

variable [∀ i, FrameCompat (A i)]

lemma has_dual (hd : CostBound u d) :
    ∃ L : Fam A u, Nonempty (L ⊗ hd.line ≅ 𝟙_ _) :=
  ⟨hd.dual, ⟨Fam.iso _ _ (fun i => linverseIso (d i))⟩⟩

@[instance_reducible] def inc (hd : CostBound u d) :
    hd.line ⟶ 𝟙_ _ := ⟨fun i => (d i).ι⟩

/-- Transition at a family of depths. -/
@[instance_reducible] def tr (hd : CostBound u d) (X : Fam A u) :
    X ⊗ hd.line ⟶ X := X ◁ hd.inc ≫ (ρ_ X).hom

lemma tr_rep (hd : CostBound u d) (X : Fam A u) (i) :
    (hd.tr X).rep i = (d i).tr (X.rep i) := rfl

end CostBound

namespace Receipt

section
variable {B : Arith} {X L : B.C}

private lemma equiv (e : L ⊗ X ≅ 𝟙_ _) :
    (tensorRight X).IsEquivalence := by
  let eq {L X : B.C} (i : L ⊗ X ≅ 𝟙_ _) :
      tensorRight L ⋙ tensorRight X ≅ 𝟭 _ :=
    (tensorRightTensor _ _).symm ≪≫ (tensoringRight _).mapIso i ≪≫ rightUnitorNatIso _
  exact .mk' _ (eq (β_ _ _ ≪≫ e)).symm (eq e)

private lemma depth_of (f : X ⟶ 𝟙_ _) [Mono f] [IsIso (B.η.map f)]
    (e : L ⊗ X ≅ 𝟙_ _) :
    ∃ D : Depth B, ∃ a : D.obj ≅ X, a.hom ≫ f = D.ι := by
  let i := Subobject.underlyingIso f
  let D : Depth B := {
    sub := Subobject.mk f
    isEquivalence := equiv (whiskerLeftIso _ i ≪≫ e)
    full := by rw [← Subobject.underlyingIso_hom_comp_eq_mk, Functor.map_comp]; infer_instance }
  exact ⟨D, i, Subobject.underlyingIso_hom_comp_eq_mk _⟩

end

open Functor.Monoidal

variable [CountablyIncomplete u] [∀ i, FrameCompat (A i)] (r : Receipt A u)

lemma depth_exists (hd : CostBound u d) :
    ∃ D : Depth r.arith, ∃ a : D.obj ≅ r.F.obj hd.line,
      a.hom ≫ r.F.map hd.inc ≫ (εIso r.F).inv = D.ι := by
  obtain ⟨L,⟨e⟩⟩ := hd.has_dual
  have := r.mono_map hd.inc (.of_forall fun i => inferInstanceAs (Mono (d i).ι))
  have := r.isIso_generic_map hd.inc (.of_forall fun i => (d i).full)
  have : IsIso (r.arith.η.map (r.F.map hd.inc ≫ (εIso r.F).inv)) := by
    rw [Functor.map_comp]
    infer_instance
  exact depth_of _ (μIso r.F L hd.line ≪≫ r.F.mapIso e ≪≫ (εIso r.F).symm)

open scoped Classical in
/-- Limiting depth (for bounded cost; zero otherwise). -/
def depth (d : ∀ i, Depth (A i)) : Depth r.arith :=
  if hd : CostBound u d then (r.depth_exists hd).choose else 0

lemma depth_line (hd : CostBound u d) :
    ∃ a : (r.depth d).obj ≅ r.F.obj hd.line,
      a.hom ≫ r.F.map hd.inc ≫ (εIso r.F).inv = (r.depth d).ι := by
  rw [depth, _root_.dite_eq_left hd]
  exact (r.depth_exists hd).choose_spec

lemma tendsto_cost (hd : CostBound u d) :
    Tendsto (fun i => (d i).cost) u (𝓝 (r.depth d).cost) := by
  obtain ⟨a, -⟩ := r.depth_line hd
  rw [Depth.cost, deg_iso a]
  exact (r.tendsto_deg hd.line).neg

variable (X Y : Fam A u)

lemma depth_tr (hd : CostBound u d) :
    ∃ a : r.F.obj X ⊗ (r.depth d).obj ≅ r.F.obj (X ⊗ hd.line),
      a.hom ≫ r.F.map (hd.tr X) = (r.depth d).tr (r.F.obj X) := by
  obtain ⟨a,ha⟩ := r.depth_line hd
  refine ⟨whiskerLeftIso _ a ≪≫ μIso r.F X hd.line, ?_⟩
  rw [Iso.trans_hom, whiskerLeftIso_hom, μIso_hom, Category.assoc, CostBound.tr,
    Functor.map_comp, ← Functor.LaxMonoidal.μ_natural_right_assoc, map_rightUnitor,
    μ_δ_assoc, ← whiskerLeft_comp_assoc, ← whiskerLeft_comp_assoc, Depth.tr, ← ha,
    Category.assoc, εIso_inv]

lemma carries (hd : CostBound u d) (he : CostBound u e)
    (f : ∀ i, GenHom (X.rep i) (Y.rep i))
    (h : ∀ᶠ i in u, Carries (d i) (e i) (f i)) :
    Carries (r.depth d) (r.depth e) (r.arrow X Y f) := by
  classical
  let g : X ⊗ hd.line ⟶ Y ⊗ he.line :=
    ⟨fun i => if hi : Carries (d i) (e i) (f i) then hi.choose else 0⟩
  obtain ⟨x,hx⟩ := r.depth_tr X hd
  obtain ⟨y,hy⟩ := r.depth_tr Y he
  refine ⟨x.hom ≫ r.F.map g ≫ y.inv, ?_⟩
  rw [← hx, ← hy, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc,
    ← r.F.map_comp, Functor.map_comp, r.arith.η.map_comp, Category.assoc,
    generic_map_arrow, generic_map_arrow, arrow_comp]
  refine congrArg _ (r.arrow_congr _ _ ?_)
  filter_upwards [h] with i hi
  rw [Fam.comp_rep, CostBound.tr_rep, CostBound.tr_rep]
  simpa only [g, _root_.dite_eq_left hi] using hi.choose_spec

lemma Realizes.onSub {r : Receipt A u} {X : Fam A u} {S s}
    (hs : r.Realizes X S s) (hd : CostBound u d) :
    r.Realizes X (fun i => (d i).onSub (S i)) ((r.depth d).onSub s) := by
  obtain ⟨Y,f,hf,rfl⟩ := hs
  obtain ⟨a,ha⟩ := r.depth_tr Y hd
  refine ⟨_, hd.tr Y ≫ f, ?_, ?_⟩
  · filter_upwards [hf] with i ⟨_,h⟩
    rw [← h, Depth.onSub_image]
    exact ⟨inferInstanceAs (Mono ((d i).tr (Y.rep i) ≫ f.rep i)),rfl⟩
  · rw [Depth.onSub_image, ← ha, Category.assoc, Subobject.image_comp_epi,
      ← r.F.map_comp]

lemma realizes_down (hd : CostBound u d) :
    r.Realizes X (fun i => (d i).down (X.rep i)) ((r.depth d).down (r.F.obj X)) := by
  simpa only [Depth.onSub_top] using (r.realizes_top X).onSub hd

@[simp] lemma depth_zero : r.depth (fun _ => 0) = 0 := by
  rw [← Depth.cost_eq_zero]
  exact tendsto_nhds_unique (r.tendsto_cost CostBound.zero) (by simp)

private lemma sub_eq (D : Depth r.arith) :
    D.sub = (D.down (r.F.obj (𝟙_ _))).push (εIso r.F).inv := by
  rw [D.push_down_of_epi, D.down_unit]

lemma depth_add (hd : CostBound u d) (he : CostBound u e) :
    r.depth (fun i => d i + e i) = r.depth d + r.depth e := by
  apply Depth.ext
  rw [sub_eq, sub_eq, Depth.add_down]
  exact congrArg _ ((r.realizes_down _ (hd.add he)).eq
    ((r.realizes_down _ hd).onSub he) (.of_forall fun _ => Depth.add_down ..))

private lemma down_anti {B : Arith} {D E : Depth B} (h : D ≤ E) (X : B.C) :
    E.down X ≤ D.down X := by
  simpa only [Depth.onSub_top] using Depth.onSub_anti h (⊤ : Subobject X)

lemma depth_le (he : CostBound u e) (h : ∀ᶠ i in u, d i ≤ e i) :
    r.depth d ≤ r.depth e := by
  rw [Depth.le_def, sub_eq, sub_eq]
  exact Subobject.push_mono _ ((r.realizes_down _ he).le
    (r.realizes_down _ (he.mono h)) (h.mono fun _ hi => down_anti hi _))

lemma depth_congr (h : ∀ᶠ i in u, d i = e i) :
    r.depth d = r.depth e := by
  have h₁ := h.mono fun _ hi => hi.le
  have h₂ := h.mono fun _ hi => hi.ge
  by_cases he : CostBound u e
  · exact (r.depth_le he h₁).antisymm (r.depth_le (he.mono h₁) h₂)
  · have hd : ¬ CostBound u d := fun hd => he (hd.mono h₂)
    simp [depth,hd,he]

lemma coprm (hd : CostBound u d) (he : CostBound u e)
    (h : ∀ᶠ i in u, (d i).Coprm (e i)) :
    (r.depth d).Coprm (r.depth e) := by
  let X := 𝟙_ (Fam A u)
  have a := ((r.realizes_down X (hd.add he)).inf_sup_of_lower
    (.of_forall fun _ => Depth.liftCut_down ..)
    (r.realizes_down X hd) (r.realizes_down X he)
    (.of_forall fun i => down_anti (le_add_of_nonneg_right (e i).nonneg) _)
    (.of_forall fun i => down_anti (le_add_of_nonneg_left (d i).nonneg) _)).2
  have b := a.eq (r.realizes_top X) (h.mono fun _ hi => hi.down_sup _)
  rw [Depth.Coprm, sub_eq, sub_eq, ← Subobject.push_sup, b, Subobject.push_top,
    Subobject.image_eq_top_iff]
  infer_instance

lemma depth_sum {ι : Type*} (s : Finset ι) (d : ι → ∀ i, Depth (A i))
    (h : ∀ j ∈ s, CostBound u (d j)) :
    CostBound u (fun i => ∑ j ∈ s, d j i) ∧
    r.depth (fun i => ∑ j ∈ s, d j i) = ∑ j ∈ s, r.depth (d j) := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty, depth_zero]
    exact ⟨CostBound.zero,trivial⟩
  | @insert j s hj ih =>
    have h₁ := h j (Finset.mem_insert_self ..)
    obtain ⟨h₂,h₃⟩ := ih (fun k hk => h k (Finset.mem_insert_of_mem hk))
    simp only [Finset.sum_insert hj]
    exact ⟨h₁.add h₂, (r.depth_add h₁ h₂).trans (by rw [h₃])⟩

end Receipt

/-! ## Specialization

For compatibility take recovering representatives: their saturations then
pass, so we get inclusion and conclude by sizes. The given representatives
have asymptotically the same specializations by Lipschitz continuity. -/

namespace Receipt

open Subobject

section
variable {B : Arith} {X Y : B.C} (D : Depth B)

private lemma down_le_pull (S : Subobject (D.red X)) :
    D.down X ≤ S.pull (D.π X) := by
  rw [← D.kernel_π, ← pull_bot]
  exact pull_mono _ bot_le

private lemma size_pull (S : Subobject (D.red X)) :
    size S = subdeg (S.pull (D.π X)) - subdeg (D.down X) := by
  have h := D.size_push_π (S.pull (D.π X))
  rwa [push_pull_of_epi, inf_of_le_right (down_le_pull D S)] at h

end

variable [CountablyIncomplete u] [∀ i, FrameCompat (A i)] (r : Receipt A u)
  (X : Fam A u)

/-- Realization on reductions. -/
def RealizesRed (d : ∀ i, Depth (A i)) (S : ∀ i, Subobject ((d i).red (X.rep i)))
    (s : Subobject ((r.depth d).red (r.F.obj X))) : Prop :=
  r.Realizes X (fun i => (S i).pull ((d i).π _)) (s.pull ((r.depth d).π _))

lemma exists_realizesRed (hd : CostBound u d)
    (S : ∀ i, Subobject ((d i).red (X.rep i))) :
    ∃ s, r.RealizesRed X d S s := by
  have low := Eventually.of_forall (f := (u : Filter I)) (fun i => down_le_pull (d i) (S i))
  have h := r.realizes_down X hd
  obtain ⟨t,ht⟩ := h.exists_ge (.of_forall fun _ => Depth.liftCut_down ..) low
  refine ⟨t.push ((r.depth d).π _), ?_⟩
  rwa [RealizesRed, pull_push, Depth.kernel_π, sup_eq_right.mpr (h.le ht low)]

private lemma hom_realizesRed (hd : CostBound u d) :
    ∃ l : BoundedLatticeHom (∀ i, Subobject ((d i).red (X.rep i)))
        (Subobject ((r.depth d).red (r.F.obj X))),
      ∀ S, r.RealizesRed X d S (l S) := by
  choose l hl using r.exists_realizesRed X hd
  unfold RealizesRed at hl
  have ops (S T) := inf_sup (hl S) (hl T) (hl (S ⊓ T)) (hl (S ⊔ T))
    (.of_forall fun _ => pull_inf ..) (.of_forall fun _ => pull_sup ..)
  have inj := pull_injective ((r.depth d).π (r.F.obj X))
  refine ⟨{
    toFun := l
    map_inf' := fun S T => inj ((ops S T).1.trans (pull_inf ..).symm)
    map_sup' := fun S T => inj ((ops S T).2.trans (pull_sup ..).symm)
    map_top' := inj ?_
    map_bot' := inj ?_
  }, hl⟩
  · rw [pull_top]
    exact (hl ⊤).eq (r.realizes_top X) (.of_forall fun _ => pull_top _)
  · rw [pull_bot, Depth.kernel_π]
    exact (hl ⊥).eq (r.realizes_down X hd)
      (.of_forall fun _ => (pull_bot _).trans (Depth.kernel_π ..))

section
variable {r X} {s : Subobject ((r.depth d).red (r.F.obj X))}

lemma RealizesRed.tendsto_size {S} (hs : r.RealizesRed X d S s) (hd : CostBound u d) :
    Tendsto (fun i => size (S i)) u (𝓝 (size s)) := by
  unfold RealizesRed at hs
  rw [size_pull _ s]
  exact (hs.tendsto_deg.sub (r.realizes_down X hd).tendsto_deg).congr
    (fun i => (size_pull _ (S i)).symm)

lemma RealizesRed.spec {P : ∀ i, Cut (X.rep i)}
    (hs : r.RealizesRed X d (fun i => (d i).spec (P i)) s)
    (hd : CostBound u d) (h : ∀ᶠ i in u, Rational (P i))
    (h' : Rational (r.cut X P)) :
    s = (r.depth d).spec (r.cut X P) := by
  have sz : size s = size ((r.depth d).spec (r.cut X P)) := by
    rw [Depth.size_spec _ h']
    apply tendsto_nhds_unique (hs.tendsto_size hd)
    exact ((r.tendsto_size X P).mul (r.tendsto_cost hd)).congr'
      (h.mono fun i hi => ((d i).size_spec hi).symm)
  suffices (r.depth d).spec (r.cut X P) ≤ s from (eq_of_le_of_size_le this sz.le).symm
  obtain ⟨Q,e,hQ,t⟩ := r.recover X _ h'
  rw [← e] at t ⊢
  let T (i) := (d i).spec (Q i) ⊔ (d i).spec (P i)
  obtain ⟨y, hy⟩ := r.exists_realizesRed X hd T
  have hle : s ≤ y := (pull_le_pull_iff ((r.depth d).π _)).mp
    (Realizes.le hs hy (.of_forall fun _ => pull_mono _ le_sup_right))
  have k := le_of_tendsto_of_tendsto ((hy.tendsto_size hd).sub (hs.tendsto_size hd))
    ((r.tendsto_dirDist X Q P).mul (r.tendsto_cost hd)) (by
      filter_upwards [hQ, h] with i q p
      simpa only [dirDist_eq_size_sup_sub] using (d i).dirDist_spec_le q p)
  rw [e, dirDist_self, zero_mul] at k
  rw [eq_of_le_of_size_le hle (sub_nonpos.mp k)]
  rw [Depth.spec, push_le_iff_le_pull]
  refine (sat_represented Q hQ t).1.le hy (.of_forall fun _ => ?_)
  exact push_le_iff_le_pull.mp le_sup_left

end

/-- A lattice map for passing words to the limit, compatible with specialization. -/
lemma specialize (hd : CostBound u d)
    (D : Depth r.arith) (hD : D = r.depth d) :
    ∃ l : BoundedLatticeHom (∀ i, Subobject ((d i).red (X.rep i)))
        (Subobject (D.red (r.F.obj X))),
      (∀ S, Tendsto (fun i => size (S i)) u (𝓝 (size (l S)))) ∧
      ∀ P : ∀ i, Cut (X.rep i), (∀ᶠ i in u, Rational (P i)) → Rational (r.cut X P) →
        l (fun i => (d i).spec (P i)) = D.spec (r.cut X P) := by
  subst D
  obtain ⟨l,hl⟩ := r.hom_realizesRed X hd
  exact ⟨l, fun S => (hl S).tendsto_size hd, fun _ => (hl _).spec hd⟩

end Receipt
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bundles.ALimit
