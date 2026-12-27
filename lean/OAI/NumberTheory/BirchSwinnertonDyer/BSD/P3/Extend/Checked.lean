module
import Mathlib.CategoryTheory.Limits.Preserves.Opposites
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.Opposite
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Extend.ExactTests
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Extend.Anchor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rect.NullKernel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rect.MultiDual
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rect.Port
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Seam.Module
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.TimeCell.CellsGeo
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rect.Cut
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Run
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pole.Flexible

/-!
# Strict anchor tests

Index the tests for a null seam increment by two ticks on a pair of axes
where the margin qualifies. The test arrow from a section is the joint
evaluation onto the respective lower slots ending at the two poles.
On obstructions use the opposite-category version, i.e. slots *above*
the two poles with map *into* the obstruction space. Apply the full
joint test criterion after testing at any arc (representable inputs
and outputs). We spell out how the criterion applies to the reflected
and unreflected lifting arguments in `Anchor`, using the geometry
of the margins.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P3.Extend
open P2 Rect Cross

attribute [local instance 2000] Preorder.smallCategory

section
variable {C : Type*} [Category* C]
  {I : Type}

structure Check (d : SeamTuple I Seam) where
  i : I
  j : I
  ne : i ≠ j
  x : Tick
  y : Tick
  qual : (d i j).Qual x y

namespace Check
variable {d e : SeamTuple I Seam}

def read (t : Check d) (a : I → Pole) : I → Arc Pole :=
  put t.j (put t.i (sections a) (Port.down (a t.i) t.x.nonneg).slot)
    (Port.down (a t.j) t.y.nonneg).slot

theorem eval (t : Check d) (a : I → Pole) : sections a ≤ t.read a :=
  (reads_down ..).joint (reads_down ..)

private theorem scaled {p : Profile} {x y : Tick} (h : p.Qual x y)
    (c : ℝ) (hc : 0 < c) :
    (c • p).Qual (x.scale c hc) (y.scale c hc) := by
  obtain ⟨ε,hε,m⟩ := h
  refine ⟨c*ε, mul_pos hc hε, fun u hu v hv => ?_⟩
  rw [Tick.scale_depth, Tick.scale_depth, Profile.thick_smul]
  rw [mul_left_comm u.R c, mul_left_comm v.R c, ← mul_add, ← mul_add]
  exact mul_le_mul_of_nonneg_left (m u hu v hv) hc.le

open Filter in
private theorem shrink {p : Profile} {x y : Tick} (h : p.Qual x y) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ (r • p).Qual x y := by
  obtain ⟨ε,hε,m⟩ := h
  let f (z : TimeAxis × TimeAxis) := z.1.R * x.depth + z.2.R * y.depth + ε
  have hc : Continuous f := by unfold f; fun_prop
  obtain ⟨B,hB⟩ := ((x.cell.isCompact_closure_set.prod y.cell.isCompact_closure_set).image hc).bddAbove
  have ex : ∃ r : ℝ, 0 < r ∧ r < 1 ∧ (1-r)*B < ε := by
    have a : ContinuousAt (fun r => (1-r)*B) (1:ℝ) := by fun_prop
    suffices h : ∀ᶠ r in nhdsWithin 1 (Set.Iio 1), 0 < r ∧ r < 1 ∧ (1-r)*B < ε from h.exists
    filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds zero_lt_one), self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (a (gt_mem_nhds (by simpa using hε)))] with r h k t
    exact ⟨h,k,t⟩
  obtain ⟨r,hr,h1,e⟩ := ex
  refine ⟨r,hr,h1,ε - (1-r)*B, sub_pos.mpr e, fun u hu v hv => ?_⟩
  have H : f (u,v) ≤ B := hB ⟨_, ⟨hu,hv⟩, rfl⟩
  rw [Profile.thick_smul]
  calc
    _ = f (u,v) - (1-r)*B := by unfold f; ring
    _ ≤ f (u,v) - (1-r)*f (u,v) := by gcongr
    _ = r * f (u,v) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (m u hu v hv) hr.le

theorem margin (t : Check d) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ((r • d) t.i t.j).Qual t.x t.y :=
  shrink t.qual

theorem transfer (t : Check d) {c : SeamTuple I Seam}
    (hq : (c t.i t.j).Qual t.x t.y)
    {J : Slope} {u v a b : I → Pole} (h : J.Match u v a b)
    (le : c ≤ J.lo • e) :
    ∃ s : Check e, arcMatch J u v (s.read a) (t.read b) := by
  have hm := Slope.match_pi.mp h
  have hn : J.lo⁻¹ • c ≤ e := (inv_smul_le_iff_of_pos J.pos).mpr le
  have p := inv_pos.mpr J.pos
  refine ⟨⟨t.i,t.j,t.ne,_,_,(scaled hq _ p).mono (hn t.i t.j)⟩, ?_⟩
  have low (k : I) (x : Tick) :
      (J.Match (u k) (v k)) (a k - (x.scale _ p).pole) (b k - x.pole) :=
    (hm k).lower (x.scale _ p).nonneg (by rw [Tick.scale_pole, smul_inv_smul₀ J.pos.ne'])
  intro k
  by_cases hmj : k = t.j
  · subst k
    simp only [read, put_self]
    exact ⟨low _ _,hm _⟩
  simp only [read, put_ne _ _ _ hmj]
  by_cases hmi : k = t.i
  · subst k
    simp only [put_self]
    exact ⟨low _ _,hm _⟩
  simp only [put_ne _ _ _ hmi]
  exact hm _

section Realization
open SharedCat

variable [Abelian C] {F G : Net (I → Arc Pole) C} {o : I → ℝ}

theorem kernel (t : Check d) (hg : ArcLaw o G) (a) :
    kernelSubobject (G.go (t.eval a)) =
      test (secsNet G) a t.i t.j t.x t.y :=
  hg.joint_down t.ne a _ _

theorem testKernel [SubobjectComplete C] {f : F ⟶ G}
    (hg : ArcLaw o G) (h : ImageLaw (secsNat f) d)
    (a) (mono : Mono (f.app (sections a))) :
    TestKernel (f.app (sections a)) (fun t : Check d => G.go (t.eval a)) := by
  rw [TestKernel.iff_sub]
  intro S
  have e : imageSubobject (f.app (sections a)) = seamKernel (secsNet G) a d := h a
  simp only [e, kernel _ hg]
  change Subobject ((secsNet G).obj a) at S
  change S ≤ seamKernel (secsNet G) a d ↔ _
  exact ⟨fun g t => le_pairKernel.mp (le_seamKernel.mp g _ _ t.ne) _ _ t.qual,
    fun g => le_seamKernel.mpr fun i j n => le_pairKernel.mpr fun x y q => g ⟨i,j,n,x,y,q⟩⟩

end Realization
end Check

/-! ## Systems with exact anchor tests -/

abbrev Sys (I : Type) (C : Type*) [Category* C] :=
  Net (NS I Seam) (Net (I → Arc Pole) C)

variable [Preadditive C]

/-- Check the null structure at a hom-input/output. -/
structure ChecksAt (A : Sys I C) (X : C) : Prop where
  direct {s t} (h : s ≤ t) (a) :
    ExactTests ((A.go h).app (sections a))
      (fun p : Check ((t : SeamTuple I Seam) - s.val) => (A.obj t).go (p.eval a)) X
  dual {s t} (h : s ≤ t) (a) :
    ExactTests ((dualNat 0 (A.go h)).app (sections a))
      (fun p : Check ((t : SeamTuple I Seam) - s.val) =>
        (dualNet 0 (A.obj s)).go (p.eval a)) (.op X)

def Checked (A : Sys I C) : Prop :=
  ∀ s x, ChecksAt A ((A.obj s).obj x)

variable {F : Twist I Pole Seam ⥤ C} (L : Layers F)

theorem sec_criterion (checked : Checked L.arc) : SecCriterion L L := by
  intro s t t' ht a b f test
  refine ((checked s (sections a)).direct ht b).lift f fun p => ?_
  obtain ⟨r,r0,r1,hq⟩ := p.margin
  refine test _ (p.eval b) r r0 r1 ?_
  intro K _ _ k h s' hs e
  obtain ⟨q,hq'⟩ := p.transfer hq h
    (e := (s' : SeamTuple I Seam) - s.val) (by
      rw [← e, smul_smul]
      exact smul_le_smul_of_nonneg_right k (sub_nonneg.mpr hs))
  exact ⟨_, q.eval a, hq', ((checked s (sections a)).direct hs a).vanish q⟩

private theorem rev_rel {J : Slope} {u v : Pole} {x y : Arc Pole}
    (h : Arc.Rel (J⁻¹.Match (-v) (-u)) y x) :
    Arc.Rel (J.Match u v) (x.rev 0) (y.rev 0) := by
  have e {a b : Pole} (k : J⁻¹.Match (-v) (-u) b a) : J.Match u v (0-a) (0-b) := by
    simpa using k.reflect
  cases x <;> cases y <;> try exact False.elim h
  · exact e h
  · exact ⟨e h.2, e h.1⟩
  · exact e h

theorem obs_criterion (checked : Checked L.arc) : ObsCriterion L L := by
  intro J s t hit u v a b
  have surj : Function.Surjective (fun x : I → Pole => 0 - x) := fun x =>
    ⟨-x, by simp⟩
  obtain ⟨a,rfl⟩ := surj a
  obtain ⟨b,rfl⟩ := surj b
  intro h f test
  have hr : J⁻¹.Match (-v) (-u) b a := by
    rw [Slope.match_pi]
    intro i
    simpa using (Slope.match_pi.mp h i).reflect
  have d := (checked t (obstructions.obj (0-b))).dual hit.left a
  have vanish := ((checked 0 (sections a)).dual hit.right b).vanish
  suffices ex : ∃ g, g ≫ ((dualNat 0 (L.arc.go hit.left)).app (sections a)) = f.op by
    obtain ⟨g,hg⟩ := ex
    exact ⟨g.unop, congrArg Quiver.Hom.unop hg⟩
  refine d.lift f.op fun p => ?_
  obtain ⟨q,k⟩ := p.transfer p.qual hr
    (e := (t : SeamTuple I Seam) - 0) (by
      change (s : SeamTuple I Seam) - 0 ≤ J.hi⁻¹ • _
      rw [sub_zero, sub_zero, le_inv_smul_iff_of_pos J.hi_pos]
      simpa using hit.seam _ J.hi_mem)
  have w := test _ _ (revAll_anti 0 (p.eval a)) (revAll_anti 0 (q.eval b))
    (fun i => rev_rel (k i)) (congrArg Quiver.Hom.unop (vanish q))
  exact congrArg Quiver.Hom.op w

/-- Basic arc laws; both increases split at their respective ends. -/
structure Healthy (A : Sys I C) : Prop where
  arc (s) : ArcLaw s.val.offset (A.obj s)
  sec {s t} (h : s ≤ t) (a) : IsSplitMono ((A.go h).app (sections a))
  obs {s t} (h : s ≤ t) (a) : IsSplitEpi ((A.go h).app (obstructions.obj a))

theorem Healthy.law (ok : Healthy L.arc) : L.Law :=
  fun s => ⟨_,ok.arc s⟩

theorem Healthy.epi (ok : Healthy L.arc) : L.EpiObs :=
  fun s h a => by
    have := ok.obs h a
    infer_instance

variable {D : Type*} [Category* D] [Preadditive D]

/-- Postcomposition of a curried diagram. -/
abbrev post {R S : Type*} [Category* R] [Category* S]
    (A : R ⥤ S ⥤ C) (F : C ⥤ D) : R ⥤ S ⥤ D :=
  A ⋙ (Functor.whiskeringRight _ _ _).obj F

variable {A B : Sys I C}

theorem Healthy.dual (ok : Healthy A) {s t} (h : s ≤ t) (a) :
    IsSplitMono ((dualNat 0 (A.go h)).app (sections a)) := by
  have := ok.obs h (0-a)
  change IsSplitMono (((A.go h).app (obstructions.obj (0-a))).op)
  infer_instance

theorem Healthy.post (ok : Healthy A) (F : C ⥤ D) [F.Additive] :
    Healthy (post A F) where
  arc s := (ok.arc s).post F
  sec h a := by
    have := ok.sec h a
    change IsSplitMono (F.map ((A.go h).app (sections a)))
    infer_instance
  obs h a := by
    have := ok.obs h a
    change IsSplitEpi (F.map ((A.go h).app (obstructions.obj a)))
    infer_instance

theorem Checked.map_full (chk : Checked A) (F : C ⥤ D)
    [F.Full] [F.Faithful] [F.PreservesZeroMorphisms] : Checked (post A F) :=
  fun _ _ =>
  { direct h a := ((chk _ _).direct h a).map_full F
    dual h a := ((chk _ _).dual h a).map_full F.op }

private def tile (e : A ≅ B) (s) (a) := (e.app s).app a

omit [Preadditive C] in
private theorem tile_inc (e : A ≅ B) {s t} (h : s ≤ t) (a) :
    (A.go h).app a ≫ (tile e t a).hom = (tile e s a).hom ≫ (B.go h).app a :=
  NatTrans.congr_app (e.hom.naturality (homOfLE h)) a

omit [Preadditive C] in
private theorem tile_go (e : A ≅ B) (s) {a b} (h : a ≤ b) :
    (A.obj s).go h ≫ (tile e s b).hom = (tile e s a).hom ≫ (B.obj s).go h :=
  (e.app s).hom.go_naturality h

theorem Checked.iso (e : A ≅ B) (chk : Checked B) : Checked A :=
  fun s a =>
  { direct h b :=
      ((chk s a).direct h b).iso (tile e _ _) (tile e _ _) (tile e _ _)
        (fun _ => tile e _ _) (tile_inc ..) (fun _ => tile_go ..)
    dual h b :=
      ((chk s a).dual h b).iso (tile e.symm _ _).op (tile e.symm _ _).op
        (tile e.symm _ _).op (fun _ => (tile e.symm _ _).op)
        (congrArg Quiver.Hom.op (tile_inc e.symm h _).symm)
        (fun _ => congrArg Quiver.Hom.op (tile_go e.symm _ _).symm) }

theorem Checked.reflect {J : Type*} (F : J → C ⥤ D)
    [∀ j, (F j).PreservesZeroMorphisms]
    (ok : Healthy A)
    (joint : ∀ s t a b (f g : (A.obj s).obj a ⟶ (A.obj t).obj b),
      (∀ j, (F j).map f = (F j).map g) → f = g)
    (chk : ∀ j, Checked (post A (F j))) : Checked A := by
  intro s a
  constructor
  · intro _ _ h b
    exact ExactTests.reflect F (fun j => (chk j s a).direct h b)
      (fun _ _ w => joint _ _ _ _ _ _ fun j => by rw [w,(F j).map_zero])
      (joint _ _ _ _) (ok.sec h b)
  · intro _ _ h b
    have op (j : J) : (F j).op.PreservesZeroMorphisms :=
      ⟨fun _ _ => congrArg Quiver.Hom.op ((F j).map_zero _ _)⟩
    apply ExactTests.reflect (fun j => (F j).op) (fun j => (chk j s a).dual h b)
      _ _ (ok.dual h b)
    · intro i g w
      apply Quiver.Hom.unop_inj
      exact joint _ _ _ _ _ _ fun j => by
        rw [unop_zero, (F j).map_zero]
        exact congrArg Quiver.Hom.unop (w j)
    · exact fun _ _ w => Quiver.Hom.unop_inj
        (joint _ _ _ _ _ _ fun j => congrArg Quiver.Hom.unop (w j))

theorem Checked.of_faithful (F : C ⥤ D) [F.PreservesZeroMorphisms] [F.Faithful]
    (ok : Healthy A) (chk : Checked (post A F)) : Checked A :=
  Checked.reflect (fun _ : Unit => F) ok
    (fun _ _ _ _ _ _ w => F.map_injective (w ())) (fun _ => chk)

end

variable {I : Type} {C D : Type*} [Category* C] [Category* D]
  [Abelian C] [Abelian D]

/-- Anchor criterion without restricting to tests on arcs. -/
structure AllChecks (A : Sys I C) : Prop where
  direct {s t} (h : s ≤ t) (a) :
    TestKernel ((A.go h).app (sections a))
      (fun p : Check (t.val - s.val) => (A.obj t).go (p.eval a))
  dual {s t} (h : s ≤ t) (a) :
    TestKernel ((dualNat 0 (A.go h)).app (sections a))
      (fun p : Check (t.val - s.val) =>
        (dualNet 0 (A.obj s)).go (p.eval a))

namespace AllChecks
variable {A : Sys I C}

theorem checked (chk : AllChecks A) : Checked A :=
  fun _ _ => ⟨fun h a => chk.direct h a _, fun h a => chk.dual h a _⟩


open SharedCat

theorem of_image [SubobjectComplete C] [SubobjectComplete Cᵒᵖ] (ok : Healthy A)
    (image : ∀ s t (h : s ≤ t),
      ImageLaw (secsNat (A.go h)) (t.val - s.val))
    (dual : ∀ s t (h : s ≤ t),
      ImageLaw (secsNat (dualNat 0 (A.go h))) (t.val - s.val)) :
    AllChecks A where
  direct h a := by
    have := ok.sec h a
    exact Check.testKernel (ok.arc _) (image _ _ h) a inferInstance
  dual h a := by
    have := ok.dual h a
    exact Check.testKernel ((ok.arc _).dual (map_zero _)) (dual _ _ h) a inferInstance

theorem map_sub (chk : AllChecks A) (ok : Healthy A) (F : C ⥤ D)
    [PreservesFiniteLimits F] [PreservesFiniteColimits F] [F.Faithful]
    (onto : ∀ X, Function.Surjective (Subobject.fmap (X := X) F)) :
    AllChecks (post A F) where
  direct h a := by
    have := ok.sec h a
    have e := (chk.direct h a).map_sub F (onto _)
    exact e
  dual h a := by
    have := ok.dual h a
    have := preservesFiniteLimits_op F
    have := preservesFiniteColimits_op F
    apply (chk.dual h a).map_sub F.op
    intro S
    obtain ⟨T,e⟩ := onto _ S.unopp
    exact ⟨T.opp, by rw [← Subobject.opp_fmap,e]; exact Subobject.opp_unopp S⟩

theorem map_complete [HasLimitsOfSize.{0,0} C] [HasColimitsOfSize.{0,0} C]
    [HasLimitsOfSize.{0,0} D] [HasColimitsOfSize.{0,0} D]
    (chk : AllChecks A) (ok : Healthy A) (F : C ⥤ D)
    [PreservesLimitsOfSize.{0,0} F] [PreservesColimitsOfSize.{0,0} F] :
    AllChecks (post A F) where
  direct h a := by
    have := ok.sec h a
    have e := (chk.direct h a).map_limits F
    exact e
  dual h a := by
    have := ok.dual h a
    have : PreservesLimitsOfSize.{0,0} F.op := preservesLimitsOfSize_op F
    have : PreservesColimitsOfSize.{0,0} F.op := preservesColimitsOfSize_op F
    exact (chk.dual h a).map_limits F.op

end AllChecks
end BSD.P3.Extend

end OAI.NumberTheory.BirchSwinnertonDyer
