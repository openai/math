module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.CompactStage

/-!
# Cofinality of compact stages
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect
open _root_.CategoryTheory CategoryTheory Limits SharedCat P3.Stars

universe v

open scoped QuickProLimit
open Truss Category

namespace Valid

attribute [local instance_reducible] IP.const PIP.const

variable {p : Cfg} {C : Type*} [Category.{v} C] [Abelian C]
    {X : Raw p C} (x : Valid X) {i : Finset ℝ}


section
variable {Z : PIP C} {a : ℝ}

/-- A subtlety: step detection of finite-support tails only for inputs
themselves in IP, *not* for general pro inputs. -/
private lemma cutV (P : Panel C) (ip : Pro.const.essImage Z) (f : Z ⟶ P.V a)
    (c : ℝ)
    (test : ∀ (I : Slab) (i : a ≤ I.lo), I = ⟨a,c⟩ ∨ c ≤ I.lo → f ≫ P.vGet i = 0) :
    f = 0 := by
  obtain ⟨T,⟨e⟩⟩ := ip
  obtain ⟨g,h⟩ := Pro.const.map_surjective (e.hom ≫ f)
  have z (I : Slab) (i : a ≤ I.lo) (l : I = ⟨a,c⟩ ∨ c ≤ I.lo) : g ≫ P.E.get i = 0 := by
    apply Pro.const.map_injective
    rw [Functor.map_comp,h,Functor.map_zero,assoc]
    change _ ≫ f ≫ P.vGet i = _
    rw [test I i l, comp_zero]
  have zero : g = 0 := by
    apply P.E.cut_ext c
    · intro I i lo
      rw [zero_comp, ← P.E.get_proj le_rfl (show (⟨a,c⟩ : Slab) ≤ I from ⟨i,lo⟩),
        ← assoc,z _ _ (.inl rfl), zero_comp]
    · intro I i hi
      rw [zero_comp,z _ _ (.inr hi)]
  rw [← cancel_epi e.hom, ← h,zero,Functor.map_zero,comp_zero]

private lemma cutE (t : Scene) (ip : Pro.const.essImage Z) (f : Z ⟶ x.wE t a)
    (c : ℝ)
    (test : ∀ (I : Slab) (i : a ≤ I.lo), I = ⟨a,c⟩ ∨ c ≤ I.lo → f ≫ x.wES t i = 0) :
    f = 0 := by
  refine limit.hom_ext fun j ↦ ?_
  rw [zero_comp]
  refine cutV (x.panel (p.hand j)) ip _ c fun I i l ↦ ?_
  have e := congrArg (· ≫ limit.π (x.bStep t I) j) (test I i l)
  unfold wES at e
  rw [zero_comp,assoc,limMap_π,← assoc] at e
  exact e

end

section
variable [fl : Flooring p] (d : Tableau p i)

private lemma tiles (A : Plate) (m : d.u.root ∈ A.face)
    (low : d.D ≤ A.left d.u.root d.x ∨ d.x ≤ (A.slab d.u.root).lo) :
    Plate.Tiled
      (fun B ↦ d.D ≤ B ∨ d.mid ≤ B.slab d.u.root ∨ d.y ≤ (B.slab d.s.root).lo) A := by
  refine .cut m d.x ?_ (.cut (by exact m) d.y ?_ ?_)
  · rcases low with l | g
    · exact .leaf (.inl l)
    refine .dead fun h ↦ ?_
    have k := h d.u.root m
    rw [Plate.left,Plate.replace_slab_same] at k
    exact (not_lt_of_ge ((min_le_right _ _).trans g)) k
  · refine .leaf (.inr (.inl ?_))
    rw [Plate.left,Plate.replace_slab_same,Plate.right,Plate.replace_slab_same]
    exact ⟨le_max_right ..,min_le_right ..⟩
  · refine .leaf (.inr (.inr ?_))
    rw [d.us.root,Plate.right,Plate.replace_slab_same]
    exact le_max_right ..

/-- The mixed propagation step: addressing a demand, we can quiet
the whole demanded band even across plate activation and root change. -/
private lemma mute {Z : PIP C} (f : Z ⟶ x.G.diagram.obj i)
    (z : f ≫ x.wGG d.s d.face.ge ≫ x.gpc d = 0)
    (t : Scene) (ut : d.u ≤ t) (h : i ⊆ t.face)
    (A : Plate) (g : Gen t A)
    (low : d.D ≤ A.left d.u.root d.x ∨ d.x ≤ (A.slab d.u.root).lo) :
    f ≫ x.wSee t h (A.slab t.root) = 0 := by
  refine x.silence f t h A g (tiles d A (g.face.le (ut.1 d.u.root_mem)) low) ?_
  rintro B _ _ _ (l|m|p')
  · left
    unfold pl
    rw [← x.beamer.plate_act x.G l d.here.ge]
    have e := congrArg (· ≫ biprod.fst ≫ biprod.fst) z
    unfold gpc at e
    rw [zero_comp, assoc, assoc, biprod.lift_fst_assoc, biprod.lift_fst,
      ← assoc (x.wGG ..)] at e
    change f ≫ x.wSee d.s d.face.ge d.low ≫ x.lowMap d = 0 at e
    rw [wSee_lowMap] at e
    unfold pl at e
    rw [← assoc,e,zero_comp]
  · right
    refine ⟨d.u,d.face_u.ge,d.mid,ut,m,?_⟩
    have e := congrArg (· ≫ biprod.fst ≫ biprod.snd) z
    unfold gpc at e
    rw [zero_comp,assoc,assoc,biprod.lift_fst_assoc,biprod.lift_snd,wGG_trim_assoc] at e
    exact e
  · right
    refine ⟨d.s,d.face.ge,_,d.us.le.trans ut,le_rfl,?_⟩
    have e := congrArg (· ≫ biprod.snd ≫ x.wES d.s p') z
    rw [zero_comp,assoc,assoc,gpc_snd_assoc,wGE_S] at e
    exact e

private lemma kernel_ip : Pro.const.essImage (kernel (x.gpc d)) :=
  Pro.const.essImage.prop_of_isLimit (limit.isLimit _) (by
    rintro (_|_)
    · exact x.wG_ip ..
    · exact x.Pc_ip d)

/-- Every wide probe for which we're ample can be observed from this stage. -/
lemma ample (t : Scene) (h : i ⊆ t.face) (a : ℝ)
    (clear : Clear p.level t a) (ample : d.Ample t a) :
    ∃ k, x.pc d ≫ k = x.wProbe t h a clear := by
  obtain ⟨ut,c,-,A,g,eqn,low,up⟩ := ample
  have r := x.g_tests.regular.post Pro.const
  obtain ⟨k,hk⟩ : ∃ k, x.wGG d.s d.face.ge ≫ k = x.wGG t h :=
    project_refine x.G r d.face.ge (d.us.le.trans ut)
  have : Epi (x.wGG d.s d.face.ge) := project_epi x.G r _ d.face.symm
  have := x.gpc_epi d
  have := x.GR_epi i
  suffices z : kernel.ι (x.gpc d) ≫ k ≫ x.wGE t a = 0 by
    refine ⟨Abelian.epiDesc (x.gpc d) _ z,?_⟩
    rw [← cancel_epi (x.GR.app i),GR_pc_assoc,GR_wProbe,Abelian.comp_epiDesc,
      ← assoc,hk]
  refine x.cutE t (x.kernel_ip d) _ c fun I i' l ↦ ?_
  rw [assoc,assoc,wGE_S]
  -- Lift the kernel input to formal G after epimorphism.
  let f := pullback.snd (kernel.ι (x.gpc d)) (x.wGG d.s d.face.ge)
  have z : f ≫ x.wGG d.s d.face.ge ≫ x.gpc d = 0 := by
    unfold f
    rw [← pullback.condition_assoc,kernel.condition,comp_zero]
  rw [← cancel_epi (pullback.fst (kernel.ι (x.gpc d)) (x.wGG d.s d.face.ge)),
    pullback.condition_assoc,reassoc_of% hk,comp_zero]
  change f ≫ x.wSee t h I = 0
  rcases l with e | hi
  · rw [e,←eqn]
    exact x.mute d f z t ut h A g (.inl low)
  obtain ⟨B,b,rfl,high⟩ := (up.mono hi).plate
  exact x.mute d f z t ut h B b (.inr (high _ (b.face.le (ut.1 d.u.root_mem))))

private lemma plate_read (d : Tableau p i)
    (B : Plate) (a : B.Above p.level) (h : i ⊆ B.face) (le : d.D ≤ B) :
    ∃ k, x.pc d ≫ k = x.RA.app i ≫ x.cell B a h := by
  refine ⟨biprod.fst ≫ biprod.fst ≫ PIP.const.map (X.sight.act le),?_⟩
  rw [pc,biprod.lift_fst_assoc,biprod.lift_fst_assoc,assoc,x.cell_act le d.above a]

private lemma cover_factors (d e : Tableau p i) (h : d.Covers e) :
    ∃ k, x.pc d ≫ k = x.pc e := by
  obtain ⟨r,hr⟩ := x.plate_read d e.D e.above e.here.ge h.1
  obtain ⟨m,hm⟩ := x.ample d e.u e.face_u.ge _ e.mx h.2.1
  obtain ⟨t,ht⟩ := x.ample d e.s e.face.ge _ e.ty h.2.2
  refine ⟨biprod.lift (biprod.lift r (m ≫ x.wES e.u (I:=e.mid) le_rfl)) t,?_⟩
  conv_rhs => unfold pc
  refine biprod.hom_ext _ _ (biprod.hom_ext _ _ ?_ ?_) ?_
  all_goals simp only [assoc,biprod.lift_fst,biprod.lift_snd]
  · exact hr
  · rw [← assoc,hm]
  · exact ht

/-- At every face, the compact reading space is exactly the cofiltered-or-empty
limit of its compact stages. -/
lemma pc_reel (i) : IsReel (fun d : Tableau p i ↦ x.pc d) where
  epi := x.pc_epi
  factors {d e} h := by
    induction h with
    | refl => exact ⟨𝟙 _,comp_id _⟩
    | tail _ c IH =>
        obtain ⟨k,hk⟩ := IH
        obtain ⟨l,hl⟩ := x.cover_factors _ _ c
        exact ⟨k ≫ l,by rw [← assoc,hk,hl]⟩
  joint eqn := by
    obtain rfl | n := i.eq_empty_or_nonempty
    · exact x.R_empty.eq_of_tgt ..
    refine x.R_ext (x.roof_ext fun _ B a h ↦ ?_) fun s h a c ↦ ?_
    · obtain ⟨d,le⟩ := Tableau.hit_plate n B h a
      obtain ⟨k,hk⟩ := x.plate_read d B a h le
      rw [assoc,assoc,← hk,← assoc,eqn d,assoc]
    · obtain ⟨d,amp⟩ := Tableau.hit_probe n s h a c
      obtain ⟨k,hk⟩ := x.ample d s h a c amp
      let j : p.Crew s := ⟨s,s.property,Trim.refl _⟩
      have e : x.wProbe s h a c ≫ limit.π _ j = x.probe s h a c := x.wProbe_π ..
      rw [← e,← hk,assoc (x.pc d), ← assoc,eqn d,assoc]

end

end Valid
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect
