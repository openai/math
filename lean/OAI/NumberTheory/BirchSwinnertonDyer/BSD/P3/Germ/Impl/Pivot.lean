module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Germ.Impl.Open
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.PV.Germs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Precision.Lattice
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.ExactPair
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.FilteredEntropy
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.InfBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.FiniteRank

/-!
# Curvature and the pivot on germs

Diagrams at exponential precision:
```
   asJet   → (f)  asJet
     ↓              ↑
     K       →     box    →   M
```
The vertical maps are isomorphisms on germs. On the right, this
is simply that truncation error is tiny on restriction. On the left,
it's a combination of this and the small-cost lift from matching.

For a local arc we still use the same germ functor on diagrams
indexed by the global set of charts. This is harmless: on charts
outside the domain we take `K=0`; the downward vertical arrow
(`tooth` on charts, `polyD` on germs) uses only charts within the
domain, as does the calculation of length.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Germ.Impl
open _root_.CategoryTheory CategoryTheory Limits Vol Precision SharedCat TopologicalSpace ArcCat PV

variable {S : Probe} [S.Saturated] {U : Opens ℂ}
  {P Q : Idx} {A B : ArcCat U S}
  (i : Index) (f : A ⟶ B)

@[instance_reducible] def boxD (B : ArcCat U S) : Idx ⥤ (i.site S).RAb where
  obj _ := (asFunctor i).obj (box B.base)
  map {P Q} _ := (asFunctor i).map (move P Q B.base)
  map_id := by simp
  map_comp g h := by rw [← Functor.map_comp, move_trans (into_of_le g.le) (into_of_le h.le)]

@[instance_reducible] def KD : Idx ⥤ (i.site S).RAb where
  obj P := (asFunctor i).obj (K P f).obj
  map h := (asFunctor i).map (kmove f (into_of_le h.le))
  map_id := by simp
  map_comp _ _ := by rw [← Functor.map_comp, kmove_trans]

@[instance_reducible] def MD : Idx ⥤ (i.site S).RAb where
  obj P := (asFunctor i).obj (M P f)
  map h := (asFunctor i).map (mmove f (into_of_le h.le))
  map_id := by simp
  map_comp _ _ := by rw [← Functor.map_comp, mmove_trans]

lemma boxD_map (B : ArcCat U S) (h : P ⟶ Q) :
    (boxD i B).map h = (asFunctor i).map (move P Q B.base) := rfl

lemma KD_map (h : P ⟶ Q) :
    (KD i f).map h = (asFunctor i).map (kmove f (into_of_le h.le)) := rfl

lemma MD_map (h : P ⟶ Q) :
    (MD i f).map h = (asFunctor i).map (mmove f (into_of_le h.le)) := rfl

def inc : KD i f ⟶ boxD i B where
  app P := (asFunctor i).map (K P f).ι
  naturality _ _ _ := by rw [KD_map, boxD_map, ← Functor.map_comp, kmove_ι, Functor.map_comp]

def proj : boxD i B ⟶ MD i f where
  app P := (asFunctor i).map (K P f).π
  naturality _ _ _ := by rw [MD_map, boxD_map, ← Functor.map_comp, ← Functor.map_comp, π_mmove]

lemma inc_app (P : Idx) : (inc i f).app P = (asFunctor i).map (K P f).ι := rfl
lemma proj_app (P : Idx) : (proj i f).app P = (asFunctor i).map (K P f).π := rfl

variable (D : Disk)

lemma ses :
    IsSES ((Germs D).map (inc i f)) ((Germs D).map (proj i f)) := by
  apply IsSES.map
  apply IsSES.of_app
  intro P
  rw [inc_app, proj_app]
  refine ⟨⟨by simp [← Functor.map_comp], ?_⟩, by infer_instance, by infer_instance⟩
  exact (ShortComplex.exact_iff_image_eq_kernel _).mpr (kernel_map_π ..).symm

def cutD (B : ArcCat U S) : boxD i B ⟶ (diagram i).obj (Entire.of B.base) where
  app P := asMap i (good_cut P _)
  naturality := by
    refine Idx.cases_hom (by simp) ?_
    intro _ _ s
    rw [boxD_map, diagram_obj_map _ _ s, jumpJet_app, asFunctor_map, ← asMap_comp, ← asMap_comp]
    exact (asMap_eq (tiny_cut s.1 _)).symm

abbrev jetD (A : ArcCat U S) := (diagram i).obj (Entire.of A.base)

def tooth (P : Idx) : (jetD i A).obj P ⟶ (KD i f).obj P := asMap i (good_polyK P f)

lemma cutD_app (B : ArcCat U S) (P : Idx) :
    (cutD i B).app P = asMap i (good_cut P _) := rfl
lemma tooth_def (P : Idx) : tooth i f P = asMap i (good_polyK P f) := rfl

@[reassoc] lemma tooth_inc (P : Idx) :
    tooth i f P ≫ (inc i f).app P = asMap i (good_poly P f) := by
  rw [tooth_def, inc_app, asFunctor_map, ← asMap_comp]
  exact asMap_congr fun _ => polyK_ι ..

instance cut_iso (B : ArcCat U S) : IsIso ((Germs D).map (cutD i B)) := by
  apply Germs.iso_map
  intro P hp
  refine ⟨asMap i (good_enter P _) ≫ Germs.ι hp (boxD i B),?_,?_⟩
  · obtain ⟨Q,hq,s,-⟩ := Idx.exists_concentric hp
    rw [← Germs.w _ hp hq (homOfLE s.le), boxD_map, cutD_app, asFunctor_map,
      ← Category.assoc, ← Category.assoc]
    apply (· =≫ _)
    rw [Category.assoc, ← asMap_comp, ← asMap_comp]
    exact asMap_eq (tiny_trunc s.1 _)
  · rw [Category.assoc, Germs.ι_map, cutD_app, ← Category.assoc, ← asMap_comp]
    nth_rw 2 [← Category.id_comp (Germs.ι hp _)]
    apply (· =≫ _)
    refine Eq.trans ?_ (asMap_id i (X := fun N => JetObj (P.n N) B.base))
    exact asMap_congr fun _ => enter_cut ..

/-- Inclusion into the box and then truncation: mono on germs. -/
def toJet : KD i f ⟶ (diagram i).obj (Entire.of B.base) :=
  inc i f ≫ cutD i B

lemma toJet_app (P : Idx) : (toJet i f).app P =
    (asFunctor i).map (K P f).ι ≫ asMap i (good_cut P _) := rfl

instance : Mono ((Germs D).map (toJet i f)) := by
  have := (ses i f D).mono
  rw [toJet, Functor.map_comp]
  infer_instance

variable {D}

open Probe Probe.RAb in
/-- Local form of `Germs.iso_map`. The maps on stages need only be
compatible on the cofinal part (disk contained in U). -/
lemma iso_local {R : Probe} {J : Type} [SmallCategory J] [IsFiltered J]
    {F H : J ⥤ R.RAb} {C : Cocone F} {E : Cocone H}
    (hc : IsColimit C) (he : IsColimit E)
    (α : C.pt ⟶ E.pt) (a : ∀ P, F.obj P ⟶ H.obj P)
    (good : J → Prop)
    (up : ∀ {P Q}, (P ⟶ Q) → good P → good Q)
    (cof : ∀ P, ∃ Q, Nonempty (P ⟶ Q) ∧ good Q)
    (fac : ∀ P, good P → C.ι.app P ≫ α = a P ≫ E.ι.app P)
    (nat : ∀ P Q (s : P ⟶ Q), good P → a P ≫ H.map s = F.map s ≫ a Q)
    (h : ∀ P, good P → ∃ b, a P ≫ b = C.ι.app P ∧ b ≫ α = E.ι.app P) :
    IsIso α := by
  rw [isIso_iff_mono_and_epi]
  constructor
  · -- Good stages have no additional kernel on mapping out via α.
    have hk P (hp : good P) :
        kernelSubobject (C.ι.app P ≫ α) ≤ kernelSubobject (C.ι.app P) := by
      rw [fac P hp,kernel_comp_colimit he]
      refine iSup₂_le fun Q s => ?_
      obtain ⟨b,hb,-⟩ := h Q (up s hp)
      rw [nat P Q s hp, ← C.w s, ← hb, ← Category.assoc]
      exact kernelSubobject_comp_le ..
    rw [mono_iff]
    intro U x y e
    refine sub_eq_zero.mp (C.pt.sheaf.sep (((isFilteredColimit hc).surj (x-y)).mono ?_))
    rintro V g ⟨P,z,hz⟩
    obtain ⟨Q,⟨s⟩,hq⟩ := cof P
    rw [← C.w s,RAb.comp_apply] at hz
    have t := hk Q hq
    rw [←Subobject.part_le_iff, Subobject.part_kernel, Subobject.part_kernel] at t
    rw [← hz, PreAb.res_zero]
    apply t
    change α (C.ι.app Q (F.map s z)) = 0
    rw [hz, ← α.natural, α.app_sub,(show α x = α y from e),sub_self,PreAb.res_zero]
  · constructor
    intro Z f g e
    refine he.hom_ext fun P => ?_
    obtain ⟨Q,⟨s⟩,hq⟩ := cof P
    obtain ⟨b,-,hb⟩ := h Q hq
    rw [← E.w s, ← hb]
    simp [e]

@[reassoc] lemma tooth_steps (hp : Guard P f) (s : P.Steps Q) :
    tooth i f P ≫ (KD i f).map (homOfLE s.le) =
      (jetD i A).map (homOfLE s.le) ≫ tooth i f Q := by
  rw [tooth_def,tooth_def,KD_map,diagram_obj_map _ _ s,jumpJet_app,
    asFunctor_map,← asMap_comp,← asMap_comp]
  exact asMap_congr fun _ => polyK_kmove f hp _ (Idx.n_le s.le _)

@[reassoc] lemma tooth_cut (hp : Guard P f) :
    tooth i f P ≫ (inc i f).app P ≫ (cutD i B).app P =
      (chart i P hp.local_disk).map f := by
  rw [tooth_inc_assoc,cutD_app,chart_map,← asMap_comp]
  refine asMap_congr fun N => ?_
  rw [poly_cut_self]
  exact (arc_eq hp.local_disk hp.column N).symm

variable {f}

lemma poly_exists (hd : D.set ⊆ U) (hf : Column f) :
    ∃ α : (Germs D).obj (jetD i A) ⟶ (Germs D).obj (KD i f),
      ∀ P (a : Idx.Over P D), P.disk.set ⊆ U →
        Germs.ι a _ ≫ α = tooth i f P ≫ Germs.ι a _ := by
  refine extension i hd (fun P a _ => tooth i f P ≫ Germs.ι a _) ?_
  intro P Q a b hp hq s
  rw [← tooth_steps_assoc i f ⟨hp,hf⟩ s,Germs.w _ a b]

def polyD (hd : D.set ⊆ U) (hf : Column f) := (poly_exists i hd hf).choose

@[reassoc] lemma ι_polyD (hd : D.set ⊆ U) (hf : Column f)
    (a : Idx.Over P D) (hp : P.disk.set ⊆ U) :
    Germs.ι a _ ≫ polyD i hd hf = tooth i f P ≫ Germs.ι a _ :=
  (poly_exists i hd hf).choose_spec P a hp

lemma polyD_toJet (hd : D.set ⊆ U) (hf : Column f) :
    polyD i hd hf ≫ (Germs D).map (toJet i f) = (sheaf i D hd).map f := by
  refine glob_ext (A := A) i hd ?_
  intro P a hp
  rw [leg,ι_sheaf _ _ _ hp,ι_app, ι_polyD_assoc _ _ _ _ hp,Germs.ι_map,
    toJet,NatTrans.comp_app,Category.assoc,tooth_cut_assoc _ _ ⟨hp,hf⟩]
  rfl

namespace Fine

variable {g : A ⟶ B} (m : Fine g)
include m

/-- At regular center, lift back to jets at the same disk. -/
lemma undo (r : Reg g P) :
    ∃ u : (KD i g).obj P ⟶ (jetD i A).obj P,
      tooth i g P ≫ u = 𝟙 _ ∧
      u ≫ (chart i P r.subset).map g = (toJet i g).app P := by
  have hw : ∀ᶠ n in Filter.atTop, P.n n ≤ (P.k+1)*n := by
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    simpa [Idx.n,add_mul]
  refine ⟨asMap i (r.good_restore m.toReady (m.iter r) _ hw),?_,?_⟩
  · rw [tooth_def, ← asMap_comp]
    refine Eq.trans ?_ (asMap_id i (X := fun N => JetObj (P.n N) A.base))
    exact asMap_congr fun _ => by rw [Reg.restore, polyK_ι_assoc, r.poly_p_self]
  · rw [chart_map,toJet_app,asFunctor_map,← asMap_comp,← asMap_comp]
    exact asMap_congr fun _ => by
      rw [show aj P r.subset g _ = _ from arc_eq r.subset m.column _]
      simp [Reg.restore]

lemma factor (hd : D.set ⊆ U) (p : P.Over D) (hp : P.disk.set ⊆ U) :
    ∃ b, tooth i g P ≫ b = Germs.ι p _ ∧ b ≫ polyD i hd m.column = Germs.ι p _ := by
  obtain ⟨Q,r,q,s⟩ := m.regular_after p hp
  obtain ⟨u,h₁,h₂⟩ := m.undo i r
  refine ⟨(KD i g).map (homOfLE s.le) ≫ u ≫ Germs.ι q _, ?_, ?_⟩
  · rw [tooth_steps_assoc _ _ ⟨hp,m.column⟩ s, ← Category.assoc _ u, h₁, Category.id_comp, Germs.w _ p]
  · rw [← cancel_mono ((Germs D).map (toJet i g)), Category.assoc,
      polyD_toJet, Category.assoc, Category.assoc, ← ι_app, ι_sheaf _ _ _ r.subset,
      ← Category.assoc u, h₂, ι_app, ← Germs.ι_map,
      Germs.w_assoc _ p]

lemma poly_iso (hd : D.set ⊆ U) : IsIso (polyD i hd m.column) := by
  refine iso_local (Germs.isColimit D (jetD i A)) (Germs.isColimit D (KD i g))
    _ (fun P => tooth i g P.val) (fun P => P.val.disk.set ⊆ U)
    (fun s => (into_of_le s.le).subset.trans)
    ?_ (fun P => ι_polyD i hd m.column P.property) ?_ (fun P => m.factor i hd P.property)
  · intro P
    obtain ⟨R,a,h,s,-⟩ := common hd P.property P.property
    exact ⟨⟨R,a⟩,⟨homOfLE s.le⟩,h⟩
  · intro P Q s hp
    rcases Idx.le_iff.mp s.le with eq|s
    · obtain rfl : P = Q := Subtype.ext eq
      rw [show s = 𝟙 P from rfl]
      rw [CategoryTheory.Functor.map_id,CategoryTheory.Functor.map_id]
      exact (Category.comp_id _).trans (Category.id_comp _).symm
    · exact tooth_steps i g ⟨hp,m.column⟩ s

end Fine

variable (f D)

/-- Map realizing the cokernel. -/
def project : (Germs D).obj (jetD i B) ⟶ (Germs D).obj (MD i f) :=
  (inv ((Germs D).map (cutD i B)) : (Germs D).obj _ ⟶ _) ≫ (Germs D).map (proj i f)

@[reassoc] lemma cut_project :
    (Germs D).map (cutD i B) ≫ project i f D = (Germs D).map (proj i f) := by
  rw [project, IsIso.hom_inv_id_assoc]

namespace Fine

variable {D} {g : A ⟶ B} (m : Fine g)
include m

lemma ses_sheaf (hd : D.set ⊆ U) : IsSES ((sheaf i D hd).map g) (project i g D) := by
  have := m.poly_iso i hd
  refine (ses i g D).of_iso (asIso (polyD i hd m.column)).symm
    (asIso ((Germs D).map (cutD i B))) (Iso.refl _) ?_ ?_
  · simp [← polyD_toJet i hd m.column,toJet]
  · simp [cut_project]

open scoped ENNReal

omit m in
lemma length_sandwich {R : Probe} {J : Type} [SmallCategory J] [IsFiltered J]
    {F : J ⥤ R.RAb} {C : Cocone F} (hc : IsColimit C)
    (p : J) (he : ∀ {q} (s : p ⟶ q), Epi (F.map s))
    (hf : elen (F.obj p) ≠ ∞)
    {a : ℝ≥0∞} (hl : ∀ q, (p ⟶ q) → a ≤ elen (F.obj q)) :
    a ≤ elen C.pt ∧ elen C.pt ≤ elen (F.obj p) := by
  have := Probe.epi_leg_of_epi hc he
  refine ⟨?_, elen_le_of_epi (C.ι.app p)⟩
  have eq := Probe.erk_comp_colimit hc (𝟙 (F.obj p)) hf
  simp only [Category.id_comp] at eq
  refine le_trans ?_ (erk_of_epi (C.ι.app p)).le
  rw [eq]
  exact le_iInf₂ fun q s => by rw [erk_of_epi]; exact hl q s

open Metric MeasureTheory

lemma rank_lower (h : P.Over D) (hp : P.disk.set ⊆ U) :
    m.w D.set ≤ (M P g).rank := by
  obtain ⟨Q,r,a,s⟩ := m.regular_after h hp
  refine le_trans ?_ (rank_anti g (into_of_le s.le))
  rw [m.rank_open r]
  exact measure_mono (closedBall_subset_ball' (by rw [add_comm]; exact a.inside))

variable {C : Disk}
lemma rank_upper (hb : C.set ⊆ U) {t} (ht : m.w C.set < t) :
    ∃ P : Idx, P.Over C ∧ P.disk.set ⊆ U ∧ (M P g).rank < t := by
  have hm := m.mass.tendsto_ball_right C.nonneg hb
  obtain ⟨R,hR,hRs⟩ := enlarge_radius hb
  obtain ⟨D,h,hd,hdt⟩ : ∃ D : Disk, C.Inside D ∧ D.set ⊆ U ∧ m.w D.set < t := by
    obtain ⟨δ,hδ,hδ'⟩ := ((hm.eventually (gt_mem_nhds ht)).and
      (Ioc_mem_nhdsGT (sub_pos.mpr hR))).exists
    exact ⟨⟨C.c,δ + C.r,add_nonneg hδ'.1.le C.nonneg⟩, by simpa [Disk.Inside] using hδ'.1,
      (closedBall_subset_closedBall (le_sub_iff_add_le.mp hδ'.2)).trans hRs,hδ⟩
  obtain ⟨P,r,a,hi,-⟩ := m.exists_regular h hd 0
  refine ⟨P,a,r.subset,?_⟩
  rw [m.rank_open r]
  exact (measure_mono (ball_subset_closedBall.trans (Disk.le_iff_subset.mp hi.le))).trans_lt hdt

lemma length (hd : D.set ⊆ U) : elen ((Germs D).obj (MD i g)) = m.w D.set := by
  have e (P : Charts D) : elen ((Charts.incl D ⋙ MD i g).obj P) = (M P.val g).rank :=
    elen_obj i _
  have near {t} (ht : m.w D.set < t) :
      elen ((Germs D).obj (MD i g)) ∈ Set.Ico (m.w D.set) t := by
    obtain ⟨P,a,hp,h⟩ := m.rank_upper hd ht
    obtain ⟨lo,hi⟩ := length_sandwich (Germs.isColimit D (MD i g)) ⟨P,a⟩
      (fun s => by
        rw [Functor.comp_map, MD_map]
        exact epi_map i (m.finite hp) (dense_mmove ..))
      (by rw [e]; exact (m.finite hp).rank_ne_top) (a := m.w D.set)
      (fun Q s => by
        rw [e]
        exact m.rank_lower Q.property ((into_of_le s.le).subset.trans hp))
    rw [e] at hi
    exact ⟨lo,hi.trans_lt h⟩
  refine le_antisymm ?_ (near (lt_top_iff_ne_top.mpr ((m.mass.finite D.compact hd).ne))).1
  exact le_of_not_gt (fun h => (near h).2.false)

end Fine

lemma ι_project_sheaf {D : Disk} (hd : D.set ⊆ U)
    {E : ArcCat U S} {h : E ⟶ B} (hf : Column h) (a : P.Over D) (hp : P.disk.set ⊆ U) :
    Germs.ι a (jetD i E) ≫ (sheaf i D hd).map h ≫ project i f D =
      asMap i (good_poly P h) ≫ (asFunctor i).map (K P f).π ≫ Germs.ι a (MD i f) := by
  rw [← polyD_toJet _ _ hf,toJet,Functor.map_comp,Category.assoc,Category.assoc,
    cut_project, ι_polyD_assoc _ _ _ _ hp,
    Germs.ι_map_assoc,Germs.ι_map,proj_app,tooth_inc_assoc]

/-- Source change equipping f with the data used in the proof. -/
structure Lens (f : A ⟶ B) where
  Y : ArcCat U S
  e : Y ≅ A
  fine : Fine (e.hom ≫ f)

namespace Lens

variable {f D} (m : Lens f)

abbrev upstairs := m.e.hom ≫ f

lemma short (hd : D.set ⊆ U) :
    IsSES ((sheaf i D hd).map f) (project i m.upstairs D) := by
  refine (m.fine.ses_sheaf i hd).of_iso ((sheaf i D hd).mapIso m.e)
    (Iso.refl _) (Iso.refl _) ?_ ?_
  · simp
  · rw [Iso.refl_hom,Iso.refl_hom,Category.id_comp,Category.comp_id]

def comparison (hd : D.set ⊆ U) :
    cokernel ((sheaf i D hd).map f) ≅ (Germs D).obj (MD i m.upstairs) :=
  (cokernelIsCokernel _).coconePointUniqueUpToIso (m.short i hd).isCokernel

@[reassoc] lemma comparison_hom (hd : D.set ⊆ U) :
    cokernel.π _ ≫ (m.comparison i hd).hom = project i m.upstairs D :=
  cokernel.π_desc _ _ _

theorem pivot (hd : D.set ⊆ U) :
    Mono ((sheaf i D hd).map f) ∧
    elen (cokernel ((sheaf i D hd).map f)) = m.fine.w D.set :=
  ⟨(m.short i hd).mono,(elen_iso (m.comparison i hd)).trans (m.fine.length i hd)⟩

def toStage (P : Idx) :
    (Germs P.disk).obj (MD i m.upstairs) ⟶ (asFunctor i).obj (M P m.upstairs) :=
  Germs.desc (fun _ h => (asFunctor i).map (mmove _ (into_of_over h)))
    (by intros; rw [MD_map,← Functor.map_comp, mmove_trans])

/-- Restrict to asymptotic ordinary quotient for P. -/
def boundary (hp : P.disk.set ⊆ U) :
    cokernel ((sheaf i P.disk hp).map f) ⟶ (asFunctor i).obj (M P m.upstairs) :=
  (m.comparison i hp).hom ≫ m.toStage i P

instance (hp : P.disk.set ⊆ U) : Epi (m.boundary i hp) := by
  let R := Classical.arbitrary (Charts P.disk)
  obtain ⟨Q,a,h,-⟩ := common hp R.property R.property
  have : Epi (m.toStage i P) := by
    refine @epi_of_epi _ _ _ _ _ (Germs.ι a _) _ ?_
    rw [toStage,Germs.ι_desc]
    exact epi_map i (m.fine.finite h) (dense_mmove ..)
  rw [boundary]
  infer_instance

open Metric MeasureTheory
lemma kernel_boundary (hp : P.disk.set ⊆ U) (h : m.fine.d P.disk.c ≠ ⊥) :
    elen (kernel (m.boundary i hp)) = m.fine.w (sphere P.disk.c P.disk.r) := by
  have r := (m.fine.reg_iff hp).mpr h
  have t := elen_kernel_add_elen (m.boundary i hp)
  rw [elen_obj,m.fine.rank_open r,(m.pivot i hp).2] at t
  have fin := (measure_mono ball_subset_closedBall).trans_lt
    (m.fine.mass.finite (isCompact_closedBall ..) hp)
  rw [← ENNReal.add_left_inj fin.ne,t,← closedBall_sdiff_ball,
    ← measure_union Set.disjoint_sdiff_left measurableSet_ball,
    Set.sdiff_union_of_subset ball_subset_closedBall]
  rfl

end Lens
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Germ.Impl
