module
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Pred
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Count
public import Mathlib.AlgebraicGeometry.AlgClosed.Basic

/-!
Images and fiber products. Geometric points on étale charts.
-/

set_option autoImplicit false
@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open AlgebraicGeometry CategoryTheory

namespace BSD.Moon

open Land

variable {P X Y Z : Land}

open Limits

variable {f : X ⟶ Y}

theorem Ft.pb (hf : Ft f) (g : Z ⟶ Y) :
    ∃ (P : Land) (a : P ⟶ X) (b : P ⟶ Z), PB a b f g := by
  refine ⟨Z.over (pullback.snd f.scm g.scm), arrow (pullback.fst f.scm g.scm),
    arrow (pullback.snd f.scm g.scm), PB.of_scm ?_⟩
  rw [arrow_scm, arrow_scm]
  exact IsPullback.of_hasPullback _ _

theorem Et.common (hf : Et f) (g : Z ⟶ Y) {x : X.Pt} {z : Z.Pt}
    (h : f x = g z) :
    ∃ (W : Land) (p : W ⟶ X) (q : W ⟶ Z) (w : W.Pt),
      Et q ∧ p ≫ f = q ≫ g ∧ p w = x ∧ q w = z := by
  obtain ⟨W,p,q,hp⟩ := hf.ft.pb g
  obtain ⟨w,H⟩ := hp.exists_pt x z h
  exact ⟨_,_,_,_,hf.bc hp,hp.w,H⟩

/-- A closed point over the center lifts to a geometric point over it. -/
theorem Ft.exists_over_center {c : Color} {f : X ⟶ spec (Ω c)} (hf : Ft f)
    (x : X.scm) (hx : IsClosed {x}) : ∃ z : X.Pt, f z = center c ∧ z.top = x := by
  let p : spec (Ω c) ⟶ X := arrow (pointOfClosedPoint f.scm x hx)
  refine ⟨p (center c), ?_, ?_⟩
  · have : p ≫ f = 𝟙 _ := by
      apply arrow_ext
      unfold p
      rw [comp_scm, id_scm, arrow_scm]
      exact pointOfClosedPoint_comp _ _ _
    rw [← comp_apply, this, id_apply]
  · unfold p
    rw [apply_top, arrow_scm]
    exact pointOfClosedPoint_apply _ _ _ _

theorem Ft.mem_range (hf : Ft f) (y : Y.Pt) :
    y ∈ Set.range f ↔ y.top ∈ Set.range f.scm := by
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨x.top, (apply_top _ _).symm⟩
  · rintro ⟨x,hx⟩
    obtain ⟨P,a,b,hp⟩ := hf.pb y.asArrow
    obtain ⟨p,_⟩ := Scheme.exists_preimage_of_isPullback hp.scm x
      (IsLocalRing.closedPoint _) hx
    obtain ⟨t,-,ht⟩ := isClosed_univ.exists_closed_singleton ⟨p,trivial⟩
    obtain ⟨z,hz,_⟩ := (hf.bc hp).exists_over_center t ht
    refine ⟨a z, ?_⟩
    rw [hp.apply, hz, asArrow_center]

theorem Et.locus (hf : Et f) : ∃ U : Y.scm.Opens, Set.range f = {y | y.top ∈ U} :=
  ⟨⟨_, f.scm.isOpenMap.isOpen_range⟩, Set.ext hf.ft.mem_range⟩

open TopologicalSpace

theorem Cl.locus (hf : Cl f) :
    ∃ U : Closeds Y.scm, Set.range f = {y | y.top ∈ U} :=
  ⟨⟨_, f.scm.isClosedEmbedding.isClosed_range⟩, Set.ext hf.ft.mem_range⟩

namespace Land

variable (X)

@[instance_reducible] def cut (U : X.scm.Opens) : Land := X.over U.ι

def ι (U : X.scm.Opens) : X.cut U ⟶ X :=
  arrow U.ι

@[simp] theorem ι_scm (U : X.scm.Opens) : (X.ι U).scm = U.ι := arrow_scm _

instance op_ι (U : X.scm.Opens) : Op (X.ι U) := by
  unfold Op
  rw [ι_scm]
  exact U.instIsOpenImmersionι

@[simp] theorem range_ι (U : X.scm.Opens) : Set.range (X.ι U) = {x | x.top ∈ U} := by
  ext x
  rw [(X.op_ι U).ft.mem_range, ι_scm]
  exact Set.ext_iff.mp (Scheme.Opens.range_ι U) x.top

open Scheme.IdealSheafData in
theorem closed (U : Closeds X.scm) :
    ∃ (Z : Land) (i : Z ⟶ X), Cl i ∧ Set.range i = {x | x.top ∈ U} := by
  let j := (vanishingIdeal U).subschemeι
  let i : X.over j ⟶ X := arrow j
  have hi : Cl i := by unfold Cl i; rw [arrow_scm]; infer_instance
  refine ⟨_, i, hi, ?_⟩
  ext x
  rw [hi.ft.mem_range]
  unfold i j
  rw [arrow_scm]
  exact Set.ext_iff.mp ((range_subschemeι (vanishingIdeal U)).trans
    (coe_support_vanishingIdeal U)) x.top

end Land

theorem Et.complement (hf : Et f) :
    ∃ (Z : Land) (i : Z ⟶ Y), Cl i ∧ Set.range i = (Set.range f)ᶜ := by
  obtain ⟨U,hU⟩ := hf.locus
  rw [hU]
  exact Y.closed ⟨_, U.isOpen.isClosed_compl⟩

theorem Op.complement (hf : Op f) :
    ∃ (Z : Land) (i : Z ⟶ Y), Cl i ∧ Set.range i = (Set.range f)ᶜ :=
  hf.et.complement

theorem Cl.complement (hf : Cl f) :
    ∃ (Z : Land) (i : Z ⟶ Y), Op i ∧ Set.range i = (Set.range f)ᶜ := by
  obtain ⟨U,hU⟩ := hf.locus
  rw [hU]
  let V : Y.scm.Opens := ⟨_, U.isClosed.isOpen_compl⟩
  exact ⟨_, Y.ι V, Y.op_ι _, Y.range_ι _⟩

theorem range_subset_scm {g : Z ⟶ Y} (h : Set.range g ⊆ Set.range f) :
    Set.range g.scm ⊆ Set.range f.scm := by
  rintro _ ⟨z,rfl⟩
  obtain ⟨z,rfl⟩ := Z.top_surjective z
  obtain ⟨x,hx⟩ := h ⟨z,rfl⟩
  exact ⟨x.top, by rw [← apply_top, hx, apply_top]⟩

theorem Op.lift (hf : Op f) (g : Z ⟶ Y) (h : Set.range g ⊆ Set.range f) :
    ∃ k : Z ⟶ X, k ≫ f = g := by
  refine ⟨arrow (IsOpenImmersion.lift _ _ (range_subset_scm h)), arrow_ext ?_⟩
  rw [comp_scm, arrow_scm, IsOpenImmersion.lift_fac]

theorem surjective_scm (h : Function.Surjective f) : Function.Surjective f.scm := by
  intro y
  obtain ⟨y,rfl⟩ := Y.top_surjective y
  obtain ⟨x,rfl⟩ := h y
  exact ⟨x.top,(apply_top _ _).symm⟩

theorem Op.isIso (hf : Op f) (h : Function.Surjective f) : IsIso f := by
  rw [isIso_iff_scm, isIso_iff_isOpenImmersion_and_surjective]
  exact ⟨hf, ⟨surjective_scm h⟩⟩

theorem PB.mem_range {a : P ⟶ X} {b : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (h : PB a b f g) (y : Y.Pt) : y ∈ Set.range b ↔ g y ∈ Set.range f := by
  constructor
  · rintro ⟨p,rfl⟩
    exact ⟨a p,h.apply p⟩
  · rintro ⟨x,e⟩
    obtain ⟨p,_,hp⟩ := h.exists_pt x y e
    exact ⟨_,hp⟩

section Equalizer

variable {a b : Z ⟶ X}


private lemma equalizer_pb {C : Type*} [Category* C] {X Y Z : C} {f : X ⟶ Y}
    {a b : Z ⟶ X} (w : a ≫ f = b ≫ f) [HasEqualizer a b] [HasPullback f f] :
    IsPullback (equalizer.ι a b ≫ a) (equalizer.ι a b)
      (pullback.diagonal f) (pullback.lift a b w) := by
  apply IsPullback.mk'
  · apply pullback.hom_ext <;> simp
    exact equalizer.condition _ _
  · exact fun _ _ _ _ h => (cancel_mono _).mp h
  · intro T x z h
    have ha := congrArg (· ≫ pullback.fst f f) h
    have hb := congrArg (· ≫ pullback.snd f f) h
    simp at ha hb
    refine ⟨equalizer.lift z (ha.symm.trans hb), ?_, equalizer.lift_ι _ _⟩
    rw [← Category.assoc, equalizer.lift_ι, ← ha]

private lemma equalizer_lift (Q : MorphismProperty Scheme)
    (h : ∀ ⦃V : Scheme.{0}⦄ (j : V ⟶ Z.scm), Q j →
      LocallyOfFiniteType j ∧ QuasiCompact j)
    (hq : Q (equalizer.ι a.scm b.scm)) :
    ∃ (V : Land) (j : V ⟶ Z), Q j.scm ∧ j ≫ a = j ≫ b ∧
      Set.range j = {z | a z = b z} := by
  obtain ⟨_,_⟩ := h _ hq
  let V := Z.over (equalizer.ι a.scm b.scm)
  let j : V ⟶ Z := arrow (equalizer.ι a.scm b.scm)
  have eq : j.scm = equalizer.ι a.scm b.scm := arrow_scm _
  have w : j ≫ a = j ≫ b := by
    apply arrow_ext
    rw [comp_scm, comp_scm, eq, equalizer.condition]
  refine ⟨V,j,eq.symm ▸ hq,w,?_⟩
  ext z
  constructor
  · rintro ⟨x,rfl⟩
    change a (j x) = b (j x)
    rw [← comp_apply, ← comp_apply, w]
  · rcases z with ⟨c,z⟩
    intro (e : Pt.mk c (z ≫ a) = Pt.mk c (z ≫ b))
    have k := scm_sq (show z ≫ a = z ≫ b by injection e)
    let l : spec (Ω c) ⟶ V := arrow (equalizer.lift _ k)
    refine ⟨⟨c,l⟩, congrArg (Pt.mk c) (show l ≫ j = z from arrow_ext ?_)⟩
    unfold l
    rw [comp_scm, arrow_scm, eq]
    exact equalizer.lift_ι _ _

theorem Et.equalizer (hf : Et f) (w : a ≫ f = b ≫ f) :
    ∃ (V : Land) (j : V ⟶ Z), Op j ∧ j ≫ a = j ≫ b ∧
      Set.range j = {z | a z = b z} := by
  apply equalizer_lift (@IsOpenImmersion)
  · intro V j h
    exact ⟨inferInstance, inferInstance⟩
  · exact MorphismProperty.of_isPullback (P := @IsOpenImmersion)
      (equalizer_pb (scm_sq w)) (by infer_instance)

theorem Et.eq_locus (hf : Et f) (w : a ≫ f = b ≫ f) :
    ∃ U : Z.scm.Opens, ∀ z : Z.Pt, a z = b z ↔ z.top ∈ U := by
  obtain ⟨V,j,hj,-,r⟩ := hf.equalizer w
  obtain ⟨U,hU⟩ := hj.et.locus
  exact ⟨U, Set.ext_iff.mp (r.symm.trans hU)⟩

theorem SepMap.equalizer (hf : SepMap f) (w : a ≫ f = b ≫ f) :
    ∃ (V : Land) (j : V ⟶ Z), Cl j ∧ j ≫ a = j ≫ b ∧
      Set.range j = {z | a z = b z} := by
  apply equalizer_lift (@IsClosedImmersion)
  · intro V j h
    exact ⟨inferInstance, inferInstance⟩
  · exact MorphismProperty.of_isPullback (P := @IsClosedImmersion)
      (equalizer_pb (scm_sq w)) (by infer_instance)

theorem SepMap.eq_locus (hf : SepMap f) (w : a ≫ f = b ≫ f) :
    ∃ U : Closeds Z.scm, ∀ z : Z.Pt, a z = b z ↔ z.top ∈ U := by
  obtain ⟨V,j,hj,-,r⟩ := hf.equalizer w
  obtain ⟨U,hU⟩ := hj.locus
  exact ⟨U, Set.ext_iff.mp (r.symm.trans hU)⟩

theorem Et.equal (hf : Et f) (w : a ≫ f = b ≫ f) {z : Z.Pt} (hz : a z = b z) :
    ∃ (V : Land) (j : V ⟶ Z) (v : V.Pt), Et j ∧ j ≫ a = j ≫ b ∧ j v = z := by
  obtain ⟨V,j,hj,h,r⟩ := hf.equalizer w
  have : z ∈ Set.range j := r.symm ▸ (show z ∈ {z | a z = b z} from hz)
  obtain ⟨v,hv⟩ := this
  exact ⟨V,j,v,hj.et,h,hv⟩

end Equalizer

end BSD.Moon

end OAI.NumberTheory.BirchSwinnertonDyer
