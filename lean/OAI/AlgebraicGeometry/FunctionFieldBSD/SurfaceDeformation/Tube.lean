module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceDeformation.Lift
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceDeformation.Principal
public import OAI.NumberTheory.Transcendence.Geo.Smooth.Affine

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory Limits OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD


namespace Deformation

open AffineSpace

abbrev Cylinder (K : Scheme.{0}) := 𝔸(Unit; K)
abbrev run (K : Scheme.{0}) := Cylinder K ↘ K
abbrev axis (K : Scheme.{0}) := raw K ()

variable {X S K Y Z : Scheme.{0}}

/-- Étale tubular neighbourhood. Identifies (Y, V(y)) with a trivial line
and zero section, étale locally along the whole bad fiber V(p). -/
def Tube (p : S.Raw) (s : Y ⟶ S) (y : Y.Raw) :=
  ∃ (K Z : Scheme) (k : K ⟶ S) (i : Z ⟶ Y) (j : Z ⟶ Cylinder K),
    i ≫ s = j ≫ run K ≫ k ∧ Associated (i.rawMap y) (j.rawMap (axis K)) ∧
    Single (s.rawMap p) i ∧ Single ((run K ≫ k).rawMap p) j ∧
    Etale i ∧ Etale j

namespace Cylinder

lemma ext {f g : X ⟶ Cylinder K} (w : f ≫ run K = g ≫ run K)
    (e : f.rawMap (axis K) = g.rawMap (axis K)) : f = g :=
  hom_ext_raw w (fun _ => e)

lemma reg (K : Scheme) : (1 : (Cylinder K).Line).Reg (axis K) :=
  fun _ => Scheme.regAt_𝒪 _ |>.mpr (regAt_raw ..)

lemma lift (f : X ⟶ K) {t} (h : (1 : X.Line).Reg t) :
    ∃ i, i ≫ run K = f ∧ i.rawMap (axis K) = t :=
  ⟨homOfRaw f (fun _ => t) (fun _ x _ => X.regAt_𝒪.mp (h x)),
    homOfRaw_over .., rawMap_homOfRaw ..⟩

end Cylinder

open Scheme.Hom

namespace Single

variable {j : Z ⟶ Y} {t : Y.Raw}

/-- The canonical lift over a bad-fiber hypersurface exhibits its Cartesian pull. -/
lemma square (h : Single t j) {b : X ⟶ Y} (z : b.rawMap t = 0) :
    ∃ a, IsPullback a (𝟙 X) j b := by
  obtain ⟨a,e,_⟩ := h b z
  refine ⟨a,.mk' (by rw [Category.id_comp]; exact e) ?_ ?_⟩
  · simp
  · intro W c d w
    refine ⟨d,(h (d ≫ b) (by rw [raw_comp,z,map_zero])).unique ?_ w, Category.comp_id _⟩
    rw [Category.assoc,e]

lemma shrink (h : Single t j) (U : Z.Opens)
    (hu : ∀ z, ¬ IsUnit (j.rawMap t z) → z ∈ U) :
    Single t (U.ι ≫ j) := by
  intro X b e
  obtain ⟨a,w,_⟩ := h b e
  have z : a.rawMap (j.rawMap t) = 0 := by rw [← raw_comp,w,e]
  obtain ⟨c,hc⟩ : ∃ c, c ≫ U.ι = a := by
    have le : Set.range a ⊆ Set.range U.ι := by
      rintro _ ⟨x,rfl⟩
      refine ⟨⟨_,hu _ (fun u => ?_)⟩,rfl⟩
      have : IsUnit (a.rawMap (j.rawMap t) x) := u.map (a.mapOs x)
      simp [z] at this
    exact ⟨_, IsOpenImmersion.lift_fac U.ι a le⟩
  refine ⟨c,?_,fun d hd => (cancel_mono U.ι).mp ?_⟩
  · dsimp only; rw [← Category.assoc,hc,w]
  · rw [hc]
    exact (h b e).unique ((Category.assoc ..).trans hd) w

lemma etaleAt (h : Single t j) [IsLocallyNoetherian Y]
    [IsLocallyNoetherian Z] [LocallyOfFinitePresentation j]
    {L : Y.Line} (ht : L.Reg t)
    (reg : ∀ x, IsRegular (j.rawMap t x)) (x) (hx : ¬ IsUnit (j.rawMap t x)) :
    j.EtaleAt x := by
  obtain ⟨B,b,hb⟩ := ht.exists_isHypersurface
  obtain ⟨a,sq⟩ := h.square hb.eq_zero
  obtain ⟨x,rfl⟩ := ((hb.pull sq.flip).mem_range_iff x).mpr hx
  exact etaleAt_of_principal hb sq x (reg _)

end Single

lemma tube_of_single {p : S.Raw} {L : S.Line} (hp : L.Reg p)
    {s : Y ⟶ S} {k : K ⟶ S} {i : Z ⟶ Y} {j : Z ⟶ Cylinder K}
    [IsLocallyNoetherian (Cylinder K)] [IsLocallyNoetherian Z]
    [LocallyOfFinitePresentation j]
    [Etale i] (hi : Single (s.rawMap p) i) (hj : Single ((run K ≫ k).rawMap p) j)
    (w : i ≫ s = j ≫ run K ≫ k)
    {y : Y.Raw} (e : Associated (i.rawMap y) (j.rawMap (axis K)))
    (reg : ∀ x, IsRegular (s.rawMap p x)) :
    Tube p s y := by
  let U : Z.Opens := ⟨{z | j.EtaleAt z}, isOpen_iff_mem_nhds.mpr
    (fun _ hz => EtaleAt.eventually hz)⟩
  have a : j.rawMap ((run K ≫ k).rawMap p) = i.rawMap (s.rawMap p) := by
    rw [← raw_comp, ← w, raw_comp]
  have hu := hj.etaleAt (hp.pull _) (by rw [a]; exact i.regular_rawMap_of_flat reg)
  refine ⟨K,U,k,U.ι ≫ i, U.ι ≫ j, by rw [Category.assoc,w,Category.assoc],
    by rw [raw_comp,raw_comp]; exact Associated.map _ e, hi.shrink U (a ▸ hu),
    hj.shrink U hu, inferInstance, ?_⟩
  exact etale_iff_forall_etaleAt.mpr fun x => (etaleAt _ x).comp x.prop

end Deformation
end OAI.AlgebraicGeometry.FunctionFieldBSD
