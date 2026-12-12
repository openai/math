import OAI.CategoryTheory.DG.DGModule.Extension

/-!
Extension of scalars on projectively cofibrant modules computes its left derived functor.
-/

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory OAI.Algebra.BigradedComplex BigradedDG

set_option backward.isDefEq.respectTransparency false

open Category

variable {A B C : DG.DGCat}

namespace DGModule

theorem preservesTrivialCof_push (f : A ⟶ B) : PreservesTrivialCof (push f) := by
  apply preservesTrivialCof_of_free (PreservesConnectedColimits.of_preserves _)
  intro x
  exact (DGModule.preservesTrivialCof_free (f.obj x)).iso
    ((freeAdj (f.obj x)).leftAdjointUniq ((freeAdj x).comp (pushPullAdj f)))

variable (f : A ⟶ B) {M : DGModule A}

/-- Unit at an `ProjectivelyCofibrant` module computes the derived unit. -/
theorem ProjectivelyCofibrant.universalArrow (h : ProjectivelyCofibrant M) :
    UniversalArrow (derivedRestrict f) (ho ((pushPullAdj f).unit.app M)) :=
  (preservesTrivialCof_push f).universalArrow (pushPullAdj f) (homotopical_pull f)
    ((free_iff _).mpr h)

/-- Test universal arrows via adjunction. -/
theorem ProjectivelyCofibrant.universalArrow_iff (h : ProjectivelyCofibrant M) {N : DGModule B}
    (k : M ⟶ restrict f N) :
    UniversalArrow (derivedRestrict f) (ho k) ↔ WeakEq (((pushPullAdj f).homEquiv _ _).symm k) := by
  let d := ((pushPullAdj f).homEquiv _ _).symm k
  have hd : (pushPullAdj f).unit.app M ≫ (pull f).map d = k :=
    (Adjunction.homEquiv_unit (pushPullAdj f) M N d).symm.trans (Equiv.apply_symm_apply ..)
  conv_lhs => rw [← hd]
  rw [ho_comp, ← derivedRestrict_ho, (h.universalArrow f).post_iff]
  exact ⟨CofCategory.sat d, WeakEq.isIso⟩

theorem projCof_resolve (M : DGModule A) : ProjectivelyCofibrant ((cofibrantReplacement _).obj M) :=
  (free_iff _).mp (cofibrant_replacement M)

/-- Every module has derived extension. -/
theorem extendsDg (M : DGModule A) :
    ∃ N : DGModule B, ∃ k : DerivedHom M (restrict f N), UniversalArrow (derivedRestrict f) k :=
  ⟨_, _, (ProjectivelyCofibrant.universalArrow f (projCof_resolve M)).pre
      (inv (ho (augment.app M)))⟩

theorem derivedRestrict_trans (g : B ⟶ C) :
    derivedRestrict (f ≫ g) = (derivedRestrict g).trans (derivedRestrict f) :=
  HoAction.ext (fun _ => derivedRestrict_comp f g _)

theorem universalArrow_trans (g : B ⟶ C) {N : DGModule B} {P : DGModule C}
    {k : DerivedHom M (restrict f N)} (hk : UniversalArrow (derivedRestrict f) k)
    (j : DerivedHom N (restrict g P)) :
    UniversalArrow (derivedRestrict (f ≫ g)) (k ≫ derivedRestrict f j) ↔
      UniversalArrow (derivedRestrict g) j := by
  rw [derivedRestrict_trans]
  exact hk.trans_iff _ _

end DGModule

open DGModule

namespace BeckChevalley

variable {X Y Z : DG.DGCat}
variable {s : A ⟶ X} {t : A ⟶ Y} {u : X ⟶ Z} {v : Y ⟶ Z}

theorem of_projCof (w : CommSq s t u v)
    (h : ∀ M, ProjectivelyCofibrant M → UniversalArrow (derivedRestrict t)
        (square w (ho ((pushPullAdj u).unit.app M)))) :
    BeckChevalley s t u v := by
  apply of_arrows w
  intro M
  refine ⟨_, _, (ProjectivelyCofibrant.universalArrow u (projCof_resolve M)).pre
      (inv (ho (augment.app M))), ?_⟩
  rw [square_pre]
  exact (h _ (projCof_resolve M)).pre _

theorem vert {t' : Y ⟶ B} {u' : Z ⟶ C} {v' : B ⟶ C}
    (w : BeckChevalley s t u v) (w' : BeckChevalley v t' u' v') :
    BeckChevalley s (t ≫ t') (u ≫ u') v' := by
  apply of_arrows (w.sq.vert_comp w'.sq)
  intro M
  obtain ⟨N, k, hk⟩ := extendsDg u M
  obtain ⟨P, j, hj⟩ := extendsDg u' N
  refine ⟨P, _, (universalArrow_trans u u' hk j).mpr hj, ?_⟩
  rw [square_vert w.sq w'.sq]
  exact (universalArrow_trans t t' (w.exact hk) _).mpr (w'.exact hj)

/-- Left-group cancellation in horizontal pasting, arrow-level. Universal after applying
`BeckChevalley` family iff universal if restriction to bottom-left corners jointly reflects
isos. -/
theorem detects {ι : Sort*} {D E : ι → DG.DGCat}
    {s : (i : ι) → D i ⟶ X} {t : (i : ι) → D i ⟶ E i}
    {v : (i : ι) → E i ⟶ Z}
    (h : ∀ i, BeckChevalley (s i) (t i) u (v i))
    (detect : ∀ {N P : DGModule Z} (k : DerivedHom N P), (∀ i, IsIso (derivedRestrict (v i) k)) →
        IsIso k)
    {M : DGModule X} {N : DGModule Z} {k : DerivedHom M (restrict u N)}
    (hk : ∀ i, UniversalArrow (derivedRestrict (t i)) (square (h i).sq k)) :
    UniversalArrow (derivedRestrict u) k := by
  obtain ⟨P, j, hj⟩ := extendsDg u M
  refine (hj.iff_isIso_desc k).mpr (detect _ fun i => ?_)
  apply (((h i).exact hj).post_iff _).mp
  rw [← square_post, hj.fac]
  exact hk i

end BeckChevalley

namespace DGModule

variable (f : A ⟶ B) {M : DGModule A} {N : DGModule B}

theorem iso_adjunct (k : M ⟶ restrict f N)
    (bij : ∀ P, Function.Bijective (fun g : N ⟶ P => k ≫ (pull f).map g)) :
    IsIso (((pushPullAdj f).homEquiv _ _).symm k) := by
  let d := ((pushPullAdj f).homEquiv _ _).symm k
  have hd : (pushPullAdj f).homEquiv _ _ d = k := Equiv.apply_symm_apply _ _
  obtain ⟨g, hg⟩ := (bij _).2 ((pushPullAdj f).homEquiv _ _ (𝟙 _))
  have e : d ≫ g = 𝟙 _ := by
    apply ((pushPullAdj f).homEquiv _ _).injective
    rw [Adjunction.homEquiv_naturality_right, hd]
    exact hg
  refine ⟨g, e, (bij _).1 ?_⟩
  change k ≫ (pull f).map (g ≫ d) = k ≫ (pull f).map (𝟙 _)
  rw [← hd, ← Adjunction.homEquiv_naturality_right, ← Category.assoc, e,
    id_comp, CategoryTheory.Functor.map_id]
  exact (Category.comp_id _).symm

theorem ProjectivelyCofibrant.universalArrow_of (h : ProjectivelyCofibrant M) (k : M ⟶ restrict f N)
    (bij : ∀ P, Function.Bijective (fun g : N ⟶ P => k ≫ (pull f).map g)) :
    UniversalArrow (derivedRestrict f) (ho k) := by
  have := iso_adjunct f k bij
  exact (h.universalArrow_iff f k).mpr (WeakEq.iso _)

/-- Yoneda unit. -/
def corepMapOver (x : A.Obj) : corep x ⟶ restrict f (corep (f.obj x)) where
  app a := f.map x a
  linear _ _ := f.map_comp _ _

theorem yonedaEval_corepMapOver (x : A.Obj) :
    yonedaEval (corepMapOver f x) = B.unit (f.obj x) := f.map_unit _

theorem corepMapOver_rep (x : A.Obj) (P : DGModule B) :
    Function.Bijective (fun g : corep (f.obj x) ⟶ P => corepMapOver f x ≫ (pull f).map g) := by
  have e (g : corep (f.obj x) ⟶ P) :
      yonedaEval (corepMapOver f x ≫ (pull f).map g) = yonedaEval g := by
    rw [yonedaEval_comp, yonedaEval_corepMapOver]
    rfl
  constructor
  · intro g k d
    apply yonedaEval_injective
    rw [← e g, ← e k]
    exact congrArg yonedaEval d
  · intro k
    refine ⟨fromCorep (M := P) (yonedaEval (x := x) k) (cycle_yonedaEval (x := x) k),
        yonedaEval_injective ?_⟩
    exact (e _).trans (yonedaEval_fromCorep ..)

theorem universalArrow_corep (x : A.Obj) :
    UniversalArrow (derivedRestrict f) (ho (corepMapOver f x)) :=
  ProjectivelyCofibrant.universalArrow_of f (projCof_corep x) (corepMapOver f x)
    (corepMapOver_rep f x)

/-! ## Criteria for restriction -/

theorem full_iff :
    (derivedRestrict f).functor.Faithful ∧ (derivedRestrict f).functor.Full ↔
      ∀ N : DGModule B, UniversalArrow (derivedRestrict f) (𝟙 (Ho.of (restrict f N))) := by
  constructor
  · rintro ⟨_, _⟩ N
    apply UniversalArrow.of_bijective
    intro P
    simp only [id_comp]
    exact ⟨(derivedRestrict f).functor.map_injective, (derivedRestrict f).functor.map_surjective⟩
  · intro h
    refine ⟨⟨?_⟩, ⟨?_⟩⟩
    · rintro ⟨N⟩ ⟨P⟩ a b e
      exact (h N).ext (by rw [id_comp, id_comp]; exact e)
    · rintro ⟨N⟩ ⟨P⟩ g
      obtain ⟨a, h⟩ := (h N).exists_desc (z := P) g
      rw [id_comp] at h
      exact ⟨a, h⟩

theorem universalArrow_iso
    [(derivedRestrict f).functor.Faithful] [(derivedRestrict f).functor.Full]
    (k : DerivedHom M (restrict f N)) [IsIso k] :
    UniversalArrow (derivedRestrict f) k := by
  rw [← comp_id k]
  exact ((full_iff f).mp ⟨‹_›,‹_›⟩ N).pre _

theorem ess_iff
    [(derivedRestrict f).functor.Faithful] [(derivedRestrict f).functor.Full]
    {k : DerivedHom M (restrict f N)} (hk : UniversalArrow (derivedRestrict f) k) :
    (derivedRestrict f).functor.essImage (.of M) ↔ IsIso k := by
  constructor
  · rintro ⟨⟨P⟩, ⟨e⟩⟩
    change Ho.of (restrict f P) ≅ Ho.of M at e
    let hu := universalArrow_iso f e.inv
    have := hu.isIso_desc hk
    rw [← hu.fac k]
    infer_instance
  · intro _
    exact ⟨.of N, ⟨(asIso k).symm⟩⟩

theorem ess_surj
    [(derivedRestrict f).functor.EssSurj] (M : DGModule A) :
    ∃ N : DGModule B, Nonempty (Ho.of (restrict f N) ≅ Ho.of M) :=
  let ⟨⟨N⟩, e⟩ := CategoryTheory.Functor.EssSurj.mem_essImage (derivedRestrict f).functor (.of M)
  ⟨N, e⟩

theorem universalArrow_equivalence [(derivedRestrict f).functor.IsEquivalence]
    (k : DerivedHom M (restrict f N)) :
    UniversalArrow (derivedRestrict f) k ↔ IsIso k :=
  ⟨fun hk => (ess_iff f hk).mp (CategoryTheory.Functor.EssSurj.mem_essImage _ _),
   fun _ => universalArrow_iso _ _⟩

theorem reflects [(derivedRestrict f).functor.ReflectsIsomorphisms] {P : DGModule B}
    (d : DerivedHom N P) (h : IsIso (derivedRestrict f d)) : IsIso d := by
  change IsIso ((derivedRestrict f).functor.map d) at h
  exact isIso_of_reflects_iso d (derivedRestrict f).functor

theorem full_of_unit
    [(derivedRestrict f).functor.ReflectsIsomorphisms]
    (h : ∀ {N P : DGModule B} (k : DerivedHom (restrict f N) (restrict f P)),
        UniversalArrow (derivedRestrict f) k → IsIso k) :
    (derivedRestrict f).functor.Faithful ∧ (derivedRestrict f).functor.Full := by
  rw [full_iff]
  intro N
  obtain ⟨P, k, hk⟩ := extendsDg f (restrict f N)
  have := h k hk
  apply (hk.iff_isIso_desc _).mpr
  apply reflects f
  have h' := hk.fac (𝟙 (Ho.of (restrict f N)))
  rw [IsIso.eq_inv_of_hom_inv_id h']
  infer_instance

theorem equivalence_of_unit
    [(derivedRestrict f).functor.ReflectsIsomorphisms]
    (h : ∀ {M : DGModule A} {N : DGModule B} (k : DerivedHom M (restrict f N)),
        UniversalArrow (derivedRestrict f) k → IsIso k) :
    (derivedRestrict f).functor.IsEquivalence := by
  obtain ⟨_, _⟩ := full_of_unit f h
  refine { essSurj := ⟨?_⟩ }
  rintro ⟨M⟩
  obtain ⟨N, k, hk⟩ := extendsDg f M
  exact (ess_iff f hk).mpr (h k hk)

theorem faithful_of_full
    [(derivedRestrict f).functor.ReflectsIsomorphisms] [(derivedRestrict f).functor.Full] :
    (derivedRestrict f).functor.Faithful := by
  refine (full_of_unit f ?_).1
  intro N P k hk
  have surj : Function.Surjective (fun i : DerivedHom N P => derivedRestrict f i) :=
    (derivedRestrict f).functor.map_surjective
  obtain ⟨i, hi⟩ := surj k
  change derivedRestrict f i = k at hi
  obtain ⟨d, hd⟩ := hk.exists_desc (𝟙 _)
  have : d ≫ i = 𝟙 _ :=
    hk.ext (by rw [HoAction.comp, ← Category.assoc, hd, id_comp, hi, HoAction.id, comp_id])
  refine ⟨_, hd, ?_⟩
  rw [← hi, ← HoAction.comp, this, HoAction.id]

end DGModule

namespace DGModule

variable {f g : A ⟶ B}

theorem universalArrow_derivedCast (e : f = g) {M : DGModule A} {N : DGModule B}
    {k : DerivedHom M (restrict f N)} (hk : UniversalArrow (derivedRestrict f) k) :
    UniversalArrow (derivedRestrict g) (k ≫ derivedCast e N) := by
  cases e
  rwa [derivedCast_rfl, comp_id]

end DGModule

namespace BeckChevalley

variable {X Y Z : DG.DGCat}
variable {s : A ⟶ X} {t : A ⟶ Y} {u : X ⟶ Z} {v : Y ⟶ Z}

theorem equiv_horiz (w : CommSq s t u v)
    [(derivedRestrict s).functor.Faithful] [(derivedRestrict s).functor.Full]
    [(derivedRestrict v).functor.IsEquivalence] :
    BeckChevalley s t u v where
  sq := w
  exact := by
    intro M N k hk
    have h := (universalArrow_trans s u (universalArrow_iso s (𝟙 (Ho.of (restrict s M)))) k).mpr hk
    rw [id_comp] at h
    have h' := universalArrow_derivedCast w.w h
    let kk := square w k
    change UniversalArrow (derivedRestrict (t ≫ v)) kk at h'
    change UniversalArrow _ kk
    obtain ⟨P, j, hj⟩ := extendsDg t (restrict s M)
    obtain ⟨d, hd⟩ := hj.exists_desc kk
    rw [← hd] at h' ⊢
    exact (hj.post_iff _).mpr ((universalArrow_equivalence _ _).mp
        ((universalArrow_trans _ _ hj _).mp h'))

theorem equiv_vert (w : CommSq s t u v)
    [(derivedRestrict t).functor.Faithful] [(derivedRestrict t).functor.Full]
    [(derivedRestrict u).functor.IsEquivalence] :
    BeckChevalley s t u v where
  sq := w
  exact := by
    intro M N k hk
    have := (universalArrow_equivalence _ _).mp hk
    unfold square
    apply universalArrow_iso

theorem cancel_right {s' : X ⟶ B} {u' : B ⟶ C} {v' : Z ⟶ C}
    (w : CommSq s t u v) (w' : BeckChevalley s' u u' v')
    [(derivedRestrict s').functor.EssSurj]
    (p : BeckChevalley (s ≫ s') t u' (v ≫ v')) :
    BeckChevalley s t u v := by
  apply of_arrows w
  intro M
  obtain ⟨L, ⟨e⟩⟩ := ess_surj s' M
  obtain ⟨P, j, hj⟩ := extendsDg u' L
  refine ⟨_, _, (w'.exact hj).pre e.inv, ?_⟩
  rw [square_pre, ← square_horiz w w'.sq]
  exact (p.exact hj).pre _

theorem cancel_left {s' : X ⟶ B} {u' : B ⟶ C} {v' : Z ⟶ C}
    (w : BeckChevalley s t u v) (w' : CommSq s' u u' v')
    [(derivedRestrict v).functor.ReflectsIsomorphisms]
    (p : BeckChevalley (s ≫ s') t u' (v ≫ v')) :
    BeckChevalley s' u u' v' where
  sq := w'
  exact := by
    intro M N k hk
    refine detects (fun _ : Unit => w) (fun d h => reflects v d (h ())) ?_
    intro _
    rw [← square_horiz w.sq w']
    exact p.exact hk

theorem equiv_iff {A' X' Y' Z' : DG.DGCat}
    {s' : A' ⟶ X'} {t' : A' ⟶ Y'} {u' : X' ⟶ Z'} {v' : Y' ⟶ Z'}
    (w : CommSq s t u v) (w' : CommSq s' t' u' v')
    (a : A ⟶ A') (x : X ⟶ X') (y : Y ⟶ Y') (z : Z ⟶ Z')
    [(derivedRestrict a).functor.IsEquivalence] [(derivedRestrict x).functor.IsEquivalence]
    [(derivedRestrict y).functor.IsEquivalence] [(derivedRestrict z).functor.IsEquivalence]
    (hs : s ≫ x = a ≫ s') (ht : t ≫ y = a ≫ t')
    (hu : u ≫ z = x ≫ u') (hv : v ≫ z = y ≫ v') :
    BeckChevalley s t u v ↔ BeckChevalley s' t' u' v' := by
  have l : BeckChevalley a t t' y := equiv_horiz ⟨ht.symm⟩
  have r : BeckChevalley x u u' z := equiv_horiz ⟨hu.symm⟩
  constructor
  · intro h
    apply cancel_left l w'
    rw [← hs, ← hv]
    exact h.horiz r
  · intro h
    apply cancel_right w r
    rw [hs, hv]
    exact l.horiz h

end BeckChevalley

namespace DGModule

theorem derivedRestrict_functor_id (A : DG.DGCat) :
    (derivedRestrict (𝟙 A)).functor = 𝟭 _ := by
  have e : derivedRestrict (𝟙 A) = .refl := HoAction.ext (fun _ => derivedRestrict_id _)
  rw [e]; rfl

theorem derivedRestrict_functor_comp (f : A ⟶ B) (g : B ⟶ C) :
    (derivedRestrict (f ≫ g)).functor = (derivedRestrict g).functor ⋙
      (derivedRestrict f).functor := by
  rw [derivedRestrict_trans]
  rfl

theorem derivedRestrict_equiv_iso (f : A ⟶ B) [IsIso f] :
    (derivedRestrict f).functor.IsEquivalence := by
  let e :=
    CategoryTheory.Equivalence.mk (derivedRestrict f).functor (derivedRestrict (inv f)).functor
    (eqToIso (by rw [←derivedRestrict_functor_comp, IsIso.inv_hom_id, derivedRestrict_functor_id]))
    (eqToIso (by rw [←derivedRestrict_functor_comp, IsIso.hom_inv_id, derivedRestrict_functor_id]))
  exact inferInstanceAs e.functor.IsEquivalence

end DGModule

namespace BeckChevalley

variable {X Y Z : DG.DGCat}
variable {s : A ⟶ X} {t : A ⟶ Y} {u : X ⟶ Z} {v : Y ⟶ Z}

theorem iso_horiz [IsIso s] [IsIso v] (w : CommSq s t u v) :
    BeckChevalley s t u v := by
  have := derivedRestrict_equiv_iso s
  have := derivedRestrict_equiv_iso v
  exact equiv_horiz w

theorem id_horiz (t : A ⟶ Y) : BeckChevalley (𝟙 A) t t (𝟙 Y) :=
  iso_horiz ⟨by rw [id_comp, comp_id]⟩

end BeckChevalley

end

end OAI.CategoryTheory.DG
