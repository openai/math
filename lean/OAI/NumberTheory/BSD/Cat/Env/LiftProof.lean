module
public import OAI.NumberTheory.BSD.Cat.Env.Lift
public import OAI.NumberTheory.BSD.Cat.Gen.API
import OAI.NumberTheory.BSD.Cat.Env.Expand
import OAI.NumberTheory.BSD.Cat.BundleTensor
import OAI.NumberTheory.BSD.Cat.SquareTensor

noncomputable section

namespace OAI.NumberTheory.BSD.AC.Trail

open ShaFiniteness Stage Obj Function HeckeWeil.AR

variable {A A' : AC} {F : AddFun A.G A'.G} {R : Trail A A' F}
  {B D K : A.Bundle} {c t : ℝ}

namespace Recipe

/-! ## Model on bundles and exact extension -/

variable (h : R.Recipe c t) (w : ∀ B, R.Image B)

@[implicit_reducible] def model : A.bundleSeed.Model A'.C where
  obj B := (w B).bundle.obj
  map f := (h.map (w _) (w _) f).obj
  map_id B := congrArg Bundle.Hom.obj (h.map_id (w B))
  map_comp g f := congrArg Bundle.Hom.obj (h.map_comp (w _) (w _) (w _) g f)
  map_add f g := congrArg Bundle.Hom.obj (h.map_add (w _) (w _) f g)

section
variable [F.Exact]

theorem preserves : A.objModel.PreservesRExact (h.model w) :=
  fun _ _ s => ⟨h.exact _ _ _ s.exact, h.surjective _ _ s.surjective⟩

theorem kernels : A.objModel.CommonKernels (h.model w) := by
  intro Y Z g
  let B := A.unseed Y
  let K := (A.objModel.map g).ker
  let D := Bundle.mkObj A K.sub (B.free.sub _)
  let f := D.ofObj B K.incl
  exact ⟨D, f, K.range_incl, h.exact _ _ _ (f := f) K.range_incl⟩

theorem extend [Generators] : ∃ E : A.objModel.Extension (h.model w), E.F.Exact := by
  obtain ⟨E, _⟩ := A.objModel.extend_rexact (h.model w) A.objModel_full A.objModel_covers
    (h.preserves w)
  exact ⟨E, E.exact_of A.objModel_full A.objModel_covers (h.kernels w)⟩
end

/-! ## Square on generic fibers -/

variable {h w} (E : A.objModel.Extension (h.model w))

theorem free {X : A.C.Obj} (hx : TF X) : TF (E.F.obj X) :=
  let B := Bundle.mkObj A X hx
  (w B).bundle.free.of_injective _ (E.link B).iso.injective

def compare :
    (A.objModel.post (A'.η.comp E.F)).NatIso (A.objModel.post (F.comp A.η)) where
  app Y :=
    let B := A.unseed Y
    ((w B).bundle.link.comp (E.link B)).iso.trans ((w B).link.comp B.link).iso.symm
  naturality f :=
    (((E.rel f).trans (h.map (w _) (w _) f).comm).sq.vert
      ((A.unseedMap f).comm.trans (h.rel_map _ _ f)).sq.vinv).w

def Agrees (s : AddFun.Square A.η A'.η E.F F) : Prop :=
  ∀ B : A.Bundle, s.Compat B.link (w B).bundle.link (E.link B) (w B).link

theorem square [Generators] [F.Exact] [E.F.Exact] : ∃ s, Agrees E s := by
  obtain ⟨t, ht⟩ := A.objModel.extend_natIso _ _ (.inl A.objModel_covers)
    (compare E) (.inl ⟨A.objModel_full, A.objModel_covers⟩)
  refine ⟨⟨t⟩, fun B => AddFun.Link.ext ?_⟩
  let l := (w B).bundle.link.comp (E.link B)
  let m := (w B).link.comp B.link
  change l.iso = (t.app (A.objModel.obj B)).trans m.iso
  rw [ht]
  change l.iso = (l.iso.trans m.iso.symm).trans m.iso
  rw [Iso.trans_assoc, Iso.symm_trans_self, Iso.trans_refl]

variable [F.Exact] [E.F.Exact] (s : AddFun.Square A.η A'.η E.F F)

@[implicit_reducible] def fiber : Map.Fiber A A' F where
  C := E.F
  sq := s
  free := free E

theorem degree : (fiber E s).toMap.Degree c t := by
  have d (B : A.Bundle) : A'.degree (E.F.obj B.obj) = c * A.degree B.obj + t * B.obj.vol := by
    rw [B.vol_obj]
    exact (A'.degree_iso (E.link B).iso).trans (h.test (w B)).mass
  have dt {X} (hx : TF X) : A'.degree (E.F.obj X) = c * A.degree X + t * X.vol :=
    d (Bundle.mkObj A X hx)
  refine ⟨fun X => ?_⟩
  obtain ⟨Y, hy, p, hp⟩ := A.exists_cover X
  have hs : p.ker.incl.Short p := ⟨p.ker.incl_injective, p.ker.range_incl, hp⟩
  have e := A'.degree_short (E.F.map_short hs)
  rw [dt (hy.sub _), dt hy, hs.vol, ← A.degree_short hs,
    mul_add, mul_add, add_add_add_comm] at e
  exact add_left_cancel e

variable {E s}

/-- All other correspondences over `B` are compatible too,
adjusting the link by the transition iso. -/
theorem Agrees.relink (a : Agrees E s) (i : R.Image B) :
    s.Compat B.link i.bundle.link
      ((E.link B).relink (h.change (w B) i).obj) i.link := by
  let l : (fiber E s).toMap.Link B (w B).bundle := ⟨E.link B, (w B).link, a B⟩
  let l' := l.relink (h.change (w B) i)
  have e : l'.fiber = i.link := (w B).link.relink_change i.link
  rw [← e]
  exact l'.comm

theorem Agrees.realized (a : Agrees E s) : R.Realized (fiber E s) :=
  fun _ _ _ hi => ⟨⟨_, _, a.relink ⟨_, _, hi⟩⟩, rfl⟩

theorem Agrees.change (a : Agrees E s) (i : R.Image B)
    {l : E.F.Link B.obj i.bundle.obj}
    (hl : (E.link B).relIso l (.refl _) (h.change (w B) i).obj) :
    s.Compat B.link i.bundle.link l i.link := by
  have e := hl.unique ((E.link B).rel_change l)
  have b := a.relink i
  rw [e, AddFun.Link.relink_change] at b
  exact b

end Recipe

section Tensor

/-! ## Monoidal model

Monoidal identities are checked using the faithful projection
of bundles. For convenience we keep composites in the world
of bundles until the last step of each identity.
-/

def Tracks (i : R.Image B) (j : R.Image D) (f : B ⟶ᵦ D) (f' : i.bundle ⟶ᵦ j.bundle) : Prop :=
  i.link.relHom j.link f.fiber f'.fiber

namespace Tracks

variable (i : R.Image B) (j : R.Image D) (k : R.Image K)

theorem id : Tracks i i B.id i.bundle.id :=
  i.link.rel_id

variable {i j k}

theorem comp {f f' g g'}
    (rg : Tracks j k g g') (rf : Tracks i j f f') :
    Tracks i k (g ∘ᵦ f) (g' ∘ᵦ f') :=
  AddFun.Link.relHom.comp rg rf

theorem eq {f f' g'}
    (rf : Tracks i j f f') (rg : Tracks i j f g') : f'.obj = g'.obj :=
  congrArg Bundle.Hom.obj (Bundle.Hom.ext_fiber (AddFun.Link.relHom.unique rf rg))

end Tracks

variable [A.Tensor] [A'.Tensor] [F.Monoidal] (r : R.HasTensor)

namespace Tracks

variable (i : R.Image B) (j : R.Image D) (k : R.Image K)

theorem associator :
    Tracks (r.imageTens (r.imageTens i j) k) (r.imageTens i (r.imageTens j k))
      (B.assoc D K).hom (i.bundle.assoc _ _).hom :=
  (i.link.rel_assoc j.link k.link).hom

theorem braid :
    Tracks (r.imageTens i j) (r.imageTens j i) (B.braid D).hom (i.bundle.braid j.bundle).hom :=
  (i.link.rel_braid j.link).hom

theorem left :
    Tracks (r.imageTens r.imageUnit i) i B.unitLeft.hom i.bundle.unitLeft.hom :=
  i.link.rel_unitLeft.hom

theorem right :
    Tracks (r.imageTens i r.imageUnit) i B.unitRight.hom i.bundle.unitRight.hom :=
  i.link.rel_unitRight.hom

variable {i j k}

theorem tens {L : A.Bundle} {m : R.Image L} {f f' g g'}
    (rf : Tracks i j f f') (rg : Tracks k m g g') :
    Tracks (r.imageTens i k) (r.imageTens j m) (f ⊗ₕᵦ g) (f' ⊗ₕᵦ g') :=
  AddFun.Link.relHom.tens rf rg

theorem tens_id {i' : R.Image B} {j' : R.Image D} {f g}
    (rf : Tracks i i' B.id f) (rg : Tracks j j' D.id g) :
    Tracks (r.imageTens i j) (r.imageTens i' j') (B ⊗ᵦ D).id (f ⊗ₕᵦ g) :=
  B.id_tens_id D ▸ rf.tens r rg

end Tracks

namespace Recipe

variable (h : R.Recipe c t) (w : ∀ B, R.Image B)

/- For any image, transition from the chosen model. -/
omit [A.Tensor] [A'.Tensor] [F.Monoidal] in
theorem switch (i : R.Image B) :
    Tracks (w B) i B.id (h.change (w B) i).hom :=
  (h.rel_change (w B) i).hom

omit [A.Tensor] [A'.Tensor] [F.Monoidal] in
theorem tracks (f : B ⟶ᵦ D) :
    Tracks (w B) (w D) f (h.map _ _ f) :=
  h.rel_map _ _ f

theorem split (B D : A.Bundle) :
    Tracks (w (B ⊗ᵦ D)) (r.imageTens (w B) (w D)) (B ⊗ᵦ D).id
      (h.change (w _) (r.imageTens (w B) (w D))).hom :=
  h.switch w _

@[implicit_reducible] def monoidal : (h.model w).Monoidal where
  unit := (h.change (w _) r.imageUnit).obj
  tens B D := (h.change (w _) (r.imageTens (w B) (w D))).obj
  naturality f g :=
    ((h.split r w _ _).comp (h.tracks w ((A.unseedMap f) ⊗ₕᵦ (A.unseedMap g)))).eq
      (((h.tracks w f).tens r (h.tracks w g)).comp (h.split r w _ _))
  assoc B D K :=
    (((Tracks.id (w B)).tens_id r (h.split r w D K)).comp
      ((h.split r w _ _).comp (h.tracks w (Bundle.assoc B D K).hom))).eq
      ((Tracks.associator r (w B) (w D) (w K)).comp
        (((h.split r w B D).tens_id r (.id (w K))).comp (h.split r w _ _)))
  braid B D :=
    ((h.split r w D B).comp (h.tracks w (Bundle.braid B D).hom)).eq
      ((Tracks.braid r (w B) (w D)).comp (h.split r w B D))
  unitLeft B :=
    (h.tracks w (Bundle.unitLeft B).hom).eq
      ((Tracks.left r (w B)).comp
        (((h.switch w r.imageUnit).tens_id r (.id (w B))).comp (h.split r w _ _)))
  unitRight B :=
    (h.tracks w (Bundle.unitRight B).hom).eq
      ((Tracks.right r (w B)).comp
        (((Tracks.id (w B)).tens_id r (h.switch w r.imageUnit)).comp (h.split r w _ _)))

/-! ## Monoidality of the square -/

theorem desc_tens {C D : Stage} [C.Tensor] [D.Tensor]
    {P Q : AddFun C D} [P.Monoidal] [Q.Monoidal] [P.RExact] (e : P.NatIso Q)
    {X X' Y Y' : C.Obj} (p : X ⟶ₒ X') (q : Y ⟶ₒ Y') (hp : Surjective p) (hq : Surjective q)
    (he : Sq (e.app (X ⊗ₒ Y)).hom ((e.app X).hom ⊗ₕ (e.app Y).hom)
      (P.tensIso X Y).hom (Q.tensIso X Y).hom) :
    Sq (e.app (X' ⊗ₒ Y')).hom ((e.app X').hom ⊗ₕ (e.app Y').hom)
      (P.tensIso X' Y').hom (Q.tensIso X' Y').hom := by
  refine Sq.of_left ?_ (e.sq (p ⊗ₕ q)) (P.map_surjective (Hom.tens_surjective hp hq))
  rw [P.tensIso_nat, Q.tensIso_nat]
  exact he.horiz ((e.sq p).tens (e.sq q))

variable {h w} [F.Exact] {E : A.objModel.Extension (h.model w)} [E.F.Exact]
  {s : AddFun.Square A.η A'.η E.F F}

include r

theorem Agrees.monoidalOver [Generators] (a : Agrees E s) :
    Nonempty (fiber E s).MonoidalOver := by
  let := h.monoidal r w
  obtain ⟨m, hm⟩ := E.monoidal_exists (.inl A.objModel_covers)
    (.inl ⟨A.objModel_full, A.objModel_covers⟩)
  suffices hs : s.IsMonoidal from ⟨{monoidalC := m, monoidalSq := hs}⟩
  constructor
  · intro X Y
    obtain ⟨B, p, hp⟩ := A.objModel_covers X
    obtain ⟨D, q, hq⟩ := A.objModel_covers Y
    exact desc_tens s.toNatIso p q hp hq (((a B).tens_iff (a D)).mp
      (a.change (r.imageTens (w B) (w D)) (hm.tens B D)))
  · exact s.compat_unit_iff.mp (a.change r.imageUnit hm.unit)

end Recipe
end Tensor

public theorem liftGap [Generators] : LiftGap where
  exists_lift R _ _ _ gen prod aff := by
    have h := Recipe.mk prod.expand aff.expand
    obtain ⟨E, _⟩ := h.extend (gen.total_expand aff).image
    obtain ⟨s, a⟩ := Recipe.square E
    refine ⟨Recipe.fiber E s, ?_, Recipe.degree E s, ?_⟩
    · exact fun _ _ _ hi => a.realized (holds_expand hi)
    · intro _ _ _ r
      exact a.monoidalOver r.expand

end OAI.NumberTheory.BSD.AC.Trail
