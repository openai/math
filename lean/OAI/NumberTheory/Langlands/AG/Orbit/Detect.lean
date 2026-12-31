module

public import OAI.NumberTheory.Langlands.AG.Orbit.Thin
public import OAI.NumberTheory.Langlands.AG.Orbit.OpDetect
public import OAI.NumberTheory.Langlands.AG.Orbit.Profile
public import OAI.NumberTheory.Langlands.AG.Orbit.Sense
public import OAI.NumberTheory.Langlands.AG.RedCore
public import OAI.NumberTheory.Langlands.AG.ZarSurj.ZarRed

/-!
# Operation detection by frame probes
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

namespace Orbit

open Langlands

open Space

variable {k : Type} [Field k] {B : Space k} {G : GD B}


open EO

variable {T W : Space k} {X : Nest G} {u : Set X.space.Pt} {v : Set T.Pt}
variable {P : Probe G}

abbrev chart (X : Nest G) (R : Profile X.gd T) : Nest G :=
  ⟨_,_,_,R.map.trans X.root⟩

def leg (X : Nest G) (R : Profile X.gd T) : chart X R ⟶ X :=
  ⟨_,R.map,rfl,rfl⟩

lemma meets {S : Nest G} (m : X.cut (X.space.red u).ι ⟶ P.self)
    (r : Reduced S.space) (x : S ⟶ X) (h : ∀ t, ptMap x.obj t ∈ u) :
    Nonempty (S ⟶ P.self) := by
  obtain ⟨g,e⟩ := r.exists_red_lift x.obj (T := u) (by rintro _ ⟨t,rfl⟩; exact h t)
  let a : S ⟶ X.cut (X.space.red u).ι :=
    ⟨g,x.map.lift g e,
      (Category.assoc ..).symm.trans (by rw [e,x.objs]),x.arrs⟩
  exact ⟨a ≫ m⟩

variable (p : ℕ) [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]


variable {R : Profile X.gd T} {f : W ⟶ T} {q : (P.on (chart X R)).space ⟶ W}

lemma liftable [FpqcSheaf T] [FpqcSheaf W]
    (c : R.Cut u v) (a : Atlas (P.on (chart X R)) q)
    (e : q ≫ f = (P.proj (chart X R)).obj ≫ R.cover)
    (m : X.cut (X.space.red u).ι ⟶ P.self) :
    Liftable p f (locus.incl v) := by
  intro D _ i
  let j := i ≫ locus.incl v
  have hz := zar_base R.surj (pb.isPullback R.cover j)
  let S := chart X R
  obtain ⟨U,r,t,red,cov,b⟩ :
      ∃ (U : Space k) (r : U ⟶ R.U) (t : U ⟶ D.perfection p),
        Reduced U ∧ FpqcSurj t ∧ r ≫ R.cover = t ≫ j :=
    ⟨_,(pb R.cover j |>.red Set.univ).ι ≫ pb.fst R.cover j,_,reduced_red _,
      hz.red_cover (PerfectLocal.reduced p),by rw [Category.assoc,pb.condition,Category.assoc]⟩
  let L : Nest G := ⟨_,_,_,(GD.pairMap b).trans S.root⟩
  let z : L ⟶ S := ⟨_,GD.pairMap b,rfl,rfl⟩
  have h (s) : ptMap (z ≫ leg X R).obj s ∈ u := by
    change ptMap (r ≫ R.f) s ∈ _
    rw [ptMap_comp, ← c.iff, ← ptMap_comp, b, ptMap_comp]
    rw [show j = i ≫ locus.incl v from rfl,ptMap_comp]
    exact locus.mem _
  obtain ⟨g⟩ := meets m red (z ≫ leg X R) h
  let n := P.pair g z
  obtain ⟨l,hl⟩ := cov.joint.exists_desc (fun _ => n.obj ≫ q) (by
    intro _ _ A x y w
    let i : (GD.pair t).arr A := ⟨(x,y),w⟩
    exact (congrArg q.app (n.map.src i).symm).trans
      ((a.pair.w_app _).trans (congrArg q.app (n.map.tgt i))))
  refine ⟨l,cov.joint.hom_ext fun i => ?_⟩
  rw [← Category.assoc,hl i,Category.assoc,e,← Category.assoc]
  exact b

variable [ChowBM k] [Biv (Space k)]

lemma shade_zero
    (c : R.Cut u v) (a : Atlas (P.on (chart X R)) q)
    (e : q ≫ f = (P.proj (chart X R)).obj ≫ R.cover)
    {α : EO X.gd u} (h : (P.fits X u).op α = 0) :
    SupOp.pull f rfl (R.act c α) = 0 := by
  obtain ⟨K⟩ := a.pairMap
  let t := P.proj (chart X R)
  let m := P.map (leg X R)
  let N : Profile (P.on X).gd W := ⟨_,_,a.cover,_,K.trans m.map⟩
  let b := K.trans t.map
  have i : b.arr = (GD.pairMap e.symm).arr := by
    ext A w
    exact Subtype.ext (Prod.ext (b.src w) (b.tgt w))
  have o : (N.post (P.proj X).map).Over R f :=
    ⟨_,e.symm,⟨.ofEq rfl (congrArg (· ≫ R.map.arr) i)⟩⟩
  have d : N.Cut (P.shade X u) (ptMap f ⁻¹' v) := by
    change ptMap q ⁻¹' (ptMap f ⁻¹' v) =
      ptMap m.obj ⁻¹' (ptMap (P.proj X).obj ⁻¹' u)
    have g : m.obj ≫ (P.proj X).obj = (P.proj (chart X R)).obj ≫ R.f := rfl
    ext w
    simp only [Set.mem_preimage, ← ptMap_comp, g, e]
    rw [ptMap_comp, c.iff,ptMap_comp]
  rw [o.act (d.post (P.proj X).map rfl) c rfl, ← Profile.act_pull]
  change N.act d ((P.fits X u).op α) = _
  rw [h,map_zero]

variable [ChowModelAPI k]

lemma senses_perfection [IsPerfect p B] {Q : Probe G} {b : P.self ⟶ Q.self}
    (d : Displays p b.obj) (x : Clear p X) (s : Q.Senses X u) :
    P.Senses X u := by
  have := x.space
  intro _ _ e
  exact s (pull_injective p (zip_cart b (GD.cart_refl _))
    (zip_display b d (f := 𝟙 X) (.refl p _)) (zip_fits b (fits_id u)).eq e)

variable [Orientation k] [QPFlatAPI k] [FlatAPI k]
variable [SmoothModelAPI k] [BMLaws (Space k)] [CycleAPI k]

include p in
lemma senses (r : Refracts P) (hu : IsClosed u)
    (m : X.cut (X.space.red u).ι ⟶ P.self) :
    P.Senses X u := by
  let := ZeroCast.charP k p
  refine (injective_iff_map_eq_zero _).mpr fun α h => eo_zero p ?_
  intro T _ R _ v c
  have s : Atlas (chart X R) R.cover := ⟨R.surj,pb.isPullback ..⟩
  obtain ⟨W,_,f,_,l,a,t⟩ := r s
  have := (sleek l (QP.perfection p ‹_›)).smooth.1.scheme
  exact base_detect p l.strong (locus.proper (c.closed hu)).rep (liftable p c a t.w m)
    (EO.change f rfl) _ (shade_zero c a t.w h)

end Orbit
end OAI.NumberTheory.Langlands.AG
