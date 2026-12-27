module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Recipe
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CodeEffective
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ZarDesc
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Affine

/-!
# Gluing line bundles by Zariski cocycles

We reduce this to fpqc effectivity (`Ctx.Code.effective`). For contexts at
an affine test point, one needs to trivialize after a single ff extension.
So rather than expect an index good on the entire affine, we use a
locally constant assignment of such indices. Then the transition cocycle
extends by gluing.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open AlgebraicGeometry CategoryTheory Limits

namespace BSD.Common

variable {R I : Type} [CommRing R] {X : Sch R}

namespace LineBundle

open Sch

variable (P : I → X.OpenSub)

public abbrev Has (p : X.Arg) (i : I) : Prop := (P i).contains p.x

public theorem has_map {p q : X.Arg} (h : p ⟶ q) {i} (s : Has P p i) : Has P q i :=
  show (P i).contains q.x from h.comm ▸ (P i).contains_map s _ _

/-- Transition units `gᵢⱼ` between local frames of a line (so that
`eᵢ = gᵢⱼ • eⱼ`). -/
public structure ZCocycle where
  g {p : X.Arg} {i j} : Has P p i → Has P p j → pˣ
  naturality : ∀ {p q : X.Arg} (h : p ⟶ q) {i j} (s : Has P p i) (t : Has P p j),
    g (has_map P h s) (has_map P h t) = Units.map h.φ.toMonoidHom (g s t)
  cocycle : ∀ {p : X.Arg} {i j k} (s : Has P p i) (t : Has P p j) (u : Has P p k),
    g s t * g t u = g s u

variable {P}

namespace ZCocycle
variable (c : ZCocycle P)

/-- Frames on each open with prescribed ratio. -/
public structure Realized (L : LineBundle X) where
  frame {p : X.Arg} {i} : Has P p i → (L.fiber p.x).Frame
  naturality : ∀ {p q : X.Arg} (h : p ⟶ q) {i} (s : Has P p i),
    (L.map h.φ h.base.w h.comm).frame (frame s) = frame (has_map P h s)
  ratio : ∀ {p : X.Arg} {i j} (s : Has P p i) (t : Has P p j),
    (frame s).ratio (frame t) = c.g s t

section

variable (P)

@[ext] structure Index (p : X.Arg) where
  atIdx : p.S.sp → I
  isOpen : ∀ i, IsOpen {x | atIdx x = i}
  good : ∀ x, X.probe p.x x ∈ (P (atIdx x)).opens

/-- For any affine open cover there is an ff refinement lifting to the
disjoint union. -/
theorem refinement (S : Test R) (U : I → S.sp.Opens)
    (h : ∀ x, ∃ i, x ∈ U i) :
    ∃ (T : Test S) (a : T.sp → I), T.ι.FaithfullyFlat ∧
      (∀ i, IsOpen {x | a x = i}) ∧ ∀ x, (S.to T).sp x ∈ U (a x) := by
  let D (i) := (U i).toScheme
  let v : (∐ D) ⟶ S.sp := Sigma.desc (fun i => (U i).ι)
  have face (i) : Sigma.ι D i ≫ v = (U i).ι := _root_.CategoryTheory.Limits.Sigma.ι_comp_desc _ _
  have : Surjective v := by
    constructor
    intro x
    obtain ⟨i,xi⟩ := h x
    obtain ⟨y,rfl⟩ := (U i).range_ι.symm.subset xi
    exact ⟨Sigma.ι D i y, by rw [← Scheme.Hom.comp_apply, face]⟩
  have : Smooth v := IsZariskiLocalAtSource.sigmaDesc (fun _ => by infer_instance)
  obtain ⟨A,p,hp,b⟩ := LocalLift.refine_affine (@Flat) v (by infer_instance)
    (.inr v.isOpenMap)
  let T : Test S := .of (spPreimage (p ≫ v))
  have e : spMap T.ι = p ≫ v := spMap_spPreimage _
  rw [← e] at hp b
  refine ⟨T,(fun x => ((sigmaMk D).symm (p x)).1),
    (fpqc_spMap_iff _).mp ⟨⟨b,hp⟩,inferInstance⟩, ?_, ?_⟩
  · intro i
    have o : IsOpen {x : Σ j, D j | x.1 = i} := by
      rw [isOpen_sigma_iff]
      intro j
      by_cases k : j = i <;> simp [Set.preimage, k]
    exact o.preimage ((sigmaMk D).symm.continuous.comp p.continuous)
  · intro x
    change spMap T.ι x ∈ _
    rw [e, Scheme.Hom.comp_apply]
    obtain ⟨⟨i,y⟩,k⟩ := (sigmaMk D).surjective (p x)
    change v (p x) ∈ U ((sigmaMk D).symm (p x)).fst
    rw [← k, Homeomorph.symm_apply_apply, sigmaMk_mk, ← Scheme.Hom.comp_apply, face]
    exact (U i).range_ι.subset ⟨_,rfl⟩

variable {P} {p q r : X.Arg}

def Index.map (h : p ⟶ q) (a : Index P p) : Index P q where
  atIdx x := a.atIdx (h.base.sp x)
  isOpen i := (a.isOpen i).preimage h.base.sp.continuous
  good x := by
    rw [← h.comm, Sch.probe_mapT]
    exact a.good _

theorem Index.map_id (a : Index P p) : a.map (𝟙 p) = a := by
  apply Index.ext
  funext x
  change a.atIdx (spMap (.id _) x) = _
  rw [spMap_id]; rfl

theorem Index.map_map (a : Index P p) (h : p ⟶ q) (k : q ⟶ r) :
    (a.map h).map k = a.map (h ≫ k) := by
  apply Index.ext
  funext x
  change a.atIdx _ = a.atIdx (spMap (k.φ.comp h.φ) x)
  rw [spMap_comp]
  rfl

def Index.const {i} (s : Has P p i) : Index P p where
  atIdx _ := i
  isOpen j := by by_cases h : i=j <;> simp [h]
  good x := ((P i).contains_iff _).mp s ⟨_,rfl⟩

theorem Index.map_const {i} (h : p ⟶ q) (s : Has P p i) :
    (Index.const s).map h = Index.const (has_map P h s) := rfl

def context (H : ∀ x, ∃ i, x ∈ (P i).opens) : Ctx X where
  obj := Index P
  map := Index.map
  map_id := Index.map_id
  map_map i j s := s.map_map i j
  cover p := by
    obtain ⟨T,a,h,o,g⟩ := refinement p.S (fun i => X.probe p.x ⁻¹ᵁ (P i).opens)
      (fun _ => H _)
    refine ⟨_, p.to T, h, ⟨a,o,fun x => ?_⟩⟩
    change X.probe (X.mapT (p.S.to T) p.x) x ∈ _
    rw [Sch.probe_mapT]
    exact g _

def Single (a : Index P p) (i : I) : Prop := ∀ x, a.atIdx x = i

variable {a : Index P p} {i j : I}

theorem Single.has (s : Single a i) : Has P p i := by
  rw [Has, OpenSub.contains_iff]
  rintro _ ⟨x,rfl⟩
  exact s x ▸ a.good x

theorem Single.map (s : Single a i) (h : p ⟶ q) :
    Single (a.map h) i := fun _ => s _

theorem Single.eq [Nontrivial p.S] (s : Single a i) (t : Single a j) : i = j := by
  let x : PrimeSpectrum p.S := Classical.ofNonempty
  exact (s x).symm.trans (t x)

def Rel (a b : Index P p) (x : pˣ) : Prop :=
  ∃ (i j : I) (s : Single a i) (t : Single b j), c.g s.has t.has = x

theorem rel_map {a b : Index P p} {x} (h : c.Rel a b x) (u : p ⟶ q) :
    c.Rel (a.map u) (b.map u) (Units.map u.φ.toMonoidHom x) := by
  obtain ⟨i,j,s,t,rfl⟩ := h
  exact ⟨i,j,s.map u,t.map u,c.naturality u _ _⟩

theorem rel_unique {a b : Index P p} {x y} (h : c.Rel a b x) (k : c.Rel a b y) : x = y := by
  cases subsingleton_or_nontrivial p.S
  · exact Units.ext (Subsingleton.elim ..)
  · obtain ⟨i,j,s,t,rfl⟩ := h
    obtain ⟨i',j',s',t',rfl⟩ := k
    cases s.eq s'
    cases t.eq t'
    rfl

abbrev arr (p : X.Arg) {T} (h : p.S ⟶ T) :
    p ⟶ (⟨T,X.mapT h p.x⟩ : X.Arg) := ⟨h,rfl⟩

theorem local3 (a b d : Index P p) (x : p.S.sp) :
    ∃ (T : Test R) (h : p.S ⟶ T), h.Around x ∧ ∃ i j k,
      Single (a.map (arr p h)) i ∧ Single (b.map (arr p h)) j ∧ Single (d.map (arr p h)) k := by
  obtain ⟨T,h,w,k⟩ := Test.exists_around (S := p.S) (p := x)
    (V := ⟨_, (a.isOpen (a.atIdx x)).inter
      ((b.isOpen (b.atIdx x)).inter (d.isOpen (d.atIdx x)))⟩) ⟨rfl,rfl,rfl⟩
  exact ⟨T,h,w,_,_,_,fun y => (k ⟨y,rfl⟩).1,
    fun y => (k ⟨y,rfl⟩).2.1, fun y => (k ⟨y,rfl⟩).2.2⟩

def family (a b : Index P p) : (GS.Gm R).space.testFun.Family p.S where
  rel h x := c.Rel (a.map (arr p h)) (b.map (arr p h)) x
  unique := c.rel_unique
  map := by
    intro T U h x hx k
    let u := Arg.factor (arr p h) (arr p (h ≫ k)) k.φ rfl
    have m := c.rel_map hx u
    rw [Index.map_map, Index.map_map, show arr p h ≫ u = arr p (h ≫ k) from Arg.hom_ext rfl] at m
    exact m
  cover x := by
    obtain ⟨T,h,w,i,j,-,s,t,-⟩ := local3 a b b x
    exact ⟨T,h,w,_,i,j,s,t,rfl⟩

theorem units_eq {p : X.Arg} {x y : pˣ}
    (h : ∀ z, ∃ (T : Test R) (u : p.S ⟶ T), u.Around z ∧
      Units.map u.φ.toMonoidHom x = Units.map u.φ.toMonoidHom y) :
    x = y :=
  (GS.Gm R).space.testFun_isSheaf.sep (S := p.S) (x := x) (y := y) h

def app (a b : Index P p) : pˣ :=
  ((GS.Gm R).space.testFun_isSheaf.glue (c.family a b)).choose

theorem app_map_of_rel (a b : Index P p) (h : p ⟶ q)
    {y} (k : c.Rel (a.map h) (b.map h) y) :
    Units.map h.φ.toMonoidHom (c.app a b) = y := by
  induction h using Arg.under_induction with
  | _ T =>
    exact ((GS.Gm R).space.testFun_isSheaf.glue (c.family a b)).choose_spec
      (i := p.S.to T) (y := y) k

theorem app_map (a b : Index P p) (h : p ⟶ q) {i j}
    (s : Single (a.map h) i) (t : Single (b.map h) j) :
    Units.map h.φ.toMonoidHom (c.app a b) = c.g s.has t.has :=
  c.app_map_of_rel a b h ⟨_,_,s,t,rfl⟩

theorem natural (a b : Index P p) (h : p ⟶ q) :
    c.app (a.map h) (b.map h) = Units.map h.φ.toMonoidHom (c.app a b) := by
  apply units_eq (p := q)
  intro x
  obtain ⟨T,k,w,i,j,-,s,t,-⟩ := local3 (a.map h) (b.map h) (b.map h) x
  refine ⟨T,k,w,(c.app_map _ _ _ s t).trans ?_⟩
  have s' := s
  have t' := t
  rw [Index.map_map] at s' t'
  exact (c.app_map _ _ _ s' t').symm

theorem app_cocycle (a b d : Index P p) : c.app a b * c.app b d = c.app a d := by
  apply units_eq (p := p)
  intro x
  obtain ⟨T,k,w,i,j,l,s,t,u⟩ := local3 a b d x
  refine ⟨T,k,w,?_⟩
  rw [map_mul]
  change Units.map (arr p k).φ.toMonoidHom _ * Units.map (arr p k).φ.toMonoidHom _ = _
  exact (congrArg₂ _ (c.app_map _ _ _ s t) (c.app_map _ _ _ t u)).trans
    ((c.cocycle _ _ _).trans (c.app_map _ _ _ s u).symm)

def code (H : ∀ x, ∃ i, x ∈ (P i).opens) : (context H).Code where
  app := c.app
  cocycle := c.app_cocycle
  naturality _ _ _ := c.natural _ _ _

theorem app_const (s : Has P p i) (t : Has P p j) :
    c.app (Index.const s) (Index.const t) = c.g s t := by
  have e := c.app_map (Index.const s) (Index.const t) (𝟙 p) (i := i) (j := j)
    (fun _ => rfl) (fun _ => rfl)
  exact Units.ext (congrArg Units.val e)

end

public theorem effective (H : ∀ x, ∃ i, x ∈ (P i).opens) :
    ∃ L : LineBundle X, Nonempty (c.Realized L) := by
  obtain ⟨L,u,e⟩ := (c.code H).effective
  refine ⟨L, ⟨{
    frame := fun s => u.app (Index.const s)
    naturality := fun h _ s => u.naturality h (Index.const s)
    ratio := ?_
  }⟩⟩
  intro p i j s t
  change u.weight.app (Index.const s) (Index.const t) = _
  rw [e]
  exact c.app_const s t

end ZCocycle
end LineBundle
end BSD.Common

end OAI.NumberTheory.BirchSwinnertonDyer
