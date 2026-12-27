module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Score
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Context.Covers.Rigidity

/-! ## Leaflet -/

namespace OAI.NumberTheory.BirchSwinnertonDyer

@[expose] public noncomputable section
set_option maxHeartbeats 30000

namespace BSD.P4.Context.Covers

open P6 Motion P2 _root_.CategoryTheory CategoryTheory SharedCat _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Log

variable {C : Context} {k} {G : EdgeKit C.R.W.arch (Cab k)}
variable {s t z : Finset ℝ} {I J : Type} {u : I → ℝ} {v : J → ℝ}
variable {h : C.Covers G s}

abbrev prism (h : C.Covers G s) (u : I → ℝ) (m : I → Log.Shape) :
    (h.wx u).vp ⥤ (h.wx (u ∘ Sigma.fst (β := fun i => m i))).vp :=
  VP.reindex (row Sigma.fst)

/-- A moderate (here exponential) list of jointly tame integral pairs. -/
structure Leaflet (h : C.Covers G s) {I : Type} {u : I → ℝ} (X Y : (h.wx u).vp) where
  m : I → Log.Shape
  size : ExpLin u (fun i => Fintype.card (m i))
  c : (h.prism u m).obj X ⟶ (h.prism u m).obj Y
  b : (h.prism u m).obj Y ⟶ (h.prism u m).obj X

abbrev plate (h : C.Covers G s) (u : I → ℝ) (i : I × Cab k) :=
  RawOver ((Glass.clear C.R).live ((h.wx u).support i))

abbrev platenPane (h : C.Covers G s) (u : I → ℝ) (i : I × Cab k) :
    (h.wx u).vp ⥤ h.plate u i := VP.evalOver i

/-- Interpret external padding (including solo performance as the evident forgetting). -/
structure Lectern (h : C.Covers G s) {I : Type} (u : I → ℝ) where
  act (i : I × Cab k) : h.plate u i ⥤ Raw C.R.A
  additive (i) : (act i).Additive

attribute [instance] Lectern.additive

variable {d : Drum C.R (Cab k)}
variable {X Y X' Y' : (h.wx u).vp}

namespace Lectern
variable (P : Lectern h u)

abbrev solo (h : C.Covers G s) (u : I → ℝ) : Lectern h u :=
  ⟨fun _ => RawOver.forget _,fun _ => inferInstance⟩

abbrev along (r : J → I) : Lectern h (u ∘ r) :=
  ⟨fun i => P.act (row r i),fun i => P.additive (row r i)⟩

abbrev point (i) := h.platenPane u i ⋙ P.act i

abbrev band (d : Drum C.R (Cab k)) : (h.wx u).vp ⥤ d.Field I where
  obj X := ⟨fun i _ p => (P.point (i,p)).obj X⟩
  map f i _ p := (P.point (i,p)).map f
  map_id X := by funext i j p; exact (P.point (i,p)).map_id ..
  map_comp _ _ := by funext i j p; exact (P.point (i,p)).map_comp ..

instance : (P.band d).Additive where
  map_add := by intros; funext i j p; exact (P.point (i,p)).map_add ..

abbrev Line (d : Drum C.R (Cab k)) (X) :=
  (d.tempo u).Hom ((P.band d).obj X) ((P.band d).obj X)

abbrev Roll (d : Drum C.R (Cab k)) (X) :=
  d.Strip ((P.band d).obj X) ((P.band d).obj X)

end Lectern

namespace Leaflet
variable (A : h.Leaflet X Y)

abbrev ι (i : I) := (A.m i).carrier

abbrev Cpart (i : I) (r : A.ι i) (p) :
    (h.platenPane u (i,p)).obj X ⟶ (h.platenPane u (i,p)).obj Y :=
  (VP.evalOver (⟨i,r⟩,p)).map A.c

abbrev Bpart (i : I) (r : A.ι i) (p) :
    (h.platenPane u (i,p)).obj Y ⟶ (h.platenPane u (i,p)).obj X :=
  (VP.evalOver (⟨i,r⟩,p)).map A.b

variable (P : Lectern h u)

abbrev cb (i : I) (r : A.ι i) (p) := (P.act (i,p)).map (A.Cpart i r p)
abbrev bc (i : I) (r : A.ι i) (p) := (P.act (i,p)).map (A.Bpart i r p)

/-- Evaluation `C;α;B`, summing over the list. Applies as-is on padding:
each C,B acts with spectator. -/
def run (a : P.Line d Y) : P.Line d X :=
  d.roll A.ι A.size <|
    (d.tempo _).pre (((P.along Sigma.fst).band d).map A.c) <|
    (d.tempo _).post (d.zip Sigma.fst (.refl _) a)
      (((P.along Sigma.fst).band d).map A.b)

def raw (a : P.Roll d Y) : P.Roll d X :=
  fun i j e => ∑ r, (d.φ e).map (A.cb P i r _) ≫ a i j e ≫ (d.φ e).map (A.bc P i r _)

open Drum

lemma run_mark (a : P.Roll d Y) :
    A.run P (d.mark u a) = d.mark u (A.raw P a) := by
  erw [run,zip_mark,post_mark,pre_mark,roll_mark]
  apply congrArg
  funext i j e
  exact batch_apply ..

lemma run_ext (B : h.Leaflet X Y)
    (w : ∀ a : P.Roll d Y, A.raw P a = B.raw P a) (a : P.Line d Y) :
    A.run P a = B.run P a := by
  obtain ⟨a,rfl⟩ := d.mark_surj u a
  rw [run_mark,run_mark,w]

abbrev head (f : X' ⟶ X) (g : X ⟶ X') : h.Leaflet X' Y where
  m := A.m
  size := A.size
  c := (h.prism u A.m).map f ≫ A.c
  b := A.b ≫ (h.prism u A.m).map g

abbrev tail (f : Y ⟶ Y') (g : Y' ⟶ Y) : h.Leaflet X Y' where
  m := A.m
  size := A.size
  c := A.c ≫ (h.prism u A.m).map f
  b := (h.prism u A.m).map g ≫ A.b

lemma head_run (f : X' ⟶ X) (g : X ⟶ X') (a : P.Line d Y) :
    (A.head f g).run P a = (d.tempo u).pre ((P.band d).map f)
      ((d.tempo u).post (A.run P a) ((P.band d).map g)) := by
  obtain ⟨a,rfl⟩ := d.mark_surj u a
  erw [run_mark, run_mark, post_mark, pre_mark]
  apply congrArg
  funext i j e
  simp only [before, Drum.pre, after, post, raw, Preadditive.sum_comp, Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  have ce (p) : (A.head f g).cb P i r p = (P.point _).map f ≫ A.cb P i r p :=
    (P.act (i,p)).map_comp ((h.platenPane u _).map f) (A.Cpart i r p)
  have be (p) : (A.head f g).bc P i r p = A.bc P i r p ≫ (P.point _).map g :=
    (P.act (i,p)).map_comp (A.Bpart i r p) ((h.platenPane u _).map g)
  erw [ce, be, Functor.map_comp, Functor.map_comp]
  simp only [Category.assoc]

lemma tail_run (f : Y ⟶ Y') (g : Y' ⟶ Y) (a : P.Line d Y') :
    (A.tail f g).run P a = A.run P ((d.tempo u).pre ((P.band d).map f)
      ((d.tempo u).post a ((P.band d).map g))) := by
  obtain ⟨a,rfl⟩ := d.mark_surj u a
  erw [run_mark, post_mark, pre_mark, run_mark]
  apply congrArg
  funext i j e
  simp only [raw, before, Drum.pre, after, post]
  refine Finset.sum_congr rfl fun r _ => ?_
  have ce (p) : (A.tail f g).cb P i r p = A.cb P i r p ≫ (P.point _).map f :=
    (P.act (i,p)).map_comp (A.Cpart i r p) ((h.platenPane u _).map f)
  have be (p) : (A.tail f g).bc P i r p = (P.point _).map g ≫ A.bc P i r p :=
    (P.act (i,p)).map_comp ((h.platenPane u _).map g) (A.Bpart i r p)
  erw [ce, be, Functor.map_comp, Functor.map_comp]
  simp only [Category.assoc]

abbrev single (X : (h.wx u).vp) : h.Leaflet X X :=
  ⟨fun _ => 1, .const .., 𝟙 _, 𝟙 _⟩

lemma single_run (a : P.Line d X) : (single X).run P a = a := by
  obtain ⟨a,rfl⟩ := d.mark_surj u a
  rw [run_mark]
  apply congrArg
  funext i j e
  let E := h.platenPane u
  change ∑ _ : Unit, (d.φ e).map ((P.act _).map (𝟙 ((E _).obj X))) ≫ a i j e ≫
    (d.φ e).map ((P.act _).map (𝟙 ((E _).obj X))) = _
  erw [Fintype.sum_unique,CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
    CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]

abbrev mute (X Y : (h.wx u).vp) : h.Leaflet X Y :=
  ⟨fun _ => 0, .const .., 0, 0⟩

lemma mute_run (a : P.Line d Y) : (mute X Y).run P a = 0 := by
  obtain ⟨a,rfl⟩ := d.mark_surj u a
  rw [run_mark, ← map_zero (d.mark u)]
  apply congrArg
  funext i j e
  have : IsEmpty ((mute X Y).ι i) := inferInstanceAs (IsEmpty Empty)
  exact Fintype.sum_empty _

section
-- Combine two arrows on a disjoint union.
variable (m : Bool → I → Log.Shape)

abbrev many (i) := Log.Shape.sigma (fun b => m b i)

abbrev rowIx (m' : I → Log.Shape) (k : ℝ) :=
  (Σ i : I, m' i) × Cab k

abbrev weld (f : ∀ b, (h.prism u (m b)).obj X ⟶ (h.prism u (m b)).obj Y) :
    (h.prism u (many m)).obj X ⟶ (h.prism u (many m)).obj Y where
  raw a := (f a.1.2.1).raw (⟨a.1.1,a.1.2.2⟩,a.2)
  over a := (f a.1.2.1).over _
  good := by
    let S (b) : Set (rowIx (many m) k) := {a | a.1.2.1 = b}
    refine VP.Good.cover S (fun i => ⟨_,rfl⟩) fun b => ?_
    let r : S b → rowIx (m b) k :=
      fun a => (⟨a.1.1.1, cast (congrArg (fun b => (m b a.1.1.1).carrier) a.2) a.1.1.2.2⟩, a.1.2)
    let t := (VP.reindex r).map (f b)
    have eq : t.raw = (fun a : S b => (f a.1.1.2.1).raw (⟨a.1.1.1,a.1.1.2.2⟩,a.1.2)) := by
      funext a; rcases a with ⟨a,e⟩
      change a.1.2.1 = b at e
      subst b
      rfl
    erw [←eq]
    exact t.good
end

abbrev combine (As : Bool → h.Leaflet X Y) : h.Leaflet X Y where
  m := many (fun b => (As b).m)
  size := by
    change ExpLin u (fun i => Fintype.card (Σ b, (As b).ι i))
    simpa only [Fintype.card_sigma, Fintype.sum_bool, Nat.cast_add] using
      (As true).size.add (As false).size
  c := weld _ (fun b => (As b).c)
  b := weld _ (fun b => (As b).b)

lemma combine_run (As : Bool → h.Leaflet X Y) (a : P.Line d Y) :
    (combine As).run P a = (As true).run P a + (As false).run P a := by
  obtain ⟨a,rfl⟩ := d.mark_surj u a
  rw [run_mark,run_mark,run_mark,← map_add]
  apply congrArg
  funext i j e
  unfold raw
  erw [Fintype.sum_sigma, Fintype.sum_bool]
  rfl

variable (m : I → Log.Shape) (hm : ExpLin u (fun i => Fintype.card (m i)))
variable (B : h.Leaflet ((h.prism u m).obj X) ((h.prism u m).obj Y))

abbrev bundle (i) := Log.Shape.sigma fun r => B.m ⟨i,r⟩

abbrev unbundle (a : Σ i, bundle m B i) : Σ j, B.m j :=
  ⟨⟨a.1,a.2.1⟩,a.2.2⟩

include hm
abbrev flatten : h.Leaflet X Y where
  m := bundle m B
  size := by
    change ExpLin u (fun i => Fintype.card (Σ r, B.ι ⟨i,r⟩))
    simpa only [Fintype.card_sigma, Nat.cast_sum] using
      exp_fiber (fun i => m i) B.size hm
  c := (VP.reindex (row (unbundle m B))).map B.c
  b := (VP.reindex (row (unbundle m B))).map B.b

lemma flatten_run (a : P.Line d Y) :
    (flatten m hm B).run P a =
      d.roll _ hm (B.run (P.along Sigma.fst) (d.zip Sigma.fst (.refl _) a)) := by
  obtain ⟨a,rfl⟩ := d.mark_surj u a
  erw [run_mark,zip_mark,run_mark,roll_mark]
  apply congrArg
  funext i j e
  erw [batch_apply,raw,Fintype.sum_sigma]
  rfl

end Leaflet

end BSD.P4.Context.Covers
end

/-! ## Folio -/

@[expose] public noncomputable section
set_option maxHeartbeats 30000

namespace BSD.P4.Context.Covers

open P6 Motion P2 _root_.CategoryTheory CategoryTheory SharedCat _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Log

variable {C : Context} {k} {G : EdgeKit C.R.W.arch (Cab k)}
variable {s t z : Finset ℝ} {I J : Type} {u : I → ℝ} {v : J → ℝ}
variable {h : C.Covers G s}

open Drum
variable {d : Drum C.R (Cab k)} {P : Lectern h u}

/-- Perform in a temporary edge system after unspecified padding. -/
structure Recital (d : Drum C.R (Cab k)) (P : Lectern h u) where
  cast {w ps n} (x : h.Token u w ps n) : P.Line d x.obj
  along {w ps n w' qs m} {x : h.Token u w ps n} {y : h.Token u w' qs m} {f} :
    Arc x y f → (d.tempo u).Equivar ((P.band d).map f) (cast x) (cast y)

/-- A stock of performances closed under extension to batches. -/
structure Season (h : C.Covers G s) (d : Drum C.R (Cab k)) where
  has {I : Type} {u : I → ℝ} {P : Lectern h u} (R : Recital d P) : Prop
  guest {I : Type} {u : I → ℝ} {P : Lectern h u} {R : Recital d P}
    (e : has R) {J : Type} (r : J → I) :
    ∃ S : Recital d (P.along r), has S ∧
      ∀ {w n} (x : h.Token u w [] n), (d.tempo (u ∘ r)).Equivar
        (((P.along r).band d).map (x.cmp r (.refl _)).hom)
        (d.zip r (.refl _) (R.cast x)) (S.cast (x.pullOnly r))

namespace Reduction
variable {w ps n}

abbrev RowTo (x : h.Token u w ps n) :=
  h.Leaflet x.obj (h.heart u).obj

def Formula (x : h.Token u w ps n) (f : x.obj ⟶ x.obj) (A : RowTo x) :=
  ∀ {d : Drum C.R (Cab k)} (D : Season h d) {P : Lectern h u} (R : Recital d P), D.has R →
    (d.tempo u).pre ((P.band d).map f) (R.cast x) = A.run P (R.cast (h.heart u))

def tests (x : h.Token u w ps n) : AddSubmonoid (x.obj ⟶ x.obj) where
  carrier := {f | ∃ A, Formula x f A}
  zero_mem' := by
    refine ⟨.mute _ _,fun D _ R _ => ?_⟩
    rw [Leaflet.mute_run, Functor.map_zero, Bimod.zero_pre]
  add_mem' := by
    rintro f g ⟨A,e⟩ ⟨B,w⟩
    refine ⟨Leaflet.combine (fun b => cond b A B), fun D _ R t => ?_⟩
    rw [Leaflet.combine_run, Functor.map_add, Bimod.add_pre, e D R t, w D R t]
    rfl

lemma apply (x : h.Token u w ps n) {A} (e : Formula x (𝟙 _) A) (D : Season h d)
    (R : Recital d P) (t : D.has R) :
    R.cast x = A.run P (R.cast (h.heart u)) := by
  rw [← e D R t, CategoryTheory.Functor.map_id, Bimod.id_pre]

variable {w' qs m} {x : h.Token u w ps n} {y : h.Token u w' qs m}

lemma forward {f} (p : Arc x y f) (a : 𝟙 _ ∈ tests x) (g) : (g ≫ f) ∈ tests y := by
  obtain ⟨A,e⟩ := a
  refine ⟨A.head g f, fun D _ R t => ?_⟩
  rw [Leaflet.head_run, ← apply x e D R t, R.along p,
    Functor.map_comp, Bimod.comp_pre]

lemma back {f} (p : Arc x y f) (mono : IsSplitMono f) (a : 𝟙 _ ∈ tests y) :
    𝟙 _ ∈ tests x := by
  obtain ⟨A,e⟩ := a
  obtain ⟨⟨⟨g,w⟩⟩⟩ := mono
  refine ⟨A.head f g, fun D _ R t => ?_⟩
  rw [Leaflet.head_run, ← apply y e D R t,
    ← Bimod.pre_post, ← R.along p, Bimod.post_post, ← Functor.map_comp, w,
    CategoryTheory.Functor.map_id, Bimod.id_pre, Bimod.post_id]

section
variable {A B : Type*} [Category A] [Category B] [Preadditive B]
  (F : A ⥤ B) (M : Bimod B)
  {X Y : A} (i : X ≅ Y) {a : M.Hom (F.obj X) (F.obj X)}
  {b : M.Hom (F.obj Y) (F.obj Y)} (wf : M.Equivar (F.map i.hom) a b)
include wf

lemma recv : M.pre (F.map i.inv) (M.post a (F.map i.hom)) = b := by
  rw [wf, ← Bimod.comp_pre, ← Functor.map_comp, i.inv_hom_id,
    CategoryTheory.Functor.map_id, Bimod.id_pre]

lemma enter (g : Y ⟶ Y) :
    M.pre (F.map i.hom) (M.post (M.pre (F.map g) b) (F.map i.inv)) =
      M.pre (F.map (i.hom ≫ g ≫ i.inv)) a := by
  rw [Bimod.pre_post, ← recv F M i wf, Bimod.pre_post (a := M.post a _),
    Bimod.post_post, ← Functor.map_comp, i.hom_inv_id, CategoryTheory.Functor.map_id,
    Bimod.post_id, Functor.map_comp, Functor.map_comp, Bimod.comp_pre, Bimod.comp_pre]

end

private lemma rolled {X : (h.wx u).vp} (β : I → Type) [∀ i, Fintype (β i)]
    (hb : ExpLin u (fun i => Fintype.card (β i)))
    (a : P.Line d X) (f : X ⟶ X)
    (g : End ((VP.reindex (row (Sigma.fst (β := β)))).obj X))
    (w : ∀ i p, f.raw (i,p) = ∑ j : β i, g.raw (⟨i,j⟩,p)) :
    d.roll β hb ((d.tempo _).pre (((P.along Sigma.fst).band d).map g)
      (d.zip Sigma.fst (.refl _) a)) = (d.tempo u).pre ((P.band d).map f) a := by
  refine d.roll_pre (X := (P.band d).obj X) β hb a (((P.along Sigma.fst).band d).map g)
    ((P.band d).map f) fun i _ p => ?_
  have e : (VP.evalOver (i,p)).map f = ∑ j : β i, (VP.evalOver (⟨i,j⟩,p)).map g := by
    apply (RawOver.forget _).map_injective
    erw [Functor.map_sum]
    exact w i p
  change (P.act _).map ((VP.evalOver (i,p)).map f) = _
  erw [e,Functor.map_sum]
  rfl

set_option maxHeartbeats 60000 in
lemma batch (x : h.Token u w [] n)
    (β : I → Type) [∀ i, Fintype (β i)]
    (hb : ExpLin u (fun i => Fintype.card (β i))) {g}
    (hg : g ∈ tests (x.sig β))
    {f : x.obj ⟶ x.obj} (ht : ∀ i p, f.raw (i,p) = x.total β g i p) :
    f ∈ tests x := by
  classical
  obtain ⟨A,e⟩ := hg
  let m i := Log.Shape.of (β i)
  let r := Sigma.fst (β := β)
  let a := x.cmp r (.refl _)
  let b := (h.heart u).cmp r (.refl _)
  refine ⟨.flatten m hb ((A.tail b.inv b.hom).head a.hom a.inv), ?_⟩
  intro d D P R t
  obtain ⟨S,hS,q⟩ := D.guest t r
  let F := (P.along r).band d
  have u₁ := recv F _ b (a := d.zip r (.refl _) (R.cast (h.heart u))) (q (h.heart u))
  have u₂ := enter F _ a (a := d.zip r (.refl _) (R.cast x)) (q x) g
  have ea := e D S hS
  erw [Leaflet.flatten_run, Leaflet.head_run, Leaflet.tail_run, u₁, ← ea, u₂]
  exact (rolled β hb (R.cast x) f (a.hom ≫ g ≫ a.inv) ht).symm

def memo (h : C.Covers G s) : Memo h where
  seen := tests
  forward := forward
  back := back
  batch := batch

lemma seed : (memo h).Seed := by
  intro I u x
  refine ⟨.single _, fun D _ R _ => ?_⟩
  rw [Leaflet.single_run,CategoryTheory.Functor.map_id, Bimod.id_pre]

variable (x : h.Token u w [] n)

/-- Reduce to the carrier uniformly, including after padding. -/
theorem formula : ∃ A, Formula x (𝟙 _) A :=
  Memo.rigidity seed x

end Reduction

/-- One reduction fitting *every* performance. In particular it does not
depend on the padding. -/
noncomputable def Token.folio {w n} (x : h.Token u w [] n) :=
  (Reduction.formula x).choose

theorem Season.read (D : Season h d) (R : Recital d P) (t : D.has R)
    {w n} (x : h.Token u w [] n) :
    R.cast x = x.folio.run P (R.cast (h.heart u)) :=
  Reduction.apply x (Reduction.formula x).choose_spec D R t

end BSD.P4.Context.Covers
end

/-! ## Sheet -/

@[expose] public noncomputable section
set_option maxHeartbeats 30000

namespace BSD.P4.Context.Covers

open P6 Motion P2 _root_.CategoryTheory CategoryTheory SharedCat _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Log

variable {C : Context} {k} {G : EdgeKit C.R.W.arch (Cab k)}
variable {s t z : Finset ℝ} {I J : Type} {u : I → ℝ} {v : J → ℝ}
variable {h : C.Covers G s}

abbrev quaver (h : C.Covers G s) (u : I → ℝ) := vunit (h.wx u).vp

abbrev LineRow (h : C.Covers G s) {I : Type} {u : I → ℝ} (X : (h.wx u).vp) :=
  h.Leaflet X (h.quaver u)

noncomputable def retreat (h : C.Covers G s) (u : I → ℝ) :
    h.quaver u ⟶ (h.heart u).obj :=
  letI := h.entry_split u
  retraction (h.entry u)

lemma returns (h : C.Covers G s) (u : I → ℝ) :
    h.entry u ≫ h.retreat u = 𝟙 _ := by
  let := h.entry_split u
  exact IsSplitMono.id _

variable {w n}

abbrev Token.stave (x : h.Token u w [] n) : LineRow h x.obj :=
  x.folio.tail (h.entry u) (h.retreat u)

namespace Score
variable (S : h.Score)

abbrev edge {X : (h.wx u).vp} (L : h.LineRow X) : (h.pulse u S.d).Hom X X :=
  L.run (Lectern.solo _ _) (S.d.beat u S.p)

abbrev cant (u : I → ℝ) : Recital S.d (Lectern.solo h u) where
  cast := S.mark
  along := S.arc

abbrev solo : Season h S.d where
  has {I u P} R := (⟨P,R⟩ : Σ P : Lectern h u, Recital S.d P) = ⟨_,S.cant u⟩
  guest := by
    intro I u P R e J r
    cases e
    exact ⟨S.cant (u ∘ r),rfl,fun x => S.step x r _⟩

private lemma base (u : I → ℝ) :
    (h.pulse u S.d).pre (h.entry u) ((h.pulse u S.d).post (S.d.beat u S.p) (h.retreat u)) =
      S.mark (h.heart u) := by
  erw [← Bimod.pre_post, ← S.entry, Bimod.post_post, h.returns, Bimod.post_id]

/-- Uniform representatives, before transfer. -/
lemma edge_eq (x : h.Token u w [] n) : S.mark x = S.edge x.stave := by
  erw [edge, Token.stave, Leaflet.tail_run]
  exact (S.solo.read (S.cant u) rfl x).trans (congrArg _ (S.base u).symm)

end Score

end BSD.P4.Context.Covers
end

end OAI.NumberTheory.BirchSwinnertonDyer
