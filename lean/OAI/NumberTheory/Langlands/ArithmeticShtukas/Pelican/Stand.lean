module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican.Octave
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Aperture
public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.ShuttleSouvenir

/-!
# Stand

We use two stands (input scene and joint kernel) which offer
repertoires. A choir on such a stand is indexed by the
crate in the layout of the stand (not necessarily the layout
of the stage played on).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican

open _root_.CategoryTheory DG LatticeModifications PIT Supply Emission Probe Galley Shuttle

set_option backward.isDefEq.lazyProjDelta false

variable {K : Ac} [Tensor K] {S : Store} {I : Type} {U : UFrame I} [Serre.Available.{0}]
variable {x : Brine K S U} {z : Bow x} {F : Face} {L : Layout S}

variable (z F L) in
structure Stand (X : DGCat.{0}) where
  vertex : z.Cell F L → X.Obj
  pass : ∀ {c d}, z.Arrow F L c d → (vertex c ⟶ vertex d)

@[instance_reducible]
def mainStand (b : Dock z F L) : Stand z F L b.D where
  vertex c := b.cell c.y c.X
  pass := b.send

abbrev Range (z : Bow x) (L : Layout S) (B : Crate F) :=
  B.cells (z.hedge F L) z.v

variable {B : Crate F}

@[instance_reducible]
def decode (q : Range z L B) : z.Cell F L :=
  ⟨⟨q.grain.w,q.grain.width,q.grown.1.usage,q.grown.1.width⟩,⟨_,q.grown.1.bound⟩⟩

lemma core (q : Range z L B) : B.Core (decode q).y.width :=
  Crate.core_width q

@[instance_reducible]
def encode (c : z.Cell F L) (h : B.inside c.y.width) : Range z L B :=
  ⟨(z.name F L c).1.1,(z.name F L c).1.2,h⟩

def question {q r : Range z L B} (f : z.Arrow F L (decode q) (decode r)) :
    q ⟶ r :=
  catchEdge (H := z.hedge F L) q r f

namespace Stand

variable {X Y : DGCat.{0}} (a : Stand z F L X)

structure ChoirData (B : Crate F) where
  map {q r : Range z L B} (f : q ⟶ r) : a.vertex (decode q) ⟶ a.vertex (decode r)
  map_id (q : Range z L B) : map (𝟙 q) = 𝟙 _
  map_comp {p q r : Range z L B} (f : p ⟶ q) (g : q ⟶ r) :
    map (f ≫ g) = map f ≫ map g

@[instance_reducible]
def ChoirData.seed {a : Stand z F L X} (c : a.ChoirData B) :
    Range z L B ⥤ X.Obj where
  obj q := a.vertex (decode q)
  map := c.map
  map_id := c.map_id
  map_comp := c.map_comp

@[instance_reducible]
def ChoirData.choir {a : Stand z F L X} (c : a.ChoirData B) : Choir X where
  Index := Range z L B
  seed := c.seed

variable [Stable X] [Stable Y]

structure Sang (P : Price X.triCat) (c : a.ChoirData B) : Prop where
  rep : Repertoire P c.seed
  ask {q r : Range z L B} (f : z.Arrow F L (decode q) (decode r)) :
    c.seed.map (question f) = a.pass f
  hinged : Hinged (z.hedge F L) z.v

def Offers (P : Price X.triCat) : Prop :=
  ∀ B, ∃ c : a.ChoirData B, a.Sang P c

variable {a} {P : Price X.triCat} {Q : Price Y.triCat}

lemma Sang.split {c : a.ChoirData B} (h : a.Sang P c) {q r} (f : q ⟶ r) :
    c.seed.map f = 0 ∨
      ∃ g : z.Arrow F L (decode q) (decode r), c.seed.map f = a.pass g := by
  have := h.rep.additive
  rcases h.hinged.split f with rfl | ⟨g,rfl⟩
  · exact Or.inl (c.seed.map_zero _ _)
  exact Or.inr ⟨g,h.ask g⟩

def Tiny (a : Stand z F L X) :=
  ∀ c d, X.NoNeg (a.vertex c) (a.vertex d)

variable [MoritaLaw]

private lemma sang {s : Range z L B ⥤ X.Obj}
    (r : Repertoire P s) (n : a.Tiny)
    (hinged : Hinged (z.hedge F L) z.v)
    (e : ∀ q, s.obj q ≅ a.vertex (decode q))
    (ask : ∀ {p q} (f : z.Arrow F L (decode p) (decode q)),
      s.map (question f) ≫ (e q).hom = (e p).hom ≫ a.pass f) :
    ∃ c : a.ChoirData B, a.Sang P c := by
  let c : a.ChoirData B := {
    map := fun {p q} f => (e p).inv ≫ s.map f ≫ (e q).hom
    map_id := by simp
    map_comp := by intros; simp
  }
  have nat {p q} (f : p ⟶ q) : s.map f ≫ (e q).hom = (e p).hom ≫ c.seed.map f :=
    (Iso.hom_inv_id_assoc ..).symm
  exact ⟨c,r.via (NatIso.ofComponents e nat) (fun _ _ => n _ _),
    fun f => (cancel_epi _).mp ((nat _).symm.trans (ask f)),hinged⟩

lemma Offers.post {d : Stand z F L Y} (h : a.Offers P)
    (complete : Q.DirectComplete)
    (G : Enh X Y) [G.h.Full] [G.h.EssSurj]
    (b : P.MapBounded Q G.h) (t : d.Tiny)
    (e : ∀ i, G.ob (a.vertex i) ≅ d.vertex i)
    (nat : ∀ {i j} (f : z.Arrow F L i j),
      G.h.map (a.pass f) ≫ (e j).hom = (e i).hom ≫ d.pass f) :
    d.Offers Q := by

  intro B
  obtain ⟨c,r⟩ := h B
  refine sang (r.rep.post complete G b) t r.hinged (fun q => e _) ?_
  intro p q f
  rw [Functor.comp_map,r.ask]
  exact nat _

end Stand

abbrev Passes (b : Dock z F L) (s : ℕ → ℕ) : Prop :=
  Souvenir (z.hedge F L) z.v b.sec (G := relief (fun _ : Idle => True))
    b.gen (0 : Idle) s

open DG.Brand Carousel

lemma offersMain [MoritaLaw] {b : Dock z F L} {s} (h : Passes b s)
    {w : F → ℂ} (m : w ∈ F.cone.tube)
    (c : (b.price w).DirectComplete) (t : (mainStand b).Tiny) :
    (mainStand b).Offers (b.price w) := by
  let H := z.hedge F L
  let j := engrave H z.v (Graph.Rep.row b.gen (0 : Idle))
  intro B
  have sub : F ⊆ H.st.F := Finset.Subset.rfl
  let k := B.pour H z.v sub
  let f := B.restrict sub j
  have box : seq.Presents (B.scripts (b.price w) f) f := by
    refine (h.face sub rfl m ?_).box B
    change b.sec.P.Redeems (F.route F w) w
    rw [Face.route_self]
    exact .self m
  have prog : Program (b.price w) _ f := ⟨c,box,fun _ n => n.2⟩
  have r : Repertoire (b.price w) (k ⋙ cells j) := by
    refine ⟨_,_,prog,?_⟩
    unfold f Crate.restrict cells
    rw [DGCat.Obj.comp_h, Strict.enh_h, ← Functor.assoc, cpx.ι_map]
    rfl
  let e := h.read.some
  exact Stand.sang r t h.hinged (fun q => Graph.Rep.isoAt e (index (k.obj q)))
    (fun {p q} g => @e.hom.naturality (index (k.obj p)) (index (k.obj q)) g)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican
