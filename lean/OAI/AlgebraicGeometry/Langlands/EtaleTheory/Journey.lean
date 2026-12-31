module

public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.Connected.Basic
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Sh.Lisse

/-! # Journeys and the fiber functor -/

@[expose] public section

noncomputable section

set_option autoImplicit false

/-!
## Transport in finite locally constant sheaves

A journey between probe points transports all finite locally constant
sheaves, preserving all addressable clopen ternary predicates. In
particular this transport is additive and natural. Later we prove (under
a local connectedness condition) that journeys always exist on connected
bases, equip journeys with a compact topology and prove realization of
finite monodromies.
-/

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

open CategoryTheory Site Filter Topology

variable {S : Site} {X Y : Spc} {p q r : S.Pt X} {F G H : Sh S X}

namespace Sh

/-- The type of finite locally constant objects. -/
abbrev Lisse (S : Site) (X : Spc) := {F : Sh S X // F.FinLisse}

abbrev FinLisse.bundle (h : F.FinLisse) : Lisse S X := ⟨F,h⟩

/--
Clopen relation: evaluating it on any triple of sections gives a
locally constant truth value.
-/
def Addressable (P : ∀ p, F.pt p → G.pt p → H.pt p → Prop) : Prop :=
  ∀ ⦃U⦄ ⦃u : U ⟶ X⦄ ⦃s t w⦄, F.Mem u s → G.Mem u t → H.Mem u w → ∀ p, ∀ᶠ q in 𝓝 p,
    P _ (s q) (t q) (w q) ↔ P _ (s p) (t p) (w p)

theorem Addressable.pull {P : ∀ p, F.pt p → G.pt p → H.pt p → Prop} (h : Addressable P)
    (f : Y ⟶ X) :
    Addressable (F := F.pull f) (G := G.pull f) (H := H.pull f) (fun q => P (q.map f)) :=
  fun _U _u _s _t _w hs => h hs

theorem Apart.eventually_iff (h : F.Apart) {U} {u : U ⟶ X} {s t}
    (hs : F.Mem u s) (ht : F.Mem u t) (p) : ∀ᶠ q in 𝓝 p, s q = t q ↔ s p = t p := by
  by_cases e : s p = t p
  · exact (eventually_eq hs ht e).mono fun _ g => iff_of_true g e
  · exact (h.ne hs ht e).mono fun _ g => iff_of_false g e

end Sh

open Sh

/-- A transport between two points for finite locally constant sheaves. -/
structure Journey (p q : S.Pt X) where
  equiv : ∀ {F : Sh S X}, F.FinLisse → (F.pt p ≃ F.pt q)
  preserves {F G H : Sh S X}
      (hF : F.FinLisse) (hG : G.FinLisse) (hH : H.FinLisse)
      (P : ∀ p, F.pt p → G.pt p → H.pt p → Prop) :
    Addressable P → ∀ x y z,
      P q (equiv hF x) (equiv hG y) (equiv hH z) ↔ P p x y z

abbrev Loop (p : S.Pt X) := Journey p p

namespace Journey

def refl (p : S.Pt X) : Loop p where
  equiv _ := Equiv.refl _
  preserves _ _ _ _ _ _ _ _ := .rfl

def trans (a : Journey p q) (b : Journey q r) : Journey p r where
  equiv h := (a.equiv h).trans (b.equiv h)
  preserves i j k P h _ _ _ :=
    (b.preserves i j k P h _ _ _).trans (a.preserves i j k P h _ _ _)

def symm (a : Journey p q) : Journey q p where
  equiv h := (a.equiv h).symm
  preserves i j k P h x y z := by rw [← a.preserves i j k P h]; simp

def push (a : Journey p q) (f : X ⟶ Y) : Journey (p.map f) (q.map f) where
  equiv h := a.equiv (h.pull f)
  preserves i j k _ h := a.preserves (i.pull f) (j.pull f) (k.pull f) _ (h.pull f)

/-- Additive transport. -/
def map (a : Journey p q) (h : F.FinLisse) : F.pt p ≃+ F.pt q where
  toEquiv := a.equiv h
  map_add' x y := by
    refine (a.preserves h h h (fun _ x y z => z = x + y) ?_ x y (x+y)).mpr rfl
    intro _ _ _ _ _ hs ht hw
    exact h.apart.eventually_iff hw (F.add_mem hs ht)

theorem natural (a : Journey p q) (hF : F.FinLisse) (hG : G.FinLisse)
    (f : F.Hom G) (x : F.pt p) :
    a.map hG (f.pt p x) = f.pt q (a.map hF x) := by
  refine (a.preserves hF hF hG (fun _ x _ z => z = f.pt _ x) ?_ x x (f.pt p x)).mpr rfl
  intro _ _ _ _ _ hs _ hw
  exact hG.apart.eventually_iff hw (f.mem hs)

theorem pair (a : Journey p q) (hF : F.FinLisse) (hG : G.FinLisse) (hH : H.FinLisse)
    (f : F.Pair G H) (x : F.pt p) (y : G.pt p) :
    a.map hH (f.pt p x y) = f.pt q (a.map hF x) (a.map hG y) := by
  refine (a.preserves hF hG hH (fun _ x y z => z = f.pt _ x y) ?_ x y (f.pt p x y)).mpr rfl
  intro _ _ _ _ _ hs ht hw
  exact hH.apart.eventually_iff hw (f.mem hs ht)

theorem section_eq (a : Journey p q) (h : F.FinLisse) {s} (hs : F.Global s) :
    a.map h (s p) = s q := by
  refine (a.preserves h h h (fun p x _ _ => x = s p) ?_ (s p) (s p) (s p)).mpr rfl
  intro _ u _ _ _ ht _ _
  exact h.apart.eventually_iff ht (F.mem_pull hs u)

@[ext] theorem ext {a b : Journey p q}
    (e : ∀ {F : Sh S X} (h : F.FinLisse) (x : F.pt p), a.map h x = b.map h x) :
    a = b := by
  have : @Journey.equiv _ _ p q a = @Journey.equiv _ _ p q b := by
    funext F h
    exact Equiv.ext (e h)
  cases a; cases b; cases this; rfl

@[simp] theorem refl_map (h : F.FinLisse) :
    (refl p).map h = AddEquiv.refl _ := rfl
@[simp] theorem symm_map (a : Journey p q) (h : F.FinLisse) :
    a.symm.map h = (a.map h).symm := rfl
@[simp] theorem trans_map (a : Journey p q) (b : Journey q r) (h : F.FinLisse) :
    (a.trans b).map h = (a.map h).trans (b.map h) := rfl

instance : Group (Journey p p) where
  mul a b := b.trans a
  one := refl p
  inv := symm
  mul_assoc _ _ _ := rfl
  one_mul _ := rfl
  mul_one _ := rfl
  inv_mul_cancel a :=
    ext fun h x => (a.map h).symm_apply_apply x

@[simp] theorem mul_map (a b : Loop p) (h : F.FinLisse) :
    (a * b).map h = (b.map h).trans (a.map h) := rfl
@[simp] theorem inv_map (a : Loop p) (h : F.FinLisse) :
    a⁻¹.map h = (a.map h).symm := rfl
@[simp] theorem one_map (h : F.FinLisse) :
    (1 : Loop p).map h = AddEquiv.refl _ := rfl

end Journey

@[simps]
def Loop.pushHom (p : S.Pt X) (f : X ⟶ Y) : Loop p →* Loop (p.map f) where
  toFun a := a.push f
  map_one' := rfl
  map_mul' _ _ := rfl

@[simps]
def Sh.FinLisse.monodromy (h : F.FinLisse) (p : S.Pt X) :
    Loop p →* AddMonoid.End (F.pt p) where
  toFun a := (a.map h).toAddMonoidHom
  map_one' := rfl
  map_mul' _ _ := rfl

end OAI.AlgebraicGeometry.Langlands.EtaleTheory

/-!
## Topology of journeys

The topology is induced by coordinates, a product of discrete finite spaces.
The preservation constraints cut out a closed set.
-/

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Journey

open Site Sh Filter Topology
variable {S : Site} {X : Spc} {p q r : S.Pt X}

@[ext] structure Coord (p q : S.Pt X) (i : Lisse S X) where
  val : i.val.pt p ≃ i.val.pt q

variable {i : Lisse S X}

instance : Finite (Coord p q i) := by
  have := i.property.finite
  exact Finite.of_injective Coord.val fun _ _ => Coord.ext

instance : TopologicalSpace (Coord p q i) := ⊥
instance : DiscreteTopology (Coord p q i) := ⟨rfl⟩

abbrev Ambient (p q : S.Pt X) := ∀ i : Lisse S X, Coord p q i

def coords (a : Journey p q) : Ambient p q :=
  fun i => ⟨a.equiv i.property⟩

theorem injective_coords : Function.Injective (coords (p := p) (q := q)) := by
  intro a b h
  ext _ k x
  exact congrArg (fun u => Coord.val (u k.bundle) x) h

instance : TopologicalSpace (Journey p q) := .induced coords inferInstance

theorem embedding_coords : IsEmbedding (coords (p := p) (q := q)) :=
  ⟨⟨rfl⟩,injective_coords⟩

instance : T2Space (Journey p q) := embedding_coords.t2Space

/-- Preservation constraints at three coordinates. -/
def Triple {i j k : Lisse S X} (a : Coord p q i) (b : Coord p q j) (c : Coord p q k) : Prop :=
  ∀ (P : ∀ p, i.val.pt p → j.val.pt p → k.val.pt p → Prop), Addressable P → ∀ x y z,
    P q (a.val x) (b.val y) (c.val z) ↔ P p x y z

theorem closed_triple (i j k : Lisse S X) :
    IsClosed {a : Ambient p q | Triple (a i) (a j) (a k)} :=
  (isClosed_discrete {x : Coord p q i × Coord p q j × Coord p q k |
    Triple x.1 x.2.1 x.2.2}).preimage ((continuous_apply i).prodMk
      ((continuous_apply j).prodMk (continuous_apply k)))

theorem range_coords (a : Ambient p q) :
    a ∈ Set.range coords ↔ ∀ i j k, Triple (a i) (a j) (a k) := by
  constructor
  · rintro ⟨w,rfl⟩ i j k
    exact w.preserves i.property j.property k.property
  · intro h
    exact ⟨⟨fun k => (a k.bundle).val, fun i j k => h i.bundle j.bundle k.bundle⟩,rfl⟩

instance : CompactSpace (Journey p q) := by
  refine IsClosedEmbedding.compactSpace ⟨embedding_coords,?_⟩
  rw [show Set.range coords = ⋂ i, ⋂ j, ⋂ k, {a : Ambient p q | Triple (a i) (a j) (a k)}
    from Set.ext fun _ => by simp only [range_coords, Set.mem_iInter, Set.mem_ofPred_eq]]
  exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter (closed_triple i j)

variable {Z : Type*} [TopologicalSpace Z]

theorem continuous_iff {f : Z → Journey p q} :
    Continuous f ↔ ∀ {F : Sh S X} (h : F.FinLisse) (z : Z),
      ∀ᶠ y in 𝓝 z, (f y).map h = (f z).map h := by
  rw [embedding_coords.continuous_iff, continuous_pi_iff]
  constructor
  · intro e F h z
    have : ∀ᶠ y in 𝓝 z, (f y).coords h.bundle = (f z).coords h.bundle :=
      ((e h.bundle).continuousAt (x := z)) ((isOpen_discrete {_}).mem_nhds rfl)
    filter_upwards [this] with y hy
    ext x
    exact congrArg (fun u => Coord.val u x) hy
  · intro e i
    refine continuous_iff_continuousAt.mpr fun z => tendsto_const_nhds.congr' ?_
    filter_upwards [e i.property z] with y hy
    apply Coord.ext
    exact congrArg AddEquiv.toEquiv hy.symm

theorem locally_map (a : Journey p q) {F : Sh S X} (h : F.FinLisse) :
    ∀ᶠ b in 𝓝 a, b.map h = a.map h :=
  continuous_iff.mp continuous_id h a

theorem continuous_symm : Continuous (symm : Journey p q → _) := by
  refine continuous_iff.mpr fun h a => ?_
  filter_upwards [a.locally_map h] with b e
  exact congrArg AddEquiv.symm e

theorem continuous_trans {f : Z → Journey p q} {g : Z → Journey q r}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun z => (f z).trans (g z)) := by
  refine continuous_iff.mpr fun h z => ?_
  filter_upwards [continuous_iff.mp hf h z, continuous_iff.mp hg h z] with y e k
  rw [trans_map, trans_map, e, k]

instance : IsTopologicalGroup (Journey p p) where
  continuous_mul := continuous_trans continuous_snd continuous_fst
  continuous_inv := continuous_symm

open CategoryTheory

theorem continuous_push {Y : Spc} (u : X ⟶ Y) :
    Continuous (fun a : Journey p q => a.push u) :=
  continuous_iff.mpr fun h a => a.locally_map (h.pull u)

/-- Every neighborhood contains a basic one, given by fixing transport
on a finite list of sheaves. -/
theorem eventually_basis (a : Journey p q) {P : Journey p q → Prop} (h : ∀ᶠ b in 𝓝 a, P b) :
    ∃ t : Finset (Lisse S X), ∀ b : Journey p q,
      (∀ i ∈ t, b.map i.property = a.map i.property) → P b := by
  rw [embedding_coords.isInducing.nhds_eq_comap, nhds_pi] at h
  obtain ⟨s,hs,e⟩ := h
  obtain ⟨t,v,hv,hsub⟩ := Filter.mem_pi'.mp hs
  refine ⟨t,fun b hb => @e b (hsub ?_)⟩
  intro i hi
  have eq : b.coords i = a.coords i := Coord.ext (congrArg AddEquiv.toEquiv (hb i hi))
  rw [eq]
  exact mem_of_mem_nhds (hv i)

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Journey

/-!
## Existence of transport

On a connected base where charts can be refined by connected charts,
any two points can be joined by a journey. For finitely many coordinates,
local connectivity gives openness of equivalence classes given by agreeing
on *all* addressable relations. Hence the general result by compactness.
-/

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

open CategoryTheory Site Sh Journey Filter Topology

variable {S : Site} {X Y : Spc}

/-- Connected neighborhoods refine charts. -/
def Site.Refinable (S : Site) (X : Spc) : Prop :=
  ∀ ⦃Y⦄ ⦃u : Y ⟶ X⦄, S.Chart u → ∀ p : S.Pt Y,
    p.Near fun {V} _ => ConnectedSpace (S.Pt V)

theorem Site.Refinable.chart (h : S.Refinable X) {u : Y ⟶ X} (hu : S.Chart u) :
    S.Refinable Y :=
  fun _ _ hv => h (S.comp hv hu)

/-- Connected base on which we will prove full classification. -/
structure Site.PathBase (S : Site) (X : Spc) : Prop where
  conn : ConnectedSpace (S.Pt X)
  refines : S.Refinable X

theorem Site.Refinable.near (h : S.Refinable X) (p : S.Pt X) :
    p.Near fun {U} _ => S.PathBase U := by
  obtain ⟨_,_,hu,hc,e⟩ := h (S.id X) p
  exact ⟨_,_,hu,⟨hc,h.chart hu⟩,e⟩

theorem propagate {T : Type*} [TopologicalSpace T] [PreconnectedSpace T]
    {P : T → Prop} (h : ∀ x, ∀ᶠ y in 𝓝 x, P y ↔ P x)
    {x} (hx : P x) (z) : P z := by
  have e : IsClopen {x | P x} := by
    have o : IsOpen {x | P x} :=
      isOpen_iff_mem_nhds.mpr fun x hx => (h x).mono fun _ r => r.mpr hx
    have c : IsOpen {x | ¬ P x} :=
      isOpen_iff_mem_nhds.mpr fun x hx => (h x).mono fun _ r => r.not.mpr hx
    exact ⟨⟨c⟩,o⟩
  exact Set.ext_iff.mp (e.eq_univ ⟨x,hx⟩) z |>.mpr trivial

theorem Sh.near_framed (t : Finset (Lisse S X)) (p : S.Pt X) :
    p.Near fun u => ∀ i ∈ t, i.val.Framed u := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨_,_,S.id _,by simp,p,rfl⟩
  | @insert i t _ ih =>
    obtain ⟨_,u,hu,h,p,rfl⟩ := ih
    obtain ⟨_,v,hv,hi,q,rfl⟩ := (i.property.pull u).frame p
    refine ⟨_,_,S.comp hv hu, fun j hj => ?_,q,rfl⟩
    rcases Finset.mem_insert.mp hj with rfl | e
    · exact hi
    · exact (h j e).base v

namespace Journey

private def parts (t : Finset (Lisse S X)) (p q : S.Pt X) : Set (Ambient p q) :=
  {a | ∀ i ∈ t, ∀ j ∈ t,
    ∀ k ∈ t, Triple (a i) (a j) (a k)}

private theorem parts_equivalence (t : Finset (Lisse S X)) :
    Equivalence fun p q => (parts t p q).Nonempty := by
  constructor
  · intro p
    exact ⟨fun _ => ⟨Equiv.refl _⟩,fun _ _ _ _ _ _ _ _ _ _ _ => .rfl⟩
  · rintro p q ⟨a,ha⟩
    refine ⟨fun i => ⟨(a i).val.symm⟩, fun i hi j hj k hk P h x y z => ?_⟩
    rw [← ha i hi j hj k hk P h]
    simp
  · rintro p q r ⟨a,ha⟩ ⟨b,hb⟩
    exact ⟨fun i => ⟨(a i).val.trans (b i).val⟩, fun i hi j hj k hk P h x y z =>
      (hb i hi j hj k hk P h _ _ _).trans (ha i hi j hj k hk P h x y z)⟩

private theorem frame_parts [PreconnectedSpace (S.Pt Y)]
    {u : Y ⟶ X} (t : Finset (Lisse S X)) (h : ∀ i ∈ t, i.val.Framed u)
    (p q : S.Pt Y) : (parts t (p.map u) (q.map u)).Nonempty := by
  have coord (i : Lisse S X) : ∃ e : Coord (p.map u) (q.map u) i, i ∈ t →
      ∀ x, ∃ s, i.val.Mem u s ∧ s p = x ∧ s q = e.val x := by
    by_cases hi : i ∈ t
    · obtain ⟨I,_,s,hs,b⟩ := h i hi
      let a r := Equiv.ofBijective _ (b r)
      exact ⟨⟨(a p).symm.trans (a q)⟩, fun _ x => ⟨_, hs ((a p).symm x),
        (a p).apply_symm_apply x, rfl⟩⟩
    · let F := i.val.pull u
      have e : F.mass p = F.mass q := by
        refine propagate (P := fun r => F.mass p = F.mass r) (fun r => ?_) (x := p) rfl q
        exact ((i.property.pull u).card r).mono fun _ h => by rw [h]
      have := i.property.finite
      obtain ⟨w⟩ := Finite.card_eq.mp e
      exact ⟨⟨w⟩, fun g => (hi g).elim⟩
  choose a ha using coord
  refine ⟨a,fun i hi j hj k hk P h x y z => ?_⟩
  obtain ⟨b,hb,rfl,e⟩ := ha i hi x
  obtain ⟨c,hc,rfl,f⟩ := ha j hj y
  obtain ⟨d,hd,rfl,g⟩ := ha k hk z
  rw [← e,← f,← g]
  exact ⟨fun hq => propagate (h hb hc hd) hq p,
    fun hp => propagate (h hb hc hd) hp q⟩

private theorem all_parts (h : S.PathBase X) (t : Finset (Lisse S X)) (p q : S.Pt X) :
    (parts t p q).Nonempty := by
  have := h.conn
  have e := parts_equivalence t
  refine propagate (P := fun r => (parts t p r).Nonempty) (fun r => ?_) (e.refl p) q
  obtain ⟨_,u,hu,k,r,rfl⟩ := near_framed t r
  obtain ⟨_,v,hv,_,s,rfl⟩ := h.refines hu r
  refine Pt.eventually_iff.mpr ⟨_,_,S.comp hv hu,fun w => ?_,s,rfl⟩
  have a := frame_parts t (fun i hi => (k i hi).base v) s w
  exact ⟨fun b => e.trans b (e.symm a), fun b => e.trans b a⟩

end Journey

theorem Site.PathBase.journey (h : S.PathBase X) (p q : S.Pt X) :
    Nonempty (Journey p q) := by
  classical
  have anti : Antitone fun t => parts t p q :=
    fun _ _ sub _ ha i hi j hj k hk => ha i (sub hi) j (sub hj) k (sub hk)
  have closed (t) : IsClosed (parts t p q) := by
    simp only [parts,Set.ofPred_forall]
    repeat' refine isClosed_iInter fun _ => ?_
    exact closed_triple ..
  obtain ⟨a,ha⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed _
    anti.directed_ge (fun t => all_parts h t p q) (fun t => (closed t).isCompact) closed
  have : a ∈ Set.range coords :=
    (range_coords a).mpr fun i j k =>
      Set.mem_iInter.mp ha {i,j,k} i (by simp) j (by simp) k (by simp)
  obtain ⟨w,_⟩ := this
  exact ⟨w⟩

end OAI.AlgebraicGeometry.Langlands.EtaleTheory

/-!
## Recognition by journeys

On refinable spaces a relation is addressable iff invariant. Consequently
morphisms are precisely maps respecting journeys. Over a connected base
the latter can be tested by equivariance at a point.
-/

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

open CategoryTheory Site Sh Journey Filter Topology
variable {S : Site} {X U V : Spc} {F G H : Sh S X}

namespace Sh

variable {P : ∀ p, F.pt p → G.pt p → H.pt p → Prop}

/-- Addressable on the pullback along u. -/
abbrev AddressableOn (P : ∀ p, F.pt p → G.pt p → H.pt p → Prop) (u : U ⟶ X) : Prop :=
  Addressable (F := F.pull u) (G := G.pull u) (H := H.pull u) (fun p => P (p.map u))

open NumberTheory.Langlands.AG.Space in
theorem addressable_local (h : ∀ p : S.Pt X, p.Near (fun u => AddressableOn P u)) :
    Addressable P := by
  intro U u s t w hs ht hw p
  obtain ⟨_,v,hv,h,q,e⟩ := h (p.map u)
  obtain ⟨r,rfl,_⟩ := Pt.through e.symm
  have k : AddressableOn P (pb.fst u v ≫ u) := by
    rw [pb.condition]
    exact h.pull (pb.snd ..)
  let f := pb.fst u v
  exact Pt.eventually_of_chart (S.fst u hv)
    (k (u := 𝟙 _) (F.mem_pull hs f) (G.mem_pull ht f) (H.mem_pull hw f) r)

/-- A predicate on triples is addressable exactly if it respects all journeys. -/
theorem addressable_iff (h : S.Refinable X)
    (hF : F.FinLisse) (hG : G.FinLisse) (hH : H.FinLisse) :
    Addressable P ↔ ∀ {p q} (a : Journey p q) x y z,
      P q (a.map hF x) (a.map hG y) (a.map hH z) ↔ P p x y z := by
  classical
  refine ⟨fun hp _ _ a => a.preserves hF hG hH P hp, fun k =>
    addressable_local (fun p => ?_)⟩
  obtain ⟨_,u,hu,t,p,rfl⟩ := near_framed {hF.bundle,hG.bundle,hH.bundle} p
  obtain ⟨V,v,hv,hV,q,rfl⟩ := (h.chart hu).near p
  let w := v ≫ u
  obtain ⟨_,_,s,hs,bs⟩ : F.Framed w := (t hF.bundle (by simp)).base v
  obtain ⟨_,_,l,hl,bl⟩ : G.Framed w := (t hG.bundle (by simp)).base v
  obtain ⟨_,_,m,hm,bm⟩ : H.Framed w := (t hH.bundle (by simp)).base v
  refine ⟨_,w,S.comp hv hu,?_,q,rfl⟩
  intro W f x y z hx hy hz p
  obtain ⟨i,hi⟩ := (bs (p.map f)).2 (x p)
  obtain ⟨j,hj⟩ := (bl (p.map f)).2 (y p)
  obtain ⟨n,hn⟩ := (bm (p.map f)).2 (z p)
  filter_upwards [eventually_eq (F.mem_pull (hs i) f) hx hi,
    eventually_eq (G.mem_pull (hl j) f) hy hj,
    eventually_eq (H.mem_pull (hm n) f) hz hn] with r e g d
  obtain ⟨a⟩ := hV.journey (p.map f) (r.map f)
  rw [← hi, ← hj, ← hn, ← e, ← g, ← d]
  rw [← a.section_eq (hF.pull w) (hs i), ← a.section_eq (hG.pull w) (hl j),
    ← a.section_eq (hH.pull w) (hm n)]
  exact k (a.push w) ..

theorem mem_of_open_eq {u : U ⟶ X} (s : ∀ p, F.pt (Pt.map p u))
    (h : ∀ {V} {f : V ⟶ U} {t}, F.Mem (f ≫ u) t → ∀ p,
      s (Pt.map p f) = t p → ∀ᶠ q in 𝓝 p, s (Pt.map q f) = t q) :
    F.Mem u s := by
  refine F.mem_local s (fun p => ?_)
  suffices ∀ p (x : F.pt (Pt.map p u)), s p = x →
      p.Near (fun f => F.Mem (f ≫ u) (fun q => s (Pt.map q f))) from this _ _ rfl
  refine F.repr_pull u _ (fun _f hf t ht q e => ?_)
  obtain ⟨_,g,hg,k,r,rfl⟩ := Pt.eventually_iff.mp (h ht q e)
  refine ⟨_,_,S.comp hg hf,?_,r,rfl⟩
  exact Eq.mpr (congrArg (F.Mem _) (funext k)) (F.mem_pull ht g)

theorem mem_binary (h : S.Refinable X)
    (hF : F.FinLisse) (hG : G.FinLisse) (hH : H.FinLisse)
    (op : ∀ p, F.pt p → G.pt p → H.pt p)
    (nat : ∀ {p q} (a : Journey p q) x y,
      op q (a.map hF x) (a.map hG y) = a.map hH (op p x y))
    {u : U ⟶ X} {s t} (hs : F.Mem u s) (ht : G.Mem u t) :
    H.Mem u (fun p => op _ (s p) (t p)) := by
  have addr : Addressable (fun p x y z => op p x y = z) := by
    refine (addressable_iff h hF hG hH).mpr ?_
    intro p q a x y z
    rw [nat, (a.map hH).injective.eq_iff]
  refine mem_of_open_eq _ ?_
  intro V f w hw p e
  exact (addr (F.mem_pull hs f) (G.mem_pull ht f) hw p).mono fun _ k => k.mpr e

theorem FinLisse.global_iff (hF : F.FinLisse) (h : S.Refinable X)
    {s : ∀ p, F.pt p} :
    F.Global s ↔ ∀ {p q} (a : Journey p q), a.map hF (s p) = s q :=
  ⟨fun hs _ _ a => a.section_eq hF hs, fun k =>
    mem_binary h hF hF hF (fun p _ _ => s p) (fun a _ _ => (k a).symm)
      (F.zero_mem _) (F.zero_mem _)⟩

/-- Morphism induced by a compatible family. -/
def Hom.ofNatural (h : S.Refinable X) (hF : F.FinLisse) (hG : G.FinLisse)
    (f : ∀ p, F.pt p →+ G.pt p)
    (k : ∀ {p q} (a : Journey p q) x, a.map hG (f p x) = f q (a.map hF x)) :
    F.Hom G where
  pt := f
  mem hs :=
    mem_binary h hF hF hG (fun p x _ => f p x) (fun a x _ => (k a x).symm) hs hs

end Sh

namespace Site.PathBase

variable (h : S.PathBase X)

/-- Chosen journey, normalized for loops. -/
def route (p q : S.Pt X) : Journey p q :=
  let a r := (h.journey p r).some
  (a p).symm.trans (a q)

@[simp] theorem route_self (p) : h.route p p = 1 :=
  Journey.ext fun k x => ((h.journey p p).some.map k).apply_symm_apply x

include h
variable (hF : F.FinLisse) (hG : G.FinLisse)
include hF hG

theorem full {p} (f : F.pt p →+ G.pt p)
    (k : ∀ (a : Loop p) x, a.map hG (f x) = f (a.map hF x)) :
    ∃ g : F.Hom G, g.pt p = f := by
  let t := h.route p
  let w (q) := ((t q).map hG).toAddMonoidHom.comp (f.comp ((t q).map hF).symm.toAddMonoidHom)
  have nat {q r} (a : Journey q r) (x) : a.map hG (w q x) = w r (a.map hF x) := by
    obtain ⟨x,rfl⟩ := ((t q).map hF).surjective x
    apply ((t r).map hG).symm.injective
    simpa [w] using k (((t q).trans a).trans (t r).symm) x
  refine ⟨Hom.ofNatural h.refines hF hG w nat, show w p = f from ?_⟩
  simp [w,t]

theorem faithful (p : S.Pt X) :
    Function.Injective (fun f : F.Hom G => f.pt p) := by
  intro f g e
  change f.pt p = g.pt p at e
  ext q x
  let a := h.route p q
  obtain ⟨x,rfl⟩ := (a.map hF).surjective x
  rw [← a.natural hF hG, ← a.natural hF hG, e]

theorem injective {f : F.Hom G} {p} (hf : Function.Injective (f.pt p)) :
    f.Injective := by
  intro q x y e
  let a := h.route q p
  apply (a.map hF).injective
  apply hf
  rw [← a.natural hF hG, ← a.natural hF hG,e]

theorem surjective {f : F.Hom G} {p} (hf : Function.Surjective (f.pt p)) :
    f.Surjective := by
  intro q y
  let a := h.route p q
  obtain ⟨y,rfl⟩ := (a.map hG).surjective y
  obtain ⟨x,rfl⟩ := hf y
  exact ⟨_, (a.natural hF hG f x).symm⟩

theorem bijective {f : F.Hom G} {p} (hf : Function.Bijective (f.pt p)) :
    f.Bijective :=
  fun q => ⟨h.injective hF hG hf.1 q, h.surjective hF hG hf.2 q⟩

end Site.PathBase

end OAI.AlgebraicGeometry.Langlands.EtaleTheory
