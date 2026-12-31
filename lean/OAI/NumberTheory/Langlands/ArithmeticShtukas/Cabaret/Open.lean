module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cabaret.Wing
import OAI.NumberTheory.Langlands.LatticeModifications.ClockData.Topology

/-! Epoch stability of cues.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cabaret

open _root_.Filter _root_.Topology LatticeModifications Supply Anchor Almanac Stereo
open scoped Ac

section
variable {X : Type} [TopologicalSpace X] [LocallyCompactSpace X]
    {I : Type} {U : UFrame I} (E : U.Epoch)
    {x : X} {h : I → X}

lemma enters (t : Tendsto h U.f (𝓝 x)) {P : X → Prop}
    (a : ∀ᶠ y in 𝓝 x, P y) :
    ∀ᶠ i in U.f, ∃ y, P y ∧ Tendsto h (E.inn i).f (𝓝 y) := by
  obtain ⟨K,k,n,u⟩ := exists_compact_subset isOpen_interior (mem_interior_iff_mem_nhds.mpr a)
  filter_upwards [E.eventually_iff.mp (t.eventually (mem_interior_iff_mem_nhds.mp n))] with i e
  obtain ⟨y,m,w⟩ := k.ultrafilter_le_nhds' ((E.inn i).ultra.map h) e
  exact ⟨y,interior_subset (u m),w⟩

end

open ClockData
lemma native_open {Leg : Type} [Finite Leg] {c : ClockData Leg}
    {p l v} (a : c.Native p l v) :
    ∀ᶠ w in 𝓝 v, c.Native p l w := by
  have pos := eventually_all.mpr fun i =>
    (continuous_apply i).continuousAt.eventually (lt_mem_nhds (a.pos i))
  have ratio := eventually_all.mpr fun i => eventually_all.mpr fun j =>
    Tendsto.eventually_lt ((continuous_apply _).tendsto v)
      (tendsto_const_nhds.mul ((continuous_apply _).tendsto v)) (a.ratio i j)
  have pair : ∀ᶠ w in 𝓝 v, ∀ i j, v i < v j → w i < w j := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => eventually_all.mpr fun h => ?_
    exact Tendsto.eventually_lt ((continuous_apply i).tendsto v) ((continuous_apply j).tendsto v) h
  filter_upwards [pos,ratio,pair] with w hw r k
  exact ⟨hw,a.pairwise.imp fun h => k _ _ h,r⟩

variable {F : Type} [Field F] [NumberField F] {B : Backdrop} {S : FieldSetup F}
    {I J : Type} {W : I → WireSys B.N} {U : UFrame I}
    [GenericKit.{0}] [VelocityKit.{0}] [Serre.Available.{0}]
    {D : Daylight S} {good : Customs S B} {b : Pins} {p q : Program S W J b}
    {E : U.Epoch} {f g : Face}
    {τ : Tuner} {φ : ∀ i, Broadcast S B (W i) g τ}

omit [Serre.Available] [VelocityKit] in
lemma Program.Aims.enters (a : p.Aims U)
    (E : U.Epoch) {P : (S.clock.Panel → ℝ) → Prop}
    (nhds : ∀ᶠ v in 𝓝 p.speed, P v)
    (mem : ∀ w, b.col w ∈ g) :
    ∀ᶠ i in U.f, ∀ w t, Terrain.Climate (p.during (E.inn i)) g p.T t →
      P (draft p t w) := by
  refine eventually_all.mpr fun w => ?_
  have hh : Tendsto (fun j => S.clock.speed ((p.T j).colors (b.col w)))
      (p.during U).f (𝓝 p.speed) := by
    cases w
    · exact a.x
    · exact a.y
  have h := Cabaret.enters (E.left _) hh nhds
  filter_upwards [(U.eventually_bind).mp h] with i hi t clim
  obtain ⟨_,v,hv,tv⟩ := hi.exists
  have tw := (S.clock.continuous_speed.tendsto _).comp (clim.colors _ (mem w))
  rwa [show draft p t w = v from tendsto_nhds_unique tw tv]

structure Original (U : UFrame I) (s : I → Shipment)
    (z : I → Badge → ℕ) (r : Route I) : Prop where
  zoom : r.zoom = z
  shipments : ∀ᶠ i in U.f, r.shipment i = s i

omit [Serre.Available] [VelocityKit] [GenericKit] in
lemma Original.unique {s z} {r r' : Route I}
    (h : Original U s z r) (h' : Original U s z r') : r = r' := by
  obtain ⟨i,e,e'⟩ := (h.shipments.and h'.shipments).exists
  have hi := e.trans e'.symm
  apply Route.ext
  · simpa [Route.shipment] using congrArg (fun s => s.x.forget) hi
  · simpa [Route.shipment] using congrArg (fun s => s.y.forget) hi
  · simpa [Route.shipment] using congrArg (fun s => s.w.forget) hi
  exact h.zoom.trans h'.zoom.symm

abbrev Fee (D : Daylight S) (p : Program S W J b)
    (s : I → Shipment) (f : Face) (E : U.Epoch)
    (z : I → Badge → ℕ) (l : I → ℝ) (μ : ℝ) :=
  Liquid D f E z l (p.journal s) p.n μ

variable {s : I → Shipment} {z : I → Badge → ℕ} {l : I → ℝ} {μ : ℝ}

lemma look (fee : Fee D p s f E z l μ) (sub : f ⊆ g) :
    ∃ σ, (∀ i, σ < p.speed i) ∧ ∀ᶠ i in U.f, ∀ (t : p.Land),
      Terrain.Climate (p.during (E.inn i)) g p.T t → Terrain.Fits g t →
      ∃ r : Route I, Original (E.inn i) s z r ∧
        Flame D f (p.journal s).P (p.during (E.inn i)) t σ ((p.journal s).here r) := by
  obtain ⟨σ,w,h⟩ := fee.ignite
  refine ⟨σ,w,?_⟩
  filter_upwards [U.eventually_bind.mp h] with i hi t hc hf
  obtain ⟨_,v⟩ := hi.exists
  obtain ⟨X,Y,A,e⟩ := v t (hc.mono sub) (hf.mono sub)
  exact ⟨⟨X,Y,A,z⟩,⟨rfl, ((E.inn i).eventually_bind.mp e.route).mono fun _ j =>
    j.exists.choose_spec⟩,e⟩

lemma inn_ci {t : p.Land} {r : Route I} {σ : ℝ}
    (e : Flame D f (p.journal s).P (p.during U) t σ ((p.journal s).here r)) :
    U.CI := by
  have on : Terrain.On U f r.A r.zoom := sees e.frame
  have slot : r.A.slots = {b.x.1,b.y.1} := e.part.slots
  obtain ⟨x,hx,_⟩ := Finset.mem_image.mp (show b.x.1 ∈ r.A.slots by simp [slot])
  exact (on.flight.big x hx).ci

lemma playing (fee : Fee D p s f E z l μ)
    (sub : f ⊆ g) (mem : ∀ w, b.col w ∈ g) :
    ∃ P : (S.clock.Panel → ℝ) → Prop, (∀ᶠ v in 𝓝 p.speed, P v) ∧
    ∀ᶠ i in U.f, ∀ (e : Debut p), (p.camp e.land).Fair (E.inn i) g →
      (∀ w, P (e.speed w)) →
      ∃ r, Original (E.inn i) s z r ∧ Lights D s (E.inn i) g e r := by
  obtain ⟨σ,hσ,h⟩ := look fee sub
  have guard : ∀ᶠ v in 𝓝 p.speed, ∀ j, σ ≤ v j := eventually_all.mpr fun j =>
    ((continuous_apply j).tendsto _).eventually (le_mem_nhds (hσ j))
  refine ⟨_,(native_open fee.crown.native).and guard, ?_⟩
  filter_upwards [h] with i hi t fair vg
  obtain ⟨r,orig,e⟩ := hi t.land fair.climate fair.fits
  refine ⟨r,orig,e.toRegistered,?_,mem,?_⟩
  · intro w
    have on : Terrain.On (E.inn i) f r.A r.zoom := sees e.frame
    have choose : pan r w ⊆ r.A := by
      have eq : r.X ∪ r.Y = r.A := e.part.cat.eq
      rw [← eq]
      cases w
      · exact Finset.subset_union_left
      · exact Finset.subset_union_right
    exact ⟨(on.sub choose).face.trans sub,(on.sub choose).flight⟩
  · intro w x lit hit
    obtain ⟨n,v⟩ := vg w
    rw [← hit] at n v
    cases w
    · exact e.dawnX x lit n v
    · exact e.dawnY x lit n v

/-- Enough lit auditions on innings, with speed control on both sides.
Allows placing different shift constraints in the two roles. -/
def Partners (D : Daylight S) (good : Customs S B) (E : U.Epoch) (g : Face)
    (s : I → Shipment) (a : Role p) (a' : Role q)
    (r r' : Filter (Offset S.n F)) :=
  ∀ ⦃P P' : (S.clock.Panel → ℝ) → Prop⦄ ⦃R R' : Offset S.n F → Prop⦄,
    (∀ᶠ v in 𝓝 p.speed, P v) →
    (∀ᶠ v in 𝓝 q.speed, P' v) →
    (∀ᶠ z in r, R z) →
    (∀ᶠ z in r', R' z) →
    ∀ᶠ i in U.f, ∃ e e' t, Costarring D good (E.inn i) g a a' e e' ∧
      Lights D s (E.inn i) g e t ∧ Lights D s (E.inn i) g e' t ∧
      (∀ w, P (e.speed w)) ∧ (∀ w, P' (e'.speed w)) ∧
      R e.shift ∧ R' e'.shift

variable {a : Role p} {a' : Role q} {ν : ℝ}

lemma Partners.swap {r r'} (h : Partners D good E g s a a' r r') :
    Partners D good E g s a' a r' r := by
  intro _ _ _ _ x y u v
  filter_upwards [h y x v u] with i hi
  obtain ⟨_,_,_,w,j,j',z,z',d,d'⟩ := hi
  exact ⟨_,_,_,w.swap,j',j,z',z,d',d⟩

lemma Costar.partners (h : Costar D good E g a a')
    (fee : Fee D p s f E z l μ) (fee' : Fee D q s f E z l ν)
    (sub : f ⊆ g) (mem : ∀ w, b.col w ∈ g) :
    Partners D good E g s a a' (pure 1) (𝓝 1) := by
  obtain ⟨_,p,l⟩ := playing fee sub mem
  obtain ⟨_,q,r⟩ := playing fee' sub mem
  intro _ _ _ _ x y u v
  filter_upwards [l,r,h.innings (p.and x) (q.and y) v] with i hl hr h
  obtain ⟨e,e',w,z,z',d,d'⟩ := h
  obtain ⟨t,o,l⟩ := hl e w.left.fair (fun b => (z b).1)
  obtain ⟨t',o',r⟩ := hr e' w.right.fair (fun b => (z' b).1)
  obtain rfl := o.unique o'
  exact ⟨_,_,_,w,l,r,fun b => (z b).2,fun b => (z' b).2,by rw [d]; exact u,d'⟩

structure Lineup (good : Customs S B) (p : Program S W J b)
    (E : U.Epoch) (g : Face) : Prop where
  bright : p.n.Bright p.banner (p.during U) p.town
  ordinary : p.nest.shape.Ordinary
  works : p.run.Works U
  repeats : ∀ᶠ i in U.f, ∃ t, (p.camp t).Fair (E.inn i) g
  welcome : good p.o p.l

def Casts (D : Daylight S) (good : Customs S B) (p q : Program S W J b)
    (E : U.Epoch) (g : Face) : Prop :=
  p.n.Supports p.banner → q.n.Supports q.banner →
  ∀ A, p.banner.Nears (p.during U) (p.n.center p.banner p.town A) →
  ∀ H, 0 < H → ∀ d,
    ∃ (a : Role p) (a' : Role q), a.d = d ∧
      p.n.Reaches p.banner (p.during U) A H a.seat.c ∧ Costar D good E g a a'

structure Ensemble (D : Daylight S) (good : Customs S B) (p q : Program S W J b)
    (E : U.Epoch) (f g : Face) : Prop where
  sub : f ⊆ g
  mem : ∀ w, b.col w ∈ g
  left : Lineup good p E g
  right : Lineup good q E g
  casts : Casts D good p q E g
  casts' : Casts D good q p E g

omit [Serre.Available] in
lemma Ensemble.swap (h : Ensemble D good p q E f g) :
    Ensemble D good q p E f g :=
  ⟨h.sub,h.mem,h.right,h.left,h.casts',h.casts⟩

namespace Concert

variable (c : Concert good p q E f g)
include c

omit [Serre.Available] in
lemma mem (w) : b.col w ∈ g := by cases w <;> [exact c.x; exact c.y]

omit [Serre.Available] in
lemma lineup : Lineup good p E g := by
  refine ⟨c.left.bright,c.left.ordinary,c.works,?_,?_⟩
  · filter_upwards [c.repeats] with i h
    obtain ⟨_,_,_,_,_,_,w⟩ := h
    exact ⟨_,w.left.toFair⟩
  · obtain ⟨_,_,_,_,_,_,w⟩ := c.sings
    exact w.left.welcome

variable [∀ i, (W i).Attained] [∀ i, (W i).Independent]

lemma casts (k : Club D good) : Casts D good p q E g := by
  intro _ support A near H pos d
  obtain ⟨a,a',d',δ,τ,φ,reach,seat,seat',lim⟩ :=
    c.seats k.house support near pos d
  refine ⟨⟨a,d⟩,⟨a',d'⟩,rfl,reach,seat.near,seat'.near,?_⟩
  intro _ _ _ x y z
  filter_upwards [seat.repeats E,seat'.repeats E,enters E lim z,
    c.left.enters E x c.mem,c.right.enters E y c.mem,c.repeats]
    with i l r stay lx ly pair
  obtain ⟨_,_,_,_,_,_,w⟩ := pair
  obtain ⟨u,zu,tu⟩ := stay
  exact ⟨_,_,w.audition k l r tendsto_const_nhds tu,
    fun b => lx _ _ w.left.climate,
    fun b => ly _ _ w.right.climate, rfl,zu⟩

lemma ensemble (k : Club D good) : Ensemble D good p q E f g :=
  ⟨c.sub,c.mem,c.lineup,c.swap.lineup,c.casts k,c.swap.casts k⟩

end Concert

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cabaret
