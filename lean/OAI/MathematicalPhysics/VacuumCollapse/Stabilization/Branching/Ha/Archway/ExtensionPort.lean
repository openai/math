module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Archway.ExtensionLock
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Archway

/-!
# The nonlinear extension

We keep the lock (the choice of smooth switching) fixed near the
reference, to have good estimates for pads and hence use the lifted
problem of `Extension.Lock` also in the estimates. Everyone is in the
same spatial shop. For cubes the cost of using Reactor permits fairly
generous level losses.

* `Soft`: proximity in a high isotropic norm. Typically verified by
  applying a box estimate on a single edge.
* `Shield.cross`: solve the lifted problem for nearby data. We start
  from the new pad plus the *old* difference between solution and pad,
  and ask for an exact change in the residual. It's enough to specify
  this change in the shop, so we can give it by a globally small source
  and use Reactor.
* `Port`: a base equipped with lock and clipping threshold.
* `Moor`: a nearby match, without temporal periodicity. Used for
  uniqueness and hence justifying selection by approximate nearness.
* `Port.extend` and `Port.around`: extension properties.
* `Fleet`: a box of nearby data.
* `Port.moors`: the solution box estimate.
* `Port.extends_box` and `Port.lip`: extension estimates.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped Extensions.Matrix SmoothBranching.FilterAll
open SmoothBranching SmoothBranching.Ha

open Set Filter Branching.Ground SmoothBranching.Ground Branching.WJ SmoothBranching.WJ Branching.EAlg SmoothBranching.EAlg Branching.Gear SmoothBranching.Gear Branching.Ultra SmoothBranching.Ultra Reactor
open scoped Topology ContDiff Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise
open scoped FastGround

sb_fix_matrix

local notation "G" => Ten ℝ
local notation "U" => Ground G
local notation "Xi" => Slots ℝ

attribute [local irreducible] Nat.sub

variable {θ : Turf} {P r : ℝ} {γ k : ℕ} {e : Setup} {ξ : Xi} {u : U}

open Branching.Micro SmoothBranching.Micro
open Extension (Input Pair Base Close ClosePair Match)
variable {L : Lock} {b : Pair} {j : ℕ}

/-! ## Proximity calculus -/

variable {v : U} {u' v' : Hy U}

structure Soft (k : ℕ) (u : U) (v : Hy U) : Prop where
  layer : Layer k u
  per : Ev (v.Per univ)
  tiny : v-u ≺₀g[Iso k univ] 1

namespace Soft

variable (h : Soft k u u')
include h

theorem atLayer : Ev (Layer k u') :=
  filter_all _i => ⟨¡(iso_near h.layer.iso h.tiny), ¡(h.per)⟩

theorem down (le : j ≤ k) : Soft j u u' :=
  ⟨h.layer.down le,h.per,h.tiny.map (.of_forall (fun _ m => Iso_of_le m le))⟩

theorem add (g : Soft k v v') : Soft k (u+v) (u'+v') :=
  ⟨h.layer.add g.layer,filter_all _i => ((¡(h.atLayer)).add ¡(g.atLayer)).per,
    (Iso_evValid.add h.tiny g.tiny).congr (.of_forall (by intro; abel))⟩

theorem sub (g : Soft k v v') : Soft k (u-v) (u'-v') :=
  ⟨h.layer.sub g.layer,filter_all _i => ((¡(h.atLayer)).sub ¡(g.atLayer)).per,
    (Iso_evValid.sub h.tiny g.tiny).congr (.of_forall (by intro; abel))⟩

theorem edge : ∀ᶠ a : Edge in atTop, tip u u' ≲g[(Iso k univ).box a.box] 1 :=
  Edge.eventually Iso_valid (Iso_valid.bound_const h.layer.iso) h.tiny

omit h

theorem const (g : Layer k u) : Soft k u u :=
  ⟨g,.of_forall g.per,Iso_evValid.zero.congr (.of_forall (sub_self _).symm)⟩

theorem zero (p : Ev (u'.Per univ)) (t : u' ≺₀g[Iso k univ] 1) : Soft k 0 u' :=
  ⟨.zero,p,t.congr (.of_forall (sub_zero _).symm)⟩

variable [RegAPI]

include h in
theorem cargo (le : j+13 ≤ k) : ∀ᶠ a : Edge in atTop, Cargo a.box j (tip u u') :=
  h.edge.mono fun a g => Cargo.of_iso a.dim g
    (a.all_iff.mpr ⟨.of_forall h.layer.per,h.per⟩) le

theorem of_cargo {a : Edge} {x : HC U} (g : Cargo a.box k x) (l : Ev (left x = u)) :
    Soft k u (right x) := by
  have i := g.iso
  obtain ⟨p,q⟩ := a.all_iff.mp g.per
  have m := ((a.iff Iso_valid).mp i).1.mem
  have r : Ev (Layer k u) := by
    filter_upwards [l,m,p] with n e h t
    exact e ▸ (⟨h,t⟩ : Layer _ _)
  exact ⟨ev_const.mp r,q,(a.diff Iso_valid i).congr (filter_all _i => congrArg _ ¡l)⟩

include h

theorem project [ParaPhysAPI] (r) (le : j+13 ≤ k) : Soft j (project r u) (project r u') := by
  obtain ⟨_,g⟩ := (h.cargo le).exists
  exact (of_cargo (u := Archway.project r u) (project_cargo g) (.of_forall rfl) :)

theorem dress [MoserAPI] (g : Soft k v v') (le : j+13 ≤ k) :
    Soft j (dress u v) (dress u' v') := by
  obtain ⟨_,m⟩ := ((g.sub h).cargo le).exists
  exact (h.down (by omega)).add
    (of_cargo (bind_cargo m) (.of_forall rfl))
end Soft

theorem East.keeps [ClipAPI] (h : East γ r P e ξ u k)
    (t : u' - u ≺₀g[Iso j univ] 1) :
    Ev (Ready γ (ke r) u') := by
  obtain ⟨_,pos,g⟩ := ClipAPI.ready_open (isCompact_ke _) (ct h.cd) h.pos h.periodic h.ready
  exact filter_all _i => g _ fun _ _ _ => (¡(iso_close t pos)) _ _

theorem East.layer (h : East γ r P e ξ u k) : Layer k u := ⟨h.iso,h.per⟩

theorem East.harp (h : East γ r P e ξ u k) : Harp r (e.expand ξ) :=
  ⟨h.core.toArena,h.shape1⟩

variable {e' : Hy Setup} {ξ' : Hy Xi}

theorem Shield.lit [ClipAPI] [Extension.Stability] [PanelAPI] (h : Shield γ θ r P e ξ u k)
    (n : Nearby P k e ξ e' ξ') (m : Soft k u u') (q : Ev (Function.Periodic u' P)) :
    Lit γ P (chamber r e ξ u) k (chamber r e' ξ' u') :=
  ⟨h.calm n m.per m.tiny,filter_all _i =>
    ((¡(h.near n m.per q m.tiny)).hub h.one rim).equipped⟩

theorem Nearby.harp (n : Nearby P k e ξ e' ξ') (hr : Radius r) (hi : 1 ≤ k) :
    Ev (Harp r (e'.expand ξ')) :=
  filter_all _i => ⟨arena ¡(n.right) hr,((¡(n.right)).shape _).of_le (by exact_mod_cast hi)⟩

theorem Nearby.periodic (n : Nearby P k e ξ e' ξ') : Ev ((e'.expand ξ').Periodic P) :=
  filter_all _i => (¡(n.right)).periodic.expand ¡(n.valid)

theorem East.soft_gap [Wiring.API] [RegAPI] [ClipAPI] [MoserAPI]
    (h : East γ r P e ξ u k) (n : Nearby P k e ξ e' ξ')
    {p : U} {p' : Hy U} (m : Soft k p p') (l : Soft k u u')
    (le : j+15 ≤ k) (hi : 1 ≤ j) :
    Soft j (gap γ (e.expand ξ) p u) (gap γ (e'.expand ξ') p' u') := by
  obtain ⟨_,g,c,d⟩ := ((rig_edge h.shape h.periodicScene n.like
    (j := j+13) (by omega)).and
    ((m.cargo (j := j+2) le).and (l.cargo (j := j+2) le))).exists
  exact (Soft.of_cargo (u := gap γ (e.expand ξ) p u)
    (gap_cargo (γ := γ) g c d le_rfl hi) (.of_forall rfl) :)

/-! ## The lifted problem -/

namespace Shield

variable [PanelAPI] [RegAPI] [Reactor.API] [Entry]

theorem unique [ParaPhysAPI] (h : Shield γ θ r P e ξ u k)
    (n : Nearby P k e ξ e' ξ')
    (l : Soft k u u') (m : Soft k u v') {p : Hy U}
    (a : Ev (Place p u')) (b : Ev (Place p v'))
    (g : Ev (Passage γ (e'.expand ξ') p u'))
    (f : Ev (Passage γ (e'.expand ξ') p v')) :
    Ev (u' = v') := by
  have le : 7 ≤ k := le_trans (by decide) h.range.1
  have c : Ev (Corr γ (chamber r e' ξ' v') 0 (u'-v')) := by
    filter_upwards [l.atLayer,m.atLayer,a,b,g,f] with i x y a b g f
    refine ⟨a.fit b r (x.down le) (y.down le),(x.sub y).per,fun t z hz => ?_⟩
    change (clip γ).eval _ (v' + _) t z - _ = 0
    rw [add_sub_cancel]
    exact sub_eq_zero.mpr ((g t hz).trans (f t hz).symm)
  have z := Reactor.API.control h.working (h.calm n m.per m.tiny) c
    ((Iso_evValid.sub l.tiny m.tiny).congr (.of_forall (sub_sub_sub_cancel_right ..)))
    (.of_forall fun _ _ => TPer.zero) (δ := 0) Iso_evValid.zero
  exact (Iso_evValid.zero_iff.mp z).mono fun h => funext fun t => funext fun y =>
    sub_eq_zero.mp (norm_le_zero_iff.mp (Iso_eval h (mem_univ t) y))

variable [ClipAPI] [Extension.Stability] [Wiring.API] [MoserAPI]

theorem cross (h : Shield γ θ r P e ξ u k)
    (n : Nearby P k e ξ e' ξ') (hi : 700000 ≤ k)
    {p : U} {p' : Hy U} (m : Soft k p p')
    (pp : Function.Periodic p P) (pp' : Ev (Function.Periodic p' P))
    (pl : Place p u) (pass : Passage γ (e.expand ξ) p u) :
    ∃ y : Hy U, Soft (k-115) u y ∧ Ev (Function.Periodic y P) ∧ Ev (Place p' y) ∧
      Ev (Passage γ (e'.expand ξ') p' y) := by
  let x : Hy U := p'+(u-p)
  have xp : Ev (Function.Periodic x P) :=
    filter_all _i => (¡pp').add (h.periodic.sub pp)
  have px : Ev (Place p' x) :=
    .of_forall (Place.refl.add (pl.sub .refl))
  have xs : Soft k u x := by
    have a := m.add (.const (h.layer.sub m.layer))
    rwa [add_sub_cancel] at a
  let g' : Hy U := gap γ (e'.expand ξ') p' x
  have d : Soft (k-15) 0 g' :=
    pass.zero ▸ h.soft_gap n m xs (by omega) (by omega)
  have force : SmallForce (k-15) (chamber r e' ξ' x) g' := by
    refine ⟨?_,d.tiny.congr (.of_forall (sub_zero _))⟩
    filter_upwards [n.harp h.core.radius (by omega),m.atLayer,xs.atLayer,px,d.per]
      with _ a b c t l
    have v := a.vacant (γ := γ) (b.screen (by omega)) (c.screen (by omega)) t
    exact ⟨l, v.safe (r := r)⟩
  have le := Nat.sub_le k 15
  have h₀ := h.down (by omega) le
  have o := Reactor.API.solves h₀.working (h₀.lit (n.down le) (xs.down le) xp) force
  let w : Hy U := solve γ (k-15) (chamber r e' ξ' x) g'
  have ws : Soft (k-15-100) 0 w := Soft.zero (o.corr.mono fun a => a.per) o.tiny
  rw [Nat.sub_sub] at ws
  refine ⟨x+w,by simpa using (xs.down (by omega)).add ws,?_,?_,?_⟩
  · filter_upwards [xp,n.periodic,pp',o.period] with _ a b c r
    exact a.add (r ⟨fun _ => rfl,b,a⟩
      (gap_periodic b c a))
  · filter_upwards [px,ws.atLayer,o.corr] with _ a b c
    exact place_corr (r := r) a (b.screen (by omega)).cd c
  · exact filter_all _i => passage_corr (r := r) ¡(o.corr)

end Shield

/-! ## Background and nearby data -/

abbrev scene (a : Input) := a.east.expand a.ξ
abbrev pad (L : Lock) (a : Input) := L.pad a.u
abbrev lifted (L : Lock) (b : Pair) := dress (pad L b.toInput) b.v

structure Port (γ : ℕ) (L : Lock) (θ : Turf) (r P : ℝ) (k : ℕ)
    (b : Pair) : Prop extends Base θ r P k b where
  high : 700000 ≤ k
  opening : Opened γ L b.u
  shield : Shield γ θ r P b.east b.ξ b.v k

theorem port [ClipAPI] (rg : Extension.Range θ k) (h : Base θ r P k b) :
    ∃ γ L, Port γ L θ r P k b := by
  have high := rg.1
  obtain ⟨γ,g,L,o⟩ := ((shield (of_range rg) h.safe).and
    (opened h.transfer.tunnel (ct (show b.u.Class 2 univ from iso_cd h.iso (by omega)))
      h.safe.studio.setup.periodic.pos h.periodic)).exists
  exact ⟨γ,L,h,by omega,o,g⟩

variable {a : Input} {x : Hy Input}

theorem nearby (g : Close P k a x) :
    Nearby P k a.east a.ξ x.east x.ξ :=
  ⟨g.keys,g.right,g.valid,g.wires,g.xi⟩

theorem close_down (g : Close P k a x) (le : j ≤ k) : Close P j a x :=
  let n := (nearby g).down le
  ⟨g.keys,n.right,g.valid,g.periodic,n.wires,g.xi,
    g.u.map (.of_forall fun _ m => Iso_of_le m le)⟩

theorem mem_down (h : (Iso k univ).mem u) (le : j ≤ k) : (Iso j univ).mem u :=
  ⟨_, Iso_of_le h.choose_spec le⟩

theorem base_down (h : Base θ r P k b) (le : j ≤ k) : Base θ r P j b :=
  ⟨safe_down h.safe le,h.transfer,h.canon,mem_down h.iso le,h.periodic⟩

namespace Port

variable (h : Port γ L θ r P k b)
include h

theorem down (hi : 700000 ≤ j) (le : j ≤ k) : Port γ L θ r P j b :=
  ⟨base_down h.toBase le,hi,h.opening,h.shield.down (by omega) le⟩

theorem rge (hi : 1000000 ≤ k) : Extension.Range θ k := ⟨hi,h.shield.range.2⟩

theorem self_match : Match r b := ⟨h.transfer,h.safe.per,h.canon⟩

theorem self_close : Close P k b.toInput b.toInput := by
  have a := nearby_fixed h.safe.studio.setup (.of_forall h.safe.studio.valid)
    (ξ := b.ξ) (by simp only [sub_self]; exact slotsGauge_valid.evValid.zero)
  exact ⟨a.keys,a.right,a.valid,.of_forall h.periodic,a.wires,a.xi,
    by simp only [sub_self]; exact Iso_evValid.zero⟩

theorem radius : Radius r := h.safe.studio.radius

theorem layer : Layer k b.v := h.shield.layer

theorem cd : b.u.Class 2 univ := iso_cd h.iso (le_trans (by decide) h.high)

theorem harp : Harp r (scene b.toInput) := h.shield.harp

theorem padP : Function.Periodic (pad L b.toInput) P := L.pad_periodic h.periodic

theorem iso_near' (g : Close P k b.toInput x) : Ev ((Iso k univ).mem x.u) :=
  iso_near h.iso g.u

section
variable [RegAPI] [MoserAPI]

theorem spec :
    Layer (k-20) (pad L b.toInput) ∧ Pad γ b.u (pad L b.toInput) := by
  have hi := h.high
  exact h.opening.pad h.iso (by omega) (by omega)

variable [ClipAPI] [PanelAPI]

theorem rise :
    Layer (k-50) (lifted L b) ∧ Place (pad L b.toInput) (lifted L b) ∧
    Same r (lifted L b) b.v ∧ Passage γ (scene b.toInput) (pad L b.toInput) (lifted L b) ∧
    project r (lifted L b) = b.v := by
  have hi := h.high
  exact h.spec.2.raise h.harp h.spec.1 (h.layer.down (by omega))
    h.transfer h.canon h.shield.ready (by omega) (by omega)

theorem post [Extension.Stability] :
    Shield γ θ r P b.east b.ξ (lifted L b) (k-50) := by
  have hi := h.high
  exact (h.shield.down (by omega) (by omega)).same h.rise.2.2.1.symm h.rise.1.iso h.rise.1.per
    (dress_periodic h.padP h.safe.periodic)

end

variable (g : Close P k b.toInput x)
include g

theorem harp' : Ev (Harp r (scene x)) :=
  (nearby g).harp h.radius (le_trans (by decide) h.high)

theorem opening' [ClipAPI] [PanelAPI] : Ev (Opened γ L x.u) :=
  h.opening.near (ct h.cd) h.shield.pos h.periodic g.u

variable [RegAPI] [MoserAPI]

theorem soft_pad : Soft (k-20) (pad L b.toInput) (pad L x) := by
  have hi := h.high
  obtain ⟨a,d⟩ := (Edge.eventually (x := tip b.u x.u) Iso_valid
    (Iso_valid.bound_const h.iso) g.u).exists
  exact (Soft.of_cargo (u := pad L b.toInput) (L.pad_cargo a.dim d (j := k-20) (by omega))
    (.of_forall rfl) :)

theorem soft_lift (m : Soft k b.v v') : Soft (k-50) (lifted L b) (lifted L ⟨x,v'⟩) := by
  have hi := h.high
  exact (h.soft_pad g).dress (m.down (by omega)) (by omega)

variable [ClipAPI] [PanelAPI]

theorem spec' : Ev (Pad γ x.u (pad L x)) := by
  have hi := h.high
  exact filter_all _i => ((¡(h.opening' g)).pad ¡(h.iso_near' g)
    (j := k-20) (by omega) (by omega)).2

end Port

/-- A matching field near the fixed one. -/
structure Moor (r : ℝ) (k : ℕ) (b : Pair) (x : Hy Input) (y : Hy U) : Prop where
  joins : Ev (Match r ⟨x,y⟩)
  tiny : y - b.v ≺₀g[Iso k univ] 1

variable {y : Hy U}

theorem Moor.congr (m : Moor r k b x y) (e : Ev (y = v')) : Moor r k b x v' where
  joins := by
    filter_upwards [m.joins,e] with _ h e
    exact e ▸ h
  tiny := m.tiny.congr (filter_all _i => congrArg (· - b.v) ¡e)

theorem Moor.down (m : Moor r k b x y) (le : j ≤ k) : Moor r j b x y :=
  ⟨m.joins,m.tiny.map (.of_forall fun _ a => Iso_of_le a le)⟩

namespace Port

variable (h : Port γ L θ r P k b)
include h

theorem soft (m : Moor r k b x y) : Soft k b.v y :=
  ⟨h.layer,m.joins.mono fun a => a.per,m.tiny⟩

theorem moor_self : Moor r k b b.toInput b.v :=
  ⟨.of_forall h.self_match,(Soft.const h.layer).tiny⟩

variable (g : Close P k b.toInput x)
include g
variable [ClipAPI] [PanelAPI] [MoserAPI] [RegAPI]

theorem raise (m : Moor r k b x y) :
    Ev (Place (pad L x) (lifted L ⟨x,y⟩)) ∧
    Ev (Passage γ (scene x) (pad L x) (lifted L ⟨x,y⟩)) ∧
    Ev (project r (lifted L ⟨x,y⟩) = y) := by
  rw [← ev_and, ← ev_and]
  have hi := h.high
  filter_upwards [m.joins,h.spec' g,h.harp' g,(h.soft_pad g).atLayer,(h.soft m).atLayer,
    h.shield.keeps m.tiny] with _ d p a c l t
  obtain ⟨_,e,_,f,n⟩ := p.raise a c (l.down (by omega)) d.transfer d.canon t
    (j := k-50) (by omega) (by omega)
  exact ⟨e,f,n⟩

variable [Extension.Stability] [Entry] [Reactor.API] [ParaPhysAPI]

theorem unique (m : Moor r k b x y) (n : Moor r k b x v') : Ev (y = v') := by
  obtain ⟨a,c,e⟩ := h.raise g m
  obtain ⟨b,d,f⟩ := h.raise g n
  have w := h.post.unique ((nearby g).down (Nat.sub_le ..))
    (h.soft_lift g (h.soft m)) (h.soft_lift g (h.soft n)) a b c d
  exact filter_all _i => (¡e).symm.trans ((congrArg _ ¡w).trans ¡f)

theorem select_low (m : Moor r 700000 b x y) : Ev (Extension.extend r b.v x = y) := by
  obtain ⟨t,c,d⟩ := m.tiny
  have e : Ev (∀ w, Match r ⟨x,w⟩ → Iso 700000 univ (w-b.v) t → w = y) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun a => ev_imp.mpr fun s =>
      (h.down le_rfl h.high).unique (close_down g h.high) ⟨a,t,s,d⟩ m
  filter_upwards [m.joins,c,e] with i a l f
  have j : ∀ w c, Match r ⟨x,w⟩ → Iso 700000 univ (w-b.v) c → Iso 700000 univ (y-b.v) c := by
    intro w c p q
    rcases le_total t c with h | h
    · exact Iso_valid.mono l h
    · exact f w p (Iso_valid.mono q h) ▸ q
  obtain ⟨p,q⟩ := Classical.epsilon_spec (p := fun v =>
    Match r ⟨x,v⟩ ∧ ∀ w c, Match r ⟨x,w⟩ → Iso 700000 univ (w-b.v) c →
      Iso 700000 univ (v-b.v) c) ⟨y,a,j⟩
  exact f _ p (q _ _ a l)

theorem select (m : Moor r k b x y) : Ev (Extension.extend r b.v x = y) :=
  h.select_low g (m.down h.high)

omit g in
theorem eq : Extension.extend r b.v b.toInput = b.v :=
  ev_const.mp (h.select h.self_close h.moor_self)

variable [Wiring.API] (hi : 1000000 ≤ k)
include hi

theorem lands :
    Moor r (k-200) b x (Extension.extend r b.v x) ∧
    Ev (Function.Periodic (Extension.extend r b.v x) P) := by
  obtain ⟨_,l,_,u,e⟩ := h.rise
  have cp := h.soft_pad g
  have s := h.spec' g
  obtain ⟨z,cz,q,t,f⟩ := h.post.cross ((nearby g).down (Nat.sub_le ..)) (by omega)
    (cp.down (by omega))
    h.padP (g.periodic.mono fun p => L.pad_periodic p) l u
  have v : Moor r (k-200) b x (project r z) := by
    refine ⟨?_,?_⟩
    · filter_upwards [s,h.harp' g,cp.atLayer,cz.atLayer,t,h.post.keeps cz.tiny,f]
        with _ p a b c d e g
      exact p.lower a (b.screen (by omega)) (c.down (by omega)) d e g
    · rw [← e]
      exact (cz.project r (by omega)).tiny
  have d := h.select_low g (v.down (by omega))
  refine ⟨v.congr (filter_all _i => (¡d).symm),?_⟩
  filter_upwards [d,q] with _ e q
  rw [e]
  exact q.comp _

theorem extend : Moor r (k-200) b x (Extension.extend r b.v x) :=
  (h.lands g hi).1

theorem near {j} (hj : 700000 ≤ j) (le : j ≤ k) (m : Moor r j b x y) :
    Ev (Port γ L θ r P j ⟨x,y⟩) := by
  have p : Ev (Function.Periodic y P) := by
    filter_upwards [h.select_low g (m.down hj),(h.lands g hi).2] with _ e p
    exact e ▸ p
  have s := (h.down hj le).shield.near ((nearby g).down le)
    (m.joins.mono fun a => a.per) p m.tiny
  filter_upwards [s,m.joins,h.iso_near' g,g.periodic,h.opening' g] with _ t u v p o
  exact ⟨⟨t.safe,u.transfer,u.canon,mem_down v le,p⟩,hj,o,t⟩

theorem around : Ev (Port γ L θ r P (k-200) ⟨x,Extension.extend r b.v x⟩) :=
  h.near g hi (by omega) (by omega) (h.extend g hi)

theorem close :
    Ev (Base θ r P (k-1000) ⟨x,Extension.extend r b.v x⟩) ∧
    Extension.extend r b.v x - b.v ≺₀g[Iso (k-1000) univ] 1 :=
  have le : k-1000 ≤ k-200 := by omega
  ⟨(h.around g hi).mono fun a => base_down a.toBase le,((h.extend g hi).down le).tiny⟩

end Port

/-! ## Boxes -/

variable {B : Hy Box}

section
variable {i : Hy (Finset ℕ)} (hi : Ev (i ⊆ B.axes))
include hi

theorem dim_sub (d : Std 0 B.dim) : Std 0 (B.withAxes i).dim :=
  d.of_le (filter_all _i => Finset.card_le_card ¡hi)

theorem at_sub {p : HC Prop} (h : Ev (B.At p)) : Ev ((B.withAxes i).At p) :=
  ev_at.mpr fun _ s => ev_at.mp h _ (filter_all _i => Finset.Subset.trans ¡s ¡hi)

theorem cargo_sub {z : HC U} (h : Cargo B k z) : Cargo (B.withAxes i) k z :=
  ⟨dim_sub hi h.dim,h.tri.box_subset Tri_evValid hi⟩

set_option synthInstance.maxSize 512 in
theorem rig_sub {base : Hy Setup} {s : HC Scene} (h : Rig B k base s) :
    Rig (B.withAxes i) k base s :=
  ⟨dim_sub hi h.dim,at_sub hi h.keys,at_sub hi h.shape,h.size,
    h.score.box_subset Score_valid.evValid hi⟩

end

variable {z : HC Input}

set_option synthInstance.maxSize 512

structure Fleet (P : ℝ) (k : ℕ) (a : Input) (B : Hy Box) (z : HC Input) : Prop where
  small : Ev (B.dim ≤ 30)
  close (i : Hy (Finset ℕ)) : Ev (i ⊆ B.axes) → Close P k a (vertex i z)
  u : z.u ≲g[(Iso k univ).box B] 1
  score : (scene z).sheet ≲g[(Score k).box B] 1

theorem Port.fleet (h : Port γ L θ r P k b)
    (c : ∀ i : Hy (Finset ℕ), Ev (i ⊆ B.axes) → Close P k b.toInput (vertex i z))
    (d : Ev (B.dim ≤ 30))
    (hw : z.east.wires ≲g[(Setup.iso k).box B] 1)
    (hu : z.u ≲g[(Iso k univ).box B] 1)
    (hx : z.ξ ≲g[slotsGauge.box B] 1) :
    Fleet P k b.toInput B z := by
  obtain ⟨_,f,g,_⟩ := Wiring.score_box_iff.mp ((Score_valid.bound_const
    (h.shield.shape.score h.shield.periodicScene)).const_box Score_valid.evValid B)
  exact ⟨d,c,hu,Wiring.score_box_iff.mpr ⟨hw,f,g,hx⟩⟩

theorem box_down {g : HC U} (h : g ≲g[(Iso k univ).box B] 1) (le : j ≤ k) :
    g ≲g[(Iso j univ).box B] 1 :=
  h.map (.of_forall fun _ a i b => Iso_of_le (a i b) le)

namespace Fleet

variable (f : Fleet P k a B z)
include f

theorem dim : Std 0 B.dim := (Std.const _).of_le f.small

theorem down (le : j ≤ k) : Fleet P j a B z :=
  ⟨f.small,fun i g => close_down (f.close i g) le,box_down f.u le,
    Wiring.score_box_of_le f.score (ev_const.mpr le)⟩

theorem rig (le : j+1 ≤ k) : Rig B j a.east (scene z) :=
  ⟨f.dim,ev_at.mpr fun i g => (f.close i g).keys,
    ev_at.mpr (fun i g =>
      filter_all _i => ((¡((f.close i g).right)).shape _).of_le (by exact_mod_cast le)),
    .const _, Wiring.score_box_of_le f.score (ev_const.mpr le)⟩

variable [RegAPI] [MoserAPI]

theorem pad_cargo (L) (le : j+14 ≤ k) : Cargo B j (pad L z) :=
  L.pad_cargo f.dim f.u le

theorem goal [Wiring.API] [ClipAPI] (γ L) (hi : 1 ≤ j) (le : j+16 ≤ k) :
    Cargo B j (goal γ (scene z) (pad L z)) :=
  goal_cargo (f.rig (j := j+13) (by omega)) (f.pad_cargo L le) le_rfl hi

end Fleet

namespace Shield

variable [PanelAPI] [RegAPI] [Entry] [Reactor.API] [Wiring.API] [ClipAPI] [MoserAPI]

/-- Suppose solutions are close at vertices. We already know box
control for the pads and for the target, which may also be an
approximate target. Then we get box control of the solutions. -/
theorem pack [ParaPhysAPI] (h : Shield γ θ r P e ξ u k) (hi : 620000 ≤ k)
    {p : U} (pl : Place p u)
    {q w f : HC U}
    (dim : Ev (B.dim ≤ 30))
    (rig : Rig B k e (scene z))
    (cq : Cargo B k q)
    (cf : Cargo B k f)
    (close : ∀ i : Hy (Finset ℕ), Ev (i ⊆ B.axes) →
      Nearby P k e ξ (vertex i z.east) (vertex i z.ξ) ∧
      Soft k p (vertex i q) ∧ Soft k u (vertex i w))
    (pw : Ev (B.At (Place q w)))
    (sol : Ev (B.At (Shoots γ (scene z) w f))) :
    Cargo B (k-6300) w := by
  let x : HC U := q+(u-p)
  have m := (close ∅ (.of_forall (by intro; exact Finset.empty_subset _))).2.1.layer
  have l := h.layer.sub m
  have cx : Cargo B (k-13) x := (cq.down (by omega)).add
    (Cargo.fixed cq.dim l.iso l.per (by omega))
  have soft (i : Hy (Finset ℕ)) (g : Ev (i ⊆ B.axes)) : Soft k u (vertex i x) := by
    have a := (close i g).2.1.add (.const l)
    rwa [add_sub_cancel] at a
  have bw : w-x ≲g[(Iso (k-6200) univ).box B] 1 := by
    refine box_control (x := chamber r z.east z.ξ x) (h := chamber r e ξ u)
      (γ := γ) (P := P) (k := k) (d := 30) (f := f - (clip γ).eval (scene z) x)
      (by omega) (by omega) dim (fun _ a b => (h.down (by omega) b).working)
      (.of_forall (fun _ => rfl)) ?_ ?_ ?_ ?_
    · exact fun i g => h.calm (close i g).1 (soft i g).per (soft i g).tiny
    · refine ev_at.mpr fun i g => ?_
      filter_upwards [ev_at.mp pw i g,ev_at.mp sol i g,
        (soft i g).atLayer,(close i g).2.2.atLayer] with _ pl' sol' lx lw
      exact sol'.corr r (Place.refl.add (pl.sub .refl))
        pl' (lx.down (by omega)) (lw.down (by omega))
    · intro i g
      have a := ((close i g).2.2.sub (soft i g)).tiny
      rw [sub_self] at a
      exact a.congr (.of_forall (sub_zero _))
    · intro a ha i lo le v cv
      have b := (rig_sub ha rig).eval γ
        (((cargo_sub ha cx).down (show i+2 ≤ _ by omega)).add (cv.down (by omega)))
        (by omega) (by omega)
      refine (((cargo_sub ha cf).down (by omega)).sub b).congr (.of_forall ?_)
      intro _ _ _
      exact (sub_sub_sub_cancel_right ..).symm
  exact Cargo.of_iso cq.dim
    (((Iso_evValid.box _).add bw (box_down cx.iso (by omega))).congr (.of_forall (by intro; exact sub_add_cancel ..)))
    (ev_at.mpr fun i g => (close i g).2.2.per) (by omega)

end Shield

namespace Port

variable [ClipAPI] [PanelAPI] [MoserAPI] [RegAPI] [ParaPhysAPI]
  [Extension.Stability] [Entry] [Reactor.API] [Wiring.API]

variable (h : Port γ L θ r P k b)
include h

theorem moors (g : Fleet P k b.toInput B z) {w : HC U}
    (m : ∀ i : Hy (Finset ℕ), Ev (i ⊆ B.axes) → Moor r k b (vertex i z) (vertex i w)) :
    Cargo B (k-6350) w := by
  have hi := h.high
  have c := fun i s => h.raise (g.close i s) (m i s)
  have cf := g.goal γ L (j := k-50) (by omega) (by omega)
  have p := h.post.pack (z := z) (w := lifted L ⟨z,w⟩)
    (by omega) h.rise.2.1 g.small (g.rig (by omega))
    (g.pad_cargo L (by omega)) cf
    (fun i s => ⟨(nearby (g.close i s)).down (by omega),
      (h.soft_pad (g.close i s)).down (by omega), h.soft_lift (g.close i s) (h.soft (m i s))⟩)
    (ev_at.mpr fun i s => (c i s).1)
    (ev_at.mpr fun i s => (c i s).2.1)
  rw [Nat.sub_sub] at p
  exact (project_cargo (r := r) p).congr
    (ev_at.mpr fun i s => (c i s).2.2)

theorem extends_box (hi : 1000000 ≤ k) (g : Fleet P k b.toInput B z) :
    Cargo B (k-6550) (Extension.extend r b.v z) := by
  have le := Nat.sub_le k 200
  exact ((h.down (by omega) le).moors (w := Extension.extend r b.v z) (g.down le)
    (fun i s => h.extend (g.close i s) hi)).down (by omega)

end Port

/-! ## Two points -/

theorem Soft.bound (h : Soft k u u') : u' ≲g[Iso k univ] 1 :=
  (Iso_evValid.add h.tiny.bound (Iso_valid.bound_const h.layer.iso)).congr
    (.of_forall (sub_add_cancel ..))

theorem Soft.congr (h : Soft k u u') (e : Ev (u' = v')) : Soft k u v' :=
  ⟨h.layer,(e.and h.per).mono fun a => a.1 ▸ a.2,h.tiny.congr
    (e.mono fun a => congrArg (· - u) a)⟩

variable {x₁ x₂ : Hy Input}

theorem close_congr (h : Close P k a x₁) (e : Ev (x₁ = x₂)) :
    Close P k a x₂ := by
  refine ⟨?_,?_,?_,?_,h.wires.congr ?_,h.xi.congr ?_,h.u.congr ?_⟩
  · exact (e.and h.keys).mono fun a => a.1 ▸ a.2
  · exact (e.and h.right).mono fun a => a.1 ▸ a.2
  · exact (e.and h.valid).mono fun a => a.1 ▸ a.2
  · exact (e.and h.periodic).mono fun a => a.1 ▸ a.2
  all_goals filter_upwards [e] with _ d; rw [d]

theorem vertex_tip {E : Type} (i : Hy (Finset ℕ)) (l r : Hy E) :
    Ev (l = vertex i (tip l r)) ∨ Ev (r = vertex i (tip l r)) :=
  ev_or.mp <| .of_forall (by
    intro _; change _ = (if 0 ∈ i then r else l) ∨ _ = (if 0 ∈ i then r else l)
    split <;> simp)

namespace Port

variable (h : Port γ L θ r P k b)
include h

theorem tip_fleet
    (g₁ : Close P k b.toInput x₁) (g₂ : Close P k b.toInput x₂) {δ : Hy ℝ}
    (w : x₂.east.wires - x₁.east.wires ≲g[Setup.iso k] δ)
    (c : x₂.u - x₁.u ≲g[Iso k univ] δ) (s : x₂.ξ - x₁.ξ ≲g[slotsGauge] δ)
    (l : Edge) (d : δ ≲[Budget.base] l.size) :
    Fleet P k b.toInput l.box (tip x₁ x₂) := by
  refine ⟨.of_forall (by intro; exact (show 1 ≤ (30:ℕ) from by decide)),fun i _ => ?_,
    l.build Iso_valid d ?_ c,l.build Score_valid d ?_ (expand_sheet w s)⟩
  · exact (vertex_tip i _ _).elim (close_congr g₁) (close_congr g₂)
  · exact (Iso_evValid.add g₁.u.bound (Iso_valid.bound_const h.iso)).congr
      (.of_forall (sub_add_cancel ..))
  · exact (Score_valid.evValid.add (expand_sheet g₁.wires g₁.xi).bound
      (Score_valid.bound_const (h.shield.shape.score h.shield.periodicScene))).congr
      (.of_forall (sub_add_cancel ..))

variable [ClipAPI] [PanelAPI] [MoserAPI] [RegAPI] [ParaPhysAPI]
  [Extension.Stability] [Entry] [Reactor.API] [Wiring.API]

theorem extend_bound (hi : 1000000 ≤ k) (g : Close P k b.toInput x) (le : j ≤ k-200) :
    Extension.extend r b.v x ≲g[Iso j univ] 1 :=
  (((h.down (by omega) (Nat.sub_le k 200)).soft (h.extend g hi)).down le).bound

theorem lip (hi : 1000000 ≤ k)
    (g₂ : Close P k b.toInput x₂) (g₁ : Close P k b.toInput x₁) {δ : Hy ℝ}
    (w : x₂.east.wires - x₁.east.wires ≲g[Setup.iso k] δ)
    (c : x₂.u - x₁.u ≲g[Iso k univ] δ) (s : x₂.ξ - x₁.ξ ≲g[slotsGauge] δ) :
    Extension.extend r b.v x₂ - Extension.extend r b.v x₁ ≲g[Iso (k-10000) univ] δ := by
  by_cases d : 1 ≲[Budget.base] δ
  · exact (Iso_evValid.sub (h.extend_bound hi g₂ (by omega))
      (h.extend_bound hi g₁ (by omega))).trans d
  · refine Edge.transfer Iso_valid (inf_small.mp (.inr d)) fun l a => ?_
    have m := h.extends_box hi (h.tip_fleet g₁ g₂ w c s l a)
    exact ((l.iff Iso_valid).mp ((m.down (show k-10000 ≤ _ by omega)).iso)).2

end Port

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Archway
