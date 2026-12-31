module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.Archway.ExtensionLock
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StabRegCanonical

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
* `Port.carry`: the solution box estimate with general target.
* `Port.extends_box` and `Port.lip`: extension estimates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.Archway

set_option autoImplicit false

@[expose] public section
noncomputable section
section
open scoped VacuumCollapse.Extensions.Matrix FilterAll

open Set Filter Ground WJ EAlg Gear Ultra Reactor
open scoped Topology ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
open scoped FastGround

sb_fix_matrix

local notation "G" => Ten ℝ
local notation "U" => Ground G
local notation "Xi" => Slots ℝ

attribute [local irreducible] Nat.sub

variable {θ : Turf} {P r : ℝ} {γ k : ℕ} {e : Setup} {ξ : Xi} {u : U}

open Micro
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
variable [ParaPhysAPI]

theorem project (r) (le : j+13 ≤ k) : Soft j (project r u) (project r u') := by
  obtain ⟨_,g⟩ := (h.cargo le).exists
  exact (of_cargo (u := Archway.project r u) (project_cargo g) (.of_forall rfl) :)

theorem dress [MoserAPI] (r) (g : Soft k v v') (le : j+13 ≤ k) :
    Soft j (dress r u v) (dress r u' v') := by
  obtain ⟨_,m⟩ := ((g.sub h).cargo le).exists
  exact (h.down (by omega)).add
    (of_cargo (bind_cargo (r := r) m) (.of_forall rfl))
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

theorem unique (h : Shield γ θ r P e ξ u k)
    (n : Nearby P k e ξ e' ξ')
    (l : Soft k u u') (m : Soft k u v') {p : Hy U}
    (a : Ev (Place r p u')) (b : Ev (Place r p v'))
    (g : Ev (Passage γ r (e'.expand ξ') p u'))
    (f : Ev (Passage γ r (e'.expand ξ') p v')) :
    Ev (u' = v') := by
  have le : 7 ≤ k := le_trans (by decide) h.range.1
  have c : Ev (Corr γ (chamber r e' ξ' v') 0 (u'-v')) := by
    filter_upwards [l.atLayer,m.atLayer,a,b,g,f] with i x y a b g f
    refine ⟨a.fit b h.core.radius (x.down le) (y.down le),(x.sub y).per,fun t z hz => ?_⟩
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
    (s : Shell r p) (s' : Ev (Shell r p'))
    (pp : Function.Periodic p P) (pp' : Ev (Function.Periodic p' P))
    (pl : Place r p u) (pass : Passage γ r (e.expand ξ) p u) :
    ∃ y : Hy U, Soft (k-115) u y ∧ Ev (Function.Periodic y P) ∧ Ev (Place r p' y) ∧
      Ev (Passage γ r (e'.expand ξ') p' y) := by
  let x : Hy U := p'+(u-p)
  have xp : Ev (Function.Periodic x P) :=
    filter_all _i => (¡pp').add (h.periodic.sub pp)
  have px : Ev (Place r p' x) :=
    filter_all _i => (Place.refl ¡s').add (pl.shell.sub s) (pl.sub (.refl s))
  have xs : Soft k u x := by
    have a := m.add (.const (h.layer.sub m.layer))
    rwa [add_sub_cancel] at a
  let g := gap γ (e.expand ξ) p u
  let g' : Hy U := gap γ (e'.expand ξ') p' x
  have d : Soft (k-15) g g' := h.soft_gap n m xs (by omega) (by omega)
  have ds := d.sub (.const d.layer)
  have vp : vacant g := h.harp.vacant (m.layer.screen (by omega)) h.screen pl
  have force : SmallForce (k-15) (chamber r e' ξ' x) (g'-g) := by
    refine ⟨?_,d.tiny⟩
    filter_upwards [n.harp h.core.radius (by omega),m.atLayer,xs.atLayer,px,ds.per]
      with _ a b c t l
    exact ⟨l, ((a.vacant (b.screen (by omega)) (c.screen (by omega)) t).sub vp).safe l⟩
  have le := Nat.sub_le k 15
  have h₀ := h.down (by omega) le
  have o := Reactor.API.solves h₀.working (h₀.lit (n.down le) (xs.down le) xp) force
  let w : Hy U := solve γ (k-15) (chamber r e' ξ' x) (g'-g)
  have ws : Soft (k-15-100) 0 w := Soft.zero (o.corr.mono fun a => a.per) o.tiny
  rw [Nat.sub_sub] at ws
  refine ⟨x+w,by simpa using (xs.down (by omega)).add ws,?_,?_,?_⟩
  · filter_upwards [xp,n.periodic,pp',o.period] with _ a b c r
    exact a.add (r ⟨fun _ => rfl,b,a⟩
      ((gap_periodic b c a).sub (gap_periodic h.periodicScene pp h.periodic)))
  · filter_upwards [px,ws.atLayer,o.corr] with _ a b c
    exact place_corr a (b.screen (by omega)).cd c
  · exact filter_all _i => passage_corr ¡(o.corr) (fun _ _ => pass.zero _)

end Shield

/-! ## Background and nearby data -/

abbrev scene (a : Input) := a.east.expand a.ξ
abbrev pad (L : Lock) (r) (a : Input) := L.pad r a.u
abbrev lifted (L : Lock) (r) (b : Pair) := dress r (pad L r b.toInput) b.v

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

theorem padP : Function.Periodic (pad L r b.toInput) P := L.pad_periodic h.periodic

theorem iso_near' (g : Close P k b.toInput x) : Ev ((Iso k univ).mem x.u) :=
  iso_near h.iso g.u

section
variable [RegAPI] [MoserAPI] [PanelAPI]

theorem spec :
    Layer (k-20) (pad L r b.toInput) ∧ Pad γ r b.u (pad L r b.toInput) := by
  have hi := h.high
  exact h.opening.pad h.radius h.iso (by omega) (by omega)

variable [ClipAPI]

theorem rise :
    Layer (k-50) (lifted L r b) ∧ Place r (pad L r b.toInput) (lifted L r b) ∧
    Same r (lifted L r b) b.v ∧ Passage γ r (scene b.toInput) (pad L r b.toInput) (lifted L r b) ∧
    project r (lifted L r b) = b.v := by
  have hi := h.high
  exact h.spec.2.raise h.harp h.spec.1 (h.layer.down (by omega))
    h.transfer h.canon h.shield.ready (by omega) (by omega)

theorem post [Extension.Stability] :
    Shield γ θ r P b.east b.ξ (lifted L r b) (k-50) := by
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

variable [RegAPI] [MoserAPI] [ParaPhysAPI]

theorem soft_pad : Soft (k-20) (pad L r b.toInput) (pad L r x) := by
  have hi := h.high
  obtain ⟨a,d⟩ := (Edge.eventually (x := tip b.u x.u) Iso_valid
    (Iso_valid.bound_const h.iso) g.u).exists
  exact (Soft.of_cargo (u := pad L r b.toInput) (L.pad_cargo a.dim d r (j := k-20) (by omega))
    (.of_forall rfl) :)

theorem soft_lift (m : Soft k b.v v') : Soft (k-50) (lifted L r b) (lifted L r ⟨x,v'⟩) := by
  have hi := h.high
  exact (h.soft_pad g).dress r (m.down (by omega)) (by omega)

variable [ClipAPI] [PanelAPI]

omit [ParaPhysAPI] in
theorem spec' : Ev (Pad γ r x.u (pad L r x)) := by
  have hi := h.high
  exact filter_all _i => ((¡(h.opening' g)).pad h.radius ¡(h.iso_near' g)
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
variable [ClipAPI] [PanelAPI] [MoserAPI] [RegAPI] [ParaPhysAPI]

theorem raise (m : Moor r k b x y) :
    Ev (Place r (pad L r x) (lifted L r ⟨x,y⟩)) ∧
    Ev (Passage γ r (scene x) (pad L r x) (lifted L r ⟨x,y⟩)) ∧
    Ev (project r (lifted L r ⟨x,y⟩) = y) := by
  rw [← ev_and, ← ev_and]
  have hi := h.high
  filter_upwards [m.joins,h.spec' g,h.harp' g,(h.soft_pad g).atLayer,(h.soft m).atLayer,
    h.shield.keeps m.tiny] with _ d p a c l t
  obtain ⟨_,e,_,f,n⟩ := p.raise a c (l.down (by omega)) d.transfer d.canon t
    (j := k-50) (by omega) (by omega)
  exact ⟨e,f,n⟩

variable [Extension.Stability] [Entry] [Reactor.API]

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
    (cp.down (by omega)) h.spec.2.shell (s.mono fun d => d.shell)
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

variable [RegAPI] [ParaPhysAPI] [MoserAPI]

theorem pad_cargo (L r) (le : j+14 ≤ k) : Cargo B j (pad L r z) :=
  L.pad_cargo f.dim f.u r le

theorem goal [Wiring.API] [ClipAPI] (γ L r) (hi : 1 ≤ j) (le : j+16 ≤ k) :
    Cargo B j (goal γ (scene z) (pad L r z)) :=
  goal_cargo (f.rig (j := j+13) (by omega)) (f.pad_cargo L r le) le_rfl hi

end Fleet

namespace Shield
variable [PanelAPI] [RegAPI] [Entry] [Reactor.API] [Wiring.API] [ClipAPI] [MoserAPI]

/-- Suppose solutions are close at vertices. We already know box
control for the pads and for the target, which may also be an
approximate target. Then we get box control of the solutions. -/
theorem pack (h : Shield γ θ r P e ξ u k) (hi : 620000 ≤ k)
    {p : U} (s : Shell r p) (pl : Place r p u)
    {q w f : HC U}
    (dim : Ev (B.dim ≤ 30))
    (rig : Rig B k e (scene z))
    (cq : Cargo B k q)
    (cf : Cargo B k f)
    (close : ∀ i : Hy (Finset ℕ), Ev (i ⊆ B.axes) →
      Nearby P k e ξ (vertex i z.east) (vertex i z.ξ) ∧
      Soft k p (vertex i q) ∧ Soft k u (vertex i w))
    (sq : Ev (B.At (Shell r q)))
    (pw : Ev (B.At (Place r q w)))
    (sol : Ev (B.At (Shoots γ r (scene z) w f))) :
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
      filter_upwards [ev_at.mp sq i g,ev_at.mp pw i g,ev_at.mp sol i g,
        (soft i g).atLayer,(close i g).2.2.atLayer] with _ sh pl' sol' lx lw
      exact sol'.corr h.core.radius
        ((Place.refl sh).add (pl.shell.sub s) (pl.sub (Place.refl s)))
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

def Tickets (γ : ℕ) (L : Lock) (r : ℝ) (a : Input) (v f : U) :=
  let w := lifted L r ⟨a,v⟩
  Place r (pad L r a) w ∧ Shoots γ r (scene a) w f ∧ project r w = v

namespace Port
variable [ClipAPI] [PanelAPI] [MoserAPI] [RegAPI] [ParaPhysAPI]
  [Extension.Stability] [Entry] [Reactor.API] [Wiring.API]

variable (h : Port γ L θ r P k b)
include h

theorem carry (g : Fleet P k b.toInput B z)
    {w f : HC U} (cf : Cargo B (k-50) f)
    (c : ∀ i : Hy (Finset ℕ), Ev (i ⊆ B.axes) →
      Soft k b.v (vertex i w) ∧ Ev (Tickets γ L r (vertex i z) (vertex i w) (vertex i f))) :
    Cargo B (k-6350) w := by
  have hi := h.high
  have sq := (ev_at (p := Shell r (pad L r z)) (b := B)).mpr
    (fun i m => (h.spec' (g.close i m)).mono fun a => a.shell)
  have p := h.post.pack (z := z) (w := lifted L r ⟨z,w⟩)
    (by omega) h.spec.2.shell h.rise.2.1 g.small (g.rig (by omega))
    (g.pad_cargo L r (by omega)) cf
    (fun i m => ⟨(nearby (g.close i m)).down (by omega),
      (h.soft_pad (g.close i m)).down (by omega), h.soft_lift (g.close i m) (c i m).1⟩)
    sq
    (ev_at.mpr fun i m => (c i m).2.mono fun a => a.1)
    (ev_at.mpr fun i m => (c i m).2.mono fun a => a.2.1)
  rw [Nat.sub_sub] at p
  exact (project_cargo (r := r) p).congr
    (ev_at.mpr fun i m => (c i m).2.mono fun a => a.2.2)

theorem moors (g : Fleet P k b.toInput B z) {w : HC U}
    (m : ∀ i : Hy (Finset ℕ), Ev (i ⊆ B.axes) → Moor r k b (vertex i z) (vertex i w)) :
    Cargo B (k-6350) w := by
  have hi := h.high
  refine h.carry g (g.goal γ L r (by omega) (by omega)) (fun i s => ⟨h.soft (m i s),?_⟩)
  obtain ⟨a,c,e⟩ := h.raise (g.close i s) (m i s)
  exact filter_all _i => ⟨¡a,¡c,¡e⟩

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

/-! ## Accuracy from residual tests

Suppose we only have a trial, with very small zeroth-order errors on
matching and equation. On the accuracy scale (or any infinitesimal
edge at least this big up to a standard factor), adjust the trial by
a small amount in high norms to achieve exact matching at the rim
through 0.130. In fact add the projection of

    taper × (pad − trial).

This is small by interpolation; so is the projection of the residual
equation on E. Thus the adjusted trial lifts to a solution with a
particular target. On E we can represent this target as a small term;
in the hole we have exact agreement with the equation on the pad. We
patch together these two representatives.

Now on a pair of such trials we can apply the same box theorem as for
the exact extension. Indeed we have box control of the patch: the
small terms independently have the size of the edge, and on the
other parts we have joint box control.
-/

variable {l : Edge}

structure Fleck (l : Edge) (k : ℕ) (y : Hy U) : Prop where
  per : Ev (y.Per univ)
  small : y ≲g[Iso k univ] l.size

theorem Fleck.down (h : Fleck l k y) (le : j ≤ k) : Fleck l j y :=
  ⟨h.per,h.small.map (.of_forall fun _ m => Iso_of_le m le)⟩

theorem Fleck.soft (h : Fleck l k y) : Soft k 0 y :=
  Soft.zero h.per (h.small.trans_rel l.tiny)

theorem Fleck.add (h : Fleck l k y) (g : Fleck l k u') : Fleck l k (y+u') :=
  ⟨(h.soft.add g.soft).per,Iso_evValid.add h.small g.small⟩

section
variable [PanelAPI] [ParaExtraAPI] [RegAPI] [ClipAPI] [MoserAPI] [ParaPhysAPI]

omit [ClipAPI] [MoserAPI] in
theorem soft_gn {δ : Hy ℝ} (h : Soft k u u')
    (hr : Radius r) (hi : 100 ≤ k) (d : δ ≲[Budget.base] l.size)
    (t : Ev (∀ t x, x ∈ ke r → ‖u' t x‖ ≤ δ^200)) :
    Fleck l ((k-13)/2) (project r u') ∧
    Ev (Extension.Canon r (project r u') ∧ Same r (project r u') u') := by
  have g := h.project r (j := k-13) (by omega)
  have m := filter_all _i =>
    (hr.project_layer ¡(h.atLayer) (j := k-13) (by omega) (by omega)).2
  refine ⟨⟨g.per, g.bound.iso_canon_interp (by omega) g.per
    (.of_forall (PanelAPI.forBand.2 r hr.project)) (filter_all _i => (¡m).1) ?_⟩,m⟩
  intro s z hz
  refine Budget.Bound.trans (Budget.Bound.of_abs_le ?_)
    ((d.pow 200).trans (Budget.Bound.of_abs_le ?_))
  · filter_upwards [hz,g.per,m,t] with _ hx hp c t
    obtain ⟨i,_,e⟩ := torRad_cube z
    have h' := mem_band.mp hx
    have a : z + grid i ∈ ke r := by rail [e,h']
    rw [abs_of_nonneg (norm_nonneg _),← hp s trivial z i,c.2.eq _ a]
    exact (t _ _ a).trans (le_abs_self _)
  · exact .of_forall (by
      intro _
      rw [abs_pow,abs_pow,abs_of_pos l.pos]
      exact pow_le_pow_of_le_one l.pos.le l.le_one (by decide))

end

def patch (γ : ℕ) (L : Lock) (r : ℝ) (a : Input) (g : U) : U :=
  let e := (clip γ).eval (scene a) (pad L r a)
  e + tint mask (g-e)

variable [PanelAPI] [ClipAPI] [MoserAPI] [RegAPI]

theorem patch_tickets {v g : U} (s : Harp r (scene a))
    (lp : Layer 40 (pad L r a)) (p : Pad γ r a.u (pad L r a))
    (m : Mutex v (pad L r a))
    (l : Layer 40 v) (c : Extension.Canon r v)
    (per : g.Per univ)
    (ge : ∀ t, EqOn (g t) ((clip γ).eval (scene a) v t) (ke r)) :
    Tickets γ L r a v (patch γ L r a g) := by
  let w := dress r (pad L r a) v
  obtain ⟨lw,pl,d⟩ := dress_spec s.radius lp l p.shell m (j := 10) (by decide) (by decide)
  refine ⟨pl,?_,recover s.radius lw (l.screen (by decide)) c d⟩
  intro t x hx
  let b := (clip γ).eval (scene a) w t
  let e := (clip γ).eval (scene a) (pad L r a) t
  have cp := lp.screen (by decide)
  have cw := lw.screen (by decide)
  have pb : TPer b := (cw.eval s.shape trivial).per
  have pe : TPer e := (cp.eval s.shape trivial).per
  obtain ⟨i,_,f⟩ := torRad_cube x
  change b x = e x + mask x • (g t x - e x)
  rw [← pb x i,← pe x i, ← mask_static.per x i, ← per t trivial x i]
  have r' := mem_ball.mp hx
  generalize hz : x + grid i = z
  rw [hz] at f
  have q (h : z ∈ ke r) : g t z = b z :=
    (ge t h).trans (d.eval s.toArena s.shape _ t h).symm
  obtain r0 | r1 := le_total (rad z) 0.130
  · have h : b z = e z := by
      dsimp only [b,e]
      rw [s.local_eval _ _ _ (by rail [r0]),s.local_eval _ _ _ (by rail [r0])]
      change (clip γ).form.resid (_, (dress r _ v).j2 t z) = _
      rw [pl.inner_jet cp.cd cw.cd t r0]
    obtain m|m := le_total (rad z) 0.123
    · rw [mask_zero m,zero_smul,add_zero,h]
    · rw [q (by rail [f,r',m]),h,sub_self,smul_zero,add_zero]
  · rw [mask_one (by rail [s.radius,f,r',r1]),one_smul,q (by rail [f,r',r1]),add_sub_cancel]

variable [Wiring.API]

omit [PanelAPI] in
theorem Port.eval (h : Port γ L θ r P k b)
    (n : Close P k b.toInput x) (m : Soft k b.v y) (hi : 1 ≤ j) (le : j+15 ≤ k) :
    Soft j ((clip γ).eval (scene b.toInput) b.v) ((clip γ).eval (scene x) y) := by
  obtain ⟨_,s,t⟩ := ((rig_edge h.shield.shape h.shield.periodicScene (nearby n).like
    (j := j+13) (by omega)).and (m.cargo (j := j+2) le)).exists
  exact (Soft.of_cargo (u := (clip γ).eval (scene b.toInput) b.v)
    (s.eval γ t le_rfl hi) (.of_forall rfl) :)

omit [PanelAPI] in
theorem Fleck.eval {x : Hy Input} (f : Fleet P k a l.box (tip x x))
    (m : Soft k v y) (d : Fleck l k u') (hi : 1 ≤ j) (le : j+15 ≤ k) :
    Fleck l j ((clip γ).eval (scene x) (y+u') - (clip γ).eval (scene x) y) := by
  have c : Cargo l.box (j+2) (tip y (y+u')) :=
    Cargo.of_iso l.dim ((l.iff Iso_valid).mpr
      ⟨m.bound,d.small.congr (.of_forall (by intro; exact (add_sub_cancel_left ..).symm))⟩)
      (l.all_iff.mpr ⟨m.per,(m.add d.soft).per⟩) le
  have g := (f.rig (j := j+13) (by omega)).eval γ c le_rfl hi
  refine ⟨?_, ((l.iff Iso_valid).mp g.iso).2⟩
  obtain ⟨p,q⟩ := l.all_iff.mp g.per
  exact filter_all _i => fun t ht => ((¡q) t ht).sub ((¡p) t ht)

omit [PanelAPI] [ClipAPI] [Wiring.API] in
theorem Soft.wick (m : Soft k v y) (le : j+13 ≤ k) :
    Soft j (tint wick v) (tint wick y) :=
  let ⟨_,c⟩ := (m.cargo le).exists
  Soft.of_cargo (wick_static.tint c) (.of_forall rfl)

omit [PanelAPI] [ClipAPI] [Wiring.API] [RegAPI] [MoserAPI] in
theorem Pad.wick_small {p} (hp : Pad γ r u p)
    (hr : Radius r) {d : ℝ} (hd : 0 ≤ d)
    (h : ∀ t x, x ∈ lip → ‖v t x - across u t x‖ ≤ d) (t x) (hx : x ∈ ke r) :
    ‖tint wick (p-v) t x‖ ≤ d := by
  rw [tint_apply,wick,Function.comp_apply,roll_eq (by rail [hr,hx])]
  by_cases n : x ∈ lip
  · have e : ‖taper x‖ ≤ 1 := by
      rw [taper,Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
      exact Real.smoothTransition.le_one _
    change ‖_ • (p t x - _)‖ ≤ d
    rw [hp.eq t n,norm_smul,norm_sub_rev]
    exact (mul_le_of_le_one_left (norm_nonneg _) e).trans (h t x n)
  · rw [taper_out hx n,zero_smul,norm_zero]
    exact hd

variable [ParaExtraAPI] [ParaPhysAPI]

structure Rinse (γ : ℕ) (L : Lock) (l : Edge) (r : ℝ) (b : Pair) (k : ℕ)
    (x : Hy Pair) (v g : Hy U) : Prop where
  soft : Soft k b.v v
  small : Fleck l k g
  diff : Fleck l k (v-x.v)
  tickets : Ev (Tickets γ L r x.toInput v (patch γ L r x.toInput g))

namespace Port
variable (h : Port γ L θ r P k b)
include h

omit [PanelAPI] [ClipAPI] [Wiring.API] [RegAPI] [MoserAPI] [ParaExtraAPI] [ParaPhysAPI] in
theorem same_fleet (t : Close P k b.toInput x) (l : Edge) : Fleet P k b.toInput l.box (tip x x) :=
  h.tip_fleet t t
    (by simp only [sub_self]; exact Setup.iso_valid.evValid.zero)
    (by simp only [sub_self]; exact Iso_evValid.zero)
    (by simp only [sub_self]; exact slotsGauge_valid.evValid.zero)
    l (δ := l.size) (Budget.Bound.refl _)

variable {δ : Hy ℝ}

/-- Correct a trial so it fits at the inner boundary and lifts, and
benefit from small residual on this trial. It suffices to do so
working to the precision of any one edge `l`. -/
theorem rinse {x : Hy Pair} (t : Extension.Test r P k b x (δ^200))
    (d : δ ≲[Budget.base] l.size) :
    ∃ v g, Rinse γ L l r b (k/3) x v g := by
  have hi := h.high
  have cp := h.soft_pad t.input
  have c : Soft k b.v x.v := ⟨h.layer,t.per,t.v⟩
  have q := h.spec' t.input
  have a := h.harp' t.input
  let e : Hy U := (clip γ).eval (scene x.toInput) x.v
  let w : Hy U := tint wick (pad L r x.toInput - x.v)
  obtain ⟨eg,ge⟩ := soft_gn (h.eval (j := k-40) t.input c (by omega) (by omega))
    h.radius (by omega) d (by
      filter_upwards [h.shield.keeps c.tiny,a,t.errors] with _ r a t
      have s := Core.mk a.toArena r
      intro _ _ hx
      rw [s.matchClip.eval (r _ _ hx)]
      exact t.equation _ _ hx)
  obtain ⟨wg,we⟩ := soft_gn ((cp.sub (c.down (by omega))).wick (j := k-40) (by omega))
    h.radius (by omega) d (filter_all _i =>
      (¡q).wick_small h.radius ((by decide : Even 200).pow_nonneg _) (¡(t.errors)).rim)
  let v : Hy U := x.v + project r w
  let f : Hy U := (clip γ).eval (scene x.toInput) v
  let z : Hy U := project r e + (f-e)
  have cv := (c.down (show k/3 ≤ k by omega)).add (wg.soft.down (by omega))
  rw [add_zero] at cv
  have cz : Fleck l (k/3) z := by
    have le : (k-40-13)/2 ≤ k := by omega
    exact (eg.down (by omega)).add (wg.eval ((h.same_fleet t.input l).down le)
      (c.down le) (by omega) (by omega))
  refine ⟨v,z,cv,cz,?_,?_⟩
  · simp only [v,add_sub_cancel_left]
    exact wg.down (by omega)
  · filter_upwards [a,cp.atLayer,q,cv.atLayer,we,t.canon,ge,cz.per]
      with _ a cp p cv we c ge zp
    refine patch_tickets a (cp.down (by omega)) p ?_ (cv.down (by omega)) ?_ zp ?_
    · intro t x hx
      have m := we.2.eq t (lip_ke h.radius (rim_lip hx))
      rw [tint_apply,wick,Function.comp_apply,roll_eq (by rail [hx]),taper_one hx.2,
        one_smul] at m
      exact (congrArg (_ + ·) m).trans (add_sub_cancel ..)
    · rw [canon_iff]
      rw [map_add,canon_iff.mp c,canon_iff.mp we.1]
    · intro t x hx
      exact (congrArg (· + (f t x - e t x)) (ge.2.eq t hx)).trans (add_sub_cancel ..)

variable [Extension.Stability] [Entry] [Reactor.API]

omit [ParaExtraAPI] in
theorem rinse_edge {x y : Hy Pair} {u v g f : Hy U}
    (rx : Rinse γ L l r b k x u g)
    (ry : Rinse γ L l r b k y v f)
    (p : Fleet P k b.toInput l.box (tip y.toInput x.toInput)) :
    x.v - y.v ≲g[Iso (k-6350) univ] l.size := by
  have hi := h.high
  let a : HC Input := tip y.toInput x.toInput
  let w : HC U := tip v u
  let z : HC U := tip f g
  have cg : Cargo l.box (k-50) z :=
    Cargo.of_iso l.dim ((l.iff Iso_valid).mpr
      ⟨ry.small.soft.bound,Iso_evValid.sub rx.small.small ry.small.small⟩)
      (l.all_iff.mpr ⟨ry.small.per,rx.small.per⟩) (by omega : _ ≤ k)
  have e : Cargo l.box (k-50) ((clip γ).eval (scene a) (pad L r a)) :=
    (p.rig (j := k-1) (by omega)).eval γ (p.pad_cargo L r (by omega)) (by omega) (by omega)
  have pol : Cargo l.box (k-50) (patch γ L r a z) :=
    e.add (mask_static.tint (cg.sub e))
  have t : Ev (l.box.At (Tickets γ L r a w (patch γ L r a z))) :=
    l.all_iff.mpr ⟨ry.tickets,rx.tickets⟩
  have cw : Cargo l.box (k-6350) w :=
    h.carry p pol (fun i m => ⟨(vertex_tip i _ _).elim ry.soft.congr rx.soft.congr,
      ev_at.mp t i m⟩)
  have m : u-v ≲g[Iso (k-6350) univ] l.size := ((l.iff Iso_valid).mp cw.iso).2
  have le := Nat.sub_le k 6350
  exact (Iso_evValid.sub m
    (Iso_evValid.sub (rx.diff.down le).small (ry.diff.down le).small)).congr
      (.of_forall (by intro; abel))

end Port

theorem mkAccuracy [Extension.Stability] [Entry] [Reactor.API] : Extension.Accuracy where
  approx hi rg b d x y w c s := by
    obtain ⟨_,_,h⟩ := port rg b
    refine Edge.transfer Iso_valid (inf_small.mp (Budget.little_base.mpr d)) fun l a => ?_
    obtain ⟨_,_,rx⟩ := h.rinse x a
    obtain ⟨_,_,ry⟩ := h.rinse y a
    have f := h.tip_fleet y.input x.input w c s l a
    exact ((h.down (by omega) (by omega)).rinse_edge rx ry (f.down (by omega))).map
      (.of_forall fun _ m => Iso_of_le m (by omega))
  across_lip := across_lip

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Ha.Archway.mkAccuracy

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.Archway
