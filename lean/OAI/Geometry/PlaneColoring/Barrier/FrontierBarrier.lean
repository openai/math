module
public import Mathlib.Tactic.ByContra
public import Mathlib.Logic.Relation
import OAI.Combinatorics.DegreeTwo.FreeInvolution
public import Mathlib.Algebra.Ring.Int.Defs

/-!
# A winding invariant for the comparison barrier

At each vertex, `Board.Hot` says its 1-cochain is not the difference of a potential
vanishing on the protected centers. The theorem `Board.barrier` proves this for
every vertex in `Board.P`.

The winding argument uses a real lift of the other angle and the sheet involution of
a double cover of the home angle. It also applies to opposite spokes.
-/

@[expose] public section
namespace OAI.Geometry.PlaneColoring.Barrier
open Relation

/-! ## The abstract setting -/

/-- A graph, with a protected region `P`. Vertices have comparison rows (`near` sets).
Certain vertices are central; each center is a whole class of mutually near such vertices,
sharing a row and a sign. Only centers appearing somewhere protected are marked.
Along the protected region we have a deck involution.

The main structure is an integer increment `I v x y` for an edge `x→y` against a vertex
`v`. These satisfy a product square relation except for spoke pairs at a common center
with far outer endpoints. Among spokes at a common center, at most two can have outer
endpoints pairwise far.
-/
structure Board (V : Type*) where
  edge : V → V → Prop
  P : V → Prop
  near : V → V → Prop
  central : V → Prop
  sign : V → ℤ
  deck : V → V
  I : V → V → V → ℤ
  edge_symm : ∀ {u v}, edge u v → edge v u
  connected : ∀ {u v}, P u → P v → ReflTransGen (fun x y => edge x y ∧ P x ∧ P y) u v
  near_refl (v) : near v v
  near_symm : ∀ {u v}, near u v → near v u
  central_near : ∀ {u v}, central u → near u v →
    central v ∧ near u = near v ∧ sign u = sign v
  sign_ne : ∀ {u}, central u → sign u ≠ 0
  central_edge : ∀ {u v}, central u → central v → edge u v → near u v
  has_protected : ∀ {u}, central u → ∃ v, P v ∧ near u v
  involutive : Function.Involutive deck
  edge_deck : ∀ {u v}, edge u v → edge (deck u) (deck v)
  P_deck : ∀ {v}, P v → P (deck v)
  near_deck : ∀ {u v}, near u v → near (deck u) (deck v)
  far_deck (u) : ¬near (deck u) u
  central_deck : ∀ {v}, central v → central (deck v) ∧ sign (deck v) = sign v
  I_deck : ∀ v x y, I (deck v) (deck x) (deck y) = I v x y
  parity : ∀ v {x y}, edge x y → (I v x y % 2 = 0 ↔ (near x v ↔ near y v))
  support : ∀ {v x y}, edge x y → ¬near x v → ¬near y v → I v x y = 0
  I_sign : ∀ {v x y}, central v → near x v → edge x y → ¬central y → I v x y = sign v
  square : ∀ {x y u v}, edge x y → P x → P y → ¬central y → edge u v → ¬central v →
    I v x y - I u x y = I x u v - I y u v ∨ central x ∧ near x u ∧ ¬near y v
  two_spokes : ∀ {c x d y e z}, central c → near c d → near c e →
    edge c x → ¬central x → edge d y → ¬central y → edge e z → ¬central z →
    ¬near x y → ¬near x z → near y z

namespace Board
variable {V : Type*} (B : Board V)

/-- The oriented edges used to read cochains: both ends protected, target noncentral.
(We ignore moves internal to a center, and take only the outward orientation on spokes.) -/
structure Step (x y : V) : Prop where
  edge : B.edge x y
  src : B.P x
  tgt : B.P y
  plain : ¬B.central y

/-- Equality of relative cohomology classes. -/
def Equivalent (J K : V → V → ℤ) : Prop :=
  ∃ p : V → ℤ, (∀ v, B.central v → p v = 0) ∧
    ∀ {x y}, B.Step x y → J x y - K x y = p y - p x

/-- The barrier test is non-vanishing of the relative class. -/
def Hot (v : V) : Prop := ¬B.Equivalent (B.I v) (fun _ _ => 0)

variable {B} {J K L : V → V → ℤ} {u v x y : V}

lemma equivalent_of_eq (h : ∀ {x y}, B.Step x y → J x y = K x y) : B.Equivalent J K :=
  ⟨fun _ => 0, fun _ _ => rfl, fun e => by rw [h e, sub_self, sub_self]⟩

lemma Equivalent.refl : B.Equivalent J J := equivalent_of_eq fun _ => rfl

lemma Equivalent.symm (h : B.Equivalent J K) : B.Equivalent K J := by
  obtain ⟨p,h₁,h₂⟩ := h
  refine ⟨fun v => -p v, fun v hv => by simp only [h₁ v hv, neg_zero], fun e => ?_⟩
  have := h₂ e
  dsimp only
  omega

lemma Equivalent.trans (h : B.Equivalent J K) (h' : B.Equivalent K L) : B.Equivalent J L := by
  obtain ⟨p,h₁,h₂⟩ := h
  obtain ⟨q,h₃,h₄⟩ := h'
  refine ⟨fun v => p v + q v, fun v hv => by simp only [h₁ v hv, h₃ v hv, add_zero], fun e => ?_⟩
  have := h₂ e
  have := h₄ e
  dsimp only
  omega

lemma Equivalent.hot (h : B.Equivalent (B.I u) (B.I v)) : B.Hot u ↔ B.Hot v :=
  not_congr ⟨fun h₁ => h.symm.trans h₁, fun h₁ => h.trans h₁⟩

lemma Hot.near (h : B.Hot v) : ∃ x, B.P x ∧ B.near x v := by
  by_contra! h'
  exact h <| equivalent_of_eq fun e => B.support e.edge (h' _ e.src) (h' _ e.tgt)

private lemma far (nx : ¬B.central x) (hv : B.central v) : ¬B.near x v :=
  fun h => nx (B.central_near hv (B.near_symm h)).1

private lemma ordinary_square (f : B.edge u v) (nu : ¬B.central u) (nv : ¬B.central v)
    (e : B.Step x y) :
    B.I v x y - B.I u x y = B.I x u v - B.I y u v :=
  (B.square e.edge e.src e.tgt e.plain f nv).resolve_right
    fun bad => far nu bad.1 (B.near_symm bad.2.1)

/-- Across edges not touching centers, even the class itself is invariant. -/
private lemma ordinary (f : B.edge u v) (nu : ¬B.central u) (nv : ¬B.central v) :
    B.Equivalent (B.I u) (B.I v) := by
  refine ⟨fun z => B.I z u v, fun _ hz => B.support f (far nu hz) (far nv hz), fun e => ?_⟩
  have := ordinary_square f nu nv e
  dsimp only
  omega

private lemma extend {Q : V → Prop}
    (h : ∀ {x y}, B.edge x y → B.P x → B.P y → Q x → Q y)
    (hx : B.P x) (hy : B.P y) (h₀ : Q x) : Q y := by
  induction B.connected hx hy with
  | refl => exact h₀
  | tail _ s ih => exact h s.1 s.2.1 s.2.2 (ih s.2.1)

private lemma same (q : V → ℤ) (nc : ∀ v, ¬B.central v) (hx : B.P x) (hy : B.P y)
    (h : ∀ {u v}, B.Step u v → q u = q v) : q x = q y :=
  extend (Q := fun y => q x = q y) (fun e hu hv r => r.trans (h ⟨e,hu,hv,nc _⟩)) hx hy rfl

/-! ## The centerless case

If there are no centers and all protected relative classes vanish, we can integrate on
the product of protected vertices. For each protected y there is an integer potential
q(x,y) integrating against y. Its change between deck-mates at the diagonal must be odd
by the comparison bit. However horizontal + vertical consistency (Stokes on the product)
makes this change equal to its negative.
-/

private theorem hot_of_no_centers (nc : ∀ v, ¬B.central v) (hx : B.P x) : B.Hot x := by
  intro hexact
  have hall (u) : ∃ q : V → ℤ, B.P u → ∀ {z w}, B.Step z w →
      B.I u z w = q w - q z := by
    by_cases hu : B.P u
    · obtain ⟨q,_,hq⟩ :=
        extend (Q := fun u => B.Equivalent (B.I u) (fun _ _ => 0))
          (fun e _ _ h => (ordinary e (nc _) (nc _)).symm.trans h) hx hu hexact
      exact ⟨q,fun _ _ _ e => by simpa only [sub_zero] using hq e⟩
    · exact ⟨fun _ => 0,fun h => (hu h).elim⟩
  obtain ⟨q,hq⟩ := Classical.axiomOfChoice hall
  have hy := B.P_deck hx
  -- Rectangle between x and deck x against a single edge f.
  have rect {u v} (f : B.Step u v) :=
    same (fun z => q v z - q u z + B.I z u v) nc hx hy (by
      intro a b e
      have sq := ordinary_square f.edge (nc _) (nc _) e
      rw [hq _ f.tgt e, hq _ f.src e] at sq
      omega)
  -- Rectangle between x and deck x both ways.
  have square :=
    same (fun z => q z (B.deck x) - q z x + q (B.deck x) z - q x z) nc hx hy (by
      intro a b f
      have r := rect f
      rw [hq _ hx f, hq _ hy f] at r
      omega)
  -- Deck involution identifies opposite legs with reversed orientation.
  have deck := same (fun z => q x z - q (B.deck x) (B.deck z)) nc hx hy (by
    intro a b e
    have de : B.Step (B.deck a) (B.deck b) :=
      ⟨B.edge_deck e.edge,B.P_deck e.src,B.P_deck e.tgt,nc _⟩
    have h := B.I_deck x a b
    rw [hq _ hy de, hq _ hx e] at h
    omega)
  rw [B.involutive] at deck
  have zero : q x (B.deck x) = q x x := by omega
  -- But this change in potential must be odd.
  have par := extend (Q := fun z => (q x z - q x x)%2 = 0 ↔ B.near z x) (by
    intro a b e ha hb ih
    have h := B.parity x e
    rw [hq _ hx ⟨e,ha,hb,nc _⟩] at h
    by_cases n : B.near a x <;> by_cases m : B.near b x <;> simp [n,m] at ih h ⊢ <;> omega)
    hx hy (by simp [B.near_refl])
  exact B.far_deck x (par.mp (by rw [zero, sub_self]; rfl))

/-! ## The center graph

The vertices are central near-classes. Arms join distinct centers through no further
centers. We show:

* Neighbors have opposite signs.
* Arms to distinct neighbors begin with opposite spokes (far outer endpoints).
* Consequently each center has at most two neighbors. All have two by the deck
  involution. The two departures will force a nonzero class even at neighbors
  not in the protected region.

This avoids selecting a minimal-winding or simple protected walk.
-/

variable (B) in
structure Center where
  row : V → Prop
  occurs : ∃ v, B.central v ∧ row = B.near v

variable {c d e : B.Center}

def center (hx : B.central x) : B.Center := ⟨B.near x,x,hx,rfl⟩
lemma center_self (hx : B.central x) : (center hx).row x := B.near_refl _

namespace Center

lemma eq (h : c.row = d.row) : c = d := by cases c; cases d; cases h; rfl

lemma mem (hx : c.row x) : B.central x ∧ c.row = B.near x := by
  obtain ⟨v,hv,r⟩ := c.occurs
  rw [r] at hx ⊢
  obtain ⟨a,b,-⟩ := B.central_near hv hx
  exact ⟨a,b⟩

lemma protected_exists (c : B.Center) : ∃ v, B.P v ∧ c.row v := by
  obtain ⟨_,h,r⟩ := c.occurs
  rw [r]
  exact B.has_protected h

lemma near (hx : c.row x) (hy : c.row y) : B.near x y := (mem hx).2 ▸ hy

lemma far (hx : c.row x) (hy : d.row y) (h : c ≠ d) : ¬B.near x y :=
  fun n => h (eq (by rw [(mem hx).2,(mem hy).2,(B.central_near (mem hx).1 n).2.1]))

def deck (c : B.Center) : B.Center where
  row x := c.row (B.deck x)
  occurs := by
    obtain ⟨x,h,r⟩ := c.occurs
    refine ⟨B.deck x,(B.central_deck h).1,?_⟩
    rw [r]
    funext y
    apply propext
    exact ⟨fun n => B.involutive y ▸ B.near_deck n,
      fun n => B.involutive x ▸ B.near_deck n⟩

lemma involutive : Function.Involutive (deck (B := B)) := by
  intro c
  apply eq
  funext x
  exact congrArg c.row (B.involutive x)

lemma deck_mem (hx : c.row x) : c.deck.row (B.deck x) := by
  show c.row _
  rwa [B.involutive]

lemma ne_deck (c : B.Center) : c ≠ c.deck := by
  obtain ⟨x,_,hx⟩ := c.protected_exists
  intro h
  exact B.far_deck x (near (deck_mem hx) (h ▸ hx))

end Center

structure Port (c : B.Center) where
  src : V
  out : V
  mem : c.row src
  step : B.Step src out

lemma Port.central (p : Port c) : B.central p.src := (Center.mem p.mem).1

variable (B) in
def Passage (u v : V) := B.Step u v ∧ ¬B.central u

structure Arm (c d : B.Center) where
  ne : c ≠ d
  p : Port c
  q : Port d
  path : ReflTransGen B.Passage p.out q.out

def Adj (c d : B.Center) : Prop := Nonempty (Arm c d)

private lemma adj_symm (h : Adj c d) : Adj d c := by
  have : Std.Symm B.Passage :=
    ⟨fun _ _ ⟨e,n⟩ => ⟨⟨B.edge_symm e.edge,e.tgt,e.src,n⟩,e.plain⟩⟩
  obtain ⟨a⟩ := h
  exact ⟨⟨a.ne.symm,a.q,a.p,symm a.path⟩⟩

private lemma adj_deck (h : Adj c d) : Adj c.deck d.deck := by
  obtain ⟨a⟩ := h
  have plain {x} (nx : ¬B.central x) : ¬B.central (B.deck x) := fun k =>
    nx (B.involutive x ▸ (B.central_deck k).1)
  have s {x y} (e : B.Step x y) : B.Step (B.deck x) (B.deck y) :=
    ⟨B.edge_deck e.edge,B.P_deck e.src,B.P_deck e.tgt,plain e.plain⟩
  exact ⟨⟨Center.involutive.injective.ne a.ne,
    ⟨_,_,Center.deck_mem a.p.mem,s a.p.step⟩,
    ⟨_,_,Center.deck_mem a.q.mem,s a.q.step⟩,
    ReflTransGen.lift B.deck
      (p := B.Passage) (fun _ _ h => ⟨s h.1,plain h.2⟩) _ _ a.path⟩⟩

private theorem center_connected (c d : B.Center) : ReflTransGen Adj c d := by
  obtain ⟨s,hs,cs⟩ := c.protected_exists
  obtain ⟨t,ht,dt⟩ := d.protected_exists
  let Q v := ∃ e, ReflTransGen Adj c e ∧ (e.row v ∨
    ¬B.central v ∧ ∃ p : Port e, ReflTransGen B.Passage p.out v)
  suffices Q t by
    obtain ⟨e,r,h⟩ := this
    have m := h.resolve_right (fun h => h.1 (Center.mem dt).1)
    have : e = d := Center.eq ((Center.mem m).2.trans (Center.mem dt).2.symm)
    exact this ▸ r
  refine extend (Q := Q) ?_ hs ht ⟨c,.refl,.inl cs⟩
  rintro u v f hu hv ⟨e,r,m|⟨nu,p,path⟩⟩
  · by_cases cv : B.central v
    · refine ⟨e,r,.inl ?_⟩
      rw [(Center.mem m).2]
      exact B.central_edge (Center.mem m).1 cv f
    · exact ⟨e,r,.inr ⟨cv,⟨u,v,m,f,hu,hv,cv⟩,.refl⟩⟩
  · by_cases cv : B.central v
    · refine ⟨center cv, ?_, .inl (center_self _)⟩
      by_cases h : e = center cv
      · exact h ▸ r
      · exact r.tail ⟨⟨h,p,⟨v,u,center_self _,B.edge_symm f,hv,hu,nu⟩,path⟩⟩
    · exact ⟨e,r,.inr ⟨cv,p,path.tail ⟨⟨f,hu,hv,cv⟩,nu⟩⟩⟩

/-! ### Reading relative classes along arms

If a cochain vanishes off departures, an arm reads it just by the values at the two
departures. This reading depends only on the relative class. Center-response cochains
are of this type; so are the adjusted cochains at spoke neighbors.
-/

namespace Arm

private lemma equiv (a : Arm c d) : B.Equivalent (B.I a.p.out) (B.I a.q.out) := by
  suffices ∀ x, ReflTransGen B.Passage a.p.out x → B.Equivalent (B.I a.p.out) (B.I x)
    from this _ a.path
  intro x h
  induction h with
  | refl => exact .refl
  | tail _ f ih => exact ih.trans (ordinary f.1.edge f.2 f.1.plain)

def read (a : Arm c d) (J : V → V → ℤ) : ℤ :=
  J a.p.src a.p.out - J a.q.src a.q.out

private lemma read_eq (a : Arm c d) (h : B.Equivalent J K)
    (agree : ∀ {x y}, B.Passage x y → J x y = K x y) : a.read J = a.read K := by
  obtain ⟨p,zero,eq⟩ := h
  have same (x) (path : ReflTransGen B.Passage a.p.out x) : p a.p.out = p x := by
    induction path with
    | refl => rfl
    | tail _ f ih =>
      have := eq f.1
      rw [agree f] at this
      omega
  have p₁ := eq a.p.step
  have p₂ := eq a.q.step
  rw [zero _ a.p.central, same _ a.path] at p₁
  rw [zero _ a.q.central] at p₂
  unfold read
  omega

private lemma center_hot (a : Arm c d) (m : c.row u) : B.Hot u := by
  have cu := (Center.mem m).1
  intro cold
  have r := a.read_eq cold (fun f => B.support f.1.edge (far f.2 cu) (far f.1.plain cu))
  unfold read at r
  rw [B.I_sign cu (Center.near a.p.mem m) a.p.step.edge a.p.step.plain,
      B.support a.q.step.edge (Center.far a.q.mem m a.ne.symm) (far a.q.step.plain cu)] at r
  exact B.sign_ne cu (by simpa using r)

end Arm

/-- Response profile of an outer neighbor v of u: a representative of the class
supported on departures at u's center, with twice the center response on each spoke
comparing near to this one. -/
private structure Profile (c : B.Center) (u v : V) where
  J : V → V → ℤ
  equiv : B.Equivalent J (B.I v)
  zero : ∀ {x y}, B.Step x y → ¬c.row x → J x y = 0
  value : ∀ {x y}, B.Step x y → c.row x → B.near y v → J x y = 2 * B.sign u

private theorem profile (m : c.row u) (f : B.edge u v) (nv : ¬B.central v) :
    Nonempty (Profile c u v) := by
  classical
  let p (z : V) := if B.central z then 0 else B.I z u v
  have cu := (Center.mem m).1
  refine ⟨⟨fun x y => B.I v x y + (p y - p x), ⟨p,fun _ h => ite_eq_left h,fun _ => by simp⟩, ?_, ?_⟩⟩
  · intro x y e diff
    have far₁ : ¬B.near u x := (Center.mem m).2 ▸ diff
    have far₂ := mt (@B.near_symm x u) far₁
    have sq := (B.square e.edge e.src e.tgt e.plain f nv).resolve_right fun h => far₂ h.2.1
    rw [B.support e.edge far₂ (far e.plain cu)] at sq
    have px : p x = B.I x u v := by
      by_cases cx : B.central x
      · exact (ite_eq_left cx).trans (B.support f far₁ (far nv cx)).symm
      · exact ite_eq_right cx
    have py : p y = B.I y u v := ite_eq_right e.plain
    omega
  · intro x y e mx near
    have sq := (B.square e.edge e.src e.tgt e.plain f nv).resolve_right fun h => h.2.2 near
    rw [B.I_sign cu (Center.near mx m) e.edge e.plain,
      B.I_sign (Center.mem mx).1 (Center.near m mx) f nv,
      ← (B.central_near cu (Center.near m mx)).2.2] at sq
    simp only [p, ite_eq_left (Center.mem mx).1, ite_eq_right e.plain]
    omega

namespace Profile

private lemma passage (p : Profile c u v) (g : B.Passage x y) : p.J x y = 0 :=
  p.zero g.1 (fun m => g.2 (Center.mem m).1)

private lemma departure (p : Profile c u v) (f : Port d) (h : d ≠ c) : p.J f.src f.out = 0 :=
  p.zero f.step (fun m => h (Center.eq ((Center.mem f.mem).2.trans (Center.mem m).2.symm)))

private lemma initial (p : Profile c u v) (a : Arm c d) (h : B.near a.p.out v) :
    a.read p.J = 2 * B.sign u := by
  unfold Arm.read
  rw [p.value a.p.step a.p.mem h, p.departure a.q a.ne.symm, sub_zero]

end Profile

private lemma Port.profile (p : Port c) : Nonempty (Profile c p.src p.out) :=
  Board.profile p.mem p.step.edge p.step.plain

namespace Arm

private lemma signs (a : Arm c d) : B.sign a.p.src = -B.sign a.q.src := by
  obtain ⟨p⟩ := a.p.profile
  obtain ⟨q⟩ := a.q.profile
  have r := a.read_eq (p.equiv.trans (a.equiv.trans q.equiv.symm))
    (fun f => (p.passage f).trans (q.passage f).symm)
  rw [p.initial a (B.near_refl _)] at r
  unfold read at r
  rw [q.departure a.p a.ne, q.value a.q.step a.q.mem (B.near_refl _)] at r
  omega

private lemma opposite (a : Arm c d) (b : Arm c e) (h : d ≠ e) : ¬B.near a.p.out b.p.out := by
  intro near
  obtain ⟨p⟩ := b.p.profile
  obtain ⟨q⟩ := b.q.profile
  have r := a.read_eq (p.equiv.trans (b.equiv.trans q.equiv.symm))
    (fun f => (p.passage f).trans (q.passage f).symm)
  rw [p.initial a near] at r
  unfold read at r
  rw [q.departure a.p b.ne, q.departure a.q h] at r
  exact B.sign_ne b.p.central (by omega)

end Arm

private lemma Center.deck_not_adj (c : B.Center) : ¬Adj c c.deck := by
  rintro ⟨a⟩
  obtain ⟨ctr,s⟩ := B.central_deck a.p.central
  have := (B.central_near ctr (near (deck_mem a.p.mem) a.q.mem)).2.2
  have := a.signs
  exact B.sign_ne a.p.central (by omega)

/-- Two neighbors have opposite departures, so any third departure
must compare near to at least one. -/
private lemma near_one (a : Arm c d) (b : Arm c e) (h : d ≠ e)
    (m : c.row u) (f : B.edge u v) (nv : ¬B.central v) :
    B.near a.p.out v ∨ B.near b.p.out v := by
  by_cases n : B.near a.p.out v
  · exact .inl n
  · exact .inr <| B.two_spokes a.p.central (Center.near a.p.mem b.p.mem)
      (Center.near a.p.mem m) a.p.step.edge a.p.step.plain
      b.p.step.edge b.p.step.plain f nv (a.opposite b h) n

private theorem Center.two_neighbors (c : B.Center) : ∃ d e, Adj c d ∧ Adj c e ∧ d ≠ e := by
  apply Combinatorics.DegreeTwo.exists_neighbors_of_free_involution Adj adj_symm center_connected _
    deck involutive adj_deck ne_deck deck_not_adj
  rintro x y z w ⟨a⟩ ⟨b⟩ ⟨d⟩ h
  rcases near_one a b h d.p.mem d.p.step.edge d.p.step.plain with n | n
  · exact .inl (by_contra fun h => a.opposite d (Ne.symm h) n)
  · exact .inr (by_contra fun h => b.opposite d (Ne.symm h) n)

/-! ## The barrier is invariant and holds on the protected region -/

private theorem central_hot (cu : B.central u) : B.Hot u := by
  obtain ⟨_,_,⟨a⟩,_⟩ := (center cu).two_neighbors
  exact a.center_hot (center_self cu)

private theorem neighbor_hot (cu : B.central u) (f : B.edge u v) : B.Hot v := by
  by_cases cv : B.central v
  · exact central_hot cv
  intro cold
  let c := center cu
  have m : c.row u := center_self _
  obtain ⟨p⟩ := profile m f cv
  have far {d} (a : Arm c d) (n : B.near a.p.out v) : False := by
    have r := a.read_eq (p.equiv.trans cold) (fun f => p.passage f)
    rw [p.initial a n] at r
    simp only [Arm.read] at r
    exact B.sign_ne cu (by omega)
  obtain ⟨_,_,⟨a⟩,⟨b⟩,h⟩ := c.two_neighbors
  exact (near_one a b h m f cv).elim (far a) (far b)

theorem invariant (f : B.edge u v) : B.Hot u ↔ B.Hot v := by
  by_cases cu : B.central u
  · exact iff_of_true (central_hot cu) (neighbor_hot cu f)
  by_cases cv : B.central v
  · exact iff_of_true (neighbor_hot cv (B.edge_symm f)) (central_hot cv)
  exact (ordinary f cu cv).hot

theorem barrier (hu : B.P u) : B.Hot u := by
  by_cases nc : ∀ v, ¬B.central v
  · exact hot_of_no_centers nc hu
  push Not at nc
  obtain ⟨v,cv⟩ := nc
  obtain ⟨w,pw,n⟩ := B.has_protected cv
  exact extend (fun f _ _ => (invariant f).mp) pw hu (central_hot (B.central_near cv n).1)

end Board
end OAI.Geometry.PlaneColoring.Barrier
