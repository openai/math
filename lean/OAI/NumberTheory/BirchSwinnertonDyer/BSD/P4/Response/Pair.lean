module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short.Net.Weft
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Response.Edge

/-!
# Two-test net

In dual restriction and return we use a minimal net. No reindexing is
needed: we ask only for compatibility with a finite pin widening.
The shape carries no data and specializations preserve budgets,
supports and all fixed parameters definitionally.

`Channel.seed` is the culmination of the chase. A readable detour through
an already-seeded edge wire produces a mist seed on the desired wire.
The proof applies `Octave.seed`, using the walk to transfer from the
high-width readings down to low.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory

namespace BSD.P4.Response

open Log P2 Short

inductive Node (α : Type) : (β : Type) → (β → α) → Type
 | low : Node α α id
 | high : Node α α id

inductive Walk (α : Type) : {β γ : Type} → (r : β → α) → (s : γ → β) →
    Node α β r → Node α γ (r ∘ s) → Type
 | hop : Walk α id id .low .high

variable {α : Type}

@[instance_reducible]
def pair (b : Budget α) : Net b where
  Test := Node α
  Walk := Walk α

variable {b : Budget α}

abbrev low : (pair b).Pt := ⟨α,id,Node.low⟩
abbrev high : (pair b).Pt := ⟨α,id,Node.high⟩
def hop : (pair b).Link := ⟨low,α,id,Node.high,Walk.hop⟩

/-- Recursion on vertices. -/
def both {motive : (pair b).Pt → Sort*} (x : motive low) (y : motive high) :
    (i : (pair b).Pt) → motive i
  | ⟨_,_,Node.low⟩ => x
  | ⟨_,_,Node.high⟩ => y

def one {motive : (pair b).Link → Sort*} (w : motive hop) :
    (i : (pair b).Link) → motive i
  | ⟨⟨_, _, _⟩,_,_,_,p⟩ =>
      Walk.rec (motive := fun r s i j p => motive ⟨⟨_,r,i⟩,_,s,j,p⟩) w p

variable {I : Type}

def weft {x y : OTb b.bump I} (h : x ≤ y) : (pair b).Weft I where
  val := both x y
  le := one h

/-- View tests indexed by the given type, at high width only. -/
inductive View (b : Budget α) (V : Type) : (pair b).Pt → Type
 | watch (v : V) : View b V high

def byView {V : Type} {motive : ∀ i, View b V i → Sort*}
    (x : ∀ v, motive high (.watch v)) : ∀ i v, motive i v
  | _, .watch v => x v

def byTest {V : Type} {motive : Sigma (View b V) → Sort*}
    (x : ∀ v, motive ⟨high, .watch v⟩) : ∀ i, motive i
  | ⟨_, .watch v⟩ => x v

variable {R : Realization} [R.World]

/-- Low and high components in the mist. -/
abbrev lowQ : (pair b).Mist (.ordinary R) ⥤ Dias R b := low.skyEval

abbrev highQ : (pair b).Mist (.ordinary R) ⥤ Dias R b := high.skyEval

def hopQ (X : (pair b).Mist (.ordinary R)) : lowQ.obj X ⟶ highQ.obj X := X.act hop

lemma naturalQ {X Y : (pair b).Mist (.ordinary R)} (f : X ⟶ Y) :
    lowQ.map f ≫ hopQ Y = hopQ X ≫ highQ.map f :=
  (congrArg (· ≫ hopQ Y) (Dias.pull_id_map (lowQ.map f))).symm.trans
    (f.naturality hop)

lemma naturalQ' {X Y : (pair b).Mist (.ordinary R)} {x : lowQ.obj X ⟶ highQ.obj X}
    {y : lowQ.obj Y ⟶ highQ.obj Y}
    (f : X ⟶ Y) (hx : hopQ X = x) (hy : hopQ Y = y) :
    lowQ.map f ≫ y = x ≫ highQ.map f := by
  rw [← hx, ← hy, naturalQ]

open Net

/-- No action on coefficients. -/
def Still (w : (pair b).Fabric I) : Prop :=
  ∀ j p g, (w.actor hop j).op.mat p g = 1

lemma still_constant (w : Yarn (α × ℕ) I) :
    Still (b:=b) (Fabric.constant w) := by
  intro j p g
  exact WOp.mat_id ..

variable {J : Type}

lemma Still.reaxis {w : (pair b).Fabric I} (h : Still w) (e : I ↪ J) :
    Still (w.reaxis e) := by
  intro j p g
  exact (WOp.mat_reaxis ..).trans (h ..)

lemma Still.times {w y : (pair b).Fabric I} (h : Still w) (k : Still y) :
    Still (w.times y) := by
  intro j p g
  exact (WOp.mat_tensor ..).trans (by rw [h,k]; exact Matrix.one_kronecker_one)

variable [Finite I] [LinearOrder I]
variable {M : ModelPlan} {r : ℕ∞} (C : Catalog R M r)

abbrev ViewSet (b : Budget α) := Set (Span b.bump.u)

abbrev tests (S : ViewSet b) := View b S

/-- An instrument on the pair. -/
structure Channel (C : Catalog R M r) (B : Walls α I) (w : (pair b).Fabric I)
    (ps : (pair b).Ps I) (i : I) : Prop where
  item : Instrument C b.bump B w.toYarn (high.see ps) i
  still : Still w

variable {C} {B : Walls α I} {w : (pair b).Fabric I}
  {ps : (pair b).Ps I} {i : I} (a : Channel C B w ps i)
  (d : (pair b).Weft I)

namespace Channel
include a

lemma act : (w.cell R B d ps).act hop = a.item.up (x := d low) (z := d high) (d.le hop) :=
  ((w.pattern.vote R B d ps hop).evidence (fun _ _ h => (w.actor hop _).keys _ h)).arch_eq
    (Step.evidence (.inc (d.le hop)) _) (openOn_empty R _ _) a.still

def reading (S : ViewSet b) : Reading (tests S) w.keys ps :=
  ⟨byView fun s => a.item.probe s⟩

lemma ready : Ready C B w := ⟨a.item.tuned⟩

abbrev mural (S : ViewSet b) (d : (pair b).Weft I) :=
  a.ready.mural (a.reading S) d

end Channel

variable [Finite J] [LinearOrder J] {K : Type}

def play {k} {T : Walls α K} (e : Echo (.ordinary R) b T B k) :
    Playback (saw R b.bump B) (listenQ R b T) :=
  ⟨e.F,e.rig,e.lift⟩

abbrev hazy : Playback (saw R b.bump B) (listenQ R b B) := play Echo.root

abbrev root : (pair b).Tier (.ordinary R) B B := .root _ _ _

/-- Factorization by readable arrows. -/
def Detour {C : Type*} [Category* C] {s : Scene C} {x y z : C}
    (p : Lens s x) (q : Lens s y) (r : Lens s z) (τ : x ⟶ z) : Prop :=
  ∃ f g, p.Reads q f ∧ q.Reads r g ∧ f ≫ g = τ

namespace Octave
variable {C D V : Type*} [Category* C] [Category* D] {L : D ⥤ C}
    [LE V] (o v u : Octave L V) (S : Set V)

def Reads (f : o.hi.wire ⟶ v.hi.wire) : Prop :=
  ∀ i ∈ S, ∃ g, (o.hi.rig i).Lift (v.hi.rig i) g ∧ o.hi.read i ≫ g = f ≫ v.hi.read i

def Detour (τ : o.lo.wire ⟶ u.lo.wire) (τ' : o.hi.wire ⟶ u.hi.wire) : Prop :=
  ∃ (f : o.Arrow v S) (g : v.Arrow u S), f.lo ≫ g.lo = τ ∧ f.hi ≫ g.hi = τ'

lemma detour {x : C} (e : x ≅ v.lo.wire) (up : x ⟶ v.hi.wire)
    (he : up = e.hom ≫ v.rise)
    {τ τ'} {f₀ : o.lo.wire ⟶ x} {f₁ : o.hi.wire ⟶ v.hi.wire}
    {g₀ : x ⟶ u.lo.wire} {g₁ : v.hi.wire ⟶ u.hi.wire}
    (hf : f₀ ≫ up = o.rise ≫ f₁) (hg : g₀ ≫ u.rise = up ≫ g₁)
    (rf : o.Reads v S f₁) (rg : v.Reads u S g₁)
    (h₀ : f₀ ≫ g₀ = τ) (h₁ : f₁ ≫ g₁ = τ') :
    o.Detour v u S τ τ' := by
  subst up
  refine ⟨⟨f₀ ≫ e.hom, f₁, ?_, rf⟩, ⟨e.inv ≫ g₀, g₁, ?_, rg⟩, ?_, h₁⟩
  · rw [Category.assoc,hf]
  · rw [Category.assoc,hg,Category.assoc,e.inv_hom_id_assoc]
  · dsimp only; rw [Category.assoc,e.hom_inv_id_assoc,h₀]

end Octave

open Limits in
theorem Instrument.seed {D U : Type*} [Category* D] [Abelian D] [Category* U] {L : U ⥤ D}
    {B : Walls α I} {P : Panel b.bump I} {w : Yarn (α × ℕ) I}
    (a : Instrument C b.bump B w P i)
    {s₀ s₁ m l₀ l₁ t p : Span b.bump.u} {S : ViewSet b}
    {z Z x X : OTb b.bump I}
    (h : Raise i t x X) (h' : Raise i t z Z)
    (shift : Shift i p x z) (shift' : Shift i p X Z)
    (short : s₀ + p = s₁) (long : l₀ + p = l₁)
    (sm : s₀ ≤ m) (sm' : s₁ ≤ m)
    (hS : s₁ ∈ S) (hM : m ∈ S) (hL : l₁ ∈ S)
    (epi : Epi ((a.glass X).read m))
    (e : Playback (saw R b.bump B) L)
    [PreservesFiniteLimits e.F] [PreservesFiniteColimits e.F]
    (g : Octave L (Span b.bump.u))
    (seed : g.lo.Seed sm' l₁)
    (de : Octave.Detour ((a.octave h).map e) g ((a.octave h').map e) S
      (e.F.map (a.up shift.le)) (e.F.map (a.up shift'.le))) :
    ((a.glass x).map e).Seed sm l₀ := by
  obtain ⟨f,v,e₀,e₁⟩ := de
  have ps : p ≤ s₁ := short ▸ le_add_self
  have mono : Mono (e.F.map (a.up shift.le)) := by
    have := a.mono shift
    infer_instance
  have epi' : Epi (e.F.map ((a.glass X).read m)) := inferInstance
  refine Octave.seed f v e₀ e₁ mono sm sm' ps hM hS hL
    ((a.tail h h' shift shift' short).map e)
    ((a.tail h h' shift shift' long).map e)
    ((a.exact shift).map e.F)
    ?_ epi' seed
  exact (e.F.map_comp ..).symm.trans
    ((congrArg e.F.map (a.zero h h' shift shift' short ps)).trans (e.F.map_zero ..))

variable {A : Walls α K} {D : Walls α J}

def highEcho (p : (pair b).Tier (.ordinary R) A B) : Echo (.ordinary R) b A B p.n := p.echo high

/-- Constant playback up to isomorphism. -/
def Flat (q : (pair b).Tier (.ordinary R) B D) : Prop :=
  ∀ x : (pair b).Gallery R D,
    ∃ e : lowQ.obj (q.send.obj x) ≅ (highEcho q).F.obj (low.there.obj x),
      hopQ (q.send.obj x) = e.hom ≫ (highEcho q).F.map (x.act hop)

omit [Finite I] [LinearOrder I] [Finite J] [LinearOrder J] in
lemma flat (c : Fork A D B) {m : α × ℕ → ℕ} (hm : Many.Fits b.bump m) :
    Flat ((root (R:=R)).more c hm) :=
  fun _ => ⟨.refl _,(Category.id_comp _).symm⟩

namespace Channel
variable {y : (pair b).Fabric J} {qs : (pair b).Ps J} {j : J}
  (g : Channel C D y qs j)
variable {d} {u : (pair b).Weft J} {t : Span b.bump.u}
  (h : Raise i t (d low) (d high)) (k : Raise j t (u low) (u high))

local notation "T" => root (R := R) (b := b) (B := B)

/-- Octave in the mist. -/
def octave (p : (pair b).Tier (.ordinary R) A B) (h : Raise i t (d low) (d high)) :=
  (a.item.octave h).map (play (highEcho p))

lemma rootRise :
    hopQ ((T).send.obj (w.cell R B d ps)) = (a.octave T h).rise :=
  congrArg (highEcho T).F.map (a.act d)

variable {S : ViewSet b}

abbrev lens (p : (pair b).Tier (.ordinary R) A B) (S : ViewSet b) (d : (pair b).Weft I) :=
  (a.mural S d).lens p

lemma reads (p : (pair b).Tier (.ordinary R) A B) (q : (pair b).Tier (.ordinary R) A D)
    (f : p.send.obj (w.cell R B d ps) ⟶ q.send.obj (y.cell R D u qs))
    (hf : (a.lens p S d).Reads (g.lens q S u) f) :
    (a.octave p h).Reads (g.octave q k) S (highQ.map f) := by
  have hf' : Octave.Reads ((a.item.octave h).map (play (p.echo high)))
      ((g.item.octave k).map (play (q.echo high))) S (highQ.map f) :=
    fun s hs => hf ⟨high,.watch ⟨s,hs⟩⟩
  exact hf'

variable {d' : (pair b).Weft I} (h' : Raise i t (d' low) (d' high))
  (q : (pair b).Tier (.ordinary R) B D)

lemma detour (hq : Flat q)
    {τ : (T).send.obj (w.cell R B d ps) ⟶ (T).send.obj (w.cell R B d' ps)}
    (hτ : Detour (a.lens T S d) (g.lens q S u) (a.lens T S d') τ) :
    (a.octave T h).Detour (g.octave q k) (a.octave T h') S (lowQ.map τ) (highQ.map τ) := by
  obtain ⟨f₁,f₂,h₁,h₂,rfl⟩ := hτ
  obtain ⟨e,he⟩ := hq (y.cell R D u qs)
  exact Octave.detour _ _ _ _ e _ (he.trans (congrArg (fun f => e.hom ≫ (highEcho q).F.map f)
      (g.act u)))
    (naturalQ' f₁ (a.rootRise h) rfl)
    (naturalQ' f₂ rfl (a.rootRise h'))
    (a.reads g h k T q f₁ h₁)
    (g.reads a k h' q T f₂ h₂)
    (lowQ.map_comp ..).symm (highQ.map_comp ..).symm

variable {s₀ s₁ m l₀ l₁ p : Span b.bump.u}
  (step : ∀ j, d j ≤ d' j)
include h k h' in
/-- A readable restriction and return in the mist yield a seed on the
original wire (after paying a small shift). -/
lemma seed (hq : Flat q)
    (shift : Shift i p (d low) (d' low))
    (shift' : Shift i p (d high) (d' high))
    (short : s₀ + p = s₁) (long : l₀ + p = l₁)
    (sm : s₀ ≤ m) (sm' : s₁ ≤ m)
    (hS : s₁ ∈ S) (hM : m ∈ S) (hL : l₁ ∈ S)
    (epi : Epi ((a.item.glass (d high)).read m))
    (seed : (g.item.glass (u low)).Seed sm' l₁)
    (det : Detour (a.lens T S d) (g.lens q S u) (a.lens T S d')
      ((T).send.map (w.ride (.inc step)))) :
    ((a.item.glass (d low)).map hazy).Seed sm l₀ := by
  let e : Playback (saw R b.bump B) (listenQ R b B) := hazy
  have : Limits.PreservesFiniteLimits e.F := Echo.root.left
  have : Limits.PreservesFiniteColimits e.F := Echo.root.right
  exact a.item.seed h h' shift shift' short long sm sm' hS hM hL epi e (g.octave q k)
    (seed.map (play (highEcho q))) (a.detour g h k h' q hq det)

end Channel
end BSD.P4.Response

end OAI.NumberTheory.BirchSwinnertonDyer
