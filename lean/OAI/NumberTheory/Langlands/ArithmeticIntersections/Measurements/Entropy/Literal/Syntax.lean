module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Print

/-!
# K recipes: syntax of records, sensors and scale frames
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy

variable {lens : Unit} [Observer lens]

namespace Literal

open Thin Desk Filter NumberField
open scoped Topology
open Real (log exp)

set_option autoImplicit false


/-- A finite set of scales with a strict partial order (earlier = faster to infinity). -/
structure Frame where
  C : Type
  [finite : Finite C]
  lt : C → C → Prop
  irrefl : ∀ c, ¬ lt c c
  trans {a b c} : lt a b → lt b c → lt a c
  /-- Always for finite posets; imposed for convenience. -/
  ranked : ∃ ρ : C → ℕ, ∀ a b, lt a b → ρ a < ρ b

attribute [instance] Frame.finite

namespace Frame

def Realizes (A : Frame) (ρ : A.C → ℕ) : Prop :=
  ∀ a b, A.lt a b → ρ a < ρ b

def pick (A : Frame) : A.C → ℕ :=
  A.ranked.choose

lemma realizes_pick (A : Frame) : A.Realizes A.pick :=
  A.ranked.choose_spec

def Total (A : Frame) : Prop := ∀ a b, a ≠ b → A.lt a b ∨ A.lt b a

abbrev seq (n : ℕ) : Frame where
  C := Fin n
  lt := (· < ·)
  irrefl := lt_irrefl
  trans := lt_trans
  ranked := ⟨Fin.val, fun _ _ => id⟩

lemma total_seq (n) : (seq n).Total :=
  fun _ _ e => lt_or_gt_of_ne (α := Fin n) e

/-- Series composition of frames. -/
def thenRel (A B : Frame) : A.C ⊕ B.C → A.C ⊕ B.C → Prop
  | .inl a, .inl b => A.lt a b
  | .inl _, .inr _ => True
  | .inr _, .inl _ => False
  | .inr a, .inr b => B.lt a b


abbrev before (A B : Frame) : Frame where
  C := A.C ⊕ B.C
  lt := thenRel A B
  irrefl := by
    rintro (x|x)
    exact A.irrefl _
    exact B.irrefl _
  trans := by
    rintro (a|a) (b|b) (c|c) <;> simp only [thenRel]
    · exact A.trans
    case inr.inr.inr => exact B.trans
    all_goals simp
  ranked := by
    obtain ⟨m,hm⟩ := Finite.exists_le A.pick
    refine ⟨Sum.elim A.pick (fun c => m + 1 + B.pick c), ?_⟩
    rintro (x|x) (y|y) h
    · exact A.realizes_pick _ _ h
    · exact Nat.lt_of_le_of_lt (hm x) (Nat.lt_add_right _ (Nat.lt_succ_self m))
    · exact False.elim h
    · exact Nat.add_lt_add_left (B.realizes_pick _ _ h) _

lemma Total.before {A B} (a : Total A) (b : Total B) : (A.before B).Total := by
  rintro (x|x) (y|y) e
  · exact a _ _ (ne_of_apply_ne _ e)
  · exact .inl trivial
  · exact .inr trivial
  · exact b _ _ (ne_of_apply_ne _ e)

/-- Disjoint parallel composition. -/
inductive Parallel {I : Type} (A : I → Frame) : (Σ i, (A i).C) → (Σ i, (A i).C) → Prop
| earlier (i) {a b} : (A i).lt a b → Parallel A ⟨i,a⟩ ⟨i,b⟩


abbrev parallel {I : Type} [Finite I] (A : I → Frame) : Frame where
  C := Σ i, (A i).C
  lt := Parallel A
  irrefl := by
    rintro _ ⟨i,h⟩
    exact (A i).irrefl _ h
  trans := by
    rintro _ _ _ ⟨i,h⟩ ⟨_,k⟩
    exact .earlier i ((A i).trans h k)
  ranked := by
    refine ⟨fun x => (A x.1).pick x.2, ?_⟩
    rintro _ _ ⟨i,h⟩
    exact (A i).realizes_pick _ _ h

end Frame

/-- Linear homogeneous in scale slots. -/
abbrev Dial (C : Type) := (C → ℝ) →ₗ[ℝ] ℝ

variable {C D E : Type}

namespace Dial

def tick (c : C) : Dial C := LinearMap.proj c

def wire (f : C → D) (x : Dial C) : Dial D where
  toFun t := x (t ∘ f)
  map_add' _ _ := x.map_add ..
  map_smul' _ _ := x.map_smul ..

@[simp] lemma wire_apply (f : C → D) (x : Dial C) (t) :
    wire f x t = x (t ∘ f) := rfl

def clock [Finite C] (ρ : C → ℕ) (x : Dial C) : Clock :=
  ⟨wire ρ x, by
    obtain ⟨n,hn⟩ := Finite.exists_le ρ
    filter_upwards [eventually_gt_atTop n] with m hm s t e
    exact congrArg x (funext fun i => e _ ((hn i).trans_lt hm))⟩

@[simp] lemma read [Finite C] (ρ : C → ℕ) (x : Dial C) (σ) :
    (clock ρ x).read σ = x (σ ∘ ρ) := rfl

end Dial

variable [VerticalSystem]

/-- An anchored tent sensor (axis site supplied by the record).
Alphabet X may be just the possible record symbols. -/
structure Pennant (V : Venue) (C L : Type) where
  ap : Apt V.N
  pole : Pole
  band : Band
  tick : C
  P : Palette
  allowed : P.F ∈ V.fields
  X : Type
  [finite : Finite X]
  anchor : L → X
  value : X → 𝓞 P.F
  W : ℝ
  nonneg : 0 ≤ W
  small (e : P.F →+* ℂ) (x) : ‖e (value x)‖ ≤ exp W

attribute [instance] Pennant.finite

/-- A record and its anchored sensors.
Axial iff x = 0. -/
structure Rod (V : Venue) (C L : Type) where
  ap : Apt V.N
  x : Dial C
  y : Dial C
  code : Code L
  flags : List (Pennant V C L)
  agrees : ∀ s ∈ flags, x = 0 ∧ info s.anchor = code

abbrev Quiver (V : Venue) (C L : Type) := Multiset (Rod V C L)

variable {V : Venue} {L M N : Type}

namespace Pennant

def cost (s : Pennant V C L) :=
  (1/s.band.a - 1/s.band.b)*s.W + 2*log 7/s.band.a

def map (f : C → D) (g : M → L) (s : Pennant V C L) : Pennant V D M :=
  { s with tick := f s.tick, anchor := s.anchor ∘ g }

/-- Forgetful to an ordinary tent. -/
def tent (n : ℕ) (d : Clock) (s : Pennant V C L) : Ordinary.Tent V L :=
  ⟨s.ap,s.pole,s.band,d,n,s.P,s.allowed,s.X,s.anchor,s.value,s.W,s.nonneg,s.small⟩

end Pennant

namespace Rod

def bare (ap : Apt V.N) (x y : Dial C) (code : Code L) : Rod V C L :=
  ⟨ap,x,y,code,[],by simp⟩

def post (y : Dial C) (code : Code L) : Rod V C L :=
  bare V.ap 0 y code

def cost (r : Rod V C L) := (r.flags.map Pennant.cost).sum

/-- Combined scale rewire, label pull and vertical lift. -/
def send (f : C → D) (g : M → L) (d : Dial D) (r : Rod V C L) : Rod V D M where
  ap := r.ap
  x := Dial.wire f r.x
  y := Dial.wire f r.y + d
  code := r.code.pull g
  flags := r.flags.map (Pennant.map f g)
  agrees := by
    intro s hs
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hs
    obtain ⟨e,h⟩ := r.agrees a ha
    rw [e,← h]
    exact ⟨rfl,rfl⟩

variable (r : Rod V C L)

def site (σ : C → ℝ) := r.ap.site ⟨r.x σ,r.y σ⟩


def board [Finite L] (σ : C → ℝ) : Pad V L :=
  record (r.site σ) r.code ⊔
  ((Multiset.ofList r.flags).map fun s =>
    ((s.tent 0 0).raw (σ s.tick)).vert (r.y σ)).sup

end Rod

namespace Quiver

def cost (q : Quiver V C L) := (q.map Rod.cost).sum

def send (f : C → D) (g : M → L) (d : Dial D) (q : Quiver V C L) : Quiver V D M :=
  q.map (Rod.send f g d)

variable (q : Quiver V C L)

def board [Finite L] (σ : C → ℝ) : Pad V L :=
  (q.map fun r => r.board σ).sup

def Reads (x : Code L) := ∀ r ∈ q, r.code ≤ x

def Separates :=
  ∀ a b : L, (∀ r ∈ q, r.code.rel a b) → a = b

/-- Coincident axial holdings are identities, not just
coincidences in one realization. -/
def Holds (y : Dial C) (x : Code L) : Prop :=
  ∀ a b : L, (∀ r ∈ q, r.x = 0 → r.y = y → r.code.rel a b) → x.rel a b

open scoped Classical in
/-- Signed response experiment. Use with a member r on axis with no flags.
Displacement z in vertical coordinate. -/
def moved [Finite L] (r : Rod V C L) (σ : C → ℝ) (z : ℝ) : Pad V L :=
  board (q - {r}) σ ⊔ axis r.code (r.y σ + z)


end Quiver

/-- Raw state, with the sum of its attached caps.
Certification by generation rules will be required. -/
structure File (V : Venue) where
  A : Frame
  L : Type
  [finite : Finite L]
  [nonempty : Nonempty L]
  q : Quiver V A.C L
  cap : ℝ

attribute [instance] File.finite File.nonempty

/-- Raw stock. -/
structure Bundle (V : Venue) where
  file : File V
  port : Rod V file.A.C file.L
  mem : port ∈ file.q
  axial : port.x = 0

/-- A recipe with given inputs and output scales faster-part
prescribed as their disjoint parallel composition.
Output label type can be chosen, with product bijection `proj`. -/
structure Step {I : Type} (u : I → Bundle V) where
  L : Type
  [finite : Finite L]
  [nonempty : Nonempty L]
  proj : L ≃ ∀ i, (u i).file.L
  tail : Frame
  total : tail.Total
  pos : I → Dial tail.C
  added : Quiver V tail.C L
  reads : added.Reads (⨆ i, (u i).port.code.pull (fun x => proj x i))

attribute [instance] Step.finite Step.nonempty

namespace Step

variable {I : Type} [Finite I] {u : I → Bundle V} (s : Step u)

abbrev base (u : I → Bundle V) : Frame :=
  Frame.parallel fun i => (u i).file.A

abbrev frame := (base u).before s.tail

def pr (i) (x : s.L) : (u i).file.L := s.proj x i

def slot (i : I) (c : (u i).file.A.C) : s.frame.C := Sum.inl ⟨i,c⟩

def extra (c : s.tail.C) : s.frame.C := Sum.inr c


def offset (i) :=
  Dial.wire s.extra (s.pos i) - Dial.wire (s.slot i) (u i).port.y

def pass (i) : Rod V (u i).file.A.C (u i).file.L → Rod V s.frame.C s.L :=
  Rod.send (s.slot i) (s.pr i) (s.offset i)

def write : Rod V s.tail.C s.L → Rod V s.frame.C s.L :=
  Rod.send s.extra id 0

def ports : Quiver V s.frame.C s.L :=
  ∑ᶠ i, ({s.pass i (u i).port} : Quiver V _ _)

def outputs : Quiver V s.frame.C s.L := s.added.map s.write

abbrev file : File V where
  A := s.frame
  L := s.L
  q := (∑ᶠ i, (u i).file.q.map (s.pass i)) + s.outputs
  cap := (∑ᶠ i, (u i).file.cap) + s.added.cost

end Step

/-- Admissible states for a given set of special initializations.
Generation witnesses supply all cap markings. States/stocks are presented
with actual names, record alphabets are up to bijective recoding (`Code`).
The chosen label and scale presentation of generated files is enough:
recipes always include renaming the scale slots of the input states to
disjoint slots. -/
inductive Generated (special : File V → Prop) : File V → Prop
| ordinary (F : File V) : F.A.Total → F.q.Separates → F.cap = F.q.cost → Generated special F
| special (F) : special F → Generated special F
| step {I : Type} [Finite I] (u : I → Bundle V) (s : Step u) :
    (∀ i, Generated special (u i).file) → Generated special s.file


namespace File
variable (F : File V)

/-- At resolution ρ. -/
def pad (ρ : F.A.C → ℕ) (σ : Scale) : Pad V F.L :=
  F.q.board (σ ∘ ρ)

def deficit (p : Nat.Primes) :=
  limUnder through (fun σ => (F.pad F.A.pick σ).loss p)

def phi := F.cap - ∑' p, F.deficit p

/-- Axial motion response. -/
structure Response (r : Rod V F.A.C F.L) (o : Pole) (e : ℝ) : Prop where
  mem : r ∈ F.q
  axial : r.x = 0
  free : r.flags = []
  tends (ρ) : F.A.Realizes ρ → ∀ d : ℝ,
    Tendsto (fun σ => (F.q.moved r (σ ∘ ρ) (d * o.sign)).rate - (F.pad ρ σ).rate)
      through (𝓝 (d*e))

/-- Back witness chosen for all realizations (alternative reading allowed:
`rigid = false`). -/
def Back (rigid : Bool) (W : Quiver V F.A.C F.L) (r : Rod V F.A.C F.L) (o : Pole) : Prop :=
  let good ρ y := W.Holds y r.code ∧
    Tendsto (fun σ => (r.y (σ ∘ ρ) - y (σ ∘ ρ)) * o.sign) through atTop
  (∀ ρ, F.A.Realizes ρ → ∃ y, good ρ y) ∧
    (rigid = true → ∃ y, ∀ ρ, F.A.Realizes ρ → good ρ y)

end File

/-- Interface to ordinary sensor price results for these files. -/
class Kit (V : Venue) : Prop where
  shape {C L : Type} [Finite L] [Nonempty L] (q : Quiver V C L) : Desk.Shape q.board
  nice {C L : Type} [Finite L] [Nonempty L] {q : Quiver V C L} (h : q.Separates) (σ) :
    (q.board σ).Nice
  loss_le {C L : Type} [Finite L] [Nonempty L] {q : Quiver V C L} (h : q.Separates) (σ p) :
    (q.board σ).loss p ≤ q.cost
  sum_loss {C L : Type} [Finite L] [Nonempty L] {q : Quiver V C L} (h : q.Separates)
    (σ) (S : Finset Nat.Primes) :
    ∑ p ∈ S, (q.board σ).loss p ≤ q.cost
  idle {C L : Type} [Finite L] [Nonempty L] {q : Quiver V C L} {x} (h : q.Reads x) :
    q.board 0 ≤ axis x 0

end Literal

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
