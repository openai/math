module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Zoom

/-!
# Tracks: choosing representatives for batch arguments
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.BlochKato.TP

open Set Filter Scale
open scoped NNReal ENNReal Topology

namespace Concerto

variable {E : Point} (T : Zoom E) (I : ℕ → Type)

/-- One row in one environment sample. Eventuality on such slots is
uniform across all rows. -/
structure Slot where
  ω : T.Ω
  i : I (T.idx ω)

abbrev Slot.n {T : Zoom E} {I : ℕ → Type} (s : Slot T I) := T.idx s.ω

def roll : Filter (Slot T I) where
  sets := {A | ∀ᶠ ω in T.env, ∀ i, ⟨ω,i⟩ ∈ A}
  univ_sets := Eventually.of_forall fun _ _ => trivial
  sets_of_superset {A B} a h := by
    change ∀ᶠ ω in T.env, ∀ i, Slot.mk ω i ∈ A at a
    exact a.mono fun _ m i => h (m i)
  inter_sets {A B} a b := by
    change ∀ᶠ ω in T.env, ∀ i, Slot.mk ω i ∈ A at a
    change ∀ᶠ ω in T.env, ∀ i, Slot.mk ω i ∈ B at b
    exact (a.and b).mono fun _ m i => ⟨m.1 i,m.2 i⟩

theorem slots {p : T.Ω → Prop} (h : ∀ᶠ ω in T.env, p ω) :
    ∀ᶠ s in roll T I, p s.ω := h.mono fun _ a _ => a

theorem atSlots {p : ℕ → Prop} (h : ∀ᶠ n in uf.f, p n) :
    ∀ᶠ s in roll T I, p s.n := slots T I (T.eventually h)

/-- A track is a zoom batch with chosen representatives. -/
structure Track (X : ℕ → Type) [∀ n, MulAction E.M (X n)] [∀ n, Nonempty (X n)] where
  val : T.Obj (fun n => I n → X n)
  atRow : (s : Slot T I) → X s.n
  agrees : ∀ᶠ s in roll T I, T.rep val s.ω s.i = atRow s

namespace Track

variable {T I} {X Y : ℕ → Type}

section

variable [∀ n, MulAction E.M (X n)] [∀ n, Nonempty (X n)]
variable [∀ n, MulAction E.M (Y n)] [∀ n, Nonempty (Y n)]

instance : CoeFun (Track T I X) (fun _ => (s : Slot T I) → X s.n) :=
  ⟨atRow⟩

def raw (u : T.Obj (fun n => I n → X n)) : Track T I X :=
  ⟨u,fun s => T.rep u s.ω s.i,.of_forall fun _ => rfl⟩

theorem eq_of (u v : Track T I X)
    (h : ∀ᶠ s in roll T I, u s = v s) : u.val = v.val := by
  have a : ∀ᶠ s in roll T I, T.rep u.val s.ω s.i = T.rep v.val s.ω s.i := by
    filter_upwards [u.agrees,v.agrees,h] with _ hu hv h using hu.trans (h.trans hv.symm)
  change ∀ᶠ ω in T.env, ∀ i, _ at a
  exact T.ext (a.mono fun ω e => funext e)

theorem test (u : Track T I X) (P : (s : Slot T I) → X s.n → Prop) :
    (∀ᶠ ω in T.env, ∀ i, P ⟨ω,i⟩ (T.rep u.val ω i)) ↔
      ∀ᶠ s in roll T I, P s (u s) := by
  change (∀ᶠ s in roll T I, P s (T.rep u.val s.ω s.i)) ↔ _
  apply eventually_congr
  exact u.agrees.mono fun _ e => e ▸ Iff.rfl

theorem test₂ (u : Track T I X) (v : Track T I Y)
    (P : (s : Slot T I) → X s.n → Y s.n → Prop) :
    (∀ᶠ ω in T.env, ∀ i, P ⟨ω,i⟩ (T.rep u.val ω i) (T.rep v.val ω i)) ↔
      ∀ᶠ s in roll T I, P s (u s) (v s) := by
  change (∀ᶠ s in roll T I, P s (T.rep u.val s.ω s.i) (T.rep v.val s.ω s.i)) ↔ _
  apply eventually_congr
  exact (u.agrees.and v.agrees).mono fun _ e => by rw [e.1,e.2]

def bind (u : Track T I X) (f : ∀ n, X n → Y n) (h : ∀ n, E.Equivar (f n)) :
    Track T I Y where
  val := T.map (fun n x i => f n (x i)) u.val
  atRow s := f _ (u s)
  agrees := by
    have eq : ∀ᶠ n in uf.f, E.Equivar (fun x : I n → X n => fun i => f n (x i)) :=
      .of_forall fun n m x => funext fun i => h n _ (x i)
    filter_upwards [slots T I (T.rep_map eq u.val),u.agrees] with s e hu
    rw [e]
    beta_reduce
    rw [hu]

def pair (u : Track T I X) (v : Track T I Y) : Track T I (fun n => X n × Y n) where
  val := T.map₂ (fun n (p : (I n → X n) × (I n → Y n)) i => (p.1 i,p.2 i)) u.val v.val
  atRow s := (u s,v s)
  agrees := by
    have eq : ∀ᶠ n in uf.f, E.Equivar
        (fun p : (I n → X n) × (I n → Y n) => fun i => (p.1 i,p.2 i)) :=
      .of_forall fun _ _ _ => rfl
    filter_upwards [slots T I (T.rep_map₂ eq u.val v.val),u.agrees,v.agrees] with s e hu hv
    exact (congrFun e _).trans (Prod.ext hu hv)

/-- Acting track: generate an arbitrary orbit. -/
def act (m : Track T I (fun _ => E.M)) (x : ∀ n, X n) : Track T I X :=
  m.bind (fun n a => a • x n) (fun _ a b => mul_smul a b _)

end

variable [∀ n, AddCommGroup (X n)] [∀ n, Module E.R (X n)]
variable [∀ n, AddCommGroup (Y n)] [∀ n, Module E.R (Y n)]

/-- Reading through a rowwise linear map. -/
def map (u : Track T I X) (f : ∀ n, X n →ₗ[E.R] Y n) : Track T I Y :=
  u.bind _ (fun _ => E.equivar_linearMap (f _))

def zero : Track T I X where
  val := 0
  atRow _ := 0
  agrees := (slots T I (T.rep_zero (X := fun n => I n → X n))).mono
    (fun _ e => congrFun e _)

def sub (u v : Track T I X) : Track T I X where
  val := u.val - v.val
  atRow s := u s - v s
  agrees := by
    filter_upwards [slots T I (T.rep_sub u.val v.val),u.agrees,v.agrees] with s e hu hv
    exact (congrFun e _).trans (congrArg₂ _ hu hv)

theorem val_zero (u : Track T I X)
    (h : ∀ᶠ s in roll T I, u s = 0) : u.val = 0 :=
  u.eq_of zero h

theorem val_sub (u v w : Track T I X)
    (h : ∀ᶠ s in roll T I, u s = v s - w s) : u.val = v.val - w.val :=
  u.eq_of (v.sub w) h

end Track

/-- A track injecting known elements, up to orbit-action on each row. -/
abbrev Fork (T : Zoom E) (I : ℕ → Type) := Track T I (fun _ => E.M)
