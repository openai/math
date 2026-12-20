module
public import OAI.NumberTheory.EllipticRank.Oscillator.Track.Cord
public import OAI.NumberTheory.EllipticRank.Oscillator.Concert.Keys

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Ramp.Track

open NSA Growth ScaleSeq Igneous Leaf
open scoped Rack

set_option synthInstance.maxSize 4096

variable {E : EC.Env}

/-- Wire regions. -/
abbrev Ports := IPred Pin

/-- Read wires in region `s`. -/
@[internal] def listen (s : Ports) : Packet E ⟶ᵢ ISub s ⟶ᵢ Amp E :=
  opack fun p => opack fun i => wire p (ival i)

@[internal] def rest (s : Ports) : Ports := ★(fun i => ¬ s i)
@[internal] def port (i : Pin) : Ports := ★(fun j => j=i)
@[internal] def fork (i j : Pin) : Ports := ★(fun k => k=i ∨ k=j)

@[simp] theorem in_rest (s : Ports) (i) : i ∈ rest s ↔ i ∉ s := by standardize; rfl
@[simp] theorem in_port (i j) : i ∈ port j ↔ i=j := by standardize; rfl
@[simp] theorem in_fork (k i j) : k ∈ fork i j ↔ k=i ∨ k=j := by standardize; rfl

theorem tuneout (s : Ports) : hIndep (listen (E:=E) s) (listen (rest s)) := by
  have h := rackwire_uniform (E:=E)
  standardize with h
  exact Mutual.pi.pull h {x | s x}

theorem listen_wide (s : Ports) : WideArrow (listen (E:=E) s) := by brief

/-- All leaves hear this region. -/
@[internal] def Uses (s : Ports) (k : Keys E) :=
  ∀ j, Keyed (listen s) (k j)

variable {s t : Ports} {k l : Keys E}

theorem Uses.extend (u : Uses s k) (h : ∀ i ∈ s, i ∈ t) : Uses t k := by
  refine fun j => (u j).of ?_
  standardize with h
  exact fun _ _ e => funext fun i => congrFun e ⟨i.val,h i.val i.prop⟩

theorem Uses.joint (u : Uses s k) (v : Uses s l) : Uses s (jointKeys k l) := by
  intro j; rw [jointKeys_val]; exact (u j).prod (v j)

theorem listens (s : Ports) {p q : Packet E} :
    listen s p = listen s q ↔ ∀ i ∈ s, wire p i = wire q i := by
  standardize
  exact ⟨fun h i hi => congrFun h ⟨i,hi⟩,fun h => funext fun i => h i.val i.prop⟩

theorem crossed_tune (i j) (p : Packet E) :
    listen (rest (fork i j)) (crossed i j p) = listen (rest (fork i j)) p := by
  refine (listens _).mpr fun k h => ?_
  rw [in_rest,in_fork,not_or] at h
  exact wire_same _ _ _ _ h.1 h.2
