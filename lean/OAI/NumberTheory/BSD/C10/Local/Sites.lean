module

public import OAI.NumberTheory.BSD.C11.B.Noise
public import OAI.NumberTheory.BSD.C11.B.Schedule
public import OAI.NumberTheory.BSD.C08.Slot.JointDefs
public import OAI.NumberTheory.BSD.MRP.ApproxDefs
public import OAI.NumberTheory.BSD.Cat.Mat.Defs

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C10

open ShaFiniteness ShaFiniteness.Stage ShaFiniteness.Stage.Obj HeckeWeil.AR

/-- Rank-one local objects and two cuts on ordered pairs. -/
structure Sites (C : Stage) [C.Tensor] where
  noise : Noise
  H : Θ → C.Obj
  k : ∀ x y, (H x ⊗ₒ H y).Cut
  t : ∀ x y, (H x ⊗ₒ H y).Cut

variable {C : Stage} [C.Tensor]

namespace Sites

variable (s : Sites C)

/-- Pair.Success volume. -/
def success (x y : Θ) : ℝ := len (s.t x y) - len (s.k x y)

def endpoint (top : Bool) : ∀ x y, (s.H x ⊗ₒ s.H y).Cut :=
  if top then s.t else s.k

open Classical in
/-- Endpoint placed at two slots. Used on apart slots. (Fallback to keep
this interface independent of Slot theorems.) -/
def pairCut (top : Bool) {E : C.Obj} {x y : Θ}
    (p : Slot (s.H x) E) (q : Slot (s.H y) E) : E.Cut :=
  if h : p.Apart q then (p.pair q h).cut (s.endpoint top x y) else ⊥

theorem pairCut_of_apart (top : Bool) {E : C.Obj} {x y : Θ}
    {p : Slot (s.H x) E} {q : Slot (s.H y) E} (h : p.Apart q) :
    s.pairCut top p q = (p.pair q h).cut (s.endpoint top x y) :=
  dite_eq_left h

variable {I : Type} [Finite I]

def host (θ : I → Θ) : C.Obj := Obj.tensor fun i => s.H (θ i)

abbrev ambient (θ : I → Θ) (E : C.Obj) := s.host θ ⊗ₒ E

def slot (θ : I → Θ) (E : C.Obj) (i : I) :
    Slot (s.H (θ i)) (s.ambient θ E) :=
  (Slot.left _ _).comp (Slot.single (fun i => s.H (θ i)) i)

abbrev outside (θ : I → Θ) (E : C.Obj) :
    Slot E (s.ambient θ E) := Slot.right _ _

abbrev Family (I : Type) [Finite I] (E : C.Obj) :=
  (θ : I → Θ) → (s.ambient θ E).Cut

/-- Endpoint at variable sites. -/
def pair (top : Bool) (E : C.Obj) (i j : I) : s.Family I E :=
  fun θ => s.pairCut top (s.slot θ E i) (s.slot θ E j)

/-- Sites admissibility grammar. Fixed family across the parameter space.
All operations restricted to one column suffice, as any number of columns
is available by varying the external factor `E`. -/
inductive Adm : {E : C.Obj} → s.Family I E → Prop
  | bot {E} : Adm (⊥ : s.Family I E)
  | top {E} : Adm (⊤ : s.Family I E)
  | inf {E} {U V : s.Family I E} (h : Adm U) (k : Adm V) : Adm (U ⊓ V)
  | sup {E} {U V : s.Family I E} (h : Adm U) (k : Adm V) : Adm (U ⊔ V)
  | map {E D} {U : s.Family I E} (h : Adm U) (f : E ⟶ₒ D) :
      Adm (fun θ => ((s.host θ).id ⊗ₕ f).map (U θ))
  | comap {E D} {U : s.Family I E} (h : Adm U) (f : D ⟶ₒ E) :
      Adm (fun θ => ((s.host θ).id ⊗ₕ f).comap (U θ))
  | pair (t : Bool) (E) {i j} (h : i ≠ j) : Adm (s.pair t E i j)
  | left (t : Bool) (i) {y : Θ} {E} (q : Slot (s.H y) E) :
      Adm (fun θ => s.pairCut t (s.slot θ E i) ((s.outside θ E).comp q))
  | right (t : Bool) (j) {x : Θ} {E} (p : Slot (s.H x) E) :
      Adm (fun θ => s.pairCut t ((s.outside θ E).comp p) (s.slot θ E j))

structure Good [C.Full] : Prop where
  vol_H (x) : (s.H x).vol = 1
  k_le_t (x y) : s.k x y ≤ s.t x y
  success_pos (x y) : 0 < s.success x y
  approx_k : MRP.Approximable s.H s.H s.k
  approx_t : MRP.Approximable s.H s.H s.t
  continuous_len {I : Type} [Finite I] {E} {U : s.Family I E} (h : s.Adm U) :
    Continuous (fun θ => len (U θ))
  continuous_k : Continuous (fun z : Θ × Θ => len (s.k z.1 z.2))
  continuous_t : Continuous (fun z : Θ × Θ => len (s.t z.1 z.2))

theorem Good.continuous_success [C.Full] {s : Sites C} (h : s.Good) :
    Continuous (fun z : Θ × Θ => s.success z.1 z.2) :=
  h.continuous_t.sub h.continuous_k

/-- Average success rank. -/
def avg : ℝ :=
  s.noise.E (fun θ : Bool → Θ => s.success (θ false) (θ true))

end Sites

/-- A matching list, with summands having the given coefficient object. -/
structure Letter (C : Stage) (pos row : Type) where
  schedule : Schedule pos row
  coeff : row → C.Obj

namespace Letter

variable {pos row : Type} (L : Letter C pos row) (s : Sites C)

abbrev mate := L.schedule.mate
abbrev wt := L.schedule.wt

def weight [Fintype row] : ℝ := ∑ r, (L.coeff r).vol

structure Good [Fintype row] : Prop where
  weight_pos : 0 < L.weight
  vol_coeff (r : row) : (L.coeff r).vol = L.wt.weight r * L.weight

variable [C.Full]

section
variable [Finite pos]
variable (θ : pos × Bool → Θ)

def rowT (r : row) : (s.ambient θ (L.coeff r)).Cut :=
  ⨅ i, s.pair true (L.coeff r) (i, false) (L.mate r i, true) θ

def rowK (r : row) : (s.ambient θ (L.coeff r)).Cut :=
  L.rowT s θ r ⊓ ⨆ i, s.pair false (L.coeff r) (i, false) (L.mate r i, true) θ

lemma rowK_le_rowT (r : row) : L.rowK s θ r ≤ L.rowT s θ r := inf_le_left

def rowObj (r : row) : C.Obj :=
  (L.rowK s θ r).interval (L.rowT s θ r)

variable [Finite row]

abbrev sumObj : C.Obj := C.pi (L.rowObj s θ)

abbrev Family : Type _ := (θ : pos × Bool → Θ) → (L.sumObj s θ).Cut

abbrev cover : C.Obj := C.pi (fun r => (L.rowT s θ r).sub)

def proj : L.cover s θ ⟶ₒ L.sumObj s θ :=
  Hom.piMap (fun r => (L.rowK s θ r).cls (L.rowT s θ r))

open Classical in
def incl : L.cover s θ ⟶ₒ s.ambient θ (C.pi L.coeff) :=
  Hom.descPi (fun r =>
    ((s.host θ).id ⊗ₕ single L.coeff r).comp (L.rowT s θ r).incl)

def pre (U : (L.sumObj s θ).Cut) : (s.ambient θ (C.pi L.coeff)).Cut :=
  (L.incl s θ).map ((L.proj s θ).comap U)

def Adm (U : L.Family s) : Prop :=
  s.Adm (fun θ => L.pre s θ (U θ))

end

variable [Fintype pos] [Finite row]

/-- Denominator for relative rank (M). -/
def mass : ℝ :=
  s.noise.E (fun θ : pos × Bool → Θ => (L.sumObj s θ).vol)

end Letter
end OAI.NumberTheory.BSD.C10
