module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Fab.Code.Wiring

/-!
# Specification of check rows and placement

One layer in the construction of Tanner hardware is purely about
rows of ports. The checks give linear relations compatible with
the desired port charges. This layer also houses the placement of
experiments.

See ADS on the binary code (fabrication). Here we specify:

* sparsity in bucket coordinates (a bucket can still have many
  level indices);
* the significant part of the code and its replicability;
* charge assignments and check rows;
* scalar certificates on the degrees of freedom in the port
  relations.

`BinaryTheory` supplies a schedule and certificates in this format.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Fab.Code

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Det ZoomCalc

/-- A term of an integer row. -/
abbrev Tag (A : Type) := Option (ℤˣ × A)

def Tag.act {A B : Type} [AddCommGroup B] (t : Tag A) (f : A → B) : B :=
  match t with
  | none => 0
  | some (σ,a) => (σ : ℤ) • f a

def Tag.move {A B : Type} (f : A → B) (t : Tag A) : Tag B :=
  t.map (Prod.map id f)

variable [Zoom] [Request] [Design] [Forecast]
variable {s : Stage} {h : Header s} {t : Ticket h}

namespace Rack

variable (r : Rack t)

/-- Address of positions. -/
abbrev Spot := r.Pair ⊕ r.Check

abbrev focus (x : t.Ex) : r.Spot := .inl (r.pod x)

/-- Replicated primary port. -/
abbrev primary (x : t.Ex) (k : r.Slot) : r.Port :=
  (r.lit x k, false)

/-- Indices of generators: a check or one of two roots. -/
abbrev Gen := r.Check ⊕ Bool

end Rack

/-- Programming the checks and placing everything on the belt. -/
structure Manifest (r : Rack t) where
  line : r.Check → Lane s → Tag r.Port
  link : r.bin → Lane s → Tag r.Slot
  pos : r.Spot → K
  bucket : r.Spot → Zed
  charge : r.Port → Freq
  root : Bool → r.Port
  pulse : r.Gen → r.Port → K

namespace Manifest

variable {r : Rack t} (m : Manifest r)

def read {A : Type} [AddCommGroup A] (f : r.Port → A) (c : r.Check) : A :=
  ∑ i, (m.line c i).act f

/-- Reading row totals and two roots. Rows are scaled by 4,
because of how checks are realized by locks. -/
def solve (f : r.Port → K) : r.Gen → K
  | .inl c => 4 * m.read f c
  | .inr b => f (m.root b)

def lab (u : r.Port) : Coord := (s.frame.lab (m.charge u)).1

def area : K :=
  let a := m.lab (m.root false)
  let b := m.lab (m.root true)
  a.b * b.q - a.q * b.b

structure Valid : Prop where
  pair_card : Price (-s.volume) (tabCard r.Pair)
  check_card : Price (-s.volume) (tabCard r.Check)
  cheap : Price 0 (tabCard r.bin)
  stamps : ∃ (I : Tablet) (f : r.Spot → I),
    Price 0 (tabCard I) ∧ Lifts f ∧ Function.Injective (fun i => (m.bucket i, f i))

  pos_lifts : Lifts m.pos
  bucket_lifts : Lifts m.bucket
  location (i) : |m.pos i / mon (-s.belt) - 0.5| ≤ 0.048
  venue (x) : Price (s.ny (s.v 230.206))
    (m.pos (r.focus x) / mon (-s.belt) - station s (t.place x.1))
  far {x y} : x ≠ y → Low (-s.ny 10) (m.pos (r.focus x) - m.pos (r.focus y))
  close (i j) : Price 0 ((m.bucket i).val - (m.bucket j).val) ↔ Price 0 (m.pos i - m.pos j)
  lit (x k) : m.pos (.inl (r.lit x k)) = m.pos (r.focus x)
  row (x k) : m.pos (.inr (r.row x k)) = m.pos (r.focus x)

  line_lifts : Lifts m.line
  link_lifts : Lifts m.link
  /-- Significant rows replicated and supported on replicated ports. -/
  chain (x k i) : m.line (r.row x k) i = (m.link k i).move (r.primary x)
  adjacent {c i σ u} : m.line c i = some (σ,u) →
    Shadows (m.pos (.inl u.1) - m.pos (.inr c)) 0

  charge_lifts : Lifts m.charge
  area : Low (s.fy 100) m.area
  mesh (u) : s.OnMesh (m.charge u)
  cancel (c) : m.read m.charge c = 0
  probe (x) : m.charge (r.primary x none) = (s.sound (t.tone x.1), 0)
  buddy (x) : (m.lab (r.pod x, true)).site (m.pos (r.focus x)) =
    (0, (t.tag x.1).val * h.q)
  weak (u) :
    let z := (m.lab u).site (m.pos (.inl u.1))
    Shadows (z.b / s.n) 0 ∧ Shadows (z.q / s.n) 0
  tiny (x k) : (m.lab (r.primary x k)).q = 0 ∧ Price (s.fy 0.2) (m.lab (r.primary x k)).b
  copy {x y k} : r.twin x y k → m.charge (r.primary x k) = m.charge (r.primary y k)

  /-- No residual freedom. -/
  detect (f) : Lifts f → m.solve f = 0 → f = 0
  pulse_lifts : Lifts (Function.uncurry m.pulse)
  pulse_price (j u) : Price (-s.volume) (m.pulse j u)
  on (j) : m.solve (m.pulse j) j = 1
  off {i j} : i ≠ j → m.solve (m.pulse i) j = 0
  uniform : ∃ a : r.bin → K, ∀ x k,
    m.pulse (.inl (r.row x k)) (r.primary x none) = a k
  near (x k) : Price 0 (m.pulse (.inl (r.row x k)) (r.primary x none))
  remote (x j) :
    (∀ k, j ≠ .inl (r.row x k)) → Price (s.fy 0.02) (m.pulse j (r.primary x none))

end Manifest

class BinaryTheory : Prop where
  schedule [Zoom] (s : Stage) (d : Deck s) :
    s.Valid → ∃ q, let h : Header s := ⟨d,q⟩
      h.Valid ∧ ∀ t : Ticket h, t.Valid → ∃ (r : Rack t) (m : Manifest r), m.Valid

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Fab.Code
