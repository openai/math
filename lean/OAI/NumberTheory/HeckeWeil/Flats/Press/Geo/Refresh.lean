module

public import OAI.NumberTheory.HeckeWeil.Flats.Press.Geo.Bundle

/-! # Refresh stencil -/

set_option autoImplicit false

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace OAI.NumberTheory.HeckeWeil.Flats.Press.Geo

open scoped Classical
open Finset Filter
open OAI.NumberTheory.Transcendence.Schanuel.TensorPrice

namespace Refresh

variable (a : Batch)

/-- Copies of connector direction (only first used); and mesh directions. -/
abbrev Dir := Fin 6 ⊕ Fin a.d

abbrev Edge := Fin a.d × Fin a.M

def ends (e : Edge a) (t : Bool) := if t then a.mesh.step e.1 e.2 else e.2

def market : Market where
  S := alphabet (Fin a.M)
  A := alphabet (Edge a)
  endpt := ends a
  cost _ := 1
  pos _ := zero_lt_one
  size := (Fintype.card_fin _).symm ▸ a.large
  connected x _ h step := a.mesh.walk x h (fun i y => step (i, y))
  ε := epsilon
  εpos := epsPos

/-- Location within base/remaining lane: subpack head and mesh port. -/
abbrev Site (k : ℕ) := Vec k × Fin a.M

/-- One cell per box-site pair (market sites are the mesh ports). -/
def shape (D : Type) [Fintype D] (k : ℕ) : Shape where
  market := market a
  R := alphabet (Vec k)
  L := alphabet (Site a k)
  C := alphabet Unit
  T := alphabet ((D × Vec k) ⊕ Edge a)

variable {k : ℕ} {D B Y : Type}
  [Fintype D] [Fintype B] [Fintype Y] [AddCommGroup Y]

/-- This exit pin is assigned here. -/
def wired (s : Sizes D) (x : Site a k) (pin : Port D × Vec k) : Prop :=
  spot a s (some pin.1) pin.2 = x

/--
Connector via arbitrary representative: if assigned a bundle for
a signed exit, follow it to counterpart at neighbor. Else self-link.
-/
def link (S : Role D → Sizes D) (off : Port D → Vec k)
    (x : Site a k) : Role D × Site a k :=
  if h : ∃ pin, wired a (S none) x pin then
    let p := h.choose
    (some p.1, spot a (S (some p.1)) (some (rev p.1)) (off p.1 + p.2))
  else (none, x)

/-- New direction step: specify walk and target location there. -/
def step (S : Role D → Sizes D) (off : Port D → Vec k)
    (x : Site a k) : Dir a → Role D × Site a k
  | .inl _ => link a S off x
  | .inr j => (none, x.1, a.mesh.step j x.2)

def layout (s : Sizes D) (l : Vec k) : Layout (shape a D k) k D where
  active i := decide (l = top s.t i)
  body i := (spot a s none i).2
  exit i d := (spot a s (some d) i).2

/--
Old cables use connector; supplies use mesh. Tags remember
original direction and outgoing slot, or supply edge.
-/
def route (off : Port D → Vec k) : Routes (shape a D k) k D (Dir a) where
  old i d := (some (.inl 0), Sum.inl (d.1, if d.2 then off d + i else i))
  supply e := (some (.inr e.1), Sum.inr e)

def request (r : Role D) : H D (k + 2) := (r, here (k + 1))

def build (S : Role D → Sizes D) (off : Port D → Vec k) :
    Local (shape a D k) k D (Dir a) (H D (k + 2)) where
  layout := layout a (S none)
  owner := top (S none).t
  dart _ x d :=
    let dest := step a S off x d.1
    (request dest.1, dest.2)
  pull _ x _ := (request none, x)
  routes _ _ := route a off

/-- See enough to compute schedules here and at neighbors. -/
def stencil : Stencil (shape a D k) k D (Dir a) where
  H := H D (k + 2)
  path := path
  rule w := build a (fun r => localSizes a (child w r)) (w.shift (here (k + 2)))

variable (f : Fabric D B (Y × Vec k))

def off b (d : Port D) := (f.graph.dart b d).2.2

def near b r := schedule a f (nb f b r)

/-- Pattern expressed via actual schedules. -/
def pattern := (stencil a).assemble ((stencil a).loc f.graph)
  (fun b => build a (near a f b) (off f b))

lemma real_pattern : (stencil a).pattern f = pattern a f := by
  unfold Stencil.pattern pattern
  congr 1
  funext b
  change build a (fun r => localSizes a (child (win f _ b) r))
    ((win f _ b).shift (here (k + 2))) = _
  simp only [child_win, local_win]
  simp only [win, path_here]
  rfl

lemma slots_eq b (l : Vec k) :
    slots (pattern a f) (b, l) = packet (span f b) l := by
  ext i
  simp only [slots, mem_filter, mem_univ, true_and, mem_packet]
  change decide (l = top (span f b) i) = true ↔ _
  simp [eq_comm]

def offset (b : B) (r : Role D) : Y :=
  r.elim 0 (fun p => (f.graph.dart b p).2.1)

omit [Fintype B] [Fintype Y] in
lemma loc b r : (stencil a).loc f.graph b (request r) = (nb f b r, offset f b r) := by
  unfold Stencil.loc
  have h : (stencil (D := D) (k := k) a).path (request r) = r.toList := by
    change _ ++ path (here (k + 1)) = _
    rw [path_here, List.append_nil]
  rw [h]
  cases r
  · rfl
  · simp [Frame.walk, Frame.send, nb, offset]

local notation "pat" => pattern a f

lemma active_iff b (l : Vec k) i :
    ((pat).layout (b, l)).active i ↔ l = (pat).owner b i :=
  decide_eq_true_iff

lemma pull m b (x : Site a k) y :
    ((pat).plan m).pullNode (((b, x), y), ()) = (((b, x.1), y), x.2) := by
  let z := (stencil a).loc f.graph b (request none)
  change (((z.1, x.1), z.2 + y), x.2) = _
  unfold z
  rw [loc]
  change (((b, x.1), (0 : Y) + y), x.2) = _
  rw [zero_add]

def direction b := step a (near a f b) (off f b)

lemma sent m j t b x y :
    ((pat).plan m).graph.send (j, t) ((b, x), y) =
      let dest := direction a f b x j
      ((nb f b dest.1, dest.2), offset f b dest.1 + y) := by
  let d := direction a f b x j
  let z := (stencil a).loc f.graph b (request d.1)
  change ((z.1, d.2), z.2 + y) = ((nb f b d.1, d.2), offset f b d.1 + y)
  unfold z
  rw [loc]

lemma send_mesh m j t b (x : Site a k) y :
    ((pat).plan m).graph.send (.inr j, t) ((b, x), y) = ((b, x.1, a.mesh.step j x.2), y) := by
  rw [sent]
  simp [direction, step, nb, offset]

end OAI.NumberTheory.HeckeWeil.Flats.Press.Geo.Refresh
