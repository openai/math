module

public import OAI.Geometry.Langlands.EF.Assembly.API
public import OAI.Geometry.Langlands.EF.Assembly.File

/-!
# Outer layer of assembly

Router contract. Bucket pin chunks and two copies of bus chunks into bins;
per bin each worker receives a fixed number of arbitrary reads. Arbitrary
layout and within-packet flattening fixed in advance.
-/

@[expose] public section
noncomputable section

namespace OAI.Geometry.Langlands.EF.Assembly.Outer

variable (s : Scale) (m : ℕ)

def bus := s.e / 2^(m + 6) / s.Q
abbrev Bus := Fin (bus s m) → Chunk s

abbrev PartId := Fin (s.P * s.f / s.Q)
/-- Packet flattening. -/
abbrev Flatten := Page.Row s × Fin s.f ≃ PartId s × Fin s.Q

/-- All chunk positions: packets and two copies of bus. -/
abbrev Coord (p : ℕ) := (Fin p × PartId s) ⊕ (Bool × Fin (bus s m))

/-- Chunks in each bin. -/
def src := s.T^10
/-- Chunks received by each worker from each bin. -/
def slots := s.T^9 + s.T^8

structure Buckets (p : ℕ) where
  bins : ℕ
  map : Fin bins × Fin (src s) ≃ Coord s m p
  addr : Fin bins × Fin (slots s) ↪ Fin (G s)

abbrev Commands (bins : ℕ) :=
  Workers s → Prog s × (Fin bins → Fin (slots s) → BitVec (s.n^12))

section

variable {s m} {p : ℕ}

def stream (e : Flatten s) (z : Fin p → Page.Packet s) (b : Bus s m) : Coord s m p → Chunk s
  | .inl (j, i) => fun a => z j (e.symm (i, a)).1 (e.symm (i, a)).2
  | .inr (_, i) => b i

def gather (v : Fin (src s) → Chunk s) (w : BitVec (s.n^12)) : Chunk s :=
  if h : w.toNat < src s then v ⟨_,h⟩ else fun _ => false

def Buckets.file (l : Buckets s m p) (c : Commands s l.bins) (v : Coord s m p → Chunk s)
    (w : Workers s) : File s :=
  Function.extend l.addr (fun x => gather (fun i => v (l.map (x.1, i))) ((c w).2 x.1 x.2))
    (fun _ _ => false)

end

variable (k : ℕ) (α : Type) [Bits α]

/-- A router around any worker. -/
structure Router (p : Page.Layout s (Rail s k × α)) (e : Flatten s)
    (run : File s × Prog s → ℤ) where
  layout : Buckets s m p.count
  small : layout.bins * (src s * s.Q) ≤ (k * 2 + 2) * s.e
  β : Type
  [inst : Bits β]
  kit : Kit s k α β
  enc : Commands s layout.bins → s.Lane → Setting s
  rewire : Rewire enc
  legal (c) : kit.Legal m (enc c)
  eval (c z) : kit.eval (enc c) z =
    ∑ᶠ b, ∏ᶠ w, run (layout.file c (stream e (p.pins z) b) w, (c w).1)

attribute [instance] Router.inst

def At : Prop :=
  ∀ (α : Type) [Bits α], width α ≤ s.tiny 3 / s.H → s.T^20 ∣ width α →
  ∀ (p : Page.Layout s (Rail s k × α)) (e : Flatten s) (run : File s × Prog s → ℤ),
    HasTag s.h s.h (s.r * s.t^4) (s.r * s.t^4) run →
    Nonempty (Router s m k α p e run)

open Filter

def Claim : Prop :=
  ∀ (k L m : ℕ), 1 ≤ k → 100 ≤ L → ∀ᶠ n in atTop, At ⟨L, n⟩ m k

end OAI.Geometry.Langlands.EF.Assembly.Outer
