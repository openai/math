module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Literal.SheetAPI

/-!
# Packet interpolation API

An inner core of a lifted sheet admits
1. exponentially good polynomial-space approximation for analytic functions, and
2. exact recovery of polynomial-space values from controlled packets.

Packets play the role of jets, but consist of clustered values rather than derivatives.
`n` is an amplification factor. The packet count grows linearly in `n`, but the decode
map bounds need not grow with `n`. `k` varies with the scale.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Literal

open Filter Topology

namespace Sheet

variable {p : ℕ} [Fact p.Prime]
variable {S : Study (Tilt p (Cp p))} {A : S.Star}

structure Core (L : Sheet A) where
  region : Set (SheetDom A)
  space : ℕ → Submodule (Cp p) (SheetDom A → Cp p)
  mono : Monotone space
  const (n : ℕ) (c : Cp p) : (fun _ => c) ∈ space n
  mul {m n : ℕ} {f g} : f ∈ space m → g ∈ space n → f * g ∈ space (m + n)

/-- Uniform approximation at degree linear in `k` with exponentially small error. -/
structure Repair {L : Sheet A} (C : Core L) (H : ℝ) where
  d : ℕ
  op (k : ℕ) : (SheetDom A → Cp p) → (SheetDom A → Cp p)
  mem (k f) : op k f ∈ C.space (d * k)
  bound {k : ℕ} (hk : 0 < k) {f} (hf : L.Reg f) (hb : ∀ x, ‖f x‖ ≤ Real.exp (H * k))
    {y} (hy : y ∈ C.region) : dist (op k f y) (f y) ≤ Real.exp (-H * k)
  over : ∀ᶠ E in stages p, ∀ k, ∀ ⦃f⦄, L.Over E f → L.Over E (op k f)

/-- Packets: `r` anchors independent of `k`; for each `k`, a center packet of
`k` points, a packet near each anchor, decoding coefficients, and port polynomials
selecting the center slots. -/
structure Packet {L : Sheet A} (C : Core L) (x : SheetDom A)
    (U : Set (SheetDom A)) (ρ H : ℝ) (n r : ℕ) where
  anchor : Fin r → SheetDom A
  anchor_in (i) : anchor i ∈ C.region ∩ U
  center {k : ℕ} : Fin k → SheetDom A
  center_in {k} (i : Fin k) : center i ∈ C.region
  center_sep {k} (i : Fin k) : L.sep (center i) x ≤ ρ
  node {k : ℕ} : Fin r → Fin k → SheetDom A
  node_in {k} (a) (i : Fin k) : node a i ∈ C.region ∩ U
  node_sep {k} (a) (i : Fin k) : L.sep (node a i) (anchor a) ≤ ρ
  decode {k : ℕ} : Fin k → Fin r → Fin k → Cp p
  decode_bound {k} (i : Fin k) (a j) : ‖decode i a j‖ ≤ Real.exp (H * k)
  recover {k} {f} : f ∈ C.space (n * k) → ∀ i : Fin k,
    f (center i) = ∑ a, ∑ j, decode i a j * f (node a j)
  port {k : ℕ} : Fin k → SheetDom A → Cp p
  port_mem {k} (i : Fin k) : port i ∈ C.space k
  port_eval {k} (i j : Fin k) : port i (center j) = if i = j then 1 else 0
  port_bound {k} (i : Fin k) (y) : ‖port i y‖ ≤ Real.exp (H * k)
  anchor_over : ∀ᶠ E in stages p, ∀ a, L.Coord E (anchor a)
  center_over : ∀ᶠ E in stages p, ∀ {k} (i : Fin k), L.Coord E (center i)
  node_over : ∀ᶠ E in stages p, ∀ {k} a (i : Fin k), L.Coord E (node a i)
  decode_over : ∀ᶠ E in stages p, ∀ {k} (i : Fin k) a j, decode i a j ∈ E
  port_over : ∀ᶠ E in stages p, ∀ {k} (i : Fin k), L.Over E (port i)

structure Core.Good {L : Sheet A} (C : Core L) (x : SheetDom A)
    (U : Set (SheetDom A)) : Prop where
  mem : x ∈ C.region
  repair (H : ℝ) : Nonempty (Repair C H)
  packet {ρ : ℝ} (hρ : 0 < ρ) : ∃ (H : ℝ) (D : ℕ), 0 < H ∧
    ∀ n : ℕ, 0 < n → ∃ r ≤ D * n, 0 < r ∧ Nonempty (Packet C x U ρ H n r)

end Sheet

class PacketTheory : Prop where
  exists_core {p : ℕ} [Fact p.Prime] {S : Study (Tilt p (Cp p))} {A : S.Star}
      (L : Sheet A) (x : SheetDom A) (V : Set (BLine (Tilt p (Cp p))))
      (hV : IsOpen V) (hb : ↑A.dom.bd ⊆ V) :
    ∃ C : L.Core, C.Good x {y | BLine.pt y.val ∈ V}

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Literal
