module
public import OAI.NumberTheory.Beal.Packet
public import OAI.NumberTheory.Beal.Rate

@[expose] public section
noncomputable section
open NumberField Filter
open scoped Kronecker

namespace OAI.NumberTheory.Beal
open Cone WindowPrice

def Packet.slice {K : Type} [Field K] {q : ℕ} {A L : Type} (P : Packet K q (A × L))
    (l : L) : Packet K q A :=
  ⟨P.angle, P.stage, fun a => P.leaf (a,l)⟩

namespace Width

/-- Prices on tests over `K`. -/
abbrev Cost (K : Type) [Field K] : Type 1 :=
  ∀ {X : Type} [Finite X] [Nonempty X] {A : Env X}, Test K A → ℝ

/-- Data, growing the leaf alphabet step by step. -/
structure Family (K : Type) [Field K] where
  q : ℕ
  angle : Angle
  stage : Stage K q
  leaf : ℕ → Leaf K q

variable {K : Type} [Field K]

namespace Family
variable (F : Family K) {A : Type}

def packet (n : A → ℕ) : Packet K F.q A :=
  ⟨F.angle, F.stage, fun a => F.leaf (n a)⟩

@[simp] theorem packet_angle (n : A → ℕ) : (F.packet n).angle = F.angle := rfl
@[simp] theorem packet_stage (n : A → ℕ) : (F.packet n).stage = F.stage := rfl
@[simp] theorem packet_leaf (n : A → ℕ) (a : A) : (F.packet n).leaf a = F.leaf (n a) := rfl

variable [NumberField K]

/-- Properties required at parameter `g` of the construction, for cold price `c`,
width step `log D`, and shaping slack `ε`. -/
structure Good (c : Cost K) (g : Rate) (D : ℕ) (ε : ℝ) : Prop where
  q_lo : g.n 10000000 ≤ F.q
  q_hi : F.q ≤ g.n 100000000
  eta_eq : F.angle.η = g.r (-1000000000)
  dvd_pow : ∃ k : ℕ, (D : 𝓞 K) ∣ F.stage.δ ^ k
  width_zero : (F.leaf 0).width ≤ g.r 10
  width_eq (n : ℕ) : (F.leaf n).width = (F.leaf 0).width + n * Real.log D
  shaped (n : ℕ) : (F.leaf n).Shaped ε
  tame (n : ℕ) : F.stage.Tame (F.leaf n) (g.r 10)

  /-- Near-saturation for launch. -/
  launch (n : ℕ) (hn : n ≤ g.n 510000) (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ g.r 12000) :
    let P := F.packet (fun _ : Unit => n)
    F.angle.ω * F.q *
        (t * 2 * Module.finrank ℚ K * (F.leaf n).width - g.r (-10000)) ≤
      c (P.taps 1 (fun _ => t))

  /-- Width step: charge reserve at expanded width. `h` are depths of exact taps
  after taking linear combinations; `top` is the marker top. Reserve taps through
  `D²` are in the same output basis. -/
  step {A : Type} [Fintype A] [DecidableEq A] (n : A → ℕ) (B : Matrix A A (𝓞 K)) (hB : IsUnit B)
      (s : A → Multiset (Slot K)) (top : ℝ) (htop : top ≤ g.r 500000)
      (h : A → ℝ) (hh : ∀ a, h a ≤ g.r 500000) :
    let P := F.packet n
    let P' := F.packet (fun a => n a + 1)
    let H := g.r 500000
    c (P.markers s top + P.taps B h) +
        F.angle.ω * F.q * Fintype.card A *
          (H * 2 * Module.finrank ℚ K * Real.log D - g.r (-10000)) ≤
      c (P'.markers s top + P'.taps B h + P'.taps B (fun _ => H) (D^2))

end Family

/-- API required of cold prices on tests. -/
structure API [NumberField K] (c : Cost K) : Prop where
  slice {q : ℕ} {A L : Type} [Fintype A] [Fintype L] [DecidableEq L]
      (P : Packet K q (A × L)) (s : A → Multiset (Slot K)) (top : ℝ)
      (B : Matrix A A (𝓞 K)) (h : A → ℝ) :
    c (P.markers (fun a => s a.1) top + P.taps (B ⊗ₖ 1) (fun a => h a.1)) =
      ∑ l, c ((P.slice l).markers s top + (P.slice l).taps B h)

  slice_reserve {q : ℕ} {A L : Type} [Fintype A] [Fintype L] [DecidableEq L]
      (P : Packet K q (A × L)) (s : A → Multiset (Slot K)) (top : ℝ)
      (B : Matrix A A (𝓞 K)) (h : A → ℝ) (H : ℝ) (m : ℕ) :
    c (P.markers (fun a => s a.1) top + P.taps (B ⊗ₖ 1) (fun a => h a.1) +
        P.taps (B ⊗ₖ 1) (fun _ => H) m) =
      ∑ l, c ((P.slice l).markers s top + (P.slice l).taps B h +
        (P.slice l).taps B (fun _ => H) m)

  reserve {q : ℕ} {A : Type} [Fintype A] (P : Packet K q A) (base : Test K P.env)
      (B : Matrix A A (𝓞 K)) (h : A → ℝ) (H : ℝ) (hh : ∀ a, h a ≤ H)
      (m : ℕ) (hm : m ≠ 0) :
    c (base + P.taps B h + P.taps B (fun _ => H) m) ≤ c (base + P.taps B h) +
      P.angle.ω * q * ∑ a, ((H - h a) * (Module.finrank ℚ K * Real.log m))

  eventual (D : ℕ) (hD : 1 < D) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ g in atTop, ∃ F : Family K, F.Good c g D ε

end Width
end OAI.NumberTheory.Beal
