module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Podium.Author
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Podium.Moon
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Podium.Vernier
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican.Booking.License

/-!
# Literal fees and width budgets: booking for an aperture trial
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Podium

open LatticeModifications Supply PIT Emission _root_.CategoryTheory DG Filter Galley
open Mountain Clearance
open scoped Ac

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}] {S : Store} {r : S.Routes}
variable {a o : Room K r} {e : Link a o}

open Pelican

section
variable {M : Type}

abbrev Room.terms (a : Room K r) (x y : Panel) (d : ℕ) (c : TariffCard)
    (τ : Mountain.Task M) (g : a.Allowance M) : Terms M a :=
  ⟨Cache.Open (x.strait y d c τ).left, Cache.Open (x.strait y d c τ).right, g.recipe⟩

abbrev booking (e : Link a o) (x y : Panel) (d : ℕ) (c : TariffCard)
    (τ : Mountain.Task M) (f : Sweep.Grid)
    (gA : a.Allowance M) (gO : o.Allowance M)
    (v : a.bow.Y y.F (joint r)) : Booking M e x y where
  Ω := τ.mask
  left := a.terms x y d c τ gA
  right := o.terms x y d c τ gO
  moon := v
  crate := Vernier.B x τ f
  xstop := Vernier.xstop x τ
  ystop := Vernier.ystop y c τ

end

namespace Vernier

omit [Serre.Available]
theorem label_width {σ : Type} [Finite σ] (L : Daylot σ) (F : Face) (t : σ → ℚ) :
    (L.stencil F).label t = F.pack (L.width t) := by
  let := Fintype.ofFinite σ
  change 0 + ∑ i, t i • F.pack (L.ray i) = _
  simp only [zero_add, ← map_smul, ← map_sum]; rfl

theorem rate_fee (x : Panel) (s : ℕ → ℕ) (d : ℕ) (t : Unit ⊕ x.F → ℚ) :
    Booking.rate x s d t = fee x s d t := by
  rw [Booking.rate, label_width]
  exact (supports_width x s d t).extend_pack

open Cuisine.Tide

theorem warm_open {F : Face} {b : Bay F} (hub : b.hub ∈ F)
    {t : ℚ} (pos : 0 < t) (bound : b.bound = t) {w : Qty} (h : Warm F t w) :
    Cache.Open b w :=
  ⟨⟨h.1, bound.symm ▸ Rat.cast_lt.mpr (h.2 ⟨_,hub⟩)⟩,
    fun i hi => pos.trans (h.2 ⟨i,hi⟩)⟩

namespace Admit

variable {M : Type} {x y : Panel} {d : ℕ} {c : TariffCard} {τ : Mountain.Task M}
    {s : ℕ → ℕ} {f : Sweep.Grid} (h : Admit x y s d c τ f)

include h

theorem openX {w : Qty} (e : Warm x.F (c.g * τ.a) w) :
    Cache.Open (x.strait y d c τ).left w :=
  warm_open (h.thermo.sound h.pos).left h.pos_fee
    (Thermo.strait_bound (x.thermo y d c) _) e

theorem openY {w : Qty} (e : Warm y.F (c.g * τ.a) w) :
    Cache.Open (x.strait y d c τ).right w :=
  warm_open (h.thermo.sound h.pos).right h.pos_fee
    (Thermo.strait_bound (x.thermo y d c) _) e

end Admit
end Vernier

open MeasureTheory

variable [Db.Law] {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] {μ : Measure G}
variable {x y : Panel} {d : ℕ} {c : TariffCard} {τ : Mountain.Task (Jordan μ)}
    {gA : a.Allowance (Jordan μ)} {gO : o.Allowance (Jordan μ)}
    {s : ℕ → ℕ} {f : Sweep.Grid} {v : a.bow.Y y.F (joint r)}

theorem Author.license (h : Author μ e x y d c τ gA gO)
    (b : e.Beside s d x y) (n : Vernier.Admit x y s d c τ f)
    (m : Moon e x y d c τ v) :
    (booking e x y d c τ f gA gO v).License s d (x.strait y d c τ) where
  beside := b
  one :=
    let a := h.left _ m.left
    ⟨a.1,a.2⟩
  two :=
    let a := h.right _ m.right
    ⟨a.1,a.2⟩
  reserve := by
    refine ⟨_, n.radius_pos, ?_, ?_⟩
    · intro w core δ sup eps t high
      have e := n.openX (n.warmX core sup (fun i => (abs_le.mp (eps i)).1) high)
      rw [← Vernier.rate_fee] at e
      exact ⟨e.1,e,e⟩
    · intro δ sup eps t high
      have e := n.openY (n.warmY sup (fun i => (abs_le.mp (eps i)).1) high)
      rw [← Vernier.rate_fee, ← m.width] at e
      exact ⟨e.1,e,e⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Podium
