module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican.Tour
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican.Fuel
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Podium.Pay

/-!
# Reducing agreement to touring in pairs
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican

set_option backward.isDefEq.lazyProjDelta false

open _root_.CategoryTheory DG LatticeModifications Supply PIT Emission Shuttle Galley Podium

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}] {S : Store} {r : S.Routes}
    {a o : Room K r} {e : Podium.Link a o} {M : Type}

variable {F G H : Face}

variable {g : SSP.Gate a.br.W o.br.W} {u : Arc e g}
    {s : ℕ → ℕ} {d : ℕ} {x y : Panel} [GeneralizedBooleanAlgebra M]

variable {c : Course M s d x y} {p : Camp c a}

open Probe DG.Brand
open scoped Fuel
variable [Db.Law]

variable [Fuel] [S.Pulls] [a.U.CI] [o.U.CI]
variable {δ : ℝ} {t : Tour c u}


variable [StrapLaw] [ComparisonAPI] [ArchLaw]

lemma working {ax : u.Arch s d x} (h : ax.Paso) (wx : u.Crew x.F) :
    Salary ax.antenna wx :=
  let l := h.left_ready
  let r := h.right_ready
  salary ax.antenna wx
    ⟨l.opens .big,l.opens .small,l.opens .cache,l.shift_opens⟩
    ⟨r.opens .big,r.opens .small,r.opens .cache,r.shift_opens⟩

open Cuisine Tide

theorem Booking.agree [InflationLaw] {σ : Strait (x.twin y)}
    (b : Booking M e x y) (lic : b.License s d σ) (sound : σ.Sound)
    (extra : Strait (x.twin y) → Booking M e x y → Prop) (ok : extra σ b)
    (go : ∀ (c : Course M s d x y) {g} (u : Arc e g) (t : Tour c u) (δ),
      t.Good δ → extra c.σ t.booking → t.Goal δ) :
    b.Agreed s d := by
  intro g u ax ay wx k wy hx hy hk δ pos
  exact by_tour b lic sound extra ok ax ay wx k wy hx hy hk
    (working hx wx) (working hy wy)
    (lic.beside.xseat.air.convertible wx (working hx wx).inflate) δ pos
    (fun c t => go c u t δ)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican
