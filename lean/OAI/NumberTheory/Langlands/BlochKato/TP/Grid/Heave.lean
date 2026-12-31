module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Grid.Theory

/-!
# Mixing conditions on a family of rectangular gauges

`Heave` will hold on the input radius gauges; it implies mixing on the
lifted gauges on the full domain. Assumes the Grid theory interface.
Part of P9 TP IPC.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Grid
open Filter Scale Studio

variable {P S : Type} [AddCommGroup P] [AddCommGroup S] [Lattice P] [PartialOrder S] [Turn S]
variable {X : World P S} {A : System X}

/-- Rectangular version of `Mult`. -/
def Gauge.RectMult (g h : Gauge A) (L : ℕ → ℤ → Prop) : Prop :=
  ∀ {I} {d : Plan P S I}, X.s.Good d → Rect d →
    ∀ r : ∀ n, I n → ℤ, (∀ᶠ n in Scale.uf.f, ∀ i, L n (r n i)) →
      ∀ {z w : A.ambient I}, z ∈ g.val d →
        (∀ᶠ ω in X.T.env, ∀ i, X.T.rep w ω i = r _ i • X.T.rep z ω i) →
        w ∈ h.val d

/-- Mixing within QP budget; diagonal row operations at larger budget. -/
structure Heave (p : HR → Gauge A) : Prop where
  sums {r : HR} (hr : 1 ≤ r) (k : ℕ → ℤ) :
    QP' (fun n ↦ (k n : ℝ)) → (p r).Sums (p r) X.s.rectDomain k
  mult {r s : HR} (hr : 1 ≤ r) (hs : 1 ≤ s) (k : ℕ → ℤ) :
    QP (uf.cls (fun n ↦ (k n : ℝ)) * r / s) →
      (p r).RectMult (p s) (fun n z ↦ |z| ≤ k n)


variable [IsOrderedAddMonoid P] [IsOrderedAddMonoid S] [Theory]

theorem Gauge.RectMult.lift {g h : Gauge A} {L}
    (H : g.RectMult h L) (ok : A.OK) (hg : g.RectRule) (hh : h.RectRule) :
    g.lift.Mult h.lift L := by
  intro I d hd r hr z w hz eq
  have R := Theory.results X
  obtain ⟨c, hc⟩ := R.chart ok hd
  have hz' := (R.sound ok hg).rule.le hd hz
  have hw : w ∈ A.w d := System.mem_w.mpr <| by
    filter_upwards [System.mem_w.mp hz', eq] with ω hzω hω i
    rw [hω i]
    exact zsmul_mem (hzω i) _
  refine (hc h hh ⟨w, hw⟩).mpr <|
    H c.good c.rect (fun n j => r n (c.idx n j)) (hr.mono fun _ h _ => h _)
      ((hc g hg ⟨z, hz'⟩).mp hz) (c.integers r _ _ eq)

theorem Heave.mult_lift {p : HR → Gauge A} (h : Heave p)
    (ok : A.OK) (hp : ∀ r, (p r).RectRule)
    {r s : HR} (hr : 1 ≤ r) (hs : 1 ≤ s) (k : ℕ → ℤ)
    (hk : QP (uf.cls (fun n ↦ (k n : ℝ)) * r / s)) :
    (p r).lift.Mult (p s).lift (fun n z ↦ |z| ≤ k n) :=
  Gauge.RectMult.lift (L := fun n z ↦ |z| ≤ k n) (h.mult hr hs k hk) ok (hp r) (hp s)

end OAI.NumberTheory.Langlands.BlochKato.TP.Grid
