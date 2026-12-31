module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Solo.Theory

/-!
# Still frames

Rich averaging in a scene where we have extra width of the envelopes.
Here width after stripping can include mask modulation in the envelopes:
the mask drift over these patches is cheap in the G construction.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Keyway

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc
open scoped Classical Matrix

open Solo

variable [Zoom]

/-- Patch widths, wide transversely. -/
structure Radius (s : Scene) where
  cost : Fin 4 → ℝ
  reserve (i) : i ≠ 3 → cost i ≤ -(3*s.N)
  stable {x} : x ∈ s.D → box cost x ⊆ s.D

namespace Radius

variable {s : Scene} (r : Radius s)

/-- Holomorphic on the broad patches in the scene. -/
def Covers {A : Type} [Arcs A] (f : K4 → A) : Prop :=
  ∀ ⦃z⦄, z ∈ s.D → Hol f (box r.cost z)

/-- Geometry regularity. -/
structure Ready : Prop where
  bg : r.Covers s.bg
  μ : r.Covers s.μ
  Γ : r.Covers s.Γ
  screen : r.Covers s.G
  pol : r.Covers s.pol
  amp : r.Covers s.amp

variable {r} [ArcTheory] {i : Fin 4} {z : K4}

theorem Covers.slow {A : Type} [AddCommGroup A] [Module K A]
    [Prices A] [Arcs A] [Cart A] {f : K4 → A}
    (h : r.Covers f) (p : ∀ x ∈ s.D, Price (-s.N) (f x)) (hz : z ∈ s.D) (hi : i ≠ 3) :
    Price (2*s.N) (difZ f z (Pi.single i 1)) := by
  rw [show 2*s.N = -s.N + 3*s.N by ring]
  refine (h hz).price_difZ_box (fun _ hx => p _ (r.stable hz hx)) mem_box_self (fun j => ?_)
  by_cases hj : j = i
  · rw [hj, Pi.single_eq_same]
    exact Price.one.mono (by linarith only [r.reserve i hi])
  · rw [Pi.single_eq_of_ne hj]
    exact .zero

theorem Ready.still (h : r.Ready) (g : s.Good) (hz : z ∈ s.D) (hi : i ≠ 3) : s.Still z i :=
  let e := neg_le_neg
    ((g.tariff.g_lt_w.trans g.tariff.w_lt_h).trans g.tariff.h_lt_N).le
  ⟨h.bg.slow (fun _ hx => (g.bg.price hx).mono e) hz hi,
    h.μ.slow (fun _ hx => (g.μ.price hx).mono e) hz hi,
    h.Γ.slow (fun _ hx => (g.Γ.price hx).mono e) hz hi,
    h.screen.slow (fun _ hx => (g.G.price hx).mono e) hz hi,
    h.pol.slow (fun _ hx => (g.pol.price hx).mono e) hz hi,
    h.amp.slow (fun _ hx => (g.amp.price hx).mono e) hz hi⟩

variable {σ : Type} [Fintype σ] [Solo.Theory] {L : Lane σ} {b : Band σ}

theorem Ready.rich (h : r.Ready) (e : L.Good s b)
    (width : ∀ t ∈ L.window, ∀ I, Proper I → r.Covers ((L.line t).y s I))
    (pay : ∀ t ∈ L.window, r.Covers (L.line t).payment)
    (edge : ∀ t, |t| = L.rad → ∀ j, ∀ x ∈ s.D, (L.line t).input j x = 0) :
    L.Rich s b := by
  have ends (t) (ht : |t| = L.rad) j x (hx : x ∈ s.D) : (L.line t).y s {j} x = 0 := by
    rw [Line.y, ((Solo.Theory.bounds (e.good (abs_le.mp ht.le))).vanish j (edge t ht j)
      (Finset.mem_singleton_self _) hx).1, smul_zero]
  refine ⟨e,
    fun j => ends _ (by rw [abs_neg, abs_of_pos e.pos]) j,
    fun j => ends _ (abs_of_pos e.pos) j,
    fun _ _ hx => h.still e.scene hx, ?_⟩
  have priceY {t} (ht : t ∈ L.window) (I) (x) (hx : x ∈ s.D) :
      Price (-s.N) ((L.line t).y s I x) :=
    ((Solo.Theory.bounds (e.good ht)).y I |>.price hx).mono (by
      have q := e.scene.tariff
      linarith only [q.pw, q.p_pos, q.w_lt_h, q.h_lt_N])
  intro _ _ hx hi
  refine ⟨0, fun j => ⟨?_,fun _ => ?_⟩⟩
  all_goals
    intro t ht
    have m : t ∈ L.window := Set.Ioo_subset_Icc_self ht
    refine ⟨0, .dir_zero _ _, ?_⟩
    rw [sub_zero]
  · exact (width t m _ (e.band.singleton j)).slow (priceY m _) hx hi
  · have w : r.Covers ((L.line t).yOpp s j) :=
      fun _ hz => (pay t m hz).smul' (width t m _ (e.band.proper_rest j) hz)
    refine w.slow (fun x hz => ?_) hx hi
    rw [Line.yOpp]
    simpa only [zero_add] using ((e.good m).payment hz).price.smul (priceY m (rest j) x hz)

end Radius

/-- Truncate in the transverse coordinates only. -/
def parking (width : Fin 4 → ℝ) : Set K4 :=
  {z | ∀ i, i ≠ 3 → High (width i) (z i)}

def focus (s : Scene) (width : Fin 4 → ℝ) : Scene :=
  { s with D := s.D ∩ parking width }

namespace focus

variable {s : Scene} {w : Fin 4 → ℝ} {z : K4}

theorem put (hz : z ∈ parking w) (r) : Solo.put z r ∈ parking w := by
  intro i e
  rw [put_there _ _ e]
  exact hz i e

theorem axis (r) : Solo.axis r ∈ parking w :=
  put (z := 0) (fun _ _ => High.zero) r

theorem wide {b : Fin 4 → ℝ} (le : ∀ i, i ≠ 3 → w i ≤ b i)
    (hz : z ∈ parking w) : box b z ⊆ parking w := by
  intro x hx i e
  rw [← sub_add_cancel (x i) (z i)]
  exact ((show High (b i) (x i - z i) from hx i).mono (le i e)).add (hz i e)

theorem sub : (focus s w).D ⊆ s.D := Set.inter_subset_left

theorem good (hs : s.Good) (h : ∀ i, i ≠ 3 → w i ≤ s.R) : (focus s w).Good where
  tariff := hs.tariff
  slab := {
    stable := fun _ hz _ hx => ⟨hs.slab.stable hz.1 hx,
      wide (b := rate s.R s.g) (fun i e => by simpa [rate,e] using h i e) hz.2 hx⟩
    hinge := hs.slab.hinge.subset sub
    maps := fun _ hz _ hx => ⟨hs.slab.maps hz.1 hx, put hz.2 _⟩
    left := fun _ _ hz hx => hs.slab.left hz.1 hx.1
    right := fun _ _ hz hx => hs.slab.right hz.1 hx.1
    left_price := fun _ hz => hs.slab.left_price hz.1
    right_price := fun _ hz => hs.slab.right_price hz.1
  }
  n := hs.n
  Λ := hs.Λ
  bg := hs.bg.subset sub
  bg_inv := hs.bg_inv.subset sub
  μ := hs.μ.subset sub
  μ_inv := hs.μ_inv.subset sub
  Γ := hs.Γ.subset sub
  G := hs.G.subset sub
  pol := hs.pol.subset sub
  amp := hs.amp.subset sub
  amp_inv := hs.amp_inv.subset sub
  ready := fun _ hz => { hs.ready hz.1 with }

end focus

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Keyway
