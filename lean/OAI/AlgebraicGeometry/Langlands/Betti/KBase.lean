module

public import OAI.AlgebraicGeometry.Langlands.Betti.Blade.Volume

/-!
Kähler forms and normal coordinates.
-/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.Betti

open scoped ComplexOrder
open Filter

variable {X Y : Type} [TopologicalSpace X] [PlotSpace X]
    [TopologicalSpace Y] [PlotSpace Y]
    {m n : ℕ} {p : V n → X} {z : V n}

lemma PureDim.patch_dim (m) [PureDim X m] {e : Patch X n} (hz : z ∈ e.source) :
    n = m :=
  let ⟨_, hx⟩ := PureDim.patch (n := m) (e z)
  patch_dim_eq (e.map_source hz) hx

namespace Form

/-- Patch formula, pointwise. -/
lemma patch_apply (a : Form X) (hp : Plot p z) {e : Patch X m} {w : V m}
    (hw : w ∈ e.source) (h : p z = e w) :
    a.ev p z = Blade.cPull (fderiv ℂ (e.symm ∘ p) z) (a.ev e w) := by
  have hx : p z ∈ e.target := h.symm ▸ e.map_source hw
  have hg := (e.holoAt_symm hx).plot hp
  rw [a.patch hp hx, hg.analyticAt.differentiableAt.fderiv_restrictScalars ℝ, h,
    e.left_inv hw]

/-- A Kähler form on a complex manifold: closed, real, type (1,1),
positive definite. Our normalization uses `I dz ∧ dbarz`. -/
structure Kaehler (ω : Form X) : Prop where
  closed : d ω = 0
  real : cc ω = ω
  mixed : ω ∈ band X (fun p q => p = 1 ∧ q = 1)
  pos {n : ℕ} (e : Patch X n) {z : V n} (hz : z ∈ e.source) (v : V n) (hv : v ≠ 0) :
    0 < Blade.diag v (ω.ev e z)

/-- Coordinates in which ω is standard at a point (not requiring
normalization of its derivatives). -/
structure Normal (ω : Form X) (e : Patch X n) (z : V n) : Prop where
  mem : z ∈ e.source
  eq : ω.ev e z = Blade.euclid n

variable {ω : Form X}

lemma Normal.plot {e : Patch X n} (h : Normal ω e z) : Plot e z :=
  e.plot h.mem

namespace Kaehler
variable (hω : Kaehler ω)
include hω

lemma mem_grade : ω ∈ grade X 2 :=
  band_mono (by intros; omega) hω.mixed

lemma mem_fil : ω ∈ fil X 1 :=
  band_mono (by intros; omega) hω.mixed

lemma even : flip ω = ω := by simp [flip_of_grade hω.mem_grade]

lemma comm (a) : ω * a = a * ω := comm_of_even hω.even a

lemma d_mul (a) : d (ω * a) = ω * d a := by
  rw [Form.d_mul, hω.closed, hω.even, zero_mul, zero_add]

lemma d_pow_mul (k : ℕ) (a) : d (ω ^ k * a) = ω ^ k * d a := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', mul_assoc, hω.d_mul, ih, mul_assoc]

lemma positive {e : Patch X n} (hz : z ∈ e.source) :
    Blade.Positive (ω.ev e z) :=
  ⟨hω.mixed (e.plot hz), by rw [← ev_cc, hω.real], hω.pos e hz⟩

lemma top_pow {e : Patch X n} (hz : z ∈ e.source) :
    0 < Blade.top ((ω ^ n).ev e z) := by
  rw [ev_pow]; exact (hω.positive hz).top_pow

lemma positive_iso (hp : IsoAt p z) : Blade.Positive (ω.ev p z) := by
  obtain ⟨e,hz,h⟩ := hp
  rw [← ω.ev_congr (e.plot hz) h.symm]
  exact hω.positive hz

lemma pull {f : Y → X} (hf : LocalIso f) :
    Kaehler (pull hf.holo ω) where
  closed := by rw [← pull_d, hω.closed, map_zero]
  real := by rw [← pull_cc, hω.real]
  mixed := pull_mem_band _ hω.mixed
  pos e _ hz v hv := by
    rw [ev_pull _ _ (e.plot hz)]
    exact (hω.positive_iso (hf.isoAt.comp (e.isoAt hz))).pos v hv

lemma normalize {e : Patch X n} (hz : z ∈ e.source) :
    ∃ b : Patch X n, ∃ w, Normal ω b w ∧ b w = e z ∧
      ∀ a : Form X,
        a.ev b w = Blade.cPull (Blade.frame (ω.ev e z)) (a.ev e z) := by
  let L := Blade.frame (ω.ev e z)
  have hL : L.IsInvertible := (hω.positive hz).frame_iso
  obtain ⟨w,hz'⟩ := hL.surjective z
  have he : L w ∈ e.source := by rwa [hz']
  have h : IsoAt L w :=
    (holoAt_of_analytic (L.analyticAt w)).iso_of_bijective
      (by rw [L.fderiv]; exact hL.bijective)
  obtain ⟨b,hw,hb⟩ := (e.isoAt he).comp h
  have eqn (a : Form X) :
      a.ev b w = Blade.cPull L (a.ev e z) := by
    rw [a.rule (h := L) (e.plot he) (L.analyticAt w) hb.symm,
      (L.analyticAt w).differentiableAt.fderiv_restrictScalars ℝ, L.fderiv, hz']
  refine ⟨b, w, ⟨hw, (eqn ω).trans (hω.positive hz).frame_norm⟩, ?_, eqn⟩
  simpa only [Function.comp_apply, hz'] using hb.eq_of_nhds.symm

lemma normal (n : ℕ) [PureDim X n] (x : X) :
    ∃ e : Patch X n, ∃ z, Normal ω e z ∧ e z = x := by
  obtain ⟨e,z,hz,rfl⟩ := PureDim.param n x
  obtain ⟨b,w,hw,h,_⟩ := hω.normalize hz
  exact ⟨_, _, hw, h⟩

lemma ext_normal (n : ℕ) [PureDim X n] {a b : Form X}
    (h : ∀ (e : Patch X n) z, Normal ω e z → a.ev e z = b.ev e z) : a = b := by
  apply ext
  intro m p z hp
  obtain ⟨e,w,hw,hx⟩ := hω.normal n (p z)
  rw [a.patch_apply hp hw.mem hx.symm, b.patch_apply hp hw.mem hx.symm, h e w hw]

end Kaehler
end Form
end OAI.AlgebraicGeometry.Langlands.Betti
