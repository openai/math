module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Light.Film.LightUp

/-!
# Light: lighting a film from sharp normalized slices

P9 TP.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Light


namespace Film

open Studio.RR

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  {R : Rates K} {E : Point} {A : Type} [AddCommGroup A] [Module E.R A]
  {D : Type} [AddCommGroup D]

/-- Seed data for lighting a film.
`sharp`: sharpness on every normalized slice. -/
structure Wheel (p : Film K E A D) (R : Rates K) : Prop where
  clear : Clear E A
  u_cut (d a) : p.u (d - p.cut a) = p.u d - Pole.width (a false)
  v_cut (d a) : p.v (d - p.cut a) = p.v d - Pole.width (a true)
  f_cut (d a) : p.f (d - p.cut a) = p.f d
  f_nonneg (d) : 0 ≤ p.f d
  meet {a b} : a ⊓ b = 0 → ∀ d,
    p.w (d - p.cut a) ⊓ p.w (d - p.cut b) = p.w (d - p.cut a - p.cut b)
  small (d) : Peb (p.w d)
  length (d) : (E.length (p.w d)).toReal = max (p.u d) 0 * max (p.v d) 0 * p.f d
  read (F d N) :
    N ≤ p.z F d ↔ N ≤ p.w d ∧ ∀ a b, Reads F a b →
      N ≤ p.w (d - p.x a) ⊔ p.w (d - p.y b)
  sharp (e) : p.u e = 0 → p.v e = 0 →
    R.catalog.pulse.Sharp (fun a => p.w (e + p.cut a)) (fun F a => p.z F (e + p.cut a))
      (fun N => (E.length N).toReal) (p.f e)

variable {p : Film K E A D}


private theorem Wheel.atPoint (h : p.Wheel R) (d) :
    ∃ W Z b,
      R.catalog.pulse.Sharp W Z (fun N => (E.length N).toReal) (p.f d) ∧
      R.catalog.pulse.width (b false) = p.u d ∧
      R.catalog.pulse.width (b true) = p.v d ∧
      (∀ c, W (b - c) = p.w (d - p.cut c)) ∧
      (∀ F c, Z F (b - c) = p.z F (d - p.cut c)) ∧
      (∀ F, Z F b = p.z F d) := by
  let b (i : Bool) := Pole.pin K ((if i then p.v d else p.u d) • Pin.H)
  have x : Pole.width (b false) = p.u d := by simp [b]
  have y : Pole.width (b true) = p.v d := by simp [b]
  let s := h.sharp (d - p.cut b) (by rw [h.u_cut,x,sub_self]) (by rw [h.v_cut,y,sub_self])
  rw [h.f_cut] at s
  have m (c) : d - p.cut b + p.cut (b-c) = d - p.cut c := by
    have q : p.cut (b-c) + p.cut c = p.cut b := by rw [← cut_add,sub_add_cancel]
    rw [← q]
    abel
  exact ⟨_,_, b, s, x, y, fun c => congrArg p.w (m c),
    fun F c => congrArg (p.z F) (m c), fun F => congrArg (p.z F) (sub_add_cancel ..)⟩

theorem Wheel.lit (h : p.Wheel R) : p.Lit R where
  clear := h.clear
  u_cut := h.u_cut
  v_cut := h.v_cut
  f_cut := h.f_cut
  f_nonneg := h.f_nonneg
  meet := h.meet
  small := h.small
  length := h.length
  read {F} _ := h.read F
  pull g ha d := by
    obtain ⟨_,_,b,k,_,_,w,z,t⟩ := h.atPoint d
    rw [← w,← z,← t]
    exact k.pull g (sub_le_self b ha)
  upper g d := by
    obtain ⟨_,r⟩ := g.exists_rated R
    obtain ⟨_,_,_,k,x,y,_,_,t⟩ := h.atPoint d
    rw [← t,← x,← y]
    exact k.upper g r.rate
  high {_ _ d} r hx hy := by
    obtain ⟨_,_,_,k,x,y,_,_,t⟩ := h.atPoint d
    rw [← t,← x,← y]
    rw [← x] at hx
    rw [← y] at hy
    exact k.high r.gentle r.rate hx hy
  guard {_ _ _ _ d} g a b c hx hy := by
    obtain ⟨_,_,_,k,x,y,_,z,_⟩ := h.atPoint d
    rw [← z,← z,← z]
    rw [← x] at hx
    rw [← y] at hy
    exact k.guard g a b c hx hy

end Film

open scoped NNReal

/-- Restrict to pulse guards (used when full sharpness is available). -/
theorem sharp_pulse
    {D P L : Type} [Add D] [SMul ℝ≥0 D]
    [AddCommGroup P] [Preorder P] [SMul ℝ≥0 P] [Lattice L]
    {c : Catalog D P} {W : (Bool → P) → L} {Z : D → (Bool → P) → L}
    {len : L → ℝ} {f : ℝ} (h : c.Sharp W Z len f) : c.pulse.Sharp W Z len f where
  pull := h.pull
  upper := h.upper
  lower := h.lower
  high := h.high
  guard g := h.guard (by
    obtain ⟨_,_,_,a,b,_,_,_,_,t,rfl,rfl,k⟩ := g
    exact k a b t)

end OAI.NumberTheory.Langlands.BlochKato.TP.Light
