module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Swatch
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR.Draws
import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Fit

/-!
# Transporting rectangular gauges
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

open Scale Set

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

variable {E : Point} {V W : Type} [AddCommGroup V] [Module E.R V]
    [AddCommGroup W] [Module E.R W] {n : ℕ} {vol C : ℝ}

/-- Arrow equivariance on a stage. -/
lemma RR.Draw.act {A : Submodule E.R V} {B : Submodule E.R W} {f : V → W}
    (hf : RR.Draw A B f) (m : E.M) {x} (hx : x ∈ A) :
    f (m • x) = m • f x :=
  congrArg Subtype.val (E.equivar_linearMap hf.lin m ⟨x,hx⟩)

private lemma radius_congr {P Q : ℝ → Set V}
    (h : Radius E n vol C P) (e : ∀ {r : ℝ}, 1 ≤ r → P r = Q r) :
    Radius E n vol C Q where
  nonneg := h.nonneg
  one_le := h.one_le
  zero := by rw [← e le_rfl]; exact h.zero
  stable hr := by rw [← e hr]; exact h.stable hr
  mono hr hl := by rw [← e hr, ← e (hr.trans hl)]; exact h.mono hr hl
  add hr _ _ := by
    rw [← e hr, ← e (one_le_mul_of_one_le_of_one_le h.one_le hr)]
    exact h.add hr
  zsmul hr z hz _ := by
    have ha : 1 ≤ |(z : ℝ)| := by
      exact_mod_cast (show 1 ≤ |z| by have := abs_pos.mpr hz; omega)
    rw [← e hr, ← e (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le h.one_le ha) hr)]
    exact h.zsmul hr z hz
  detect hr _ hd ht x := by rw [← e hr]; exact h.detect hr hd ht x

  cover {p} hp hd {H} hH := by
    have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
    have hg : 1 ≤ (H * (p : ℝ)) ^ C := Real.one_le_rpow
      (one_le_mul_of_one_le_of_one_le (by linarith) hp') (zero_le_one.trans h.one_le)
    rw [← e hg]; exact h.cover hp hd hH

private lemma ball_image {A : Submodule E.R V} {B : Submodule E.R W} {f : V → W}
    (hf : RR.Draw A B f) {P : ℝ → Set V} (h : Expense.Ball E P)
    (ha : ∀ {r : ℝ}, 1 ≤ r → P r ⊆ (A : Set V)) :
    Expense.Ball E (fun r => f '' P r) where
  mono hr hl := image_mono (h.mono hr hl)
  stable hr m := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨_, h.stable hr m hx, hf.act _ (ha hr hx)⟩
  zero hr := ⟨_, h.zero hr, hf.zero⟩
  zsmul hr z := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨_, h.zsmul hr z hx, congrArg Subtype.val (map_zsmul hf.lin z (⟨x,ha hr hx⟩ : A))⟩
  add hr hs := by
    rintro _ _ ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
    exact ⟨_, h.add hr hs hx hy, hf.add (ha hr hx) (ha hs hy)⟩

variable {b : ℕ → ℝ} {X : (ℕ →₀ Pole K) → Submodule E.R V}
    {Y : (ℕ →₀ Pole K) → Submodule E.R W}

lemma BoxHigh.mono {d d' : ℕ →₀ Pole K} (hd : BoxHigh b d) (h : d ≤ d') :
    BoxHigh b d' :=
  fun i => (hd i).trans (add_le_add le_rfl (Pole.width_mono (h i)))

theorem Swatch.image {P}
    (h : Swatch E b X n C P) {f : V → W} (hf : RR.DrawsIso X Y f) (hx : Monotone X) :
    Swatch E b Y n C (fun d r => f '' P d r) where
  one_le := h.one_le
  mem hd _ hr := by
    rintro _ ⟨x,hx,rfl⟩
    exact (hf.draws _).mem (h.mem hd hr hx)
  larger hd hl _ hr := image_mono (h.larger hd hl hr)
  ball hd := ball_image (hf.draws _) (h.ball hd) fun hr => h.mem hd hr
  radius {d} hd := by
    let e := hf.equiv d
    refine radius_congr ((h.radius hd).pull e.symm.toLinearMap e.symm.bijective) ?_
    intro r hr
    ext y
    obtain ⟨x,rfl⟩ := e.surjective y
    change (e.symm (e x)).val ∈ P d r ↔ f x.val ∈ f '' P d r
    rw [e.symm_apply_apply]
    constructor
    · exact mem_image_of_mem _
    · rintro ⟨z,hz,q⟩
      exact hf.inj d (h.mem hd hr hz) x.property q ▸ hz
  patch {d} hd i {g} hg hc {r} hr z hz read _ hH := by
    obtain ⟨x,hx',rfl⟩ := hf.surj _ hz
    refine (h.patch hd i hg hc hr x hx' ?_ hH).imp ?_
    · intro p hp
      obtain ⟨a,_,ha,⟨y,hy,rfl⟩,hz⟩ := read p hp
      refine ⟨a,y,ha,hy,?_⟩
      let e := d + Finsupp.single i a
      have le : d ≤ e := le_add_of_nonneg_right <|
        Finsupp.single_nonneg.mpr (ha ▸ inf_le_left (b := p))
      have le' : e - Finsupp.single i p ≤ e :=
        sub_le_self _ (Finsupp.single_nonneg.mpr (ha ▸ inf_le_right (a := a)))
      obtain ⟨z,hz,q⟩ := hf.surj _ hz
      have hi := hx le hx'
      have hj := h.mem (hd.mono le) hr hy
      rw [← (hf.draws e).sub hi hj] at q
      exact hf.inj e (hx le' hz) ((X e).sub_mem hi hj) q ▸ hz
    · exact fun m hm => ⟨_, hm, (hf.draws _).act m hx'⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
