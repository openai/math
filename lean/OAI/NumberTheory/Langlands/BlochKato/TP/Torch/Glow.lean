module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Hearth
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Palettes.Good.Palettes
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Grouping
public import OAI.ArithmeticGeometry.Langlands.BranchAPI
import OAI.NumberTheory.Langlands.AR.Basic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PartGap
import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Attenuate
import OAI.NumberTheory.Langlands.Profile.Step.RefineStep

/-!
# Flash of a finite-place pin

Uniform band giving ignition at fixed place (not necessarily at
the field of the present machine). Use an actual lamp over the
smaller field and refine its slot test, then descend on the other
side by grouping.
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch

open ArithmeticGeometry.Langlands

open OrderDual Filter _root_.NumberField
open ArithmeticIntersections Toric.Axis First Mixed Arith

variable {μ : Type} [Finite μ] {g : ℕ} {T : PlaceTower} {M : Machine (frame g) T}
  {e : μ ≃ Fin g} {F : GField} {a : Vec g} {W : (frame g).Width}

private lemma damp {q : Pin} {α : ℕ → 𝓞 F} (h : Given q α)
    (v : FinPlace F) {d : ℝ} (hd : d < q (Pin.over F v.toPlace)) (m : (frame g).Axes) :
    ∀ᶠ n in U.f, ∀ i j, v.toPlace.abv (lamp m α n i j) ≤ Real.exp (n.factorial * -d) := by
  let x := Pin.over F v.toPlace
  have hx : x.place F = _ := Pin.place_over F v.toPlace
  have hn : x.rational ≠ noon := by
    rw [← x.rational_place F, hx]
    simp [FinPlace.toPlace, noon]
  let ε := (q x - d) / speck x
  have he : ε * speck x = q x - d := div_mul_cancel₀ _ (speck_pos _).ne'
  filter_upwards [h ε (div_pos (sub_pos.mpr hd) (speck_pos _))] with n h i j
  classical
  rw [lamp, Matrix.diagonal_apply]
  split
  · rw [← hx, PinPoint.abv_place]
    apply (h x).2.trans_eq
    simp [cap, he, sky_finite hn]; ring
  · simp; positivity

private lemma extend_lamp {q : Pin} {α : ℕ → 𝓞 F} (h : Given q α)
    {K : GField} (le : F ≤ K) (m : (frame g).Axes) :
    ∃ β : ℕ → 𝓞 K, Given q β ∧ extend le (lamp m α) = lamp m β :=
  ⟨fun n => RingOfIntegers.mapRingHom (GField.incl le) (α n), fun ε he => by
    simpa [GField.incl] using h ε he, by
    ext n i j
    simp [extend, lamp, Matrix.diagonal_apply]
    split <;> simp⟩

variable [BoxBranchAPI] [ScreenAPI] {B : Base} [Full B.R] [Grouping B.R]

private lemma glow
    (good : Palettes.Good B.pal Set.univ) (full : M.Full) (v : FinPlace F)
    {k} (le : F ≤ T.K k) {D : Display M e (T.K k) a W} {x c}
    (ember : Ember B k D x c)
    (hx : x.Works B.pal (Set.Iic (T.K k)) 1 W.w)
    {q : Pin} (hq : 0 < q) (through : q.Through F)
    {s : ℝ} (hs : 0 ≤ s) (fits : Pin.width (s • q) ≤ W.w)
    {d : Dial μ} (hd : d.Ready (T.K k)) (sub : D.reel.eval d ≤ D.reel.pin q)
    {t H r h : ℝ} (ht : 0 < t) (hH : t ≤ H)
    (hr : r < (s • q : Pin) (Pin.over F v.toPlace))
    (hh : 0 < h) (mass : (ash F h).mass ≤ W.w)
    (slack : H < r - h * Digit.logP v.p) :
    (B.pal F).sp v 0 t x.X (x.slot F ((1-t/H).toNNReal • ash F h)) ≤
      (B.pal F).sp v 0 t x.X (ofDual ((c.eval d).ge s)) := by
  -- descend at v by grouping
  have gd := good.groups (by trivial) (by trivial) le v
  have := gd.1.finite
  let := Fintype.ofFinite {p : FinPlace (T.K k) // p.restrict (LField.incl le) = v}
  rw [← hx.refine le Set.self_mem_Iic le]
  unfold Palette.sp
  rw [← gap_eq_zero, gd.gap_sp]
  refine Finset.sum_eq_zero fun p _ => gap_eq_zero.mpr ?_
  rw [show refineSlot le ((1-t/H).toNNReal • ash F h) =
    (1-t/H).toNNReal • refineSlot le (ash F h) by ext; rfl]
  -- flash needs the inclusion on the first side
  refine ember.flash hd s ((ash_step _).by_refine le) p ht hH ?_
  have cut : ofDual ((D.reel.pin q).ge s) ≤ ofDual ((D.reel.eval d).ge s) := sub s
  have send := (M.ar k).sp_mono p.val cut 0 H
  refine le_trans ?_ send
  have sq : 0 ≤ s • q := smul_nonneg hs hq.le
  obtain ⟨α, hα⟩ := exists_given F sq (through.smul _)
  obtain ⟨β, hβ, eq⟩ := extend_lamp hα le (axes a)
  obtain ⟨V, hV⟩ : ∃ V : (frame g).Width, W.w - V.w = Pin.width (s • q) :=
    ⟨(frame g).width (W.w - Pin.width (s • q)), by
      rw [OrdFrame.width_w (sub_nonneg.mpr fits)]; ring⟩
  rw [D.pin hq (through.mono le) hs V hV _ hβ, ← eq]
  exact attenuate full le v p p.property hh.le mass (ht.le.trans hH) slack _
    (by rw [eq, hV]; exact lamp_bound sq hβ _) (damp hα v hr _)

/-- Through a duration strictly less than `d`, a uniform band
(thickness independent of the field stage) specializes into
the repaired pin direction of depth `d`, even using some level below one. -/
theorem glow_uniform (e : μ ≃ Fin g) (a : Vec g)
    (good : Palettes.Good B.pal Set.univ) (full : M.Full)
    (v : FinPlace F) {t d : ℝ} (ht : 0 < t) (hd : t < d)
    (fit : v.toPlace.weight*d < W.w) :
    ∃ f : Profile F.G, ∃ u > 0, ∃ s < (1:ℝ),
      (∀ y : ℝ, 0 < y → y < u → u ≤ f (Multiplicative.ofAdd y, 1)) ∧
      ∀ k, F ≤ T.K k → ∀ (D : Display M e (T.K k) a W) x c, Ember B k D x c →
        x.Works B.pal (Set.Iic (T.K k)) 1 W.w →
        ∀ d' : Dial μ, d'.Ready (T.K k) → D.reel.eval d' ≤ D.reel.pin (d • Pin.stud F v.toPlace) →
        (B.pal F).sp v 0 t x.X (x.slot F f) ≤
          (B.pal F).sp v 0 t x.X (ofDual ((c.eval d').ge s)) := by
  have dw := mul_pos v.toPlace.weight_pos (ht.trans hd)
  obtain ⟨s, h, hs⟩ := exists_between ((div_lt_one (ht.trans hd)).mpr hd)
  have sp := (div_pos ht (ht.trans hd)).trans h
  obtain ⟨r, h, hr⟩ := exists_between ((div_lt_iff₀ (ht.trans hd)).mp h)
  obtain ⟨H, h, slack⟩ := exists_between h
  obtain ⟨b, hb, mass, slack⟩ := exists_ash (dw.trans fit) v slack
  have g : 0 < 1-t/H := sub_pos.mpr ((div_lt_one (ht.trans h)).mpr h)
  refine ⟨(1-t/H).toNNReal • ash F b, min (1/2) ((1-t/H) * b), by positivity, s, hs, ?_, ?_⟩
  · intro y hy hy'
    rw [Profile.smul_apply, Real.coe_toNNReal _ g.le, ash_value hb.le hy (lt_min_iff.mp hy').1.le]
    exact min_le_right ..
  · have pos : 0 < d • Pin.stud F v.toPlace := by
      refine (smul_nonneg (ht.trans hd).le (Pin.stud_nonneg F v.toPlace)).lt_of_ne fun h => ?_
      apply dw.ne
      simpa [mul_comm] using congrArg Pin.width h
    have fits : Pin.width (s • d • Pin.stud F v.toPlace) ≤ W.w := by
      simp
      nlinarith
    intro k le D x c he hx _ ready sub
    exact glow good full v le he hx pos ((Pin.through_stud ..).smul _) sp.le fits ready sub
      ht h.le (by simpa using hr) hb mass slack

end OAI.NumberTheory.Langlands.BlochKato.TP.Torch
