module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Epoch.Coil
public import OAI.NumberTheory.Langlands.Tensor.WidthBasic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.TestBasics
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Scene.BlendBasic

/-!
# Raw heat clips

Record the label again at the prescribed horizontal displacement.
The width is half the perimeter of a trapezoid. We compute by triangulating
it (support function identity). This gives the energy curve. For the
guard condition use certain records being free along the guard interval.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

variable {rawFog : UFrame ℕ} [RawFree rawFog]


open Filter Real Measurements
open scoped RealInnerProductSpace Topology

namespace Perimeter

open Tensor (meanWidth suppFun)
open scoped Pointwise

/-- Diagonal 1↔4 for a trapezoid with sides (1,2) and (3,4) parallel. -/
theorem quad {E : Type*} [DecidableEq E] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (a b c d : E)
    (h : ∀ u, ⟪u,b⟫ ≤ ⟪u,a⟫ ∨ ⟪u,c⟫ ≤ ⟪u,d⟫) :
    meanWidth {a,b,c,d} = (dist a b + dist c d + dist a c + dist b d) / 2 := by
  have e (u) : suppFun (({a,b,c,d} : Finset E) + ({a,d} : Finset E)) u =
      suppFun (({a,b,d} : Finset E) + ({a,c,d} : Finset E)) u := by
    rw [Tensor.suppFun_add (Finset.insert_nonempty ..) (Finset.insert_nonempty ..),
      Tensor.suppFun_add (Finset.insert_nonempty ..) (Finset.insert_nonempty ..)]
    simp only [Tensor.suppFun_insert (Finset.insert_nonempty ..), Tensor.suppFun_pair]
    specialize h u
    grind
  have e' := (Tensor.meanWidth_le (fun u => (e u).le)).antisymm
    (Tensor.meanWidth_le (fun u => (e u).ge))

  rw [Tensor.meanWidth_add (Finset.insert_nonempty ..) (Finset.insert_nonempty ..),
    Tensor.meanWidth_add (Finset.insert_nonempty ..) (Finset.insert_nonempty ..),
    Tensor.meanWidth_pair, Tensor.meanWidth_triple, Tensor.meanWidth_triple,
    dist_comm d a] at e'
  linarith

def span (x y H : ℝ) := (x + y + H + √(H^2 + (x-y)^2))/2

lemma width {x y H : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hH : 0 ≤ H) :
    meanWidth ({0,(x : Plane),⟨0,H⟩,⟨y,H⟩} : Finset Plane) = span x y H := by
  rw [quad]
  · simp only [dist_eq_norm, Complex.norm_def, Complex.normSq_apply, Complex.sub_re,
      Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re, Complex.neg_im, neg_zero,
      sub_self, zero_sub, neg_mul_neg, mul_zero, add_zero, zero_add,
      Real.sqrt_mul_self hx, Real.sqrt_mul_self hy, Real.sqrt_mul_self hH]
    unfold span
    ring_nf
  · intro z
    simp [Complex.inner]
    rcases le_total z.re 0 with h|h
    · left; nlinarith
    · right; nlinarith


def merit (x y H : ℝ) := 4 * H * (span x y H - (x+y)/2 - H)

lemma merit_tends (x y : ℝ) :
    Tendsto (merit x y) atTop (𝓝 ((x-y)^2)) := by
  have h₁ : Tendsto (fun H => √(1+((x-y)/H)^2)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ)) |>.add
      ((tendsto_const_nhds (x := x-y) |>.div_atTop
        (show Tendsto id (atTop : Filter ℝ) atTop from tendsto_id)).pow 2)).sqrt
  have h₂ := (tendsto_const_nhds (x := 2*(x-y)^2)).div (h₁.add_const 1) (by norm_num)
  rw [show 2*(x-y)^2/(1+1) = (x-y)^2 by ring] at h₂
  refine h₂.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with H hH
  simp only [Pi.div_apply]
  rw [show 1+((x-y)/H)^2 = (H^2+(x-y)^2)/H^2 by field_simp, sqrt_div (by positivity),
    sqrt_sq hH.le, merit, span]
  rw [div_eq_iff (by positivity)]
  have hh (q : ℝ) :
      4*H*((x+y+H+q)/2-(x+y)/2-H) * (q/H+1) = 2*(q^2-H^2) := by field_simp; ring
  rw [hh, sq_sqrt (by positivity)]
  ring

end Perimeter


namespace Cuts
variable {p : ℕ} [Fact p.Prime] {N : Type}
variable (c : LocalScene p N) (a : Apt N) {L : Type} [Finite L]

def fire (x : ℝ) : State c.D.data L :=
  c.D.record (0,0) id ⊔ c.D.record (a.atTime 0 x) id

lemma price_fire_pair [Nonempty L] {x y H : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hH : 0 ≤ H) :
    (both c H (fire (L := L) c a x) (fire c a y)).val.price =
      ((Perimeter.span x y H * log (Nat.card L) : ℝ) : EReal) := by
  classical
  let z : Finset Plane := {0,(x : Plane),⟨0,H⟩,⟨y,H⟩}
  have hz : z.Nonempty := Finset.insert_nonempty ..
  have he : both c H (fire (L := L) c a x) (fire c a y) =
      c.D.records (z.image a.site) id := by
    simp [both, fire, Scene.vert_record, z, higher, Apt.atTime, Apt.site, sup_assoc]
  rw [he, Scene.price_records_id _ _ (hz.image _), c.bookLaw.width_apt,
    Perimeter.width hx hy hH]

lemma price_fire [Nonempty L] {x : ℝ} (hx : 0 ≤ x) :
    (fire (L := L) c a x).val.price = ((x * log (Nat.card L) : ℝ) : EReal) := by
  rw [← both_zero_self c (fire ..), price_fire_pair c a hx hx le_rfl]
  simp [Perimeter.span]

lemma zero_fire :
    fire (L := L) c a 0 = c.D.record (0,0) id := by simp [fire, Apt.atTime]


lemma mosaic_record {b : State c.D.data Bool} {q : Book N}
    (hb : c.D.record q id ≤ b) :
    Patchwork.Mosaic b (c.D.record (L := L) q id) := by
  intro I _ e f g
  apply le_trans _ (sup_le_sup (sup_le_sup (State.pull_mono _ hb) le_rfl) le_rfl)
  rw [Scene.pull_record, Scene.pull_record, Scene.pull_record, Scene.pull_record,
    ← Scene.record_prod, ← Scene.record_prod]
  apply Scene.record_le
  simp only [Prod.mk.injEq, id_eq]
  rintro _ _ ⟨⟨he,hf⟩,hg⟩
  rw [he,hf,hg]

lemma mono_fire [Nontrivial N] [VerticalSystem] [TestAPI]
    {x y : ℝ} (hx : 0 ≤ x) (hy : x ≤ y) :
    fire (L := L) c a x ≤ fire c a y := by
  cases isEmpty_or_nonempty L
  · exact (Subsingleton.elim ..).le
  refine sup_le le_sup_left ?_
  have hc : c.Held (fire (L := L) c a y) (0,0) id := c.held_iff.mpr le_sup_left
  apply c.held_iff.mp
  apply ((c.spectrum _).bits_iff hc a x).mpr
  intro w q
  apply le_trans _ (((c.spectrum _).bits_iff hc a y).mp (c.held_iff.mpr le_sup_right) w q)
  simp [Complex.inner]
  rcases le_total q.re 0 with h|h
  · rw [ENNReal.ofReal_of_nonpos (by nlinarith)]; exact zero_le
  · apply ENNReal.ofReal_le_ofReal; nlinarith

end Cuts


namespace Epoch

open Cuts

variable {p : ℕ} [Fact p.Prime] {N : Type} (r : Epoch p N)
    {X Y : ℕ → Type} [∀ s, Finite (X s)] [∀ s, Finite (Y s)]

def heat (t : ℝ) : r.Clip X :=
  fun s => fire (r.c s) r.ap t

lemma blank_eq : (r.blank : r.Clip X) = r.heat 0 :=
  funext fun _ => (zero_fire ..).symm

lemma heat_pull (e : ∀ s, Y s ≃ X s) (t : ℝ) :
    pull e (r.heat t) = r.heat t := by
  funext s; unfold pull heat fire
  have h := (r.c s).D.record_eq (a := fun w => id (e s w)) (b := id)
  simp only [State.pull_sup, Scene.pull_record]
  rw [h _ (fun _ _ => (e s).injective.eq_iff), h _ (fun _ _ => (e s).injective.eq_iff)]

lemma heat_prod (t : ℝ) :
    (r.heat t : r.Clip (fun s => X s × Y s)) = bothClip (r.heat t) (r.heat t) := by
  funext s; unfold bothClip heat fire twin
  simp only [State.pull_sup, Scene.pull_record]
  rw [sup_sup_sup_comm,
    ← Scene.record_prod, ← Scene.record_prod]
  rfl

lemma height_top {J : ℝ} (hJ : 0 < J) :
    Tendsto (height J) atTop atTop :=
  scale_top.atTop_mul_const hJ

lemma height_pos {J : ℝ} (hJ : 0 < J) (s : ℕ) :
    0 < height J s := mul_pos (scale_pos s) hJ


variable [∀ s, Nonempty (X s)] {m : ℕ → ℝ} {v : ℝ}

lemma heat_clear {x : ℝ} (hx : 0 ≤ x) (s : ℕ) : Clear (r.c s) ((r.heat x : r.Clip X) s) where
  center := le_sup_left
  real := by rw [heat, price_fire _ _ hx, EReal.toReal_coe]

lemma heat_curve (h : Tendsto (fun s => log (Nat.card (X s)) / m s) haze.f (𝓝 v))
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    r.Curve m (r.heat x : r.Clip X) (r.heat y) (v * (x-y)^2) where
  link _ _ hH :=
    ⟨r.heat_clear hx _, r.heat_clear hy _, le_sup_left.trans le_sup_left,
      by rw [heat, heat, price_fire_pair _ _ hx hy hH.le, EReal.toReal_coe]⟩
  tends J hJ :=
    (h.mul ((Perimeter.merit_tends x y).comp ((height_top hJ).mono_left haze_free))).congr fun s => by
      rw [bill, heat, heat, price_fire_pair _ _ hx hy (height_pos hJ s).le,
        price_fire _ _ hx, price_fire _ _ hy]
      simp only [EReal.toReal_coe, Function.comp_apply, Perimeter.merit]
      ring

variable [Nontrivial N] [VerticalSystem] [TestAPI]

lemma mosaic_heat {X : Type} [Finite X] (s) {t : ℝ} (ht : 0 ≤ t) (hb : t ≤ reach s) :
    Patchwork.Mosaic (r.guard s) (Cuts.fire (L := X) (r.c s) r.ap t) := by
  refine (Cuts.mosaic_record _ (le_sup_left.trans le_sup_left)).sup (Cuts.mosaic_record _ ?_)
  exact le_sup_right.trans ((Cuts.mono_fire _ _ ht hb).trans le_sup_left)

lemma heat_tame (h : Tendsto (fun s => log (Nat.card (X s)) / m s) haze.f (𝓝 v))
    {x : ℝ} (hx : 0 ≤ x) :
    r.Tame m (r.heat x : r.Clip X) where
  mosaic := by
    filter_upwards [(reach_top.mono_left haze_free).eventually (eventually_ge_atTop x)] with s hs
    exact r.mosaic_heat s hx hs
  self := by simpa using r.heat_curve h hx hx
  origin := by
    rw [blank_eq]
    exact ⟨_, r.heat_curve h le_rfl hx,
      by rw [sub_sq_comm]; exact r.heat_curve h hx le_rfl⟩


lemma heat_letter (X : Type) [Finite X] [Nonempty X] {x : ℝ} (hx : 0 ≤ x) :
    r.Tame (fun _ => 1) (r.heat x : r.Clip (fun _ => X)) :=
  r.heat_tame tendsto_const_nhds hx

omit [Nontrivial N] [VerticalSystem] [TestAPI] in
lemma heat_letter_curve (X : Type) [Finite X] [Nonempty X] {x y : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    r.Curve (fun _ => 1) (r.heat x : r.Clip (fun _ => X)) (r.heat y)
      (log (Nat.card X) * (x-y)^2) :=
  r.heat_curve (by simp) hx hy

end Epoch
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
