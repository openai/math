module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Nimbus
public import OAI.NumberTheory.Langlands.BlochKato.Cal.Exposure
import OAI.NumberTheory.Langlands.BlochKato.Eye.Readings

/-!
# Watching families of frames

SR. Solar calculus on general metric spaces of states (in particular
on a whole marker grove), observed along an ultrafilter of phases at one
kind of site. We use unnormalized (not divided by rate) quantities.

-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SR

open Filter
open scoped Topology

open Lab EN Cal MeasureTheory

variable {I : Type} {X : I → Geo finiteKit} {U : UFrame I}

/-- Eye observations. -/
structure Watch (U : UFrame I) (X : I → Geo finiteKit) where
  Ω : I → Type
  e : ∀ i, Eye (X i) (Ω i)
  atPhase : ∀ i, Ω i

/-- A metric space framed. -/
structure Scape (X : I → Geo finiteKit) (L : I → Lab finiteKit) (Y : Type) where
  o : Y
  pt : ∀ i, Y → State (X i) (L i)

variable {L : I → Lab finiteKit} {Y : Type}

structure Scape.Good (f : Scape X L Y) (U : UFrame I) [MetricSpace Y] : Prop where
  metric (x y) : Tendsto (fun i => dist (f.pt i x) (f.pt i y)) U.f (𝓝 (dist x y))

def Scape.Close (f : Scape X L Y) (U : UFrame I)
    (x : Y) (x' : ∀ i, State (X i) (L i)) : Prop :=
  Tendsto (fun i => dist (f.pt i x) (x' i)) U.f (𝓝 0)

def Calm (U : UFrame I) (X : I → Geo finiteKit) (t : Probes L) : Prop :=
  ∃ C : ℝ, ∀ᶠ i in U.f, dist (Tone.state (X i) (t i)) 0 ≤ C

namespace Watch
variable (w : Watch U X) (f : Scape X L Y)

structure Valid : Prop where
  ok i : Resolves (w.e i)

def D (i) (x y : State (X i) (L i)) (s : ℝ) :=
  (w.e i).δ x y s (w.atPhase i)

def K (t : Probes L) (i) (x : State (X i) (L i)) :=
  (w.e i).J x (t i) (w.atPhase i)

/-- Solar metric -/
def sun : Nimbus Y :=
  fun s x y => limUnder U.f fun i => w.D (L := L) i (f.pt i x) (f.pt i y) s

/-- Centered J reading -/
def J (t : Probes L) (x) :=
  limUnder U.f fun i => w.K t i (f.pt i x) - w.K t i (f.pt i f.o)

namespace Valid

open Probability.Langlands

private lemma conv (a : I → ℝ) {b : I → ℝ} {c : ℝ}
    (h : Tendsto b U.f (𝓝 c)) (le : ∀ᶠ i in U.f, |a i| ≤ b i) :
    Tendsto a U.f (𝓝 (limUnder U.f a)) := by
  apply tendsto_nhds_limUnder
  obtain ⟨x,-,hx⟩ := (isCompact_Icc (a := -(c+1)) (b := c+1)).ultrafilter_le_nhds
    (U.ultra.map a) (le_principal_iff.mpr
      (show ∀ᶠ i in U.f, a i ∈ Set.Icc _ _ from
        (le.and (h.eventually (gt_mem_nhds (show c < c+1 by linarith)))).mono
          fun _ h => abs_le.mp (h.1.trans h.2.le)))
  exact ⟨x,hx⟩

variable [MetricSpace Y] {w f} (h : w.Valid) (g : f.Good U)
include h g

theorem solar (x y) {s} (hs : 0 < s) :
    Tendsto (fun i => w.D (L := L) i (f.pt i x) (f.pt i y) s) U.f
      (𝓝 (w.sun f s x y)) := by
  apply conv _ ((g.metric x y).const_mul s)
  refine Eventually.of_forall fun i => ?_
  obtain ⟨cone, ⟨_,_,law⟩,_⟩ := h.ok i
  rw [D,abs_of_nonneg (law.δ_nonneg ..)]
  exact law.δ_le _ _ hs.le _

theorem law : (w.sun f).Law where
  nonneg hs x y := ge_of_tendsto' (h.solar g x y hs) fun i => by
    obtain ⟨_,⟨_,_,law⟩,_⟩ := h.ok i
    exact law.δ_nonneg ..
  symm hs x y := tendsto_nhds_unique_of_eventuallyEq (h.solar g x y hs)
    (h.solar g y x hs) (Eventually.of_forall fun i => by
      obtain ⟨_,⟨_,_,law⟩,_⟩ := h.ok i; exact law.δ_symm ..)
  tri hs x y z := le_of_tendsto_of_tendsto' (h.solar g x z hs)
    ((h.solar g x y hs).add (h.solar g y z hs)) fun i => by
      obtain ⟨_,⟨_,_,law⟩,_⟩ := h.ok i; exact law.δ_triangle ..
  le hs x y := le_of_tendsto_of_tendsto' (h.solar g x y hs)
    ((g.metric x y).const_mul _) fun i => by
      obtain ⟨cone,⟨_,_,law⟩,_⟩ := h.ok i; exact law.δ_le _ _ hs.le _
  quad hs x y p z s hpos := by
    have q x y := (h.solar g x y hs).pow 2
    have r z := (((q x z).add (q y z)).div_const 2).sub ((q x y).div_const 4)
    exact le_of_tendsto_of_tendsto' (q p z)
      (((r z).const_mul _).add ((r p).const_mul _)) fun i => by
        obtain ⟨_,⟨_,_,law⟩,_⟩ := h.ok i
        exact law.solarQuad _ _ _ _ _ _ s hpos

variable {t : Probes L}

theorem reads (b : Calm U X t) (x y) :
    Tendsto (fun i => w.K t i (f.pt i y) - w.K t i (f.pt i x)) U.f
      (𝓝 (w.J f t y - w.J f t x)) := by
  obtain ⟨C,e⟩ := b
  have a (y) : Tendsto _ U.f (𝓝 (w.J f t y)) := conv _ ((g.metric y f.o).mul_const C)
    (e.mono fun i m => by
      obtain ⟨cone,⟨_,_,law⟩,_⟩ := h.ok i
      exact (law.J_lip ..).trans (mul_le_mul_of_nonneg_left m dist_nonneg))
  exact ((a y).sub (a x)).congr (fun _ => sub_sub_sub_cancel_right ..)

theorem mixed (b : Calm U X t) {v} (a : Calm U X v) {C}
    (e : ∀ᶠ i in U.f,
      dist (Tone.state (X i) (t i)) (Tone.state (X i) (v i)) ≤ C) (x y) :
    |(w.J f t y - w.J f t x) - (w.J f v y - w.J f v x)| ≤ dist y x * C := by
  refine le_of_tendsto_of_tendsto
    ((h.reads g b x y).sub (h.reads g a x y)).abs ((g.metric y x).mul_const C) ?_
  filter_upwards [e] with i m
  rw [sub_sub_sub_comm]
  obtain ⟨cone,⟨_,_,law⟩,_⟩ := h.ok i
  exact (law.J_mixed ..).trans (mul_le_mul_of_nonneg_left m dist_nonneg)

theorem lip {C} (b : ∀ᶠ i in U.f, dist (Tone.state (X i) (t i)) 0 ≤ C) (x y) :
    |w.J f t y - w.J f t x| ≤ dist y x * C :=
  le_of_tendsto_of_tendsto
    (h.reads g ⟨_,b⟩ x y).abs ((g.metric y x).mul_const C)
    (b.mono fun i m => by
      obtain ⟨cone,⟨_,_,law⟩,_⟩ := h.ok i
      exact (law.J_lip ..).trans (mul_le_mul_of_nonneg_left m dist_nonneg))

theorem lip_sq {k} (b : ∀ᶠ i in U.f, dist (Tone.state (X i) (t i)) 0 ^ 2 ≤ k) (x y) :
    (w.J f t x - w.J f t y) ^ 2 ≤ dist x y ^ 2 * k := by
  obtain ⟨_,k'⟩ := b.exists
  have a := h.lip g (b.mono fun _ m => Real.le_sqrt_of_sq_le m) y x
  simpa [mul_pow,Real.sq_sqrt ((sq_nonneg _).trans k')] using
    pow_le_pow_left₀ (abs_nonneg _) a 2

theorem reading {k} (b : ∀ᶠ i in U.f, dist (Tone.state (X i) (t i)) 0 ^ 2 ≤ k) :
    (w.sun f).Reading k (w.J f t) := by
  have a : Calm U X t := ⟨_, b.mono fun _ m => Real.le_sqrt_of_sq_le m⟩
  constructor
  · intro s hs x y t' ht
    refine le_of_tendsto_of_tendsto ((h.reads g a x y).const_mul _)
      ((((h.solar g x y hs).pow 2).const_mul _).add_const _) ?_
    filter_upwards [b] with i m
    obtain ⟨cone,⟨_,_,law⟩,_⟩ := h.ok i
    exact (law.solarLip _ _ _ hs _ t' ht).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left m (by positivity)))
  intro s hs x y p
  have q x y := (h.solar g x y hs).pow 2
  have r := (((q x p).add (q y p)).div_const 2).sub ((q x y).div_const 4)
  have u := (((h.solar g x y (show 0 < 2*s by positivity)).pow 2).div_const 4).sub (q x y)
  have e (x y z : ℝ) : x+y-2*z = (x-z)+(y-z) := by ring
  rw [SolarMid,e]
  refine le_of_tendsto_of_tendsto
    (((h.reads g a p x).add (h.reads g a p y)).const_mul s)
    ((r.const_add _).add u) ?_
  filter_upwards [b] with i m
  rw [←e]
  obtain ⟨cone,⟨_,_,law⟩,_⟩ := h.ok i
  have l := law.solarMid (f.pt i x) (f.pt i y) (f.pt i p) (t i) hs (w.atPhase i)
  exact le_trans l (add_le_add (add_le_add (mul_le_mul_of_nonneg_left m (by norm_num))
    le_rfl) le_rfl)

omit g in
theorem close_K {u v : ∀ i, State (X i) (L i)}
    (l : Tendsto (fun i => dist (u i) (v i)) U.f (𝓝 0))
    (b : Calm U X t) :
    Tendsto (fun i => w.K t i (u i) - w.K t i (v i)) U.f (𝓝 0) := by
  obtain ⟨C,b⟩ := b
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    (show Tendsto (fun i => dist (u i) (v i) * C) _ _ by simpa using l.mul_const C)
  filter_upwards [b] with i m
  obtain ⟨cone,⟨_,_,law⟩,_⟩ := h.ok i
  rw [Real.norm_eq_abs]
  exact (law.J_lip ..).trans (mul_le_mul_of_nonneg_left m dist_nonneg)

theorem reads_close (b : Calm U X t) {x y u v} (cu : f.Close U x u)
    (cv : f.Close U y v) :
    Tendsto (fun i => w.K t i (v i) - w.K t i (u i)) U.f
      (𝓝 (w.J f t y - w.J f t x)) := by
  have l := ((h.reads g b x y).sub (h.close_K cv b)).add (h.close_K cu b)
  rw [sub_zero,add_zero] at l
  exact l.congr (fun i => by ring)

omit h g in
private lemma four {a b c d e f : ℝ}
    (h : a ≤ c + e) (h' : e ≤ b + d)
    (s : b ≤ c + f) (s' : f ≤ a + d) :
    |a - b| ≤ c + d := by rw [abs_le]; constructor <;> linarith

theorem solar_close {x y u v} (cu : f.Close U x u) (cv : f.Close U y v)
    {s} (hs : 0 < s) :
    Tendsto (fun i => w.D (L := L) i (u i) (v i) s) U.f (𝓝 (w.sun f s x y)) := by
  refine (h.solar g x y hs).congr_dist ?_
  unfold Scape.Close at cu cv
  have l := (cu.const_mul s).add (cv.const_mul s)
  rw [mul_zero, add_zero] at l
  refine squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) l
  obtain ⟨cone,⟨_,_,law⟩,_⟩ := h.ok i
  rw [Real.dist_eq]
  unfold D
  refine le_trans ?_ (add_le_add (law.δ_le _ _ hs.le (w.atPhase i)) (law.δ_le _ _ hs.le
    (w.atPhase i)))
  refine four (law.δ_triangle ..) ?_ ?_ (law.δ_triangle ..)
  · rw [law.δ_symm (f.pt i y)]
    exact law.δ_triangle ..
  · nth_rw 1 [law.δ_symm (f.pt i x)]
    exact law.δ_triangle ..

variable {m : Type} [Fintype m] [DecidableEq m]

lemma expose (z : Cov.Point m → Y) {r} (hr : 0 < r)
    (d : ∀ P Q, dist (z P) (z Q)^2 = r * dist P Q ^ 2)
    (a : ∀ P Q, (w.sun f).Full (z P) (z Q)) :
    Exposure U r w.e w.atPhase (fun i P => f.pt i (z P)) := by
  have k (P Q) : √r * dist P Q = dist (z P) (z Q) := by
    apply (sq_eq_sq₀ (mul_nonneg (Real.sqrt_nonneg _) (P.dist_nonneg Q)) dist_nonneg).mp
    rw [mul_pow,Real.sq_sqrt hr.le,d]
  refine ⟨hr,Eventually.of_forall h.ok,?_,?_⟩
  · intro P Q; rw [k]; exact g.metric ..
  intro P Q s hs
  have l : w.sun f s (z P) (z Q) = s * dist (z P) (z Q) := by
    apply (sq_eq_sq₀ ((h.law g).nonneg hs ..) (by positivity)).mp
    rw [a P Q s hs,mul_pow]
  rw [k,←l]
  exact h.solar g _ _ hs

omit [Fintype m] in
lemma snap (z : Cov.Point m → Y) {r} (b : Calm U X t) (P Q) :
    let j := snapshot U r w.e w.atPhase (fun i P => f.pt i (z P)) t
    j Q - j P = (w.J f t (z Q) - w.J f t (z P)) / r := by
  simp only [snapshot]
  have l (P) := (h.reads g b (z 1) (z P)).limUnder_eq
  unfold K at l
  rw [l,l]
  ring

end Valid
end Watch
end OAI.NumberTheory.Langlands.BlochKato.SR
