module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Telescope.Scan
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Parameters and plateaux for long root-changing restrictions

We fix a small unit of time length and plan all the hops, using only
the finite block and input height/location constants. Pair plateaux
are long enough to absorb either child in the hop square; mass is so
small that we will always be in the subcritical regime on the input
side there. The auxiliary leaf is narrower and much higher, with
fixed excess mass. Its height determines when we should cut from
hopping to the bounded case: it dictates how much height to budget
on the pair plateaux, increasing by exponentially small steps as
we recurse back towards bounded times.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Telescope

open Stars Real

/-- Monochrome arena for restrictions. -/
structure Court (ι : Type) where
  V : Finset ι
  size : 3 ≤ V.card
  ℓ : ℝ
  pos : 0 < ℓ
  b : ι → ℝ
  valid : ∀ i ∈ V, 0 < b i

namespace Court

variable {ι : Type} (K : Court ι)

def base : Base ι Unit := ⟨K.V, Palette.mono _⟩

abbrev short := K.base.Short K.ℓ

abbrev Star := Subtype K.short

structure Plan where
  /-- Original control constant. -/
  H : ℝ
  large : 1 ≤ H
  /-- Time unit for all the small geometry. -/
  u : ℝ
  pos : 0 < u
  tiny : u ≤ 1/100
  fits : 128*u ≤ K.ℓ
  light : ∀ i ∈ K.V, 48*u*(H+1) ≤ K.b i / 2
  /-- Height at an auxiliary leaf. -/
  A : ℝ
  tall : 0 < A
  heavy : ∀ i ∈ K.V, K.b i + 1 ≤ (2*u)*A
  /-- Bottom of the recursive zone. -/
  B : ℝ
  inside : 4 ≤ B
  buffer : (2*A) * exp 1 ≤ exp B
  /-- Control for recursive input. -/
  c : ℝ
  room : A + B + 10 + H ≤ c
  mesh : exp (-c) ≤ u

lemma plan {H : ℝ} (h : 1 ≤ H) : ∃ p : K.Plan, p.H = H := by
  have hs : K.V.Nonempty := Finset.card_pos.mp ((by decide : 0 < 3).trans_le K.size)
  obtain ⟨i,hi,hmin⟩ := K.V.exists_min_image K.b hs
  obtain ⟨j,hj,hmax⟩ := K.V.exists_max_image K.b hs
  let u := min (min (1/100) (K.ℓ / 128)) (K.b i/2/(H+1)/48)
  have := K.valid _ hi
  have := K.valid _ hj
  have := K.pos
  have : 0 < H+1 := by linarith
  have hu : 0 < u := by positivity
  let A := (K.b j + 1)/(2*u)
  let B := (2*A) * exp 1 + 4
  have hA : 0 < A := by positivity
  refine ⟨⟨H,h,u,hu, min_le_of_left_le (min_le_left ..), ?_, ?_, A, hA, ?_, B, ?_, ?_,
    max (A+B+10+H) (-log u), le_max_left .., ?_⟩, rfl⟩
  · have : u ≤ K.ℓ/128 := min_le_of_left_le (min_le_right ..)
    linarith
  · intro x hx
    refine le_trans (b := K.b i/2) ?_ (by gcongr; exact hmin _ hx)
    rw [← le_div_iff₀ this, mul_comm, ← le_div_iff₀ (by norm_num : (0 : ℝ) < 48)]
    exact min_le_right ..
  · intro x hx
    rw [mul_comm, ← div_le_iff₀ (by positivity)]
    exact div_le_div_of_nonneg_right (add_le_add_left (hmax _ hx) _) (by positivity)
  · exact le_add_of_nonneg_left (by positivity)
  · exact le_trans (by unfold B; linarith) (add_one_le_exp B)
  rw [← le_log_iff_exp_le hu, neg_le]
  exact le_max_right ..

namespace Plan
variable {K} (p : K.Plan)

lemma buffered : p.H + 10 ≤ p.c := by linarith [p.inside,p.room,p.tall]
lemma cap : p.A ≤ p.c := by linarith [p.inside,p.room,p.large]

variable {d c : ℝ}

lemma cut (hd : 0 ≤ d) (hc : p.c ≤ c) : exp (-(d+c)) ≤ p.u :=
  (exp_le_exp.mpr (by linarith)).trans p.mesh

lemma high (hd : 0 ≤ d) (hc : p.c ≤ c) : p.A ≤ exp (d+c) :=
  p.cap.trans (by linarith [add_one_le_exp (d+c)])

lemma b_small (i : ι) (hi : i ∈ K.V) : K.b i ≤ p.A :=
  ((le_add_of_nonneg_right zero_le_one).trans (p.heavy i hi)).trans
    (mul_le_of_le_one_left p.tall.le (by linarith [p.tiny]))

lemma deficit_range {i : ι} (hi : i ∈ K.V) (hd : 0 ≤ d) (hc : p.c ≤ c)
    {w : Window} (hm : w.mass ≤ K.b i/2) :
    -(w.mass - K.b i) ∈ Set.Icc (exp (-(d+c))) (exp (d+c)) := by
  have : p.u ≤ K.b i/2 := le_trans (by nlinarith [p.large,p.pos]) (p.light i hi)
  constructor
  · linarith [p.cut hd hc]
  linarith [w.mass_nonneg, p.b_small i hi, p.high hd hc]

open MeasureTheory in
lemma mass_bound {w : Window} {R h t : ℝ}
    (hR : 0 ≤ R) (hs : ∀ x, 0 < w x → |x-t| ≤ R) (hb : ∀ x, w x ≤ h) :
    w.mass ≤ (2*R)*h := by
  rw [Window.mass, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Icc (t-R) (t+R))]
  · refine (setIntegral_mono_on w.integrable.integrableOn
      (integrableOn_const (C := h) measure_Icc_lt_top.ne) measurableSet_Icc
      (fun x _ => hb x)).trans ?_
    rw [setIntegral_const,smul_eq_mul, Real.volume_real_Icc_of_le (by linarith)]
    exact le_of_eq (by ring)
  intro x hx
  by_contra ne
  have := abs_le.mp (hs x ((w.nonneg _).lt_of_ne' ne))
  exact hx ⟨by linarith, by linarith⟩

lemma light_win {w : Window} {t : ℝ}
    (hs : ∀ x, 0 < w x → |x-t| ≤ 24*p.u) (hb : ∀ x, w x ≤ p.H+1)
    {i : ι} (hi : i ∈ K.V) : w.mass ≤ K.b i / 2 := by
  refine (mass_bound (by linarith [p.pos]) hs hb).trans ?_
  linarith [p.light i hi]

/-! ### Three shapes

* `pair`: the recursive profile,
* `aux`: the supercritical auxiliary profile (two possible centres),
* `hangar`: terminal profile for a bounded interval of centres.
-/

/-- A particularly simple plateau, with radius at most 30 units. -/
structure Shape where
  t : ℝ
  h : ℝ
  h0 : 0 ≤ h
  hc : h ≤ p.c
  r : ℝ
  fade : ℝ
  fac : p.u ≤ fade
  rad : r + fade ≤ 30*p.u

variable {p} {x : ℝ}

namespace Shape
variable (w : p.Shape)

def win := w.h.toNNReal • Window.plateau (w.t-w.r) (w.t+w.r) w.fade

lemma form (x) : w.win x = w.h * Window.plateau (w.t-w.r) (w.t+w.r) w.fade x := by
  rw [win,Window.smul_apply,coe_toNNReal _ w.h0]

lemma bound (x) : w.win x ≤ w.h := by
  rw [w.form]
  exact mul_le_of_le_one_right w.h0 (Window.plateau_le_one ..)

lemma full (hx : |x-w.t| ≤ w.r) : w.win x = w.h := by
  rw [abs_le] at hx
  rw [w.form,Window.plateau_one (p.pos.trans_le w.fac) ⟨by linarith, by linarith⟩, mul_one]

lemma supp (hx : 0 < w.win x) : |x-w.t| ≤ w.r+w.fade := by
  rw [w.form] at hx
  obtain ⟨a,b⟩ := (Window.plateau_pos (p.pos.trans_le w.fac)).mp (pos_of_mul_pos_right hx w.h0)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

lemma short : ShortWind K.ℓ (fun _ : Unit => w.win) := by
  refine ⟨w.t-30*p.u,w.t+30*p.u,by linarith [p.fits,p.pos], fun _ x hx => ?_⟩
  have := abs_le.mp ((w.supp hx).trans w.rad)
  exact ⟨by linarith, by linarith⟩

lemma ctrl (hd : 0 ≤ d) (lo : 1-p.c ≤ w.t) (hi : w.t ≤ d+p.c-1) : Window.Ctrl p.c d w.win :=
  Window.Plate.ctrl ⟨fun _ hx => by
    have := abs_le.mp ((w.supp hx).trans w.rad)
    exact ⟨by linarith [p.tiny], by linarith [p.tiny]⟩,
    ⟨_,_,_,_,(p.cut hd le_rfl).trans w.fac, w.h0,w.hc,w.form⟩⟩ hd

end Shape

variable (p)

/-- The recursive profile. -/
def pair (t : ℝ) : p.Shape :=
  ⟨t, p.H + min 1 (exp (p.B-t)), by have := p.large; positivity,
   by linarith [min_le_left 1 (exp (p.B-t)), p.buffered],
   20*p.u, 4*p.u, by linarith [p.pos], by linarith [p.pos]⟩

lemma height (t) : (p.pair t).h ∈ Set.Icc p.H (p.H+1) :=
  ⟨le_add_of_nonneg_right (by positivity),add_le_add_right (min_le_left ..) _⟩

lemma pair_mass (t) {i} (hi : i ∈ K.V) : (p.pair t).win.mass ≤ K.b i / 2 := by
  refine p.light_win (t := t) (fun x hx => ?_)
    (fun x => ((p.pair t).bound x).trans (p.height t).2) hi
  exact ((p.pair t).supp hx).trans (by dsimp [pair]; linarith)

lemma pair_ctrl {t} (hd : 0 ≤ d) (ht : t ∈ Set.Icc (-p.H) (d+p.H)) :
    Window.Ctrl p.c d (p.pair t).win := by
  obtain ⟨l,r⟩ := ht
  exact (p.pair t).ctrl hd (by change _ ≤ t; linarith [p.buffered])
    (by change t ≤ _; linarith [p.buffered])

/-- At bounded range we can always start in a hangar. -/
def hangar (t : ℝ) : p.Shape :=
  ⟨t, p.H+1, by linarith [p.large], by linarith [p.buffered],
   26*p.u, 4*p.u, by linarith [p.pos], by linarith⟩

lemma hangar_contains {t s} (h : |t-s| ≤ p.u) :
    (p.pair t).win ≤ (p.hangar s).win := by
  intro x
  rcases le_or_gt ((p.pair t).win x) 0 with z|z
  · exact z.trans (Window.nonneg ..)
  rw [(p.hangar s).full]
  · exact ((p.pair t).bound _).trans (p.height _).2
  exact (abs_sub_le x t s).trans ((add_le_add ((p.pair t).supp z) h).trans
    (by dsimp [pair,hangar]; linarith [p.pos]))

lemma hangar_ctrl {s} (hd : 0 ≤ d) (hs : s ∈ Set.Icc (-p.H) (p.B+3)) :
    Window.Ctrl p.c d (p.hangar s).win := by
  obtain ⟨l,r⟩ := hs
  exact (p.hangar s).ctrl hd (by change _ ≤ s; linarith [p.buffered])
    (by change s ≤ _; linarith [p.large,p.room,p.tall])

lemma slack {s t x : ℝ} (e : t = s+3/2) (hs : p.B ≤ s) (lo : s-1 ≤ x) :
    (p.pair t).h + exp (-x) * p.A ≤ (p.pair s).h := by
  change p.H + min 1 (exp (p.B-t)) + _ ≤ p.H + min 1 (exp (p.B-s))
  have h₁ : 2 * exp (p.B-t) ≤ exp (p.B-s) := by
    rw [show p.B-s = 3/2 + (p.B-t) by linarith, exp_add]
    gcongr
    linarith [add_one_le_exp (3/2)]
  have h₂ : 2 * (exp (-x) * p.A) ≤ exp (p.B-s) := calc
    _ = (2*p.A) * exp (-x) := by ring
    _ ≤ (2*p.A) * exp (1 + -s) := by have := p.tall; gcongr; linarith
    _ ≤ _ := by
      rw [exp_add,← mul_assoc,sub_eq_add_neg,exp_add]
      gcongr
      exact p.buffer
  rw [min_eq_right (show exp (p.B-s) ≤ 1 from exp_le_one_iff.mpr (by linarith))]
  linarith [min_le_right 1 (exp (p.B-t))]

/-- Children of the recursive split are within radius 13 about
the modified centre with this offset. -/
def offset (right : Bool) := if right then 11*p.u else -(11*p.u)

lemma offset_bound (right) : |p.offset right| ≤ 11*p.u := by
  unfold offset
  split <;> exact abs_le.mpr ⟨by linarith [p.pos], by linarith [p.pos]⟩

/-- One auxiliary profile for each side. -/
def aux (right : Bool) : p.Shape :=
  ⟨3/2 + p.offset right, p.A, p.tall.le, p.cap, p.u,p.u,le_rfl,by linarith [p.pos]⟩

lemma aux_supp {right} {x} (hx : 0 < (p.aux right).win x) :
    |x - (3/2 + p.offset right)| ≤ 2*p.u :=
  ((p.aux right).supp hx).trans (by dsimp [aux]; linarith)

lemma aux_time {right} {x} (hx : 0 < (p.aux right).win x) : x ∈ Set.Ioo 1 2 := by
  have := abs_le.mp (p.aux_supp hx)
  have := abs_le.mp (p.offset_bound right)
  constructor <;> linarith [p.tiny]

lemma aux_ctrl (hd : 0 ≤ d) (right) : Window.Ctrl p.c d (p.aux right).win := by
  have := abs_le.mp (p.offset_bound right)
  exact (p.aux right).ctrl hd (by dsimp [aux]; linarith [p.buffered,p.large,p.tiny])
    (by dsimp [aux]; linarith [p.buffered,p.large,p.tiny])

lemma aux_mass (hd : 0 ≤ d) (hc : p.c ≤ c) (right) {i} (hi : i ∈ K.V) :
    (p.aux right).win.mass - K.b i ∈ Set.Icc (exp (-(d+c))) (exp (d+c)) := by
  let w := p.aux right
  have lo : K.b i + 1 ≤ w.win.mass := by
    refine (p.heavy i hi).trans ?_
    rw [show 2*p.u = (w.t+p.u)-(w.t-p.u) by ring]
    exact w.win.area_le_mass (by linarith [p.pos]) (fun x ⟨l,r⟩ => (w.full (by
      change |x-w.t| ≤ p.u
      exact abs_le.mpr ⟨by linarith,by linarith⟩)).ge)
  have up : w.win.mass ≤ p.A :=
    (mass_bound (by linarith [p.pos]) (fun _ => p.aux_supp) w.bound).trans
      (mul_le_of_le_one_left p.tall.le (by linarith [p.tiny]))
  change w.win.mass - _ ∈ _
  constructor
  · linarith [p.cut hd hc, p.tiny]
  · linarith [p.high hd hc,K.valid i hi]

end Plan
end Court
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Telescope
