module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Cycle.Stasis
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Cycle.Section.Probe
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Cycle.Whisper
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphereBasic

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Cycle.Section

set_option autoImplicit false

/-!
# Secants at the horizon

Apply the angular probe to the actual stationary horizon. We already have
access (in `Ready`) to strong continuity of the horizon; here we show it
admits secant linearization around the spherical background
(`height_secant`). Thus the console can read the generator dynamics: the
display (probe at the horizon) inherits the linearization rule of `Probe`
(`display_secant`).
-/

open scoped Accelerate FastAdditive
open Drive Cyl Filter Topology Red

open DifferentiableAt

/-! ## Mixed height equation

Given two actual horizons, use orthogonality against the opposite
angular velocity to derive the secant height equation. Its transport
coefficient is small near a spherical metric; its zeroth-order
coefficient is nonzero. Applying transport inversion shows that the
height secant tends to Drive.height.
-/

namespace Mixed
open Extensions

abbrev Wind := X 3 → X 3

def point (s : Side) (n : X 3) (r : ℝ) :=
  X.cons s.sign (r • ang n)

def ray (n : X 3) := X.cons 0 (ang n)

/-- Putative generator velocity if section position were at radius r. -/
def vel (s : Side) (n : X 3) (r : ℝ) (f : Profile) (v : X 3) :=
  Drive.T s (point s n r) +
    X.cons 0 (r • fderiv ℝ ang n v + fderiv ℝ f n v • ang n)

/-- Pair two putative generator velocities. This tests the metric and
the first jet of the section (we pass the zeroth-order input separately). -/
def test (s : Side) (g : Met) (f : Profile) (b c : Wind) (p : X 3 × ℝ) :=
  (g (point s p.1 p.2)).bil
    (vel s p.1 p.2 f (b p.1)) (vel s p.1 p.2 f (c p.1))

/-- At an actual horizon this vanishes if either b or c is
the true angular velocity. -/
def cross (s : Side) (g : Met) (f : Profile) (b c : Wind) (n : X 3) :=
  test s g f b c (n, f n)

def diagonal (s : Side) (g : Met) (f h : Profile) (b c : Wind) (n : X 3) :=
  slopeAt (test s g f b c) (n, f n) (0, 1) (h n - f n)

def breeze (s : Side) (g : Met) (f h : Profile) (b c : Wind) (n : X 3) :=
  let r := h n
  let G := g (point s n r)
  G.bil (ray n) (vel s n r h (c n)) • b n +
    G.bil (vel s n r f (b n)) (ray n) • c n

variable {n : X 3} {s : Side} {g g' : Met} {f h : Profile} {b c : Wind}

theorem vel_sub (df : DifferentiableAt ℝ f n) (dh : DifferentiableAt ℝ h n)
    (v : X 3) (r : ℝ) :
    vel s n r h v - vel s n r f v =
      fderiv ℝ (h-f) n v • ray n := by
  simp [vel, ray, fderiv_sub dh df, ← X.cons_sub, ← X.cons_smul, sub_smul]

theorem test_sub (df : DifferentiableAt ℝ f n) (dh : DifferentiableAt ℝ h n) :
    cross s g h b c n - test s g f b c (n, h n) =
      fderiv ℝ (h-f) n (breeze s g f h b c n) := by
  have e (G : Mat 4) u v w z :
      G.bil u v - G.bil w z = G.bil (u-w) v + G.bil w (v-z) := by
    rw [Mat.bil_sub_left, Mat.bil_sub_right]; abel
  unfold cross test
  rw [e, vel_sub df dh, vel_sub df dh]
  simp [breeze, mul_comm]

/-- Mixed secant equation for two profiles f and h. We will apply this
with b, c the respective generator velocities.

Subtract zero from zero, changing the test inputs in three steps:
* The radius. Divided difference is `diagonal`; at a sphere this is
  `Drive.radial`, our nondegeneracy coefficient.
* Its gradient. This gives the `breeze` term.
* The metric; this gives the source (RHS below).
-/
theorem equation (df : DifferentiableAt ℝ f n) (dh : DifferentiableAt ℝ h n)
    (a : cross s g f b c n = 0) (d : cross s g' h b c n = 0) (t : ℝ)
    (nd : diagonal s g f h b c n ≠ 0) :
    let D := diagonal s g f h b c n
    let u := t • (h-f)
    u n + fderiv ℝ u n (D⁻¹ • breeze s g f h b c n) =
      -cross s (t • (g'-g)) h b c n / D := by
  intro D u
  have slope : (h n - f n) * D = test s g f b c (n, h n) := by
    unfold cross at a
    simpa [a] using! smul_slopeAt (test s g f b c) (n, f n) (0, 1) (h n - f n)
  have cst : cross s (t • (g'-g)) h b c n =
      t * (cross s g' h b c n - cross s g h b c n) := by
    simp [cross, test, Mat.sub_bil]
  unfold u
  rw [cst, d, ← sub_add_cancel (cross s g h b c n) (test s g f b c (n, h n)),
    test_sub df dh, ← slope, fderiv_const_smul (dh.sub df)]
  change D ≠ 0 at nd
  simp only [Pi.smul_apply, Pi.sub_apply, smul_apply, map_smul, smul_eq_mul]
  field_simp
  ring

theorem calmTan (h1 : ang n ⬝ᵥ b n = 0) (h2 : ang n ⬝ᵥ c n = 0) :
    ang n ⬝ᵥ breeze s g f h b c n = 0 := by
  simp [breeze, dotProduct_add, dotProduct_smul, h1, h2]

theorem swap (hs : Nice g) :
    cross s g f b c n = cross s g f c b n :=
  (hs.symm _).bil _ _

theorem cross_zero [Cut] (hg : Still g) (hn : n ≠ 0) :
    cross s g (shape g s) (wind s g) c n = 0 := by
  have e v : vel s n (shape g s n) (shape g s) v =
      Drive.T s (loc g s n) + span g s n v := by
    rw [spanD_apply s hn (soundShape hg s hn).reg]
    rfl
  unfold cross test
  rw [e, e]
  exact null_vel hg s hn (c n)

theorem test_flat (p : X 3 × ℝ) :
    test s g f 0 0 p = scaleNorm s g (point s p.1 p.2) := by
  simp [test, vel, scaleNorm]

theorem cross_flat :
    cross s g f 0 0 n = nullTest s g f n :=
  test_flat (n, f n)

theorem breeze_flat : breeze s g f h 0 0 n = 0 := by simp [breeze]

section
variable {k : ℕ∞} (s : Side) (hn : n ≠ 0) {r : ℝ}
    {F H : ❄ Profile} {G : ❄ Met} {B C : ❄ Wind}

include hn

theorem icePoint :
    Floe k (fun p : X 3 × ℝ => point s p.1 p.2) (n, r) :=
  let i := iceId k (n, r)
  iceCons (iceC s.sign) (i.snd.smul (i.fst.smooth (contDiffAt_ang hn)))

theorem iceVel (hf : Floe (k+1) F n) (hb : Floe k B n) :
    Floe k (fun p : X 3 × ℝ => vel s p.1 p.2 F (B p.1)) (n, r) := by
  have i := iceId k (n, r)
  have a : Floe (k+1) ang n := .fixed (contDiffAt_ang hn)
  exact ((iceC s.sign).smul (icePoint s hn)).add (iceCons (iceC 0)
    ((i.snd.smul (i.fst.chain (a.fderivJet.eval hb))).add
      (i.fst.chain ((hf.fderivJet.eval hb).smul (a.lower le_self_add)))))

theorem iceTest (hg : Floe k G (point s n r))
    (hf : Floe (k+1) F n) (hb : Floe k B n) (hc : Floe k C n) :
    Floe k (test s G F B C) (n, r) :=
  iceBil ((icePoint s hn).chain hg) (iceVel s hn hf hb) (iceVel s hn hf hc)

theorem iceDiagonal (hg : Floe (k+1) G (event s (@F noon) n))
    (hf : Floe (k+1+1) F n) (hh : Floe k H n) (e : @H noon n = @F noon n)
    (hb : Floe (k+1) B n) (hc : Floe (k+1) C n) :
    Floe k (diagonal s G F H B C) n := by
  have i := (hf.lower le_self_add).lower le_self_add
  have d := iceSlopeAt (iceTest s hn (r := @F noon n) hg hf hb hc) (0, 1)
  apply (((iceId k n).prodMk i).prodMk (hh.sub i)).chain
    (g := fun z => slopeAt (test s G F B C) z.1 (0, 1) z.2)
  simpa only [e, sub_self] using d

theorem iceBreeze (hg : Floe k G (event s (@H noon) n))
    (hf : Floe (k+1) F n) (hh : Floe (k+1) H n)
    (hb : Floe k B n) (hc : Floe k C n) :
    Floe k (breeze s G F H B C) n := by
  have i := (iceId k n).prodMk (hh.lower le_self_add)
  have m := i.chain ((icePoint s hn).chain hg)
  have j := iceCons (iceC (0:ℝ)) ((iceId k n).smooth (contDiffAt_ang hn))
  exact ((iceBil m j (i.chain (iceVel s hn hh hc))).smul hb).add
    ((iceBil m (i.chain (iceVel s hn hf hb)) j).smul hc)

end

theorem diagonal_flat (hg : Nice g) (hn : n ≠ 0) :
    diagonal s g Drive.round Drive.round 0 0 n = Drive.radial s g n := by
  rw [diagonal, sub_self, slopeAt_zero]
  have rg := hg.reg _ (event_ne_zero s Drive.round n)
  have c := (iceTest (k := 12) s hn (r := Drive.round n) (F := Drive.round) (B := 0)
    (C := 0) (Floe.fixed rg) (iceC _) (iceC _) (iceC _)).reg
  apply (DifferentiableAt.along_line (c.differentiableAt (by decide)) (0, 1)).unique
  apply (DifferentiableAt.along_line ((norm_reg rg s).differentiableAt (by decide))
    (X.cons 0 (ang n))).congr_of_eventuallyEq
  filter_upwards with a
  rw [test_flat]
  congr 1
  simp [point, event, ← X.cons_smul, ← X.cons_add, add_smul]

end Mixed

/-! ## Display at the actual horizon -/

@[expose] public section

abbrev display (s : Side) (g : Met) := face s g (shape g s)

/-- Stationary neighborhood, for continuity. -/
structure Vista [Cut] (A : ℋ Met) (g : Met) : Prop where
  ref : Still g
  still : Ev (Still A)
  geo : Frost 12 A g
  hor (s : Side) : Frost 12 (shape A s) (shape g s)

/-- Stationary secant at a round background. -/
structure Chord [Cut] (g : Met) (A B : ℋ Met) (t : ℋ ℝ) (h : Met) : Prop where
  base : Base g
  round (s : Side) : shape g s = Drive.round
  a : Vista A g
  b : Vista B g
  nice : Nice h
  geo : Frost 12 (t⁻¹ • (B-A)) h
  cv : Cv t 0
  ne : Ev (t ≠ 0)
end

variable [Cut] {A B : ℋ Met} {g h : Met} {t : ℋ ℝ}

namespace Vista
variable (a : Vista A g) (s : Side)
include a

private theorem probe {n : X 3} (hn : n ≠ 0) :
    Probe 11 s (fun _ => snow A g) (fun _ => snow (shape A s) (shape g s)) n :=
  ⟨soundShape a.ref s hn,
    (iceId _ _).snd.chain (g := snow (shape A s) (shape g s)) (a.hor s _ hn),
    (iceId _ _).snd.chain (g := snow A g) (a.geo _ (event_ne_zero _ _ _))⟩

public theorem face : Frost 11 (display s A) (display s g) :=
  fun n hn => ((iceC (0:ℝ)).prodMk (iceId _ n)).chain (a.probe s hn).iceFace

public theorem wind : Frost 11 (wind s A) (wind s g) :=
  fun n hn => ((iceC (0:ℝ)).prodMk (iceId _ n)).chain (a.probe s hn).iceTurn

public theorem gram : Frost 11 (gram s A (shape A s)) (gram s g (shape g s)) :=
  fun n hn => ((iceC (0:ℝ)).prodMk (iceId _ n)).chain (a.probe s hn).iceGram

end Vista

open Mixed

namespace Chord
variable (p : Chord g A B t h) (s : Side)
include p

private theorem frost_wind {M : ℋ Met} (m : Vista M g) :
    Frost 11 (wind s M) 0 := by
  intro x₀ n x c
  apply (m.wind s _ n _ c).congr (by evt []; exact .rfl)
  filter_upwards [eventually_ne_nhds n] with _ ne
  rw [wind, p.round, turnRound p.base s ne]
  rfl

private theorem frost_hor {M : ℋ Met} (m : Vista M g) :
    Frost 12 (shape M s) Drive.round := by rw [← p.round s]; exact m.hor s

public theorem height_secant :
    Frost 10 (t⁻¹ • (shape B s - shape A s)) (height s g h) := by
  let D : ℋ Profile := diagonal s A (shape A s) (shape B s) (wind s A) (wind s B)
  let V : ℋ Wind := breeze s A (shape A s) (shape B s) (wind s A) (wind s B)
  let R : ℋ Profile := Mixed.cross s (t⁻¹ • (B-A)) (shape B s) (wind s A) (wind s B)
  have coeff {x₀ : X 3} (n : x₀ ≠ 0) {x : ℋ (X 3)} (cx : Cv x x₀) :
      CvJet 10 D x (Drive.radial s g) x₀ ∧ CvJet 10 V x 0 x₀ ∧
      CvJet 10 R x (nullTest s h Drive.round) x₀ := by
    have a : Floe 12 (snow (shape A s) Drive.round) x₀ := p.frost_hor s p.a _ n
    have b : Floe 12 (snow (shape B s) Drive.round) x₀ := p.frost_hor s p.b _ n
    have c : Floe 11 (snow (wind s A) 0) x₀ := p.frost_wind s p.a _ n
    have d : Floe 11 (snow (wind s B) 0) x₀ := p.frost_wind s p.b _ n
    have m : Floe 12 (snow A g) (event s Drive.round x₀) := p.a.geo _ (event_ne_zero _ _ _)
    have l : Floe 12 (snow (t⁻¹ • (B-A)) h) (event s Drive.round x₀) :=
      p.geo _ (event_ne_zero _ _ _)
    refine ⟨?_, ?_, ?_⟩
    · have e := iceDiagonal (k := 10) s n (m.lower (by decide)) a (b.lower (by decide)) rfl c d _ cx
      refine e.congr (by evt []; exact .rfl) ?_
      filter_upwards [eventually_ne_nhds n] with y ny
      exact (diagonal_flat p.base.toNice ny).symm
    · have e := iceBreeze (k := 11) s n (m.lower (by decide)) a b c d _ cx
      refine (e.lower (by decide)).congr (by evt []; exact .rfl) ?_
      filter_upwards with y
      exact breeze_flat.symm
    · have e := ((iceId 11 x₀).prodMk (b.lower (by decide))).chain
        (iceTest s n (l.lower (by decide)) b c d) _ cx
      refine (e.lower (by decide)).congr (by evt []; exact .rfl) ?_
      filter_upwards with y
      exact cross_flat.symm
  -- Apply transport inversion with these coefficients.
  apply whisper (k := 10) (fun x => (D x)⁻¹ • V x) (fun x => -R x / D x)
  · evt [p.b.still, p.a.still] with b a
    exact fun x n => contDiffAt_const.smul
      (((shape_reg b s n).sub (shape_reg a s n)).of_le (by decide))
  · exact fun _ n => (height_reg p.base p.nice s n).of_le (by decide)
  · intro x₀ n x cx
    obtain ⟨d, v, -⟩ := coeff n cx
    simpa [Function.comp_def] using! ((d.smooth (g₀ := Inv.inv)
      (contDiffAt_id.inv (p.base.radial s _ n))).smul v)
  · intro x₀ n x cx
    obtain ⟨d, -, r⟩ := coeff n cx
    unfold height
    simp only [div_eq_mul_inv]
    exact r.neg.mul (d.smooth (g₀ := Inv.inv) (contDiffAt_id.inv (p.base.radial s _ n)))
  · intro x₀ n x cx
    have nd := (coeff n cx).1.val.ev
      (eventually_ne_nhds (p.base.radial s _ n))
    evt [nd, cx.ev (eventually_ne_nhds n), p.a.still, p.b.still] with nd nx a b
    have m := soundShape a s nx
    have k := soundShape b s nx
    refine ⟨?_, equation m.reg k.reg (cross_zero a nx)
      ((swap b.toNice).trans (cross_zero b nx)) _ nd⟩
    rw [dotProduct_smul, calmTan m.turns.tan k.turns.tan, smul_zero]

public theorem display_secant :
    Frost 8 (t⁻¹ • (display s B - display s A)) (out g h s) ∧
    ∃ q, Frost 8 (t⁻¹ • (gram s B (shape B s) - gram s A (shape A s))) q :=
  secant p.base
    (fun _ n _ c => (p.a.geo _ n _ c).lower (by decide))
    (fun _ n _ c => (p.frost_hor s p.a _ n _ c).lower (by decide))
    (fun _ n _ c => (p.geo _ n _ c).lower (by decide))
    (p.height_secant s) p.cv p.ne

end Chord

public theorem vista_const (w : Still g) : Vista g g where
  ref := w
  still := by evt []; exact w
  geo := fun _ n _ c => CvJet.fixed (w.reg _ n) c
  hor s := fun _ n _ c => CvJet.fixed ((shape_reg w s n).of_le (by decide)) c

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Cycle.Section
