module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Score
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Tune -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Chorus.ParaAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.CuspBounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondUniform -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Polynomial -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAlgebra

-- internal

/-!
# Choosing the slot prescription [V F4–5]

The active Kit parameters (drive, initial slots and slate) are not
assumed to arise from any actual play on-shell. Slots solve their ODEs
even off-shell and are compatible with any given actual solution. The
result `tune` includes the high-regularity properties of the cusp
needed in the para-wave argument.

Here we finish by checking the song and para
bounds.

To interface the arbitrary (including infinite dimensional)
parameter spaces to the symbolic estimates, we test along lines.
On a test line we use an affine line of profiles: their supports
are jointly compactly contained off the axis. Quantitatively we
have uniform bounds above and below for distance from the origin.

First we bound the static cusp, a primitive used with formal,
independent readouts as parameters so as not to charge spatial
derivatives to the slots paths (`song_poly`).

We then turn to para suppression on the off-shell path.
A test along a line yields a family of slot solutions, jointly
regular, in a germ about the desired time. As long as a candidate
linear operator "hears" the family, i.e. is moderately regular
with the needed agreement near the focus, we can feed it to
`Source.Chorus` and obtain the full spatial PS gain with regular
dependence and controlled losses. This does not require that
the metric solves the equations.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug

set_option autoImplicit false
set_option synthInstance.maxSize 512
open scoped Accelerate

noncomputable section

-- begin internal

namespace Tune

open Source ER Cyl Filter Topology Set Scale Ode.Polynomial

variable {c : Config} {g : Game c} {K : Scale} {a r : ℋ ℝ} {p : ℋ (Play c)}

/-! ## Microphone schedule along a line -/

def band (u : ℝ → Feed ℝ) :=
  tsupport (u 0).profile ∪ tsupport (u 1).profile

/-- A microphone schedule along an affine line through a nearby input. -/
structure Vocal (g : Game c) (K : Scale) (p : ℋ (Play c)) (a : ℋ ℝ)
    (f : ℋ (ℝ → g.Mic)) (r : ℋ ℝ) : Prop extends g.Valid K p a, Thread K 0 f r

namespace Vocal
open scoped Price

variable {f : ℋ (ℝ → g.Mic)} (h : Vocal g K p a f r)

local notation "u" => fun x => g.feed p (f x)

include h

lemma rate_poly : K.PolyAt ⊤ (fun y => (u y).rates) r :=
  h.post h.feed_rates

lemma profile_poly [c.Ready] (x : ℋ (X 3)) :
    K.PolyAt (3 * c.r : ℕ∞) (fun y => (u y.1).profile y.2) (r, x) :=
  h.joint (h.feed_profile (by costs c []) x)

lemma tight : Ev (Tight (band u)) :=
  h.feed_reg.mono fun hr => (hr _).profile.tight.union (hr _).profile.tight

lemma support : Ev (∀ y, tsupport (u y).profile ⊆ band u) := by
  evt [h.affine] with hf
  intro y
  let z := (u 0).profile
  let w := (u 1).profile
  have e : (u y).profile = z + y • (w - z) := by
    simp only [hf y]
    let b := ((f 0).send g.move).profile
    let d := ((f 1).send g.move).profile
    change p.profile + (b + y • (d - b)) =
      (p.profile + b) + y • ((p.profile + d) - (p.profile + b))
    rw [add_sub_add_left_eq_sub, ← add_assoc]
  rw [e]
  apply (tsupport_add z _).trans
  refine union_subset subset_union_left ?_
  refine (tsupport_smul_subset_right (fun _ => y) (w - z)).trans ?_
  exact (tsupport_sub w z).trans (union_comm ..).subset

lemma mic : K.Negl (f r) :=
  negl_sub_origin.mp h.near

lemma close : Ev (|(u r).rates.s - c.r| < 2) := by
  obtain ⟨v, hv, hg, he⟩ := h.cv_rates h.mic
  exact hv.ev (Rates.window hg.pos (by price only [he]))

lemma cue [c.Ready] : Ev (Cue (3 * c.r) (fun y _ => (u y).profile) r) := by
  have hr : Ev (∀ x, CAt (3 * c.r) (fun y => (u y.1).profile y.2) (r, x)) := by
    refine Ev.forall_dep.mpr fun x => ?_
    norm_cast
    exact (h.profile_poly x).reg _ (by simp)
  evt [hr, h.support, h.tight] with hr hs ht
  exact Cue.mk_const _ ht (.of_forall hs) hr

variable {G : Gauge} {y : ℋ (X 3)}

lemma safe (hy : Ev (y ∈ band u)) : G.Safe {x | x ≠ 0} y :=
  let ⟨_, _, hb, _, bound⟩ := h.feed_bounds
  (Gauge.Safe.of_compact hb.compact (by
    evt [hy, bound]
    exact union_subset (bound _).support (bound _).support hy)).mono (fun _ hx => hb.off _ hx)

lemma safe_norm (hy : Ev (y ∈ band u)) : G.Safe (Ioi 0) ‖y‖ :=
  (h.safe hy).map continuous_norm.continuousOn (fun _ hx => norm_pos_iff.mpr hx)

lemma level : StageLevel G c (u r).rates g.s.L (band u) :=
  let ⟨_, hv, hg, _⟩ := h.cv_rates h.mic
  { good := h.good_rates h.mic
    limited := (hv.safe univ_mem).dom
    speed := ((hv.post (continuousAt_apply ..)).safe (Ioi_mem_nhds hg.pos)).dom_one_left
    pos := .all h.valid.pos
    step := (Gauge.Safe.const (mem_Ioi.mpr h.valid.pos)).dom_one_left
    tight := h.tight
    limited_box := fun _ hy => (h.safe hy).dom
    off := fun _ hy => (h.safe_norm hy).dom_one_left }

end Vocal

/-! ## Static song bounds with formal slots and metric -/

lemma elim_ones {ι κ : Type} :
    Sum.elim (fun _ : ι => (1 : ℝ)) (fun _ : κ => 1) = fun _ => 1 :=
  Sum.elim_const_const _

lemma song_poly [c.Ready] (h : g.Valid K p a) {t : ℋ ℝ} (ht : Ev (t ∈ g.I a))
    {x : ℋ (X 3)} (hx : K.Modt x) :
    K.PolyAt (9 * c.r / 10 : ℕ) (g.song p) ((0, p.slots t, p.G (X.cons t focus), t), x) := by
  let k := 9 * c.r / 10 + 1
  obtain ⟨_, hz, hz'⟩ := h.slots t
  obtain ⟨_, hb, hb'⟩ := h.metric _ (.all (h.valid.ray t))
  refine Thread.test ?_ fun f hf => poly_of_boost fun r hr L hl => ?_
  · exact .prodMk (.prodMk .zero (.prodMk (.of_cv hz) (.prodMk (.of_cv hb) (h.time_modt ht)))) hx
  have hf := hf.move hr
  have hv : Vocal g K p a (fun y => (f y).1.1) r := ⟨h, hf.fst.fst⟩
  have hp := hf.poly.lower (show (k : ℕ∞) ≤ ⊤ from le_top)
  have hd : Ev ((k : ℝ) + 1 ≤ m (g.feed p (f r).1.1).rates) := by
    evt [hv.close, hv.good_rates hv.mic] with hc hg
    unfold k
    costs c [hc, hg.m_bounds]
  have hq : (k : ℕ∞) + c.W ≤ 3 * c.r := by unfold k; costs c []
  have hz := cv_transfer hz hf.near.fst.snd.fst
  have hb := cv_transfer hb hf.near.fst.snd.snd.fst
  refine sym_cusp zero_lt_one hv.level hd
    ((hz.post continuousAt_fst.fst).safe hz'.eventually)
    (hb.safe (Game.open_temporal.mem_nhds hb'))
    (hv.cue.mono fun hc => hc.lower hq)
    (hv.support.mono fun hs => .of_forall fun y _ => hs y)
    (poly_sym hl hp.fst.snd.snd.fst)
    (poly_sym hl hp.fst.snd.fst)
    (poly_sym hl (hv.rate_poly.lower le_top))
    (poly_sym hl hp.fst.snd.snd.snd).drift
    (poly_sym hl hp.snd).drift
    (fun _ y => ?_)
  rw [elim_ones]
  exact poly_sym hl ((hv.profile_poly y).lower hq)

/-! ## Para bounds -/

abbrev Coeff := Wave.LinearEq IdS

def listen (q : Play c) (A : Coeff) : Chorus c where
  toConductor := voices q
  A := A
  profiles := fun _ => q.profile

lemma ps_eq (q : Play c) (A : Coeff) (S : Torus.ConeCover 3) (b : ℕ) (t : ℝ) :
    (listen q A).PS false q.L S b t = q.PS (.para S b) A t := by
  have he : (listen q A).field false q.L = q.cusp :=
    funext fun x => one_smul ℝ (q.cusp x)
  rw [Chorus.PS, he]
  rfl

lemma meets {q : Play c} {A : Coeff} {s : ℝ}
    (ha : A =ᶠ[𝓝 (X.cons s focus)] q.fundamental) : (voices q).Matches A s :=
  let he : Wave.slice A s =ᶠ[𝓝 focus] Wave.slice q.fundamental s :=
    (X.continuous_cons.comp (continuous_const.prodMk continuous_id)).continuousAt.eventually ha
  funext fun _ => pds_congr _ he

variable [c.Ready] {t s : ℋ ℝ}

lemma ceiling : (high c : ℝ) ≤ c.r + 20000 := by costs c []

variable (h : g.Valid K p a)

include h
local notation "T" => g.trial p (assign g p a)

section

variable {A : ℋ (g.Kit → Coeff)} {f : ℋ (ℝ → g.Kit)}
    (hA : g.Hears K p a (assign g p a) A) (ht : Ev (t ∈ g.I a))
    (hf : Thread K (g.kit p a) f r) (hs : K.Negl (s - t))

include hA ht hf hs

lemma exactness :
    Ev (∀ᶠ y in 𝓝 (r, s),
      (voices (T (f y.1))).Plays y.2 ∧
      (voices (T (f y.1))).Matches (A (f y.1)) y.2 ∧
      Torus.Per (Wave.slice (A (f y.1)) y.2)) := by
  refine monad_nhds (K := K) fun x hx => ?_
  have hu := (hf.move hx.fst).near
  have hs := hx.snd.trans hs
  exact (plays h ht hu hs).and
    ((hA.per t ht _ hu _ hs).mono fun h => ⟨meets h.2, h.1⟩)

/-- Estimates for Chorus, on a line at a nearby parameter and time. -/
lemma observe :
    let bandplay : ℋ (ℝ → Chorus c) := fun y => listen (T (f y)) (A (f y))
    Ev (Chorus.Score false g.s.L bandplay r s) ∧
    ∀ L : Scale, L.Bd 0 K.val → Chorus.Bounds L.g false g.s.L bandplay r s
      (band (fun y => (T (f y)).feed)) (fun _ => 1) ⊤ 1 1 := by
  intro bandplay
  -- Profile/speed and readouts along this test
  have hv : Vocal g K p a (fun x => (f x).1) r := ⟨h, hf.fst⟩
  let k := 5 * c.D
  have ht' := Negl.prodMk (Negl.refl (x := r)) hs
  have slot : K.PolyAt k (fun y => (T (f y.1)).slots y.2) (r, s) :=
    (hf.joint (((strum h).poly_slots t ht).lower (by unfold k; costs c []))).transfer ht'
  have meter : K.PolyAt k (fun y => (voices (T (f y.1))).metric y.2) (r, s) :=
    (hf.joint (((strum h).poly_G_ray ht).lower (by unfold k; costs c []))).transfer ht'
  have coeff (x : ℋ (X 3)) : K.PolyAt k (fun y => A (f y.1) y.2) (r, X.cons s x) :=
    let ha := hA.poly (X.cons t x) (by simpa using ht)
    (hf.joint (ha.lower (by unfold k; costs c []))).transfer (.prodMk .refl (negl_cons hs x))
  -- Qualitative hypotheses
  have score : Ev (Chorus.Score false g.s.L bandplay r s) := by
    have hc : Ev (∀ x, CAt k (fun y => A (f y.1) y.2) (r, X.cons s x)) :=
      Ev.forall_dep.mpr fun x => (coeff x).reg _ le_rfl
    evt [hv.close, hv.cue, hv.rate_poly.reg (3 * c.r) le_top,
      exactness h hA ht hf hs, slot.reg k le_rfl, meter.reg k le_rfl, hc]
      with hl hq hr he hs hm hc
    exact
      { close := hl
        clock := h.valid.pos
        exactness := he
        cue := hq
        rate := by exact_mod_cast hr
        slots := by exact_mod_cast hs
        amp := contDiffAt_const
        metric := by exact_mod_cast hm
        coeff := by exact_mod_cast hc }
  -- Quantitative hypotheses
  refine ⟨score, fun L hl => ?_⟩
  obtain ⟨_, hz, hz'⟩ := (strum h).cv_pose ht hf.near hs
  obtain ⟨_, hb, hb'⟩ := (strum h).cv_G_ray ht hf.near hs
  exact
    { score := score
      clock := .const _
      pose := hz.safe hz'.eventually
      temporal := hb.safe (Game.open_temporal.mem_nhds hb')
      rate := poly_sym hl (hv.rate_poly.lower le_top)
      tight := hv.tight
      support := hv.support.mono fun hs => .of_forall fun y _ => hs y
      size := fun _ hy => (hv.safe hy).dom
      off := fun _ hy => (hv.safe_norm hy).dom_of_continuousOn
        (continuousOn_id.inv₀ fun _ hy => (mem_Ioi.mp hy).ne')
      profile := fun _ y => by rw [elim_ones]; exact poly_sym hl (hv.profile_poly y)
      slots := by rw [elim_ones]; norm_cast; exact poly_sym hl slot
      amp := by rw [elim_ones]; exact .const (.const _)
      metric := by rw [elim_ones]; norm_cast; exact poly_sym hl meter
      coeff := fun y => by rw [elim_ones]; norm_cast; exact poly_sym hl (coeff y) }

lemma ship {b : ℋ ℕ} (hb : K.Modt ((2 : ℝ) ^ b)) :
    K.PolyAt 33 (fun x => (Wave.Acc IdS).pack (high c)
      ((T (f x.1)).PS (.para g.s.cover b) (A (f x.1)) x.2)) (r, s) := by
  simp_rw [← ps_eq]
  refine poly_of_boost fun z hz L hl => ?_
  have hc (n) : L.g.Dom ((Wave.Mode.para g.s.cover b).cost n) 1 :=
    boost hl ((Modt.of_cv (cv_const (a := g.s.cover.cost n))).mul hb)
  have record := observe h hA ht (hf.move hz.fst) (hz.snd.trans hs)
  have hsym := (record.2 L hl).sym hc ceiling
  simp only [mul_one, elim_ones] at hsym
  exact hsym.lower (by decide)

end

theorem tune : g.Tune K p a (assign g p a) where
  toRiff := strum h
  song _ ht _ hx := song_poly h ht hx
  PS {A} hA {b} hb t ht := by
    constructor
    · intro u hu s hs
      have hf : Thread K (g.kit p a) (fun _ => u) 0 := .const h.modt_kit hu
      evt [(observe h hA ht hf hs).1] with score
      rw [← ps_eq]
      exact score.has _ _ ceiling
    · have hm := h.modt_kit.prodMk (h.time_modt ht)
      refine Thread.test hm fun f hf => ?_
      have i : K.PolyAt 33 (fun y : ℝ => y) 0 := .id .zero
      have hi := i.prodMk (hf.poly.snd.lower le_top)
      exact hi.thenPost (ship h hA ht hf.fst hf.near.snd hb) (by decide)

end Tune

-- end internal

variable {c : Source.Config} [c.Ready] {K : Scale}
    {s : Stage} {p : ℋ (Play c)} {g : Game c} {a : ℋ ℝ}

/-- Compactness for the first two pose derivatives on the poly base. -/
public theorem PolyBase.pose_derivs (h : PolyBase K s p) {t : ℋ ℝ} {r : ℝ} (ht : Cv t r) :
    ∃ z, Cv (deriv p.pose t, deriv (deriv p.pose) t) z := /-impl-/
  Tune.pose_bounds h ht

public theorem Game.Valid.tune (h : g.Valid K p a) : ∃ F, g.Tune K p a F := /-impl-/
  ⟨_, StableAttractors.Aug.Tune.tune h⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug
