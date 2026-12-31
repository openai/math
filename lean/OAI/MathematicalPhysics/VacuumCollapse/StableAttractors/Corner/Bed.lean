module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Corner.Project
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Corner.Coda
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Corner.Pairing
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Corner.CornerPinion

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Corner

set_option autoImplicit false

@[expose] public section
noncomputable section

/-!
# Pipeline: building corner expansions

* Quiet pair at all orders: `Rest.scene`.
* Lifting radiation data: ability to tune the outer amplitude.
* Applying the outgoing correction to an inner column (uses Coda).
* Main routines of the corner API: pipeline based on three solvers
  (`Drive`); assuming their contract (`Sound`), we deliver algorithms
  preparing an outer row, finishing an inner column and rephasing a row.
* Leading wave construction: start from incoming radiation, fill inner
  column, determine outgoing radiation (uses Pairing).

Definitions in Spec and internal refinement of the invariant in Stage.
See Builder (API), Engine (implementing the solvers).
-/

open Veil Focus Focus.Rows
open ER (IdS)
open scoped Accelerate

variable {h : Hub} {K : Scale} {f g : Face} {n m : ℕ} {z : Tick} {i : Tone}
  {c d : ℋ Coil} {B : Branch}

/-! ## The quiet expansion

`rest`: no singular correction or amplitude anywhere. Bulk and ports
give the base solution, and we simply continue the base phase to
the inner face using its outer terms (polar Taylor).
-/

theorem Plain.term_star {w : W} (p : Plain h f n w) :
    term h f n (star w) = star (term h f n w) :=
  p.term_clm Complex.conjCLE.toContinuousLinearMap

open ER in
theorem pencil_eik {R : Type*} [CommRing R] [Algebra ℚ R]
    (D : Four (R → R)) (ds : Four R) (δ : R → R) (p : R) (port : Ports R)
    (G : Ten R) (q : Four R) (A : Ten R) :
    (pencil D ds δ p port G q A).eik = Raw.quad (Raw.adj G) q := rfl

namespace Rest
open scoped Price

open Coil

def block (h : Hub) (B : Branch) := term h .outer 0 (h.phase B)
def phase (h : Hub) (B : Branch) (n : ℕ) := Face.inner.showTerm (block h B n)

variable (hh : h.Good) (B : Branch)

theorem coef_inner (i : Tone) :
    coef i ((rest h).chi .inner B) =
      if i.δ = false ∧ i.k = 0 then phase h B i.n else 0 := rfl

theorem real_const {S : Set Pt} (u : Pt → ℝ) : RealTone S (Face.const u) i :=
  (Calm.one (i := 0) rfl rfl u).truth i le_rfl

theorem base_const (u : Pt → ℝ) (t : i.n = 0) (x : Pt) :
    coef i (Face.const u) x = if i.δ then 0 else (u x : ℂ) := by
  rw [Face.const, coef_C]
  split
  · rename_i e; subst i; rfl
  · rename_i e; rw [ite_eq_left (zero_tickδ t e)]; rfl

include hh

theorem outer {G : Gauge} : PH G h .outer 0 (h.phase B) := (hh.phase_series B).ph

theorem inner {G : Gauge} (n : ℕ) :
    Series G h .inner n (phase h B n) (single 0 (block h B n)) :=
  ((outer hh B).allowed n).swap.series hh

theorem phase_rim : Set.EqOn (phase h B 0) (fun _ => -B.sgn) (Face.inner.rim h) := by
  intro x hx
  exact (Face.showTerm_germ hx).eq_of_nhds.trans
    ((hh.phase_head B).top (Face.cone hx))

theorem phase_star (n : ℕ) (x : Pt) :
    star (phase h B n x) = phase h B n x := by
  have a : star (h.phase B) = h.phase B := by funext; simp [Hub.phase]
  have t := (hh.phase_head B).plain.term_star
  rw [a] at t
  have b : star (block h B n x) = block h B n x := congrFun (congrFun t.symm n) x
  simp only [phase, Face.showTerm, star_smul, star_trivial, b]

theorem sparse (e : m % 4 ≠ 0) : block h B m = 0 :=
  Ev.const_iff.mp (((outer (G := ordinary) hh B).allowed m).parity (Ne.symm e))

theorem scale (m : ℕ) {a : ℝ} (ha : 0 < a) (x : Pt) :
    block h B m (dilate (a^4) x) = a^m • block h B m x := by
  by_cases e : m % 4 = 0
  case neg => simp [sparse hh B e]
  have p := pow_pos ha 4
  rw [block, (hh.phase_series B).std.term_eq, thin, ite_eq_left e, Sky.block]
  by_cases hx : x ∈ h.cone
  · rw [chop_mem hx, chop_mem ((Hub.dilate_cone p).2 hx)]
    simp only [Face.outer_bd, rad_dilate p.le, hat_dilate p, mul_pow, ← pow_mul,
      show 4*(m/4) = m by omega, mul_smul]
  · simp [chop, Hub.dilate_cone p, hx]

theorem cell_inner (k : ℤ) (δ : Bool) :
    cell n k δ ((rest h).chi .inner B) =
      if δ = false ∧ k = 0 then phase h B n else 0 := by
  rcases scheduled n k δ with ⟨i, rfl, rfl, rfl⟩ | bad
  · rw [cell_self, coef_inner]
  · rw [cell_nil bad]
    split
    · rename_i e
      have hn : n % 4 ≠ 0 := fun h => bad (by unfold Tone.Admits; omega)
      funext x; simp [phase, sparse hh B hn, Face.showTerm]
    · rfl

theorem joint {a : ℝ} (ha : 0 < a) (n m : ℕ) (k : ℤ) (δ : Bool) :
    Joint h a n m (cell n k δ ((rest h).chi .outer B))
      (cell m k δ ((rest h).chi .inner B)) := by
  rw [cell_inner hh]
  have e : cell n k δ ((rest h).chi .outer B) =
      if n = 0 ∧ k = 0 ∧ δ = false then h.phase B else 0 :=
    cellOne 0 (h.phase B)
  rw [e]
  by_cases s : δ = false ∧ k = 0
  · rw [ite_eq_left s]
    have t := (inner hh B m).std
    split
    · rename_i r; obtain ⟨rfl, -⟩ := r
      refine ⟨(hh.phase_head B).plain, t.plain, fun x => ?_⟩
      rw [t.term_eq, single, ite_eq_left rfl, pow_zero, one_smul]
      exact scale hh B m ha x
    · rename_i r
      have ne : n ≠ 0 := fun p => r ⟨p, s.2, s.1⟩
      exact .mk_zero .zero t.plain (by rw [term_zero]; rfl)
        (by rw [t.term_eq, single, ite_eq_right ne])
  · rw [ite_eq_right s, ite_eq_right (fun t => s t.2.symm)]
    exact .zero

theorem bg (i : Tone) : Background h K (rest h) i where
  slot l := Ev.all ⟨real_const _, fun k _ _ => congrFun (rest_fast k _) _⟩
  regular l := by
    simp only [Coil.rest, Face.const, coef_C]
    split
    · exact hh.back_reg l
    · exact .zero
  base l t := Ev.all fun x _ => base_const _ t x

theorem honest (f : Face) (i : Tone) : Honest h f i (rest h) := by
  intro l
  evt []
  cases l with
  | chi B =>
    cases f
    · exact real_const _
    · intro x _
      change coef i.opp ((rest h).chi .inner B) x = star (coef i ((rest h).chi .inner B) x)
      have hc : (i.opp.δ = false ∧ i.opp.k = 0) = (i.δ = false ∧ i.k = 0) := by simp
      simp only [coef_inner, hc, Tone.n_opp]
      by_cases hi : i.δ = false ∧ i.k = 0 <;> simp [hi, phase_star hh]
  | _ => cases f <;> exact fun _ _ => (star_zero ℂ).symm

theorem chi (f : Face) (i : Tone) :
    Stamp h K f (.chi B) i (coef i ((rest h).chi f B)) := by
  constructor
  · apply Imprint.chi
    cases f
    · simp only [Coil.chi, Coil.rest, Face.const, coef_C]
      split
      · rename_i e; subst i; exact outer hh B
      · exact .zero
    · rw [coef_inner]; split
      · exact (inner hh B _).ph
      · exact .zero
  intro S r a
  evt []
  cases a with
  | mute k => exact fun x _ => congrFun (rest_fast k _) x
  | outer t => exact fun x _ => base_const (h.chi B) t x
  | inner e =>
    subst i
    simpa [coef_inner] using phase_rim hh B

theorem layout : Layout h K Span.total (rest h) where
  bg i _ := bg hh i
  stamps f i _ l := by
    cases l with
    | chi B => exact chi hh B f i
    | _ =>
      cases f <;>
        exact ⟨.zero, fun s => by cases s <;> exact Ev.all fun _ => rfl⟩
  seam n m δ _ _ k l := Ev.all (by
    intro _
    cases l with
    | chi B => exact joint hh B (step_pos K) ..
    | _ =>
      change Joint _ _ _ _ (cell _ _ _ 0) (cell _ _ _ 0)
      simp only [cell, coef_zero, ite_self]
      exact .zero)

/-! The outer equations by embedding the static plate calculation.
Everything embeds by `C` at tone zero; here we *can* work with
a slightly modified pencil, because the amplitude is zero so
there is no dependence on the problematic power of the small
parameter (`Face.p`). -/

section embed
omit hh

theorem C_vec (i : Fin 4) (u : W) :
    f.vec i (C u) = C (Z f.radius i u) := by
  apply Rows.ext; intro j
  rw [coef_vec, coef_C, coef_C]
  split
  · rfl
  · exact Z_zero ..

theorem C_D (s : Fin 4) (u : W) :
    C ((Face.outer.plate h).brush.d s u) = Face.outer.D h s (C u) := by
  rw [Face.D_vec, Brush.d, C.map_add, map_sum, apply_ite C, C.map_zero]
  simp only [C_vec, C.map_mul]
  rfl

theorem C_ds (s : Fin 4) : C ((Face.outer.plate h).brush.ds s) = Face.outer.ds h s := by
  simp only [Brush.ds, Face.ds, map_sum, C.map_mul]; rfl

theorem slow (l : IdS) :
    C ((Face.outer.plate h).bgBulk l) = (rest h).slow .outer l :=
  (add_zero _).symm

/-- Ink pencil with that ratio and the circle derivative set to zero. -/
def clearInk (h : Hub) (χ : Sheet) : Pencil Sheet :=
  pencil (Face.outer.D h) (Face.outer.ds h) 0 0
    (Ports.scale Face.outer.scale (rest h).port)
    ((rest h).slow .outer) (axisQ (Face.outer.D h) (Face.outer.ds h) χ) 0

theorem embedded (h : Hub) (χ : W) :
    Pencil.map C ((Face.outer.plate h).ink χ) = clearInk h (C χ) := by
  let R := mapPoly (C : W →+* Sheet)
  let d := (Face.outer.plate h).brush
  have D (s : Fin 4) {u : Unit → W} {v : Sheet} (p : C (u ()) = v) :
      C (d.d s (u ())) = Face.outer.D h s v := p ▸ C_D s _
  funext
  exact pencil.polyrel R (fun _ => d.d) _ D (fun _ => d.ds) _ C_ds
    (fun _ => spinK 0) 0 (by
      intro u v _
      change C (spinK 0 (u ())) = 0
      simp [spinK])
    0 0 (R.zero 0)
    _ _ (Ports.scale.polyrel R (fun _ => d.scale) Face.outer.scale rfl
      (fun _ l => (Face.outer.plate h).bg (.port l)) _ (fun _ => rfl))
    (fun _ => (Face.outer.plate h).bgBulk) _ slow
    _ _ (axisQ.polyrel R (fun _ => d.d) (Face.outer.D h) D
      (fun _ => d.ds) (Face.outer.ds h) C_ds (fun _ => χ) _ rfl)
    0 0 (fun _ => R.zero _) _

theorem mapped_eik (χ : W) :
    Pencil.eik ((rest h).ink h .outer (C χ)) = C (Pencil.eik ((Face.outer.plate h).ink χ)) := by
  rw [Pencil.map_eik, embedded]
  simp only [Coil.ink, clearInk, pencil_eik]

theorem mapped_wave (χ : Sheet) (l : IdS) :
    Pencil.wave ((rest h).ink h .outer χ) l =
      C (Pencil.wave ((Face.outer.plate h).ink 0) l) := by
  rw [Pencil.map_wave, embedded]
  apply congrFun
  apply clear_pencil
  intro s
  simpa only [Brush.d_zero, C.map_zero] using (C_D (h := h) s 0).symm

end embed

theorem outerE (i : Tone) : Eik h .outer i (rest h) := fun B => by
  evt []
  change Set.EqOn (coef i (Pencil.eik ((rest h).ink h .outer (C (h.phase B))))) 0 h.punct
  rw [mapped_eik, coef_C]
  split
  · exact hh.static_eik B
  · exact fun _ _ => rfl

theorem outerW (i : Tone) : Wave h .outer i (rest h) := fun l => by
  evt []
  intro x hx
  change coef i (Pencil.wave ((rest h).ink h .outer ((rest h).mix h .outer)) l) x = 0
  rw [mapped_wave, coef_C]
  split
  · exact hh.static_wave 0 l hx
  · rfl

variable (K)
include K

theorem innerBlank (r : Read)
    (a : ∀ j : Tone, Ev (Blank h .outer j.n (coef j ((rest h).read h .outer r)))) (i : Tone) :
    Blank h .inner i.n (coef i ((rest h).read h .inner r)) := by
  funext n
  exact Ev.const_iff.mp
    ((layout (K := K) hh).pulled (i := i) (m := n) hh r trivial trivial fun j _ => a j)

theorem cast (f : Face) (z : Tick) : Cast h K f z (rest h) := (layout hh).cast trivial

theorem innerE (i : Tone) : Eik h .inner i (rest h) :=
  fun B => Ev.all (innerBlank K hh (.eik B)
    (fun j => (outerE hh j).blank hh (cast K hh _ _) B) i)

/-- Inner full wave equation by matching: apply `inactive` with negative
duty width (no active times). -/
theorem solved (i : Tone) : Solved h (rest h) i := by
  have p := Ev.const_iff.mp (cast K hh .inner i.tick).sharp
  have a : Active h (-1) i.tick (rest h) := fun _ _ _ => ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  have t (l : IdS) := innerBlank K hh (.wave l)
    (fun j => (outerW hh j).blank hh (cast K hh _ _) (fun k _ => outerE hh k) l) i
  have lo : SolvedBefore h i.tick (rest h) := fun j hj => solved j
  have q := inactive hh p a lo rfl (fun l n _ => congrFun (t l) n)
  intro l
  apply (inner_live_iff l).2
  intro x hx
  rw [dry_wave (fun _ _ _ => rfl)]
  exact q l x ⟨hx, by price⟩
termination_by i.tick.degree
decreasing_by exact Tick.strictMono_degree hj

/-- Works to all orders. -/
theorem scene : Scene h K Span.total (rest h) where
  toLayout := layout hh
  honest f i _ := honest hh f i
  eik
    | .outer, i, _ => outerE hh i
    | .inner, i, _ => innerE K hh i
  wave
    | .outer, i, _, _ => outerW hh i
    | .inner, i, _, _ => fun l => Ev.all (solved K hh i l)

end Rest

/-! ## Homogeneous wave adjustment

Following base rays, radiation can be tuned by a homogeneous amplitude
solution. `tune_open`: tune a completed outer row (as often as desired)
using real radiation. We need also the effect of complex tuning during an
inner column; below the basic properties concern complex tuning.
-/

/-- Complex radiation at a tick; `Tip.OK` additionally requires reality. -/
structure Tunable (h : Hub) (K : Scale) (z : Tick) (T : ℋ Tip) : Prop where
  good (i : Tone) : i.tick = z → Trace.OK h K (T i.k)
  mean (i : Tone) : i.tick = z → i.k = 0 → Ev (Set.EqOn (T i.k) 0 h.unit)

def chime (h : Hub) (B : Branch) (T : Tip) : Edit
  | .amp l => fun i => liftArray h B (T i.k) l
  | _ => 0

theorem tune_eq (c : Coil) (T : Tip) :
    c.tune h z B T = c.editFace z .outer (chime h B T) := rfl

variable {T : ℋ Tip}

theorem Tip.OK.tunable (q : Tip.OK h K z T) : Tunable h K z T where
  good := q.good
  mean i e k := by rw [k]; exact (q.mean i e k).mono fun p _ hx => p _ hx

theorem liftTip_vanish {u : Trace} {x : Pt} (e : u (h.label B x) = 0) :
    liftTip h B u x = 0 := by
  rw [liftTip_apply, e, map_zero]

theorem liftTip_congr {u v : Trace} (hh : h.Good) (e : Set.EqOn u v h.unit) :
    Set.EqOn (liftTip h B u) (liftTip h B v) h.punct := by
  intro x hx; rw [liftTip_apply, liftTip_apply, e (hh.label_unit B hx)]

/-- A lift is supported on the respective ray bundle. -/
theorem Tunable.shadow (q : Tunable h K z T) (hh : h.Good)
    (hi : i.tick = z) (B : Branch) {e : ℝ} (he : h.b < e) :
    Ev (∀ l, Set.EqOn (liftArray h B (T i.k) l) 0 (h.shadow B e)) := by
  evt [(q.good i hi).support _ he] with t
  intro l x hx
  have a : T i.k (h.label B x) = 0 :=
    by_contra fun n => hx.2 (t _ (hh.label_unit B hx.1) n)
  exact congrFun (liftTip_vanish a) l

theorem Tunable.graft (q : Tunable h K z T) (hh : h.Good) (B : Branch) :
    Graft h K .outer z (chime h B T) := by
  rintro i hi (l|l|l)
  · exact .zero
  · exact .zero
  refine ⟨⟨⟨(hh.lift_series B (q.good i hi).regular l).ph, ?_, fun e => by cases e⟩, ?_⟩,
    fun e => by cases e⟩
  · intro S s
    cases s with
    | fog e =>
      evt [q.shadow hh hi B e] with t
      exact (t l).mono Hub.fog_sub_shadow
  · intro k
    evt [q.mean i hi (not_not.mp k)] with a
    intro x hx
    exact congrFun (liftTip_vanish (show T i.k (h.label B x) = 0 from a (hh.label_unit B hx))) l

theorem Tunable.lift_ampZero (q : Tunable h K z T) (hh : h.Good)
    (hi : i.tick = z) (k : i.k ≠ 0) (B : Branch) :
    Ev (∀ l, Set.EqOn (Face.outer.ampOp h B i.k (liftArray h B (T i.k)) l) 0 h.punct) := by
  evt [Ev.forall_finite.mpr fun l => (hh.lift_series B (q.good i hi).regular l).ph.smooth]
    with smooth
  intro l x hx
  exact hh.amp_inj B k hx (hh.ampFlow B k smooth x hx) (hh.lift_flow B _ _ hx) l

namespace Stage
variable (p : Stage h K .outer z c) (q : Tunable h K z T) (B : Branch)
include p q

theorem tune : Stage h K .outer z (c.tune h z B T) := p.edit (q.graft p.good B)

/-- Tuning doesn't affect even the current outer wave residual. On the
beam use homogeneous propagation; elsewhere the tune vanishes locally. -/
theorem tune_wave (hi : i.tick = z) (l : IdS) :
    ReadsSame h .outer i c (c.tune h z B T) (.wave l) := by
  have m := p.move_edit (q.graft p.good B)
  by_cases k : i.k = 0
  · evt [m] with a
    exact (a.mean_still hi k editFace_keep (fun l => editFace_skips hi (.sing l)) l).1.eq
  evt [m, q.lift_ampZero p.good hi k B, q.shadow p.good hi B p.good.room] with a eq v
  intro x hx
  by_cases hx' : x ∈ Face.outer.beam h B
  · exact ((a.fast (B := B) (A := liftArray h B (T i.k)) hi k
      (fun l => editFace_skips hi (.amp l)) l).congr ((eq l).mono Face.beam_sub)).eq hx'
  · have xt : x ∈ h.shadow B (1/4) :=
      ⟨hx, fun hc => hx' (p.good.beam_of_label le_rfl hx hc)⟩
    have no : Swatch (h.shadow B (1/4)) h .outer i c (c.tune h z B T) 0 0 :=
      a.high hi k (fun _ h => h.1) p.good.open_shadow fun l =>
        (editFace_skips hi (.amp l)).congr (v l)
    exact (no.still l).1.eq xt

end Stage

/-- Changing amplitudes doesn't affect the eikonal equation. -/
theorem Eik.unchanged (p : Eik h f i c)
    (q : Ev (d.bulk = c.bulk ∧ d.sing f = c.sing f ∧ d.chi f = c.chi f)) :
    Eik h f i d := fun B => by
  evt [p B, q] with a e
  have eq : d.read h f (.eik B) = c.read h f (.eik B) := by
    have s : d.slow f = c.slow f := by unfold Coil.slow; rw [e.1, e.2.1]
    simp only [Coil.read, Coil.eik, Coil.ink, pencil_eik, s, e.2.2]
  rw [eq]
  exact a

theorem Eik.tune (p : Eik h .outer i c) : Eik h .outer i (c.tune h z B T) := by
  apply p.unchanged
  evt []
  rw [tune_eq]
  exact ⟨funext fun _ => Rows.ext fun _ => editFace_bg _,
    funext fun _ => Rows.ext fun _ => by simp [Coil.sing, editFace_fr, chime],
    funext fun _ => Rows.ext fun _ => by simp [Coil.chi, editFace_fr, chime]⟩

theorem Wave.tune (a : Wave h .outer i c) (p : Stage h K .outer z c)
    (q : Tunable h K z T) (hi : i.tick = z) : Wave h .outer i (c.tune h z B T) :=
  a.congr (p.tune_wave q B hi)

/-! The real projection of a tuning comes from projecting the tip.
Hence tuning an open coil with real data, in particular, remains
real (so constitutes its own projection). -/

def polishTip (T : Tip) : Tip :=
  fun k => shade (T k) (T (-k))

theorem Trace.OK.shade {u v : ℋ Trace} (a : Trace.OK h K u) (b : Trace.OK h K v) :
    Trace.OK h K (shade u v) where
  regular := .pi fun l => (a.regular.apply l).shade (b.regular.apply l)
  support e he := by
    evt [a.support e he, b.support e he] with p q
    intro y hy ne
    by_contra t
    have uz : u y = 0 := by_contra fun n => t (p y hy n)
    have vz : v y = 0 := by_contra fun n => t (q y hy n)
    apply ne
    change Corner.shade (u y) (v y) = 0
    rw [uz, vz, shade_zero]

theorem Tunable.polish (p : Tunable h K z T) : Tip.OK h K z (polishTip T) where
  good i hi := (p.good i hi).shade (by simpa using p.good i.opp (by simpa))
  real i _ := by
    evt []
    intro y _
    funext l
    simp only [polishTip, neg_neg]
    exact (shade_star _ _).symm
  mean i hi k := by
    evt [p.mean i hi k] with t
    rw [k] at t
    intro y hy
    change shade (T 0 y) (T (-0) y) = 0
    rw [neg_zero, t hy]
    exact shade_zero

theorem chime_glazed {U : ℋ Tip} (hc : Coil.Open h K c z) (hh : h.Good)
    (e : ∀ i : Tone, i.tick = z → Ev (Set.EqOn (U i.k) (polishTip T i.k) h.unit)) :
    Glazed h .outer z c (chime h B T) (chime h B U) := by
  refine .honest (fun i hi => hc.scene.honest .outer i hi.le) fun i hi l => ?_
  evt [e i hi] with e
  intro x hx
  cases l with
  | amp l =>
    change liftTip h B _ x l = shade (liftTip h B _ x l) (liftTip h B _ x l)
    rw [liftTip_congr hh e hx]
    rw [liftTip_apply, liftTip_apply, liftTip_apply, Tone.k_opp]
    let y := h.label B x
    change liftL h B x (shade (T i.k y) (T (-i.k) y)) l = _
    rw [shade, map_smul, map_add, liftL_star]
    rfl
  | _ => exact shade_zero.symm

theorem tune_open (hc : Coil.Open h K c z) (hh : h.Good) (hz : 0 < z.n)
    (B : Branch) (ht : Tip.OK h K z T) :
    Coil.Open h K (c.tune h z B T) z := by
  have p := hc.scene.outerStage hh hz
  have g : Glazed h .outer z c (chime h B T) (chime h B T) := by
    refine chime_glazed hc hh fun i hi => ?_
    evt [ht.real i hi] with t
    intro y hy
    funext l
    exact (shade_self (congrFun (t y hy) l)).symm
  refine (g.polish.close (p.tune ht.tunable B) ?_ ?_).spec
  · exact fun i hi => (hc.scene.eik .outer i hi.le).tune
  · intro i hi n
    have k := n.resolve_right (by decide)
    exact (hc.scene.wave .outer i hi.le (.inl k)).tune p ht.tunable hi

theorem tune_mean (p : Stage h K .outer z c) (q : Tunable h K z T) (B : Branch)
    (a : Coil.Mean h c z) : Coil.Mean h (c.tune h z B T) z := by
  intro i hi k
  exact Wave.tune (a i hi k) p q hi

/-! ## Emitting an outgoing adjustment

Apply Coda after the preliminary inner wave solve. It returns a
solution of the full inner wave equation via an inner edit; also
an outgoing tip restoring matching.
-/

/-- Paired edit: outer via outgoing tip; inner arbitrary. -/
structure Reply where
  tip : Tip
  delta : Edit

namespace Reply

def apply (h : Hub) (z : Tick) (c : Coil) (r : Reply) : Coil :=
  (c.tune h z .outgoing r.tip).editFace z .inner r.delta

def more (r : Reply) (d : Edit) : Reply :=
  ⟨r.tip, r.delta+d⟩

def both (h : Hub) (r : Reply) : Face → Edit
  | .outer => chime h .outgoing r.tip
  | .inner => r.delta

variable {c : Coil} {r : Reply} {F : Edit}

theorem pre_edit :
    r.apply h z (c.editFace z .inner F) = (r.more F).apply h z c := by
  simp only [apply, tune_eq, more]
  rw [editFace_comm (F := F), editFace_add, add_comm F]

theorem post_edit :
    (r.apply h z c).editFace z .inner F = (r.more F).apply h z c :=
  editFace_add

end Reply

/-- Edit in `addAfter`. -/
def afterEdit (a : After) : Edit
  | .sing l => fun i => if i.k = 0 then a.delta i l else 0
  | .amp l => fun i => if i.k = 0 then 0 else a.delta i l
  | _ => 0

def After.reply (a : After) : Reply := ⟨a.tip, afterEdit a⟩

/-- Preliminary target reached ⟹ ready to apply Coda (given the
low-wave condition if required). In particular even the reinstated
residual is rapid. -/
theorem Scored.draft (p : Scored h K .inner z c) (can : Coil.CanFinish h c z) :
    Draft h K z c where
  fabric := p.here.fabric
  sharp := p.here.sharp
  resonant B := by
    have e : (0 : Tone).tick < z := lt_of_le_of_ne (Tick.zero_le z) p.ne.symm
    evt [p.honest .inner 0 e (.chi B), (p.here.stamps 0 e.le (.chi B)).pin (.inner rfl)]
      with a b
    exact ⟨a, fun _ s t => b ⟨s, t⟩⟩
  dim _ := p.here.dim
  active _ := p.here.active
  lower := p.solvedBefore
  reinst i hi l := by
    evt [p.almost, p.here.sharp, p.here.dim p.good.room, p.score i hi (.inr rfl) l]
      with a b m s
    exact (a.reinst p.good b m le_rfl hi.le l).mpr s
  wave i hi := p.score i hi (.inr rfl)
  can := can

variable {a : ℋ After}

namespace After.Good

variable (p : After.Good h K z c a)
include p

theorem tunable : Tunable h K z a.tip where
  good := p.trace
  mean i e k := by rw [k]; exact p.zero i e k

theorem bud (hi : i.tick = z) (l : Front) : Bud h K .inner i l (afterEdit a l i) := by
  cases l with
  | chi _ => exact .zero
  | sing l =>
    simp only [afterEdit]
    by_cases k : i.k = 0
    · simp only [ite_eq_left k]
      exact .used k ⟨p.ph i hi l, (fun s => by cases s with | sing e => exact p.time _ e i hi l),
        fun s => by cases s⟩
    · simp only [ite_eq_right k]; exact .zero
  | amp l =>
    simp only [afterEdit]
    by_cases k : i.k = 0
    · simp only [ite_eq_left k]; exact .zero
    · simp only [ite_eq_right k]
      exact .used k ⟨p.ph i hi l, (fun s => by cases s with | idle e => exact p.time _ e i hi l),
        fun _ e => p.dark _ e i hi k l⟩

/-- Sprout matching uses precisely that the tip is the leading
radiation. For the mean it is zero, so both the lift and inner
leading term vanish. -/
theorem sprout (hh : h.Good) : Sprout h K .inner z (a.reply.both h) where
  bud
    | .outer, i, hi, l => (p.tunable.graft hh .outgoing i hi l).toBud
    | .inner, _, hi, l => p.bud hi l
  leading _ i hi l := by
    evt [Ev.forall_finite.mpr (p.leading i hi), evIf (p.tunable.mean i hi),
      Ev.forall_finite.mpr (hh.lift_term .outgoing (p.trace i hi).regular)] with rad mute lifted
    intro x hx
    have zero (k : i.k = 0) (l : IdS) : a.tip i.k (edge .outgoing x) l = 0 :=
      congrFun (mute k (edge_unit _ hx)) l
    simp only [After.reply, Reply.both]
    cases l with
    | amp l =>
      have hp := pow_pos (step_pos K) 4
      refine (lifted l ((Hub.dilate_cone hp).mpr hx)).trans ?_
      simp only [edge_dilate _ hp, afterEdit]
      split
      · rename_i k
        rw [zero k, term_zero]; rfl
      · exact (rad l x hx).symm
    | sing l =>
      simp only [chime, afterEdit, Pi.zero_apply, term_zero]
      split
      · rename_i k; rw [rad l x hx, zero k]
      · rw [term_zero]; rfl
    | chi _ => simp [chime, afterEdit, term_zero]

end After.Good

theorem Stage.outer (p : Stage h K .inner z c) : Stage h K .outer z c where
  toLayout := p.toLayout.mono fun _ _ s => post_le s
  good := p.good
  pos := p.pos
  honest := p.honest
  eik g i e := p.eik g i (pre_low e)
  wave g i e := p.wave g i (pre_low e)

theorem opposite_edit (ne : g ≠ f) (F : ℋ Edit) (r : Read) :
    ReadsSame h f i c (c.editFace z g F) r := by
  evt []
  have a : Alike h f i.tick c (c.editFace z g F) :=
    ⟨fun _ _ _ _ _ => by rw [editFace_bg], fun _ _ _ _ _ => by simp [editFace_fr, ne.symm]⟩
  exact a.read r i le_rfl

/-- Apply this bilateral edit; it does tune the outer amplitude,
but even after tuning we have outer equations through this tick. -/
theorem Stage.reply (p : Stage h K .inner z c) (q : After.Good h K z c a) :
    Stage h K .inner z (a.reply.apply h z c) := by
  have t : Input h K .inner z (c.tune h z .outgoing a.tip) :=
    (p.outer.tune q.tunable .outgoing).next
      (fun i hi => (p.eik .outer i hi.le).tune)
      (fun i hi => (p.wave .outer i hi.le).tune p.outer q.tunable hi)
  exact t.stage (p.layout_twist (F := a.reply.both h) (q.sprout p.good)) editFace_pre

theorem After.Good.waves (q : After.Good h K z c a) :
    Waves h .inner z (a.reply.apply h z c) := by
  intro i hi _
  have t : Wave h .inner i (c.editFace z .inner a.reply.delta) :=
    fun l => (q.solved i hi).mono fun s => s l
  simp only [Reply.apply, tune_eq, editFace_comm (g := .inner)]
  exact t.congr fun _ => opposite_edit (g := .outer) (by decide) _ _

/-- Projection of an outgoing reply to impose reality after solving all
equations. -/
def Reply.shine (c : Coil) (r : Reply) : Reply where
  tip := polishTip r.tip
  delta := glaze c .inner r.delta

namespace Reply
variable {r : ℋ Reply}

theorem lower : Coincide h (prior z) c (r.apply h z c) :=
  twist_lower (F := r.both h)

theorem polish (hc : Coil.Open h K c z) (hh : h.Good) :
    Polish h .inner z (r.apply h z c) ((r.shine c).apply h z c) := by
  apply polish_twist (F := r.both h) (G := (r.shine c).both h)
  rintro (_|_) _
  · exact chime_glazed hc hh (fun _ _ => Ev.all fun _ => rfl)
  · exact glazed

end Reply

/-! ## Pipeline based on three solvers

Putting it all together:
* `prepare`: outer seed and wave edits, phase, polish (regular mean).
* `finish`: inner seed and wave edits, outgoing correction, phase, polish.
* `rephase`: phase and polish (after a background update).

All edits additive; we must keep track of the total edit (for
`finish`, one reply accumulating all edits).
-/

theorem Score.waves (q : Score h .outer z c) : Waves h .outer z c :=
  fun i e n l => (q i e n l).mono fun a _ hx => a hx

theorem outer_input (hh : h.Good) (hz : 0 < z.n) (p : Coil.Before h K c z)
    (hb : ∀ i : Tone, i.tick = z → Coil.Background h K c i) :
    Input h K .outer z c where
  toLayout := p.scene.toLayout
  good := hh
  pos := hz
  honest := p.scene.honest
  eik := p.scene.eik
  wave g i s := p.scene.wave g i s (.inr s)
  base _ := hb

theorem inner_input (hh : h.Good) (hz : 0 < z.n) (p : Coil.Open h K c z)
    (q : Coil.Mean h c z) : Input h K .inner z c := by
  apply (p.scene.outerStage hh hz).next fun i hi => p.scene.eik .outer i hi.le
  intro i hi
  by_cases k : i.k = 0
  · exact q i hi k
  · exact p.scene.wave .outer i hi.le (.inl k)

theorem WaveStep.live {c d : Coil} {l : IdS}
    (p : WaveStep (f.zone h) h f i c d l 0 0) :
    Set.EqOn (coef i (c.read h f (f.live l))) (coef i (d.read h f (f.live l))) (f.zone h) := by
  cases f
  · exact p.1.eq
  · exact p.2.eq

namespace Drive
variable (D : Drive) (h : Hub) (z : Tick) (c : Coil)

/-- Seed followed by wave update. -/
def start (f : Face) : Edit :=
  let e := D.seed f c
  e + D.wave f (c.editFace z f e)

/-- Prepare outer row (phase, polish after wave solve). -/
def prepare : Edit :=
  let e := D.start z c .outer
  glaze c .outer (e + rephaseEdit (D.phase .outer (c.editFace z .outer e)))

/-- Fill inner column through the outgoing correction. -/
def correct : Reply :=
  let e := D.start z c .inner
  (after h z (c.editFace z .inner e)).reply.more e

def finishRaw : Reply :=
  let r := D.correct h z c
  r.more (rephaseEdit (D.phase .inner (r.apply h z c)))

/-- Fill inner column (phase, polish after outgoing correction). -/
def finish : Reply := (D.finishRaw h z c).shine c

/-- Rephase an outer row with changed regular background. Only the new
phase is recomputed (and polished). -/
def rephase : PhaseEdit :=
  fun B i => shade (D.phase .outer c B i) (D.phase .outer c B i.opp)

end Drive

variable {D : ℋ Drive}

namespace Sound
variable (sound : Sound h K z D)
include sound

theorem start (p : Input h K f z c) :
    Scored h K f z (c.editFace z f (D.start z c f)) := by
  simpa only [Drive.start, editFace_add] using sound.wave (sound.seed p)

theorem phase_wave (p : Stage h K f z c) (hi : i.tick = z) (l : IdS) :
    ReadsSame h f i c (adjust c z f (D.phase f c)) (f.live l) := by
  evt [move p.good p.ne p.here (sound.phase p).here editFace_lower] with m
  apply WaveStep.live
  by_cases k : i.k = 0
  · exact m.mean_still hi k editFace_keep (fun l => editFace_skips hi (.sing l)) l
  · exact m.fast_still hi k (fun l => editFace_skips hi (.amp l)) l

/-- Shared last step: after solving wave, solve eikonal and polish. -/
theorem close (p : Stage h K f z c) (w : Waves h f z c)
    (q : Polish h f z (adjust c z f (D.phase f c)) d) : Scene h K (post f z) d :=
  let t := sound.phase p
  q.close t.toStage t.eiks fun i hi n => (w i hi n).congr (sound.phase_wave p hi)

theorem phase_regular (p : Stage h K .outer z c) (q : Coil.RegularMean h K c z) :
    Coil.RegularMean h K (adjust c z .outer (D.phase .outer c)) z := by
  intro i hi k l
  obtain ⟨u, r, e⟩ := q i hi k l
  refine ⟨u, r, ?_⟩
  evt [sound.phase_wave p hi l, e] with a b
  exact fun _ hx => (a hx).symm.trans (b _ hx)

private theorem endOuter (p : Scored h K .outer z c)
    (q : Polish h .outer z (adjust c z .outer (D.phase .outer c)) d) :
    Coil.Open h K d z ∧ Coil.RegularMean h K d z :=
  ⟨(sound.close p.toStage p.score.waves q).spec,
    q.regularMean (sound.phase p.toStage).toStage (sound.phase_regular p.toStage (p.regular rfl))⟩

theorem prepare (p : Input h K .outer z c) :
    Coil.Open h K (c.editFace z .outer (D.prepare z c)) z ∧
      Coil.RegularMean h K (c.editFace z .outer (D.prepare z c)) z := by
  apply sound.endOuter (sound.start p)
  simp only [adjust, editFace_add, Drive.prepare]
  exact glazed.polish

theorem correct (p : Input h K .inner z c) (can : Coil.CanFinish h c z) :
    Tunable h K z (D.correct h z c).tip ∧
      Stage h K .inner z ((D.correct h z c).apply h z c) ∧
      Waves h .inner z ((D.correct h z c).apply h z c) := by
  have s := sound.start p
  have a := after_good p.good p.pos (s.draft (can.preserves editFace_lower))
  simp only [Drive.correct, ← Reply.pre_edit]
  exact ⟨a.tunable, s.toStage.reply a, a.waves⟩

theorem finish (hh : h.Good) (hz : 0 < z.n) (p : Coil.Open h K c z)
    (m : Coil.Mean h c z) (can : Coil.CanFinish h c z) :
    Tip.OK h K z (D.finish h z c).tip ∧ Coil.Works h K ((D.finish h z c).apply h z c) z := by
  obtain ⟨q, s, w⟩ := sound.correct (inner_input hh hz p m) can
  refine ⟨q.polish, (sound.close s w ?_).spec⟩
  simp only [adjust, Reply.post_edit]
  exact Reply.polish (r := D.finishRaw h z c) p hh

/-- After changing background fields in the top outer row we only
need to redo phase (of course mean is still pending). -/
theorem rephase (hh : h.Good) (hz : 0 < z.n) (hc : Coil.Open h K c z)
    (lower : ∀ l i, i.tick < z → Coil.Agrees h c d l i)
    (outer : ∀ l i, i.tick = z → Coil.Agrees h c d (.front .outer l) i)
    (bg : ∀ i : Tone, i.tick = z → Coil.Background h K d i) :
    Coil.Open h K (adjust d z .outer (D.rephase d)) z := by
  have coin : Coincide h (prior z) c d :=
    ⟨fun _ t _ => lower _ _ t, fun _ _ t _ => lower _ _ t⟩
  have fr (f : Face) (i : Tone) (s : (middle z).has f i.tick) (l : Front) :
      Coil.Agrees h c d (.front f l) i := by
    cases f
    · exact (lt_or_eq_of_le s).elim (lower _ _) (outer _ _)
    · exact lower _ _ s
  -- We still have a stage.
  have p := hc.scene.outerStage hh hz
  have q : Stage h K .outer z d := by
    refine p.input.stage (p.toLayout.rebase fr ?_) coin
    intro i s
    rcases lt_or_eq_of_le (show i.tick ≤ z from s) with t|e
    · exact (p.bg i s).congr (coin.bg _ t) (coin.bg _ (by simpa))
    · exact bg _ e
  have honest (i : Tone) (hi : i.tick = z) : Honest h .outer i d :=
    (hc.scene.honest .outer i hi.le).congr (fr .outer _ hi.le)
      (fr .outer _ (show i.opp.tick ≤ z by simp [hi]))
  refine (sound.close q ?_ ?_).spec
  · -- Fast equation still holds.
    intro i hi n
    have k := n.resolve_right (by decide)
    refine (hc.scene.wave .outer _ hi.le (.inl k)).congr fun l => ?_
    evt [move hh p.ne p.here q.here coin, Ev.forall_finite.mpr (fr .outer i hi.le)] with m e
    exact (m.fast_still hi k (fun l => .zero (e (.amp l))) l).live
  · -- The last polish only has to project the phase increment.
    apply Glazed.polish
    refine .honest honest fun i _ l => ?_
    evt []
    intro x _
    cases l with
    | chi _ => rfl
    | _ => exact shade_zero.symm

end Sound

/-! ## Leading wave

First tune a resting solution to insert the given incoming radiation,
then `finish`. The outgoing tip is exactly the negative of the incoming
one by Pairing. Phase and mean slots at the new tick may also have
changed; we may restore them to rest, keeping the waves, by the same
top-tick decoupling used throughout.
-/

/-- Use quiet slots of `d`, wave slots of `c`. -/
def combine (c d : Coil) : Coil
  | .front f (.amp l) => c.amp f l
  | s => d s

theorem combine_left {R : Span} (e : Coincide h R c d) : Coincide h R c (combine c d) where
  bg := e.bg
  fr f i hi
    | .amp _ => Coil.Agrees.refl ..
    | .sing _ => e.fr f i hi _
    | .chi _ => e.fr f i hi _

theorem combine_right {R : Span} (e : Coincide h R c d) : Coincide h R d (combine c d) :=
  e.symm.trans (combine_left e)

theorem Layout.combine {R : Span} (p : Layout h K R c) (q : Layout h K R d) :
    Layout h K R (combine c d) where
  bg i s := ⟨(q.bg i s).slot, (q.bg i s).regular, (q.bg i s).base⟩
  stamps f i s l := by
    cases l with
    | amp _ => exact p.stamps f i s _
    | _ => exact q.stamps f i s _
  seam n m δ s t k l := by
    cases l with
    | amp _ => exact p.seam n m δ s t k _
    | _ => exact q.seam n m δ s t k _

/-- Splice amplitudes at top tick between two solutions with the same lower data. -/
theorem combine_scene (hh : h.Good) (ne : z ≠ 0) (p : Scene h K (through z) c)
    (q : Scene h K (through z) d) (e : Coincide h (prior z) c d) :
    Scene h K (through z) (combine c d) := by
  have b := p.toLayout.combine q.toLayout
  refine ⟨b, ?_, ?_, ?_⟩
  · intro f i s l
    cases l with
    | amp _ => exact p.honest f i s _
    | _ => exact q.honest f i s _
  · exact fun f i s => (q.eik f i s).unchanged (Ev.all ⟨rfl, rfl, rfl⟩)
  intro f i s _
  rcases (show i.tick ≤ z from s).lt_or_eq with t|hi
  · exact (p.fullWave f s).congr fun _ => (combine_left e).read (f := f) t _
  have a : (through z).has f z := le_rfl
  by_cases k : i.k = 0
  · refine (q.fullWave f s).congr fun l => ?_
    evt [move hh ne (q.cast a) (b.cast a) (combine_right e)] with m
    exact (m.mean_still hi k (fun _ => .refl) (fun _ => .zero fun _ _ => rfl) l).live
  · refine (p.fullWave f s).congr fun l => ?_
    evt [move hh ne (p.cast a) (b.cast a) (combine_left e)] with m
    exact (m.fast_still hi k (fun _ => .zero fun _ _ => rfl) l).live

def Drive.launch (D : Drive) (h : Hub) (z : Tick) (T : Tip) : Coil :=
  let c := (Coil.rest h).tune h z .incoming T
  combine ((D.finish h z c).apply h z c) (Coil.rest h)

theorem tip_neg (p : Tip.OK h K z T) : Tip.OK h K z (-T) where
  good i e :=
    ⟨(p.good i e).regular.neg, fun r t => by
      simpa using (p.good i e).support r t⟩
  real i e := by
    evt [p.real i e] with t
    intro y hy
    simp [t y hy]
  mean i e k := by simpa using p.mean i e k

theorem liftTip_neg (H : Trace) (x : Pt) :
    liftTip h B (-H) x = -liftTip h B H x := map_neg (liftL h B x) _

theorem Reply.amplitude (T : Tip) (r : Reply) (hi : i.tick = z) (l : IdS) (x : Pt) :
    coef i ((r.apply h z ((Coil.rest h).tune h z .incoming T)).amp .outer l) x =
      liftTip h .incoming (T i.k) x l - liftTip h .outgoing ((-r.tip) i.k) x l := by
  simp [Coil.amp, apply, tune_eq, editFace_fr, hi, chime, liftArray, liftTip_neg, Coil.rest]

theorem Coincide.agrees_prior (p : Coincide h (prior z) c d)
    (l : Strand) (i : Tone) (t : i.tick < z) : Coil.Agrees h c d l i := by
  cases l with
  | bg _ => exact p.bg i t _
  | front f _ => exact p.fr f i t _

theorem Sound.launch (sound : Sound h K z D) (hh : h.Good) (hz : 0 < z.n)
    (ht : Tip.OK h K z T) :
    Coil.Works h K (D.launch h z T) z ∧ Coil.Starts h (D.launch h z T) z T := by
  have s := Rest.scene K hh
  have a : Scene h K (through z) (Coil.rest h) := s.mono fun _ _ _ => trivial
  have b : Scene h K (middle z) (Coil.rest h) := s.mono fun _ _ _ => trivial
  let c : ℋ Coil := (Coil.rest h).tune h z .incoming T
  let r : ℋ Reply := D.finish h z c
  let d : ℋ Coil := r.apply h z c
  have e : Coincide h (prior z) (Coil.rest h) c :=
    editFace_lower (F := chime h .incoming T)
  -- Outer tuned solution: open and mean solved.
  have o : Coil.Open h K c z := tune_open b.spec hh hz .incoming ht
  have m : Coil.Mean h c z :=
    tune_mean (b.outerStage hh hz) ht.tunable _ (s.spec.mean z trivial)
  have can : Coil.CanFinish h (Coil.rest h) z :=
    .inr fun _ _ _ _ => Ev.all fun _ _ => rfl
  -- Fill the column; splice this amplitude with rest.
  obtain ⟨hr, hd⟩ : Tip.OK h K z r.tip ∧ Coil.Works h K d z :=
    sound.finish hh hz o m (can.preserves e)
  have t : Coincide h (prior z) d (Coil.rest h) := (e.trans Reply.lower).symm
  refine ⟨(combine_scene hh (b.outerStage hh hz).ne hd.scene a t).spec,
    (combine_right t).symm.agrees_prior, ?_, ?_⟩
  · intro l ne i _
    evt []
    intro x _
    cases l with
    | bg => rfl
    | front f l =>
      cases l with
      | amp j => exact (ne f j rfl).elim
      | _ => rfl
  · intro l j hi
    -- Pairing identifies the incoming data with minus outgoing.
    have g := (pairing hh hd t.agrees_prior ht (tip_neg hr)
      (fun l j hj => Ev.all fun x _ => r.amplitude T hj l x) j hi).1
    evt [g] with g
    intro x hx
    rw [liftTip_congr (B := .outgoing) hh g hx]
    exact r.amplitude T hi l x

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Corner
