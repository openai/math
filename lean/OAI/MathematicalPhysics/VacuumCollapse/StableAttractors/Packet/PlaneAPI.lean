module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.Plane
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.Scope -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.BackLeakage

-- internal

/-!
# Velocity graph, gauge and chart comparison by local WKB tests

See the API below (`public section`), `Plane` for definitions.

* `Pulse.velocity`, `.displacement`: the displacement evolves on
  the velocity graph; `lift` reconstructs it from `out`.
* `Fits.lift_model`, `.lift_pulse`: constructing such a pulse.
* `Pulse.constraint` and `PulseArc.constraint`: constraint row size
  from actual constraint, also on variation.
* `Canon.compare`: measurements of canonical variation of a pulse,
  i.e. adjusted for chart, gauge and bias, give variation of physical
  readings (adjusted by reset symbols), to some accuracy.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet

set_option autoImplicit false
open scoped Accelerate FastAdditive

noncomputable section

open scoped Dominance Est Pad.Q

open ER PS
open scoped Matrix Matrix.Norms.Elementwise
open Pad Packet.Frame -- internal

variable {S : Scope} {P : Patch S} {τ : ℋ ℝ}

-- begin internal

section
open scoped Price
open scoped FastComplex
variable {N : Node P} {p : Pitch P} {a b m d : ℝ}

/-! ## Reading a short wave

Transfer a `Pulse` to the page calculus at this spot (see `Tint`).
The resulting `q` is on graph by WKB positivity. Identify
the `y` coordinate as application of the tester to q, the
`c` coordinate as normalized constraint on q.
-/

def Node.pitchOf (N : Node P) (h : S.K.Bd (0.82 * S.r) (τ + N.g.ham P.z)) :
    Pitch P := ⟨τ, by simpa using (h.mono (by cash P)).sub N.ham_bd⟩

theorem Pitch.Phys.toPulse (N : Node P) {u : P.Av IdS} {v : ℋ (CF IdS)} (h : p.Phys u v)
    (hp : N.tuned p) (hu : N.Graph .e p u) :
    P.Pulse p.τ N.g v :=
  ⟨N.fits, hp, h.has.modt, (N.sound_phys .e h).zero_iff.mp (hu.sound_zero)⟩

namespace Patch.Pulse

variable {g : ℋ Glass} {v : ℋ (CF IdS)}

-- Choose one pitch and hold it fixed over an arc. Also keeps
-- defeq from comparing pitches constructed at different pulses.

theorem pitch (h : P.Pulse τ g v) : ∃ p : Pitch P, @τ = @p.τ :=
  ⟨Node.pitchOf (P := P) ⟨_, h.fits⟩ h.root, rfl⟩

variable (h : P.Pulse p.τ g v)

def node : Node P := ⟨g, h.fits⟩

def q (_h : P.Pulse p.τ g v) : P.Av IdS := Q.make _ (P.drop p.τ v)

theorem phys : p.Phys h.q v := by apply Q.has_make; exact h.amp

theorem graph : h.node.Graph .e p h.q :=
  h.node.graph_of_sound .e p h.root ((h.node.sound_phys .e h.phys).zero_iff.mpr h.wave)

theorem out : (reading.q h.node 1 ▶ h.q).Has (P.out p.τ g v) :=
  play.has (reading.has_q h.node 1) h.phys.has

theorem outY : (h.node.Y p h.q).Has (P.outY p.τ g v) := by
  rw [← h.graph.Y]
  exact grab_has _ h.out

def c := Body.C.send h.node p h.q

theorem phys_c : p.Phys h.c (g.fr.linCℂ g.g v) := h.phys.linCℂ _

theorem outC : (normalizeC.q h.node 1 ▶ h.c).Has (P.outC p.τ g v) := by
  rw [c, ← h.graph.C_eq]
  exact grab_has _ h.out

theorem c_bd (hc : P.Cost m (g.fr.linCℂ g.g v)) : h.c.Bd m := h.phys_c.bd hc

end Patch.Pulse

/-! ## Reading variations along a pulse arc

Differentiate the y, c operator statements above, using lines to
extract tracks. In each case we have an evolving physical field
(displacement, resp. constraint) and an output amplitude (y, resp.
c coordinate). Track the physical field's amplitude; this identifies
its rate as variation of the physical field and lets us compute the
rate of the output in page algebra.

We get plots of the output from the stencil; get plots of constraint
via c output and inverse normalization.
-/

section
variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]

/-- Arc rate of an amplitude or field, read pointwise. -/
def arcRate (K : Scale) [Cur] (f : ℝ → X 4 → A) :=
  fun x => K.pcoeff .arc (fun t => f t x) 1

lemma Pad.Line.has_rate {f : ℋ (ℝ → X 4 → A)}
    (h : P.amp.Line m f) {q : Pad.Ray → P.amp.Q A} {u u' : P.amp.Q A}
    (hq : Track q u u') (hrep : ∀ r, (q r).Has (f (S.K.val ^ r.val))) :
    u'.Has (arcRate S.K f) := by
  have h1 := Q.has_make (h.coeff 1).modt
  have hm := h.track hrep (Q.has_make (h.ok 0 .zero).modt) h1
  rw [(Track.eq hq hm fun _ => rfl).2]
  exact h1.congr (fun x _ => Ev.all (Scale.pcoeff_apply ..))

lemma Pad.Line.represent {f g : ℋ (ℝ → X 4 → A)} (h : P.amp.Line m f)
    (he : ∀ t : ℋ ℝ, S.K.Bd 0 t → ∃ u : P.amp.Q A, u.Has (f t) ∧ u.Has (g t)) :
    P.amp.Line m g where
  ok t ht := by
    obtain ⟨_, hf, hg⟩ := he t ht
    exact hg.ok (hf.bd (h.ok t ht))
  plot x hx := by
    refine Scale.Plot.of_approx fun b => ⟨_, h.plot x hx, fun t ht => ?_⟩
    obtain ⟨_, hf, hg⟩ := he t ht
    exact hg.like hf rfl x hx b

end

section
variable {ι : Type} [Fintype ι]

lemma rate_drop [Cur] (τ : ℝ) (v : ℝ → CF ι) (x : X 4) :
    arcRate S.K (fun t => P.drop τ (v t)) x =
      P.drop τ (arcRate S.K v) x := Scale.pcoeff_smul ..

lemma exists_track {f : ℋ (ℝ → CF ι)}
    (hl : ∃ m, P.amp.Line m (fun t => P.drop p.τ (f t)))
    {w : P.Av ι} {q : Pad.Ray → P.Av ι}
    (h0 : p.Phys w (f 0))
    (hq : ∀ r, p.Phys (q r) (f (S.K.val ^ r.val))) :
    ∃ u, Track q w u ∧ p.Phys u (arcRate S.K f) := by
  obtain ⟨_, hl⟩ := hl
  have ht := hl.track (fun r => (hq r).has) h0.has (Q.has_make (hl.coeff 1).modt)
  exact ⟨_, ht, (hl.has_rate ht (fun r => (hq r).has)).congr (fun _ _ => Ev.all (rate_drop ..))⟩

end

namespace Patch.PulseArc

variable {G : ℋ (ℝ → Glass)} {g : ℋ (ℝ → CF IdS)} (h : P.PulseArc p.τ G g)
include h

theorem base : P.Pulse p.τ (G 0) (g 0) := h.pulse 0 .zero

theorem plus (r : Pad.Ray) :
    P.Pulse p.τ (G (S.K.val ^ r.val)) (g (S.K.val ^ r.val)) :=
  h.pulse _ (by dominance [r.prop])

def curve : Curve h.base.node := ⟨G, h.arc, by intro; rfl⟩

lemma input_line : ∃ m, P.amp.Line m (fun t => P.drop p.τ (g t)) := by
  obtain ⟨m, hm⟩ := h.amp
  refine ⟨m, hm, fun x hx => ?_⟩
  unfold Patch.drop
  refine (Scale.Plot.const ?_).smul (h.plot x hx)
  refine ⟨0, ?_⟩
  have he : Ev (‖Complex.exp (Complex.I * ((-(X.cons p.τ P.z.2 ⬝ᵥ x) : ℝ) : ℂ))‖ = 1) :=
    Ev.all (Complex.norm_exp_I_mul_ofReal _)
  dominance

lemma output_line : ∃ m, P.amp.Line m (fun t => P.out p.τ (G t) (g t)) := by
  obtain ⟨_, hl⟩ := h.input_line
  exact ⟨_, (h.curve.line reading).run hl⟩

lemma cout_line : ∃ m, P.amp.Line m (fun t => P.outC p.τ (G t) (g t)) := by
  obtain ⟨_, hl⟩ := h.output_line
  exact ⟨_, hl.clm (ContinuousLinearMap.pi fun i => .proj (BIndex.c i))⟩

lemma y_line : ∃ m, P.amp.Line m (fun t => P.outY p.τ (G t) (g t)) := by
  obtain ⟨_, hl⟩ := h.output_line
  exact ⟨_, hl.clm (ContinuousLinearMap.pi fun i => .proj (BIndex.y i))⟩

lemma c_line : ∃ m, P.amp.Line m
    (fun t => P.drop p.τ ((G t).fr.linCℂ (G t).g (g t))) := by
  obtain ⟨_, hl⟩ := h.cout_line
  refine ⟨_, ((h.curve.line normalPair.inv).run hl).represent fun t ht => ?_⟩
  have hv := h.pulse t ht
  refine ⟨hv.c, ?_, hv.phys_c.has⟩
  have he := play.has (normalPair.inv.has_q hv.node 1) hv.outC
  rw [← star_play, normalPair.inv_prod, unit_play] at he
  exact he

/-- Variation of y coordinate in terms of the tester variation. -/
lemma y_rate : ∃ u, p.Phys u (arcRate S.K g) ∧
    (h.curve.dY p h.base.q + h.base.node.Y p u).Has
      (arcRate S.K (fun t => P.outY p.τ (G t) (g t))) := by
  obtain ⟨u, ht, hu⟩ := exists_track (p := p) (q := fun r => (h.plus r).q)
    h.input_line h.base.phys (fun r => (h.plus r).phys)
  obtain ⟨_, hl⟩ := h.y_line
  exact ⟨u, hu, hl.has_rate (h.curve.track_Y _ ht) (fun r => (h.plus r).outY)⟩

/-- Variation of c coordinate in terms of constraint variation. -/
lemma c_rate : ∃ u, p.Phys u
      (arcRate S.K (fun t => (G t).fr.linCℂ (G t).g (g t))) ∧
    ((h.curve.rate normalizeC).q ▶ h.base.c + normalizeC.q h.base.node 1 ▶ u).Has
      (arcRate S.K (fun t => P.outC p.τ (G t) (g t))) := by
  obtain ⟨u, ht, hu⟩ := exists_track (p := p) (q := fun r => (h.plus r).c)
    h.c_line h.base.phys_c (fun r => (h.plus r).phys_c)
  obtain ⟨_, hl⟩ := h.cout_line
  exact ⟨_, hu, hl.has_rate ((h.curve.track_plus normalizeC).pair play ht)
    (fun r => (h.plus r).outC)⟩

end Patch.PulseArc

/-! ## Comparing variations on the physical component

* By `Fine`, geometry variations on the relevant data ("scrubbed"
  geometry) agree through some accuracy. By the arc-rate comparison
  of `Tangent`, this lets us compare the actual tester variation
  with the pure change-of-convention one.
* Thus via `BackLeakage`, y variation after reset is Y applied to
  canonical variation (with error). See `Curve.compare`.
* For the latter we exploit information on the canonical variation at
  the center: there Y can be approximated by its pointwise action
  (`Node.Y_local`).
-/

variable {u : P.Av IdS}

theorem Scope.vary_scrub (S : Scope) [Cur] (G : Glass) (W : Change) :
    S.fan • S.K.pcoeff .arc (fun t => (S.vary G W t).scrub.film) 1 =
    G.changeDir W := by
  funext x
  rw [Pi.smul_apply, Scale.pcoeff_apply]
  change S.fan • S.K.pcoeff .arc (fun t => Glass.scrubL ((S.vary G W t).film x)) 1 = _
  rw [Scale.pcoeff_map, ← Scale.pcoeff_apply, ← map_smul]
  exact congrArg Glass.scrubL (congrFun (S.vary_film G W) x)

theorem pcoeff_pair (K : Scale) [Cur] {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] (f : ℝ → A) (g : ℝ → B) :
    K.pcoeff .arc (fun t => (f t, g t)) 1 = (K.pcoeff .arc f 1, K.pcoeff .arc g 1) :=
  Prod.ext (K.pcoeff_fst ..) (K.pcoeff_snd ..)

theorem Patch.Fine.film {G : ℋ (ℝ → Glass)} {W : ℋ Change} {gain : ℋ ℝ}
    (h : P.Fine G W gain a) :
    P.mat.OK a (gain • S.K.pcoeff .arc (fun t => (G t).scrub.film) 1 -
      (G 0).changeDir W) := by
  have hz : P.mat.OK a (fun x =>
      gain • S.K.pcoeff .arc (fun t => (G t).z x) 1 - W.dl x) := by
    intro x hx
    refine Gauge.Sym.pi fun i => ?_
    simp only [Pi.sub_apply, Pi.smul_apply, Change.dl, Scale.pcoeff_apply,
      smul_eq_mul, one_div, inv_mul_eq_div]
    exact h.form i x hx
  refine (OK.prodMk (OK.prodMk (R := P.mat) h.metric h.axes)
    ((hz.clm Glass.zAuxL).prodMk OK.zero)).congr ?_
  intro x _; evt []
  have he (g : Glass) : g.scrub.film x =
      ((g.g x, (g.j x, g.θ x)), Glass.zAuxL (g.z x), 0) := rfl
  simp only [Pi.sub_apply, Pi.smul_apply, Scale.pcoeff_apply, he, pcoeff_pair, Scale.pcoeff_map,
    Glass.changeDir, Scale.pcoeff_const]
  rw [map_sub, map_smul]
  exact Prod.ext (Prod.ext (sub_neg_eq_add ..) (sub_zero _))
    (Prod.ext rfl (by simp))

namespace Curve

variable (C : Curve N) (W : Drift P b) {gain : ℋ ℝ} (hg : S.K.Bd d gain)
  (hf : P.Fine C.g W.val gain a)
include hf

lemma fine {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] (t : Pen S m A) :
    (push hg (C.rate t.scrub).q - t.scrub.delta N W 1).Bd (m * P.ℓ + a) := by
  pages
  refine (t.reads (1 : Coin P)).compare C.arc.scrub (W.arc N).scrub ?_
    hg.modt S.fan_modt ?_
  · intro; rw [C.base, Scope.vary_zero]
  · refine hf.film.congr fun x _ => ?_
    evt []
    rw [S.vary_scrub, C.base]

variable {v : P.Av (Fin 4)}

lemma fine_Y (hu : u.Bd 0) :
    (push hg (C.dY p u) - W.deltaY N p u).Bd (P.ℓ / 2 + a) := by
  simp only [dY, Drift.deltaY, Arr.add, add_sub_add_comm,
    ← Pairing.push_left, ← Pairing.sub_left]
  unfold test0 test1
  est [C.fine W hg hf Tester.y0, C.fine W hg hf Tester.y1]
  price

lemma compare {bias : ℋ ℝ} {c : ℝ} (hb : S.K.Bd c bias)
    {u' v' : P.Av IdS} (h : N.Graph .e p u) (hu : u.Bd 0)
    (hc : P.Clean m N.g) (hm : (Body.C.send N p u).Bd m)
    (he : (v' - (((push hg u' - push hb u) + W.act N p u) + Body.J.send N p v)).Bd m)
    (hn : 0 ≤ b) :
    (push hg (C.dY p u + N.Y p u') - push hb (N.Y p u) -
      W.back N 1 ▶ N.Y p u - N.Y p v').Bd
      (P.ℓ / 2 + max (m + b + P.ℓ) a) := by
  have hz := W.Z_back N h hu hc hm
  have ht := C.fine_Y W hg hf (p := p) hu
  have hy := N.Y_bd p he
  refine ((ht.addMax hz).subMax hy).reframe ?_ (by cash P)
  simp only [Drift.Z, Node.Y_sub, Node.Y_add, Node.Y_J, Node.Y_push, Arr.add]
  abel

end Curve

namespace Node

variable {f g : ℋ (CF IdS)} {y z : ℋ (CF (Fin 2))}

theorem Y_head (hu : p.Phys u f) (hb : u.Bd b) (hy : (N.Y p u).Has y) :
    S.K.Bd (P.ℓ / 2 + b - 0.32 * S.r)
      (y P.z.1 - test0.fn (S := S) N.g 1 P.z *ᵥ P.drop p.τ f P.z.1) := by
  have h1 : (test1.q N 1).Bd (-(1 / 2) * P.ℓ - S.radius) := by
    rw [← sub_zero (test1.q N 1), ← test1_zero N]
    exact (test1.mark N).one_sub
  have he : (N.Y p u - Fog.spot.lock (test0.q N 1) ⋅₀ u).Bd (P.ℓ / 2 + b - 0.32 * S.r) := by
    rw [Y, add_sub_right_comm]
    est [play_leading (a := test0.q N 1) (by est) hb]
    simp only [Fog.cap, Fog.r]; cash P
  have hm := Q.point.has (Fog.spot.lock.has (test0.has_q N 1)) hu.has
  exact ((hy.sub hm).ok he).cost _ (ball_self P .spot)

theorem Y_local {v : P.Av IdS} (hu : p.Phys u f) (hb : u.Bd 0) (hy : (N.Y p u).Has y)
    (hv : p.Phys v g) (hg : v.Bd b) (hz : (N.Y p v).Has z)
    {D : ℋ ℂ} (hD : S.K.Bd b D) (h : S.K.Bd d (g P.z.1 - D • f P.z.1)) :
    S.K.Bd (P.ℓ / 2 + max d (b - 0.32 * S.r)) (z P.z.1 - D • y P.z.1) := by
  have hfg : S.K.Bd d (P.drop p.τ g P.z.1 - D • P.drop p.τ f P.z.1) := by
    refine ((Patch.bd_drop (P := P) (x := P.z.1) (v := fun x => g x - D • f x)
      p.τ).mpr h).congr (Ev.all ?_)
    intro; unfold Patch.drop; rw [smul_sub, smul_comm _ D]
  let T : ℋ (Mx (Fin 2) IdS) := test0.fn (S := S) N.g 1 P.z
  have ht : S.K.Bd ((1 / 2) * P.ℓ) T :=
    ((test0.has_q N 1).ok (by est)).cost _ P.box_self
  have hm : S.K.Bd ((1 / 2) * P.ℓ + d)
      (joinB T (P.drop p.τ g P.z.1 - D • P.drop p.τ f P.z.1)) :=
    .of_dom ((ht.dom.bilinear hfg.dom joinB).trans (by dominance))
  simp only [joinB_apply, Join.m_vec] at hm
  have herr := (Y_head hv hg hz).sub_max (hD.smul (Y_head hu hb hy))
  refine ((herr.add_max hm).mono (by price)).congr ?_
  evt []
  dsimp only [T]
  rw [smul_sub, Matrix.mulVec_sub, Matrix.mulVec_smul]
  abel

end Node

end

-- end internal

/-! ## API -/

public section

namespace Patch

section
variable {G : ℋ Glass} {u : ℋ (CF IdS)}

/-- Velocity graph: demodulated derivative from displacement amplitude. -/
theorem Pulse.velocity (h : P.Pulse τ G u) :
    P.ZeroAt (P.drop τ (pd 0 u) - P.run (S.vel G 1) (P.drop τ u)) := /-impl-/ by
  obtain ⟨p, rfl⟩ := h.pitch
  exact (h.phys.diff 0).has.like
    (play.has ((h.node.vel .e).has 1) h.phys.has) h.graph

/-- Displacement amplitude from branch coordinates. -/
theorem Pulse.displacement (h : P.Pulse τ G u) :
    P.ZeroAt (P.drop τ u - P.run (S.lift G 1) (P.out τ G u)) := /-impl-/ by
  obtain ⟨p, rfl⟩ := h.pitch
  refine h.phys.has.like (play.has (writing.has_q h.node 1) h.out) ?_
  rw [← star_play, write_read, unit_play]

/-- Bound c coordinate by constraint. -/
theorem Pulse.constraint (h : P.Pulse τ G u) {m : ℝ}
    (hc : P.Cost m (G.fr.linCℂ G.g u)) :
    P.Cost m (P.outC τ G u) := /-impl-/ by
  obtain ⟨p, rfl⟩ := h.pitch
  refine (h.outC.ok ?_).cost
  est [h.c_bd hc]; cash P

/-- Given branch data evolving by the generator, any field representing
the lift is a pulse. -/
theorem Fits.lift_model (hg : P.Fits G)
    {f : ℋ (CF BIndex)} {m : ℝ} (hf : P.Amp m f)
    (ht : S.K.Bd (0.82 * S.r) (τ + G.ham P.z))
    (he : P.ZeroAt (pd 0 f + (Complex.I * (τ : ℂ)) • f - P.run (S.gen G 1) f))
    {v : ℋ (CF IdS)} {d : ℝ} (hAmp : P.Amp d (P.drop τ v))
    (hRep : P.ZeroAt (P.drop τ v - P.run (S.lift G 1) f)) :
    P.Pulse τ G v := /-impl-/ by
  let N : Node P := ⟨G, hg⟩
  let p := N.pitchOf ht
  let a : P.Av BIndex := Q.make _ f
  have ha : a.Has f := Q.has_make ⟨_, hf⟩
  have he' : p.diff 0 a = gen.q N 1 ▶ a := by
    pages; exact he
  have hp : p.Phys (writing.q N 1 ▶ a) v :=
    (play.has (writing.has_q N 1) ha).switch ⟨_, hAmp⟩ (Like.symm hRep)
  exact hp.toPulse N ht (N.graph_write p a he')

/-- In particular for the natural representative. -/
theorem Fits.lift_pulse (hg : P.Fits G)
    {f : ℋ (CF BIndex)} {m : ℝ} (hf : P.Amp m f)
    (ht : S.K.Bd (0.82 * S.r) (τ + G.ham P.z))
    (he : P.ZeroAt (pd 0 f + (Complex.I * (τ : ℂ)) • f - P.run (S.gen G 1) f)) :
    P.Pulse τ G (P.put τ (P.run (S.lift G 1) f)) := /-impl-/ by
  have hw := (writing.disk hg).ok (1 : Coin P).ok
  apply hg.lift_model hf ht he
  · simp only [drop_put]
    exact (play (F := .spot)).ok hw hf
  · intro x _
    simp only [drop_put, Pi.sub_apply, sub_self]
    dominance

end

variable {G : ℋ (ℝ → Glass)} {u : ℋ (ℝ → CF IdS)}

/-- c-coordinate variation bound from actual constraint and its variation. -/
theorem PulseArc.constraint (h : P.PulseArc τ G u) {m M f : ℝ}
    {gain : ℋ ℝ} (hg : S.K.Bd f gain)
    (hc : P.Cost m ((G 0).fr.linCℂ (G 0).g (u 0)))
    (hd : P.Cost M (fun x => gain • S.K.pcoeff .arc
      (fun t => (G t).fr.linCℂ (G t).g (u t) x) 1)) :
    P.Cost (max (m + f) M)
      (fun x => gain • S.K.pcoeff .arc (fun t => P.outC τ (G t) (u t) x) 1) := /-impl-/ by
  obtain ⟨p, rfl⟩ := (h.pulse 0 .zero).pitch
  obtain ⟨w, hw, he⟩ := h.c_rate
  refine (((push hg).has he).ok ?_).cost
  rw [Arr.add, ← Pairing.push_right _ _ (v := w)]
  est [h.base.c_bd hc, (hw.scale hg).bd hd]; cash P

/-- Compatibility of the *physical reset* (chart action plus scalar bias)
with canonical estimates at a point. If the canonical variation agrees
there with `D` times nominal waveform through some accuracy, then similarly
for y after reset (with error according to geometry residuals,
fineness of base variation, and size of canonical variation and D). -/
theorem Canon.compare {W : ℋ Change} {gain bias : ℋ ℝ}
    {v : ℋ (CF IdS)} {V : ℋ (CF (Fin 4))}
    {m a b c : ℝ} {D : ℋ ℂ}
    (h : P.Canon τ G u W gain bias v V m)
    (hf : P.Fine G W gain a)
    (hv : P.Amp b (P.drop τ v)) (hD : S.K.Bd b D)
    (he : S.K.Bd c (v P.z.1 - D • u 0 P.z.1)) :
    S.K.Bd (P.ℓ / 2 + max (m + 20000 * (S.r + 1)) (max a (max c (b - 0.32 * S.r))))
      ((gain • S.K.pcoeff .arc (fun t => P.outY τ (G t) (u t) P.z.1) 1 -
        bias • P.outY τ (G 0) (u 0) P.z.1 -
        P.run (S.back (G 0) W 1) (P.outY τ (G 0) (u 0)) P.z.1) -
       D • P.outY τ (G 0) (u 0) P.z.1) := /-impl-/ by
  obtain ⟨p, rfl⟩ := (h.pulse 0 .zero).pitch
  -- Identify the amplitude pages.
  let A := h.toPulseArc
  let k := A.base
  let N := k.node
  let B : Drift P 10000 := ⟨_, h.field, by unfold Scope.maxChange; cash P⟩
  have hu : k.q.Bd 0 := k.phys.has.bd h.nom

  let av : P.Av IdS := Q.make _ (P.drop p.τ v)
  let ag : P.Av (Fin 4) := Q.make _ (P.drop p.τ V)
  have hpv : p.Phys av v := Q.has_make ⟨_, hv⟩
  have hpg : p.Phys ag V := Q.has_make h.gauge
  have hav : av.Bd b := hpv.has.bd hv

  -- Apply comparison on pages.
  obtain ⟨_, hg⟩ := h.gain_ok
  obtain ⟨_, hb⟩ := h.bias_ok
  obtain ⟨du, hd, hy⟩ := A.y_rate
  have hm := (hpv.sub ((((hd.scale hg).sub (k.phys.scale hb)).add
    (B.act_phys N p k.phys)).add (hpg.Jℂ N))).bd h.agree
  have hs := A.curve.compare B hg hf hb k.graph hu h.clean (k.c_bd h.constraint)
    hm (by norm_num)

  -- Representative of Y on canonical variation. At center this is
  -- close to D times nominal reading; plug into the page estimate.
  have hw := (N.Y p av).has_get
  have hl := Node.Y_local k.phys hu k.outY hpv hav hw hD he
  have ho := (((push hg).has hy).sub ((push hb).has k.outY)).sub
    (play.has ((B.back N).has 1) k.outY)
  have hj := ((ho.sub hw).ok hs).cost _ (ball_self P .spot)
  exact ((hj.add_max hl).mono (by cash P)).congr (Ev.all (sub_add_sub_cancel ..))

end Patch

end

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet
