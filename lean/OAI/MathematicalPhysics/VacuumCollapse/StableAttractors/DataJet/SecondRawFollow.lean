module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Equations
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Velocity
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCv
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSym
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.PoseAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.VelocityAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymComp -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPDiff -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcImplicit -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.Drift.CalcSymBootstrap -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAxes -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcReprice

-- internal

/-!
# Following the axis

Pointwise regularity of slots from an ambiently regular metric. Can be
used after CK extension from a suitable side of the ray; one only has to
keep low jets so that the equations still hold.

* `follow`: pointwise order k+1 slot estimate from order k symbol bounds on
  metric and fixed-setting tapes at the ray. Induct on k using the slot
  ODE and smooth velocity map on usable tape+slot arguments. The key is to
  **also** keep track of drift bounds for the slots, hence for the ray, one
  cost factor cheaper. This avoids squaring costs when composing tapes along
  the ray.
* `follow_extension`: enough to control metric tape of an extension
  matching on the ray; returns drift as well.
* `lin_follow`: also follow a tangent vector, using smoothness of the
  velocity variation and its linearity in slot, rate and tape variations.
* Finally `velocity_congr`, `linVelocity_congr`: for replacing metric
  and tangent vector by extensions already in the equations before starting.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.DataJet

set_option autoImplicit false
public section
open scoped Accelerate FastAdditive
noncomputable section

open scoped EO Est

open Filter Topology Aug
open Source (Config)

variable {c : Config}

/-- Admissible axis germ, metric/settings jets at ordinary size.
Use the play with metric appearing in the equations; we may substitute
an extension in the regularity input only (`follow_extension`). -/
structure Germ (p : ℋ (Play c)) (t : ℋ ℝ) : Prop where
  usable : Ev (Source.Usable (c.arity+1) p.par.base p.g p.rates t (p.slots t))
  rates : ∃ v, Cv p.rates v ∧ Source.Good c v
  slots : ∃ z : Source.Slots c, Cv (p.slots t) z ∧ z.pose.Valid
  value : ∃ g, Cv (p.g (p.ray t)) g ∧ Temporal (ER.unpack g)
  tape : ordinary.Dom (StableAttractors.tape (c.arity+1) p.g (p.ray t)) 1
  data : ordinary.Dom (StableAttractors.tape (c.arity+1) p.par.base.data (p.ray t)) 1
  eqn : Ev (∀ᶠ s in 𝓝 t, HasDerivAt p.slots (p.velocity s) s)

variable {G : Gauge} {p : ℋ (Play c)} {t : ℋ ℝ} {k : ℕ∞} {L w : ℋ ℝ}

-- begin internal

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem bootstrap {z v : ℋ (ℝ → E)}
    (l : Ev (1 ≤ L))
    (eqn : Ev (∀ᶠ s in 𝓝 t, HasDerivAt z (v s) s))
    (val : G.Dom (z t) w)
    (step : ∀ n : ℕ, n ≤ k →
      G.Drift n z t (fun _ => L) (L⁻¹*w) →
      G.Sym n z t (fun _ => L) w →
      G.Sym n v t (fun _ => L) w) :
    G.Drift (k+1) z t (fun _ => L) (L⁻¹*w) ∧ G.Sym (k+1) z t (fun _ => L) w := by
  have sym {m : ℕ∞} (h : G.Drift m z t (fun _ => L) (L⁻¹*w)) :
      G.Sym m z t (fun _ => L) w := by
    refine (h.mono (.of_le ?_)).sym val
    evt [l]
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr (lt_of_lt_of_le one_pos l))]
    exact mul_le_of_le_one_left (abs_nonneg _) (inv_le_one_of_one_le₀ l)
  have d : G.Drift (k+1) z t (fun _ => L) (L⁻¹*w) := by
    refine .bootstrap_deriv eqn fun n hn ih =>
      (step n (by enat_omega) ih (sym ih)).mono (Gauge.Dom.refl.congr_right ?_)
    evt [l]
    field_simp
  exact ⟨d, sym d⟩

-- end internal

/-- Charting the ray preserves the cost L. -/
theorem ray_drift (safe : ∃ z : Source.Slots c, Cv (p.slots t) z ∧ z.pose.Valid)
    (l : Ev (1 ≤ L)) (z : G.Drift k p.slots t (fun _ => L) L⁻¹) :
    G.Drift k p.ray t (fun _ => L) L⁻¹ := /-impl-/ by
  obtain ⟨a, ca, ha⟩ := safe
  have sm : CAt k (fun b : Source.Slots c => b.pose.center) a := by
    unfold Source.Pose.center
    exact ((ha.smooth_fwd Cyl.focus).lower le_top).chain (x := a)
      (f := fun b : Source.Slots c => (b.1.1, Cyl.focus))
      (show CAt k (fun b => (b.1.1, Cyl.focus)) a by est)
  have b : G.Dom (1 : ℋ ℝ) L :=
    .of_le (by evt [l]; simpa using l.trans (le_abs_self _))
  have cen := ((CvJet.fixed sm ca).sym.drift.of_ordinary.raise_unit b).comp z.fits_inv
  exact ((Gauge.Drift.id.raise_unit b).prodMk cen).clm
    (X.consEquiv 3).toContinuousLinearEquiv.toContinuousLinearMap

-- begin internal

private abbrev Input (c : Config) :=
  Source.DTape (c.arity+1) × Source.GTape (c.arity+1) × Cyl.Rates × Source.Slots c

private def arg (p : Play c) (s : ℝ) : Input c :=
  (tape _ p.par.base.data (p.ray s), tape _ p.g (p.ray s), p.rates, p.slots s)

private def vel (a : Input c) :=
  Source.velocityTape (a.1.trunc le_self_add) (a.2.1.trunc le_self_add) a.2.2.1 a.2.2.2

private def jacobian (a : Input c) :=
  Source.velJac a.1 a.2.1 a.2.2.1 a.2.2.2

private abbrev Ok (p : Play c) (s : ℝ) :=
  Source.Usable (c.arity+1) p.par.base p.g p.rates s (p.slots s)

private theorem eval {p : Play c} {s : ℝ} (h : Ok p s) :
    p.velocity s = vel (arg p s) :=
  Source.velocity_eq (h.of_le (by enat_omega))

private theorem eval_lin {p : Play c} {s : ℝ} (h : Ok p s) {u : Feed ℝ} {v : Run c ℝ}
    (reg : CAt (c.arity+1) v.g (p.ray s)) :
    p.linVelocity u v s =
      jacobian (arg p s) (0, tape _ v.g (p.ray s), u.speed, 0, v.slots s) :=
  Source.linVelocity_eq h reg u.speed _

private def cutTape {n : ℕ} : Tape (Fin 4) E (n+1) →L[ℝ] Tape (Fin 4) E n :=
  ContinuousLinearMap.pi fun i => .proj (⟨i.1, i.2.trans le_self_add⟩ : TapeIdx _ (n+1))

private theorem sm (ok : Germ p t) :
    ∃ a : Input c, Cv (arg p t) a ∧ CAt ⊤ vel a ∧ CAt ⊤ jacobian a := by
  obtain ⟨z, cz, vz⟩ := ok.slots
  obtain ⟨v, cv, gv⟩ := ok.rates
  obtain ⟨d, cd⟩ := ok.data.exists_cv
  obtain ⟨g, cg⟩ := ok.tape.exists_cv
  have ht : Temporal (ER.unpack g.value) := by
    obtain ⟨_, cu, temp⟩ := ok.value
    rwa [tendsto_nhds_unique (show Cv (p.g (p.ray t)) g.value from
      tendsto_pi_nhds.mp cg ⟨[], Nat.zero_le _⟩) cu]
  refine ⟨(d, g, v, z), cd.prodMk_nhds (cg.prodMk_nhds (cv.prodMk_nhds cz)), ?_,
    Source.smooth_velJac _ gv ht vz⟩
  exact (Source.smooth_velocityTape (cutTape d) (b := cutTape g) gv ht vz).chain
    (x := (d, g, v, z))
    (f := fun a : Input c => (cutTape a.1, cutTape a.2.1, a.2.2)) (by est)

private theorem ok_nhds (ok : Germ p t) : Ev (∀ᶠ s in 𝓝 t, Ok p s) := by
  evt [ok.usable, ok.eqn] with h e
  have a : ContinuousAt (fun s => (p.rates, s, p.slots s)) t :=
    continuousAt_const.prodMk (continuousAt_id.prodMk e.self_of_nhds.continuousAt)
  exact a.eventually (h.eventually (by simp))

private theorem arg_post (ok : Germ p t)
    {f : ℋ ER.TenF}
    (agrees : Ev (∀ s, tape (c.arity+1) p.g (p.ray s) = tape (c.arity+1) f (p.ray s)))
    (g : G.Sym k (tape (c.arity+1) f) (p.ray t) (fun _ => L) 1)
    (d : G.Sym k (tape (c.arity+1) p.par.base.data) (p.ray t) (fun _ => L) 1)
    (fit : G.Fits k p.ray t (fun _ => L) (fun _ => L))
    (z : G.Sym k p.slots t (fun _ => L) 1)
    {a : Input c} (ca : Cv (arg p t) a) {V : Input c → E} (hs : CAt ⊤ V a) :
    G.Sym k (V ∘ arg p) t (fun _ => L) 1 := by
  obtain ⟨_, cv, -⟩ := ok.rates
  have b := (g.comp fit).congr (agrees.mono fun h => Eventually.of_forall h)
  have ar : G.Sym k (arg p) t (fun _ => L) 1 :=
    (d.comp fit).prodMk (b.prodMk ((Gauge.Sym.const cv.dom.of_ordinary).prodMk z))
  let := Axes.ofBasis (Module.finBasis ℝ (Input c))
  exact (CvJet.fixed (hs.lower le_top) ca).sym.of_ordinary.comp ar.drift.fits_one

-- end internal

theorem follow_extension (ok : Germ p t) (l : Ev (1 ≤ L))
    {f : ℋ ER.TenF}
    (agrees : Ev (∀ s, tape (c.arity+1) p.g (p.ray s) = tape (c.arity+1) f (p.ray s)))
    (g : G.Sym k (tape (c.arity+1) f) (p.ray t) (fun _ => L) 1)
    (d : G.Sym k (tape (c.arity+1) p.par.base.data) (p.ray t) (fun _ => L) 1) :
    G.Drift (k+1) p.slots t (fun _ => L) L⁻¹ ∧ G.Sym (k+1) p.slots t (fun _ => L) 1 := /-impl-/ by
  rw [show (fun [Cur] => L⁻¹) = (fun [Cur] => L⁻¹*1) by simp]
  obtain ⟨_, cs, _⟩ := ok.slots
  obtain ⟨_, ca, s, _⟩ := sm ok
  refine bootstrap l ok.eqn cs.dom.of_ordinary ?_
  intro n hn dr sy
  have fit := (ray_drift ok.slots l (k := n) (G := G) (by simpa using dr)).fits_inv
  apply (arg_post ok agrees (g.lower hn) (d.lower hn) fit sy ca s).congr
  evt [ok_nhds ok] with h
  exact h.mono fun _ hx => eval hx

theorem follow (ok : Germ p t)
    (large : Ev (1 ≤ L))
    (g : G.Sym k (tape (c.arity+1) p.g) (p.ray t) (fun _ => L) 1)
    (d : G.Sym k (tape (c.arity+1) p.par.base.data) (p.ray t) (fun _ => L) 1) :
    G.Sym (k+1) p.slots t (fun _ => L) 1 := /-impl-/
  (follow_extension ok large (Ev.all fun _ => rfl) g d).2

theorem lin_follow (ok : Germ p t)
    {u : ℋ (Feed ℝ)} {v : ℋ (Run c ℝ)}
    (large : Ev (1 ≤ L))
    (g : G.Sym k (tape (c.arity+1) p.g) (p.ray t) (fun _ => L) 1)
    (d : G.Sym k (tape (c.arity+1) p.par.base.data) (p.ray t) (fun _ => L) 1)
    (eqn : Ev (∀ᶠ s in 𝓝 t, HasDerivAt v.slots (p.linVelocity u v s) s))
    (speed : G.Dom u.speed w)
    (value : G.Dom (v.slots t) w)
    (reg : Ev (CAt (c.arity+1) v.g (p.ray t)))
    (var : G.Sym k (tape (c.arity+1) v.g) (p.ray t) (fun _ => L) w) :
    G.Sym (k+1) v.slots t (fun _ => L) w := /-impl-/ by
  obtain ⟨dr, sy⟩ := follow_extension ok large (Ev.all fun _ => rfl) g d
  have fit := (ray_drift ok.slots large dr).fits_inv
  obtain ⟨_, ca, _, s⟩ := sm ok
  have j := arg_post ok (Ev.all fun _ => rfl) g d (fit.lower le_self_add)
    (sy.lower le_self_add) ca s
  have dg := (var.comp (fit.lower le_self_add)).clm cutTape
  refine (bootstrap large eqn value ?_).2
  intro n hn _ vs
  have b := (j.lower hn).eval
    (Gauge.Sym.zero.prodMk ((dg.lower hn).prodMk
      ((Gauge.Sym.const speed).prodMk (Gauge.Sym.zero.prodMk vs))))
  simp only [one_mul] at b
  apply b.congr
  evt [ok_nhds ok, fit.uc 0 (by simp), reg] with h ct rg
  filter_upwards [h, ct.continuousAt.eventually (rg.ev (by simp))] with y o r
  exact eval_lin o r

/-! ### Transfer of velocity identities -/

-- begin internal

private def setMetric (q : Play c) (g : ER.TenF) : Play c :=
  { q with path := (g, q.slots) }

private theorem transfer {p : Play c} {t : ℝ} {g : ER.TenF} (ok : Ok p t)
    (reg : CAt (c.arity+1) g (p.ray t))
    (he : tape (c.arity+1) g (p.ray t) = tape (c.arity+1) p.g (p.ray t)) :
    Ok (setMetric p g) t ∧ arg (setMetric p g) t = arg p t := by
  refine ⟨?_, Prod.ext rfl (Prod.ext he rfl)⟩
  refine ⟨ok.good, ok.valid, ?_, reg, ok.data⟩
  have h : g ((p.slots t).pose.event t) = p.g _ := congrArg Tape.value he
  change Temporal (ER.unpack (g ((p.slots t).pose.event t)))
  rw [h]
  exact ok.temporal

-- end internal

theorem velocity_congr {p : Play c} {t : ℝ} {g : ER.TenF}
    (ok : Source.Usable (c.arity+1) p.par.base p.g p.rates t (p.slots t))
    (reg : CAt (c.arity+1) g (p.ray t))
    (he : tape (c.arity+1) g (p.ray t) = tape (c.arity+1) p.g (p.ray t)) :
    ({ p with path := (g, p.slots) } : Play c).velocity t = p.velocity t := /-impl-/ by
  obtain ⟨a, b⟩ := transfer ok reg he
  exact (eval a).trans ((congrArg vel b).trans (eval ok).symm)

theorem linVelocity_congr {p : Play c} {u : Feed ℝ} {v : Run c ℝ}
    {t : ℝ} {g h : ER.TenF}
    (ok : Source.Usable (c.arity+1) p.par.base p.g p.rates t (p.slots t))
    (reg : CAt (c.arity+1) g (p.ray t))
    (he : tape (c.arity+1) g (p.ray t) = tape (c.arity+1) p.g (p.ray t))
    (vr : CAt (c.arity+1) v.g (p.ray t))
    (hr : CAt (c.arity+1) h (p.ray t))
    (hv : tape (c.arity+1) h (p.ray t) = tape (c.arity+1) v.g (p.ray t)) :
    ({ p with path := (g, p.slots) } : Play c).linVelocity u (h, v.slots) t =
      p.linVelocity u v t := /-impl-/ by
  obtain ⟨a, b⟩ := transfer ok reg he
  refine (eval_lin (u := u) (v := (h, v.slots)) a hr).trans (Eq.trans ?_ (eval_lin ok vr).symm)
  rw [b]
  exact congrArg _ (Prod.ext rfl (Prod.ext (congrArg cutTape hv) rfl))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.DataJet
