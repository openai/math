module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.APIVCore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.APIImage
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Root.Exchanges

/-!
# The critical gradient estimate

Comparison with ADS Xray (summation) and its use in Y.

`critical` proves the critical estimates for the residual, both in
value and at one variation of the state. The comparison in
`Exchanges` and the pair-opening identities (`OpeningAPI`)
handle the cubic, exchange, and source terms. The rest is paid
using higher product estimates in `Higher`. The decompositions
of the nonlinear gradient and its derivative are provided
by `FormAPI`.

Here we handle all the prices with a slot fee. The main state
`x` has size about `l` (this can vary with the application)
and is regular and dispersed up to a fractional tail of size
`β`. Variation `y` and test `t` need not be regular or dispersed.
The fee per `x` slot is

```
   a = l × (dust + β)
```

where `dust` is a tiny power. We'll thus get a double or single
dispersion gain (value respectively derivative). The price is
a simple polynomial in frequency × fee; see `pay_value`,
`pay_change`.

One more task here is reflection algebra. For reflected-parity
inputs we can assume this parity on the test as well.

See `Null.API.Critical` for statements.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Root

set_option autoImplicit false

noncomputable section
section

open Ultra Micro RM Years Action MeasureTheory
open scoped Real Years.TimePrice FastInstances FastInstances.Normed

open Null.Diag Front

section

/-! ## The principal forms and the errors -/

variable [Request] [Design] [Scene] [Potentials] [Press] [UIdx] [Horizon]

/-- One sided contribution of the linear veil. -/
def halfFill (x y t : RunField) : ℂ :=
  fill (linearVeil x) y t / 2

def model3 (x y t : RunField) : ℂ :=
  halfFill x y t + halfFill y x t + softTerm x y t

def model4 (x y z t : RunField) : ℂ :=
  fill (pairVeil (wavePart x) (wavePart y)) z t

def modelF (F : RawField) (x t : RunField) : ℂ :=
  fill (forceVeil F) x t

lemma principal_model (F x t) :
    potentialTerm F x x t + softTerm x x t =
      modelF F x t + model3 x x t + model4 x x x t := by
  unfold model3 model4 modelF halfFill fill potentialTerm potential
  rw [Veil.op_append, Veil.op_append, MatOp.add_ap, MatOp.add_ap,
    linear_cbra.two.map_add, linear_cbra.two.map_add]
  ring

lemma model3_symm (h : PotentialLaws) (x y t) : model3 x y t = model3 y x t := by
  unfold model3
  rw [h.soft_symm]
  abel

omit [Request] [Design] [Scene] [Potentials] [Press] [UIdx] [Horizon] in
lemma eval_matrix {I J : Type} {x : Arr I} : Laws (fun T : MatOp I J => T x) :=
  ⟨fun _ _ => MatOp.add_ap .., fun _ _ => MatOp.smul_ap ..⟩

lemma linear_model3 (h : PotentialLaws) : Laws₃ model3 := by
  have m : Laws₃ halfFill := by
    unfold halfFill fill
    exact
      ⟨(linear_cbra.two.comp (eval_matrix.comp h.linear)).div,
       (linear_cbra.two.comp (linear_ap.comp linear_ap)).div,
       (linear_cbra.one.comp linear_ap).div⟩
  unfold model3
  exact ⟨(m.one.add m.two).add (h.soft_left ..),
    (m.two.add m.one).add (h.soft_right ..),
    (m.three.add m.three).add (h.soft_test ..)⟩

lemma linear_model4 (h : PotentialLaws) : Laws₄ model4 := by
  unfold model4 fill
  exact
    ⟨linear_cbra.two.comp (eval_matrix.comp (Laws.comp (L := wavePart.run) (h.pair_left _) linear_ap)),
     linear_cbra.two.comp (eval_matrix.comp (Laws.comp (L := wavePart.run) (h.pair_right _) linear_ap)),
     linear_cbra.two.comp (linear_ap.comp linear_ap),
     linear_cbra.one.comp linear_ap⟩

lemma linear_modelF (F) : Laws₂ (modelF F) := by
  unfold modelF fill
  exact ⟨linear_cbra.two.comp (linear_ap.comp linear_ap),
    linear_cbra.one.comp linear_ap⟩

variable [KitPt] [StagePt] [RawKit] [Tie]

def loss3 (x y t : RunField) : ℂ :=
  gThree inj(x) inj(y) inj(t) - model3 x y t

def loss4 (x y z t : RunField) : ℂ :=
  gFour inj(x) inj(y) inj(z) inj(t) - model4 x y z t

def lossF (F : RawField) (x t : RunField) : ℂ :=
  -(2 * cbra link(x, t) F) - modelF F x t

lemma linear_loss3 (h : PotentialLaws) : Laws₃ loss3 := by
  unfold loss3
  have v := linear_model3 h
  exact ⟨(linear_gThree.one.comp linear_ap).sub v.one,
    (linear_gThree.two.comp linear_ap).sub v.two,
    (linear_gThree.three.comp linear_ap).sub v.three⟩

lemma linear_loss4 (h : PotentialLaws) : Laws₄ loss4 := by
  unfold loss4
  have v := linear_model4 h
  exact ⟨(linear_gFour.one.comp linear_ap).sub v.one,
    (linear_gFour.two.comp linear_ap).sub v.two,
    (linear_gFour.three.comp linear_ap).sub v.three,
    (linear_gFour.four.comp linear_ap).sub v.four⟩

omit [StagePt] [RawKit] in
lemma linear_lossF (F) : Laws₂ (lossF F) := by
  unfold lossF
  have v := linear_modelF F
  exact ⟨(linear_cbra.one.comp (linear_tie.one.comp linear_ap)).mul.neg.sub v.one,
    (linear_cbra.one.comp (linear_tie.two.comp linear_ap)).mul.neg.sub v.two⟩

/-! ## Expansion along lines -/

lemma residual_line (F x y t) :
    (fun z : ℂ => residual F (x + z • y) t) =
      (fun z : ℂ => gGrad F (inj(x) + z • inj(y)) inj(t) + cbra inj(t) F -
        (modelF F (x + z • y) t +
          model3 (x + z • y) (x + z • y) t +
          model4 (x + z • y) (x + z • y) (x + z • y) t)) := by
  funext z
  rw [residual, gForce_line, sub_sub, principal_model]

lemma residual_deriv (h : PotentialLaws) (F x y t) (z : ℂ) :
    HasDerivAt (fun ζ : ℂ => residual F (x + ζ • y) t)
      (deriv (fun ζ : ℂ => gGrad F (inj(x) + ζ • inj(y)) inj(t)) z -
        (modelF F y t + 2 * model3 y (x + z • y) t +
          (model4 y (x + z • y) (x + z • y) t +
           (model4 (x + z • y) y (x + z • y) t + model4 (x + z • y) (x + z • y) y t)))) z := by
  rw [residual_line]
  refine ((differentiable_gGrad_line _ _ _ _ z).hasDerivAt.add_const _).sub ?_
  have a : Laws₂ (model3 · · t) := ⟨(linear_model3 h).one, (linear_model3 h).two⟩
  have b : Laws₃ (model4 · · · t) :=
    ⟨(linear_model4 h).one, (linear_model4 h).two, (linear_model4 h).three⟩
  have l := Stroke.line (z := z) x y
  apply HasDerivAt.add
  · apply HasDerivAt.add
    · exact (Stroke.linear (linear_modelF F).one l).hasDerivAt
    · simpa only [model3_symm h (x + z • y) y t, two_mul] using (a.stroke l l).hasDerivAt
  · exact (b.stroke l l l).hasDerivAt

lemma residual_diff (h : PotentialLaws) (F x y t) :
    Differentiable ℂ (fun z : ℂ => residual F (x + z • y) t) :=
  fun z => (residual_deriv h F x y t z).differentiableAt

lemma linear_test (h : PotentialLaws) (F x) : Laws (residual F x) := by
  unfold residual potentialTerm
  exact (((linear_gForce).add (linear_cbra.one.comp linear_ap)).sub
    (linear_cbra.one.comp linear_ap)).sub (h.soft_test ..)

end

section

variable [Request] [Design] [Scene] [Kit] [Stage] [RawKit] [Tie] [TieAPI] [RawFormAPI]

lemma gFour_comm [Pace] [Span] (x y z t : Hy RawField) :
    Ev (gFour x y z t = gFour y x z t) := by
  filter_upwards [RawFormAPI.cubic_swap01] with _ a
  unfold gFour
  rw [TieAPI.tie_comm x y, a x y]

-- Common assumptions for the expansions.

set_option linter.unusedSectionVars false

variable [Potentials] [Press] [Pace] [Span] [GoodSpan] [FormAPI] [PotentialAlgebra]
variable {F : Hy RawField} {x y t : Hy RunField}

lemma expansion (g : Conorm F) (hx : Conorm inj(x)) (ht : Conorm inj(t)) :
    Ev (residual F x t =
      lossF F x t + loss3 x x t + loss4 x x x t + gRest inj(x) inj(t)) := by
  filter_upwards [FormAPI.expansion g hx ht] with _ h
  rw [residual, gForce, h, sub_sub, principal_model]
  unfold loss3 loss4 lossF
  abel

lemma deriv_expansion (g : Conorm F) (hx : Conorm inj(x)) (hy : Conorm inj(y))
    (ht : Conorm inj(t)) :
    Ev (deriv (fun z : ℂ => residual F (x + z • y) t) 0 =
      lossF F y t + 2 * loss3 y x t +
        loss4 y x x t + loss4 x y x t + loss4 x x y t + dRest inj(x) inj(y) inj(t)) := by
  filter_upwards [FormAPI.deriv_expansion g hx hy ht, PotentialAlgebra.laws,
    gFour_comm inj(x) inj(y) inj(x) inj(t)] with _ h l c
  rw [(residual_deriv l F x y t 0).deriv, h, zero_smul, add_zero]
  unfold loss3 loss4 lossF
  rw [c]
  ring

end

/-! ## Reading the principal terms

Given our opening formulas and estimates, the errors from
the polarized models are paid at the same rates as for the
principal terms comparison in `Exchanges`.
-/

section

-- Common context for groups of estimates

set_option linter.unusedSectionVars false

variable [Request] [Design] [Scene] [Pace] [Span] [Mosaic]
variable [GoodSpan] [Timing] [Sparse] [SiteAPI] [MosaicOK] [LocalGeoAPI] [CutAPI]
variable [Kit] [Stage] [KitSym] [TieSym] [RawKit] [Front.RakeData]
variable [RoughAPI] [ConAPI] [GalaxyAPI] [BrightSky] [BaseAPI] [TimeAPI] [PaneAPI]
variable [RunAPI] [ExtractionCost] [RawBasic] [MirrorOK] [BandsAPI] [ExtractionBandsAPI]
variable [TieAtomAPI] [SlotAPI] [BreachAPI] [ScoreAPI]
variable [KitCost] [KitBasic] [StageOK] [RawCost] [RawFormAPI]
variable [Core.SessionAPI]
variable [ReadAPI] [Edge.WallAPI] [ExclusionAPI]
variable [Tie] [TieFormula] [DyadAPI]
variable [KernelAPI] [ThroughAPI] [Edge.ExteriorAPI]
variable [Press] [Potentials] [OpeningAPI] [PotentialAlgebra] [TieAPI] [FormAPI]

variable {i : HPane} {F : Hy RawField}
variable {x y z t : Hy RunField} {a b c d : Hy ℝ}

lemma pay_F (g : GoodForce F) (hx : Leaf i x a) (ht : Leaf i t b) :
    ‖lossF F x t‖ ≲[faint] ceiling(i) * m * dust * a * b := by
  refine Reduces.two hx ht (.of_forall (linear_lossF F)) ?_
  intro x t a b hx ht
  have p := OpeningAPI.force g hx.toTested ht.toTested hx.mirror ht.mirror
  exact pay_eq (.of_forall (by intro; unfold lossF modelF; ring))
    (pay_sub (pay_scale (-2) (totalF g hx ht))
      (p.trans (by price [hx.low, ht.low])))

lemma pay_3 (hx : Leaf i x a) (hy : Bud i y b) (ht : Leaf i t c) :
    ‖loss3 x y t‖ ≲[faint] ceiling(i) * a * b * c := by
  refine Reduces.three hx hy ht (PotentialAlgebra.laws.mono fun h => linear_loss3 h) ?_
  rintro x y t a b c hx ⟨hy, r⟩ ht
  have p := OpeningAPI.linear hx.toTested hy.toTested ht.toTested hy.mirror ht.mirror
  have q := OpeningAPI.linear hy.toTested hx.toTested ht.toTested hx.mirror ht.mirror
  refine pay_eq ?_
    (pay_sub (total_trilinear hx hy ht (.inr (.inl r)))
      ((pay_div 2 (pay_add p q)).trans (by price [hx.low, hy.low, ht.low])))
  filter_upwards [OpeningAPI.soft ht.mirror x y] with _ h
  rw [loss3, model3, halfFill, halfFill, h]
  ring

lemma pay_4 (hx : Leaf i x a) (hy : Leaf i y b) (hz : Leaf i z c) (ht : Leaf i t d) :
    ‖loss4 x y z t‖ ≲[faint] ceiling(i)^2 * a * b * c * d := by
  refine Reduces.four hx hy hz ht (PotentialAlgebra.laws.mono fun h => linear_loss4 h) ?_
  intro x y z t a b c d hx hy hz ht
  have p := OpeningAPI.pair hx.toTested hy.toTested hz.toTested ht.toTested hz.mirror ht.mirror
  exact pay_eq (.of_forall (by intro; unfold loss4 model4; ring))
    (pay_sub (total_four hx hy hz ht)
      (p.trans (by price [hx.low, hy.low, hz.low, ht.low])))

/-! ## Basic payment with reflected test -/

lemma pay_value (g : GoodForce F) (hx : Bud i x a) (ht : Leaf i t 1)
    (hp : Ev (0 ≤ a)) (hl : m * dust ≲[faint] a)
    (cx : Conorm inj(x)) (ct : Conorm inj(t)) :
    ‖residual F x t‖ ≲[faint] a * price (ceiling(i)) a := by
  refine pay_eq (expansion g.motif.conorm cx ct)
    (pay_add (pay_add (pay_add ?_ ?_) ?_) (higher hx hp ht))
  · exact (pay_F g hx.leaf ht).trans (by unfold price; price [hp, hl])
  · exact (pay_3 hx.leaf hx ht).trans (by unfold price; price [hp])
  · exact (pay_4 hx.leaf hx.leaf hx.leaf ht).trans (by unfold price; price [hp])

lemma pay_change (g : GoodForce F) (hx : Bud i x a) (hy : Leaf i y 1) (ht : Leaf i t 1)
    (hp : Ev (0 ≤ a)) (hl : m * dust ≲[faint] a)
    (cx : Conorm inj(x)) (cy : Conorm inj(y)) (ct : Conorm inj(t)) :
    ‖deriv (fun z : ℂ => residual F (x + z • y) t) 0‖ ≲[faint] price (ceiling(i)) a := by
  refine pay_eq (deriv_expansion g.motif.conorm cx cy ct)
    (pay_add (pay_add (pay_add (pay_add (pay_add ?_ ?_) ?_) ?_) ?_) (higher_d hx hp hy ht))
  · exact (pay_F g hy ht).trans (by unfold price; price [hp, hl])
  · exact pay_scale _ ((pay_3 hy hx ht).trans (by unfold price; price [hp]))
  · exact (pay_4 hy hx.leaf hx.leaf ht).trans (by unfold price; price [hp])
  · exact (pay_4 hx.leaf hy hx.leaf ht).trans (by unfold price; price [hp])
  · exact (pay_4 hx.leaf hx.leaf hy ht).trans (by unfold price; price [hp])

end

/-! ## Projecting the test onto the wall parity -/

section

variable [Request] [Design] [Scene] [Press]

/-- Applying a veil to a conic wave field gives a finite spectrum:
cone and spatial cutoff together. -/
lemma veil_finite [JointAPI] [BaseAPI] [UIdx]
    (h : Press.Rules) (n : 0.3 + N ^ (-0.7 : ℝ) ≤ 0.5)
    (v : Veil) {x : WaveField} (hx : InCone 0.3 x) :
    FinSupp (v.op x) := by
  have c := h.cone (w := 0.3) (by norm_num) (by norm_num) v hx
  obtain ⟨r, g⟩ := ((List.finite_toSet v).image PartVeil.p).bddAbove
  refine (finite_full_le (7 * (32 * r))).subset fun j hj => ?_
  obtain ⟨_, k, _⟩ := exists_of_ap_ne hj
  obtain ⟨u, m, b⟩ := h.veil_op v k
  change lam j.1 ≤ _
  have l := (c.support_lam n hj).2
  have s : u.p ≤ r := g ⟨_, m, rfl⟩
  have e := b.band_out.2
  linarith

omit [Request] [Design] [Scene] [Press] in
lemma wave_mirror [AlignedAPI] (x : RunField) :
    wavePart (reflectRun .wall x) = reflectWave .wall (wavePart x) := by
  rw [reflectRun_ap, wavePart, sumLeft_sumPair]

omit [Request] [Design] [Scene] [Press] in
lemma fits_wave {x : RunField} (hx : Fits 1 x) : Fits 1 (wavePart x) :=
  (mbd_sumLeft 1).maps.ap hx

variable [Pace] [Kit] [Stage] [Potentials] [RakeData] [WGeo.Yard]
variable [AlignedAPI] [BaseAPI] [MirrorOK] [JointAPI] [PressAPI] [PotentialOK] [Span]

lemma potential_mirror {x t : Hy RunField}
    (hc : Ev (InCone 0.3 (wavePart x))) (hx : Reflected x) (ht : Ev (Fits 1 t))
    (F : Hy RawField) :
    Ev (potentialTerm F x x (reflectRun .wall t) = potentialTerm F x x t) := by
  have n : Ev (0.3 + N ^ (-0.7 : ℝ) ≤ 0.5) := by
    have s : Ev (N ^ (-0.7 : ℝ) ≤ 0.2) := by price []
    exact s.mono fun _ => by linarith
  filter_upwards [hc, hx, ht, n, PressAPI.rules, PotentialOK.mirror] with _ hc hx ht n r m
  have a := mirror_cbra MirrorOK.wave .wall (fits_wave ht)
    ((veil_finite r n (potential F x) hc).fits 1)
  rw [← wave_mirror t, ← (MirrorOK.wave.rowFin _).mul_ap, m, (r.localTime _).rowFin.mul_ap,
    ← wave_mirror x, hx] at a
  unfold potentialTerm
  exact a

end

section

-- Common context for groups of estimates

set_option linter.unusedSectionVars false

variable [Request] [Design] [Scene] [Pace] [Mosaic]
variable [Timing] [Sparse] [SiteAPI] [MosaicOK] [LocalGeoAPI] [CutAPI]
variable [Kit] [Stage] [KitSym] [TieSym] [RawKit] [Front.RakeData]
variable [RoughAPI] [ConAPI] [GalaxyAPI] [BrightSky] [BaseAPI] [TimeAPI] [PaneAPI]
variable [RunAPI] [ExtractionCost] [RawBasic] [MirrorOK] [BandsAPI] [ExtractionBandsAPI]
variable [TieAtomAPI] [SlotAPI] [BreachAPI] [ScoreAPI]
variable [KitCost] [KitBasic] [StageOK] [RawCost] [RawFormAPI]
variable [Core.SessionAPI]
variable [ReadAPI] [Edge.WallAPI] [ExclusionAPI]
variable [Tie] [TieFormula] [DyadAPI]
variable [KernelAPI] [ThroughAPI] [Edge.ExteriorAPI]
variable [Press] [Potentials] [OpeningAPI] [PotentialAlgebra] [TieAPI] [FormAPI]
variable [CastAPI] [WGeo.Yard] [AlignedAPI] [JointAPI] [PressAPI] [PotentialOK]

variable {i : HPane} {F : Hy RawField} {x y t : Hy RunField}

section
variable [Span] [GoodSpan]

/-- Reflection and domain assumptions needed for projection. -/
structure Entry (x : Hy RunField) : Prop where
  cone : Ev (InCone 0.3 (wavePart x))
  mirror : Reflected x
  conorm : Conorm x
  paired : Conorm inj(x)

lemma tested_entry (hx : Tested i x) (mx : Reflected x) : Entry x :=
  ⟨hx.cone, mx, hx.motif.conorm, (ready_inject hx.toPlayer).motif.conorm⟩

lemma Entry.scale (hx : Entry x) (z : Hy ℂ) : Entry (z • x) := by
  refine ⟨hx.cone.mono ?_, hx.mirror.mono ?_, hx.conorm.smul z, ?_⟩
  · intro _ g; rw [map_smul]; exact g.smul z
  · intro _ g; rw [map_smul, g]
  · simp only [map_smul]
    exact hx.paired.smul z

lemma Entry.add (hx : Entry x) (hy : Entry y) : Entry (x + y) := by
  refine ⟨(hx.cone.and hy.cone).mono ?_, (hx.mirror.and hy.mirror).mono ?_,
    hx.conorm.add hy.conorm, ?_⟩
  · intro _ g; rw [map_add]; exact g.1.add g.2
  · intro _ g; rw [map_add, g.1, g.2]
  · simp only [map_add]
    exact hx.paired.add hy.paired

lemma Entry.congr (hx : Entry x) (h : Ev (x = y)) : Entry y := by
  refine ⟨(hx.cone.and h).mono ?_, (hx.mirror.and h).mono ?_, hx.conorm.congr h,
    hx.paired.congr (h.mono (congrArg injectPair))⟩ <;>
    exact fun g => by simp only [← g.2]; exact g.1

lemma mirror_projects (t : Hy RunField) : Reflected (testMirror t) := by
  refine Ev.of_forall ?_
  intro; unfold testMirror; rw [map_smul, map_add, Cast.Wall.reflect_inv, add_comm]

lemma project (g : GoodForce F) (hx : Entry x) (ht : Tested i t) :
    Ev (residual F x t = residual F x (testMirror t)) := by
  have h := potential_mirror hx.cone hx.mirror ht.motif.ball.fits F
  have a := FormAPI.wall g.motif.conorm hx.conorm ht.motif.conorm
  have b := OpeningAPI.mirror t x x
  filter_upwards [h, a, b, hx.mirror, g.mirror, PotentialAlgebra.laws,
    inject_reflect ht.motif.conorm .wall,
    (ready_inject ht.toPlayer).motif.ball.fits, g.motif.ball.fits]
    with _ h a b m n l r i j
  have f := mirror_cbra MirrorOK.state .wall i j
  rw [n] at f
  rw [m, n] at a
  have u : residual F x (reflectRun .wall t) = residual F x t := by
    unfold residual
    rw [h, a, r, f, b]
  have w := linear_test l F x
  rw [testMirror, w.map_smul, w.map_add, u, smul_eq_mul]
  ring

lemma project_deriv (g : GoodForce F) (hx : Entry x) (hy : Entry y) (ht : Tested i t) :
    Ev (deriv (fun z : ℂ => residual F (x + z • y) t) 0 =
      deriv (fun z : ℂ => residual F (x + z • y) (testMirror t)) 0) := by
  have h : Ev (∀ z : ℂ, residual F (x + z • y) t = residual F (x + z • y) (testMirror t)) :=
    ev_forall.mpr fun z => project g (hx.add (hy.scale z)) ht
  exact h.mono fun g => by simp only [g]

/-! ## Applying with a stellar input -/

variable {l β : Hy ℝ}

lemma target_entry (h : Target i F x l β) : Entry x := by
  refine ((tested_entry h.stellar.toTested h.stellar.mirror).scale ↑l).congr ?_
  filter_upwards [h.pos] with _ p
  rw [Complex.coe_smul, smul_inv_smul₀ p.ne']

lemma target_fee (h : Target i F x l β) :
    Ev (0 ≤ l * (dust + β)) ∧ m * dust ≲[faint] l * (dust + β) := by
  price [h.lower, h.pos, h.stellar.beta_nonneg]

lemma basic (h : Target i F x l β) (ht : Tested i t) :
    ‖residual F x t‖ ≲[faint]
      l * price (ceiling(i)) l * (dust + β^2) := by
  have e := target_entry h
  refine pay_eq (project h.good e ht)
    ((pay_value h.good (bud_star h.stellar h.pos) (leaf_one ht.mirror (mirror_projects _))
      (target_fee h).1 (target_fee h).2 e.paired
      (ready_inject ht.mirror.toPlayer).motif.conorm).trans ?_)
  unfold price
  price [h.pos, h.stellar.beta_nonneg, h.stellar.beta_le]

lemma variation (h : Target i F x l β) (ht : Tested i t) (hy : Tested i y) (hs : Reflected y) :
    ‖deriv (fun z : ℂ => residual F (x + z • y) t) 0‖ ≲[faint]
      price (ceiling(i)) l * (dust + β) := by
  have e := target_entry h
  have u := tested_entry hy hs
  refine pay_eq (project_deriv h.good e u ht)
    ((pay_change h.good (bud_star h.stellar h.pos) (leaf_one hy hs)
      (leaf_one ht.mirror (mirror_projects _))
      (target_fee h).1 (target_fee h).2 e.paired u.paired
      (ready_inject ht.mirror.toPlayer).motif.conorm).trans ?_)
  unfold price
  price [h.pos, h.stellar.beta_nonneg, h.stellar.beta_le]

end

public theorem critical : Critical where
  basic := basic
  variation := variation
  tie_small h _ := (tie_small h h).norm
  differentiable := PotentialAlgebra.laws.mono fun h => residual_diff h

end

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Null.Root.critical

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Root
