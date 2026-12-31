module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseCodec
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFixedPrice
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Soft.PinProof.AtPlane

/-!
# Displacement operator inversion

On either background (plane or pilot), with widths up to twice
the main band. Includes the estimate on the perturbation, paying
special attention to the toric means.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Soft.PinProof

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped XPay

open ZoomCalc
open scoped Matrix ComplexConjugate ZoomCalc.Tablet FastAdd

variable [Zoom]

variable {G H : Rest} {w p q r : ℝ} {l : Label} {X : K4} {Z Z' : Song}

section Scenes
variable [Request] [Design] [Forecast]

def ground (s : Stage) : Option Rest → Rest
| none => s.rest
| some G => pen s G

def toneAt (s : Stage) (o : Option Rest) (i : Beat) : Label :=
  (if o.isSome then (lab s i).1 else (0,0), twist s i)

abbrev edge (s : Stage) (o : Option Rest) (i : Beat) :=
  track (toneAt s o i) (ground s o) 0

/-- Full displacement response. -/
abbrev response (s : Stage) (o : Option Rest) (i : Beat) :=
  sway (ground s o) (toneAt s o i)

/-- Working hypotheses at a width. -/
structure Scene (s : Stage) (o : Option Rest) (i : Beat) (w : ℝ) : Prop
    extends FitsWidth s i w where
  cap : w ≤ 2*s.bandN
  facing : Facing (ground s o) (toneAt s o i) w
  rev : (ground s o).Reversible
  near (X : K4) : Price 0 (X 2) → Price (s.fy 0.3) ((ground s o).g X - s.rest.g X)

variable {s : Stage} {i : Beat} {o : Option Rest}

theorem toneAt_none (s : Stage) (i : Beat) : toneAt s none i = tint s i := rfl

theorem toneAt_some (s : Stage) (G : Rest) (i : Beat) : toneAt s (some G) i = lab s i := rfl

theorem toneAt_neg (s : Stage) (o) (i : Beat) : toneAt s o (-i) = -toneAt s o i := by
  cases o
  · simp [toneAt_none,tint,lab_neg,Label.ell]
  · exact lab_neg ..

theorem toneAt_zero (s : Stage) (o) : toneAt s o 0 = 0 := by
  cases o
  · rw [toneAt_none,tint,lab_zero]; rfl
  · exact lab_zero _

theorem twist_neg (s : Stage) (i : Beat) : twist s (-i) = -twist s i :=
  congrArg Label.ell (lab_neg ..)

theorem twist_zero (s : Stage) : twist s 0 = 0 :=
  congrArg Label.ell (lab_zero s)

theorem twist_lifts (s : Stage) : Lifts (twist s) := (lab_lifts s).snd

theorem toneAt_lifts (s : Stage) (o) : Lifts (toneAt s o) := by
  cases o
  · exact (LiftsOn.const _).pair (twist_lifts s)
  · exact lab_lifts s

theorem Scene.neg (C : Scene s o i w) : Scene s o (-i) w :=
  ⟨⟨C.stage, tick_neg.mpr C.tick, C.plane, by rw [twist_neg]; exact C.tone.neg⟩,
    C.cap, by rw [toneAt_neg]; exact C.facing.neg, C.rev,C.near⟩

theorem Scene.mono (C : Scene s o i w) (e : w ≤ r) (b : r ≤ 2*s.bandN) : Scene s o i r :=
  ⟨C.toFitsWidth.mono e, b, C.facing.mono e, C.rev,C.near⟩

theorem Scene.top (C : Scene s o i w) : Scene s o i (2*s.bandN) :=
  C.mono C.cap le_rfl

private theorem weight (s : Stage) (j) : Price 0 (dilWeight s.α j) := by
  have h := (exactPrice_alpha s).price.mono (shrink_pos s).le
  fin_cases j
  · exact h
  · exact (h.pow 2).mono (by simp)
  · exact h
  · exact Price.one

theorem uniform_pen (hu : UniformZ w G.g) (s : Stage) : UniformZ w (pen s G).g := by
  have h := hu.pre_linear (w := w) (dilLin s.α) (fun x hx =>
    high_pi_iff.mpr fun j => ((weight s j).mul_high (hx.apply j)).mono (by simp))
  exact .matrix fun j k => (UniformZ.const _).mul' (h.entry j k)

theorem close_pen (hh : ClosePilot G H p) (s : Stage) :
    Price (p - s.fy 1) ((pen s G).g - (pen s H).g) := by
  rw [pen,pen,Rest.pen_g,Rest.pen_g,← penF_sub]
  refine fun X j k => ?_
  rw [penF_apply]
  exact ((((weight s j).mul (weight s k)).div ((exactPrice_alpha s).pow 2).low).mul
    ((hh.1.apply _).entry _ _)).mono (by norm_num; linarith [show 2*shrink s ≤ s.fy 1 by xpay s.weight_pos []])

variable [ProfileTheory]

theorem vacuum_pen (hc : Calm s G) (hx : Price 0 (X 2)) :
    (pen s G).Vacuum X :=
  (hc.timber.valid.field.pen_vacuum (alpha_pos s).ne' X).mpr
    (hc.vacuum_core (hx.mono (neg_nonpos.mpr (bandR_pos s).le)))

private theorem pen_price (hs : s.Valid) (hc : Calm s G) (hx : Price 0 (X 2)) :
    Price 0 ((pen s G).g X) ∧ Price (s.fy 0.3) ((pen s G).g X - s.rest.g X) :=
  let t := ((hc.thin_min hs).2.fieldTape.tape_pen hc.timber (exactPrice_alpha s)
    le_rfl (le_refl 0) (by xpay s.weight_pos []) (X := X) (by simpa)).g
  ⟨t.plus.mono (by simp), t.gap.mono (by xpay s.weight_pos [])⟩

theorem scene_pen (hs : s.Valid) (hc : Calm s G) (hi : Tick s i)
    (ht : Thin s G w) (hw : w ≤ 2*s.bandN) (hl : Price (-w) (lab s i)) :
    Scene s (some G) i w := by
  have gv := hc.timber.valid.field
  have nz := (alpha_pos s).ne'
  have P (X : K4) := pen_price (X := X) hs hc
  have f : FrameOK (pen s G) :=
    ⟨gv.pen nz, gv.pen_gaussian hc.timber.gaussian nz,
     ⟨0, fun X hx => vacuum_pen hc ((show High 0 (X 2) by simpa [disc] using hx).price)⟩,
     fun X hx => (P X hx).1⟩
  exact ⟨⟨hs,hi,ht.2,hl.snd⟩,hw,
    ⟨f,ht.nonneg,uniform_pen ht.1 s,hl⟩,hc.reversible.pen _,fun X hx => (P X hx).2⟩

theorem scene_band (hs : s.Valid) (hc : Calm s G) (hi : Tick s i) :
    Scene s (some G) i s.bandN :=
  scene_pen hs hc hi (hc.thin hs) (by xpay s.weight_pos []) (hi.price hs)

variable [PlaneTheory]

theorem scene_plane (F : FitsWidth s i w) (hw : w ≤ 2*s.bandN) : Scene s none i w :=
  have g := F.plane.geometry
  have f : FrameOK s.rest :=
    ⟨g.valid,g.gaussian,⟨0,fun X _ => g.vacuum X⟩,fun X hx =>
      (F.plane.fieldTape.tape (le_refl 0) (X := X) (by simpa) 0).g.center.mono (by simp)⟩
  ⟨F,hw,⟨f,F.nonneg,g.metric_uniform,⟨⟨.zero,.zero⟩,F.tone⟩⟩,g.reversible,
    fun _ _ => by rw [ground,sub_self]; exact Price.zero⟩

theorem Scene.plain (C : Scene s o i w) : Scene s none i w :=
  scene_plane C.toFitsWidth C.cap

theorem scene_low (hs : s.Valid) (hi : Tick s i) :
    Scene s none i (freqLow s) :=
  scene_plane ⟨hs,hi,plane_valid_mono hs.frame.plane (by xpay s.weight_pos []),
    (hi.price_freqLow hs).snd⟩ (by xpay s.weight_pos [])

end Scenes

/-! ## Cost of motion

Local price modulo a constant translation.
-/

variable {u v : Motion}

def Drift (c : Fin 4 → KC) := ∀ j, ¬ toric j → c j = 0

def PartCost (p : ℝ) (u : Motion) (X : K4) (w : ℝ) :=
  ∃ c, Drift c ∧ ∀ Y ∈ disc w X, Price p (u Y - c)

theorem partCost_plain (hp : ∀ Y ∈ disc w X, Price p (u Y)) :
    PartCost p u X w :=
  ⟨0,fun _ _ => rfl,fun Y hy => by simpa using hp Y hy⟩

theorem pullLie_sub [ArcTheory] (G : Rest) (hu : Reg u) (hv : Reg v) :
    pullLie G (u-v) = pullLie G u - pullLie G v :=
  eq_sub_of_add_eq ((pullLie_add G (hu.sub hv) hv).symm.trans (by rw [sub_add_cancel]))

section Lie

variable [ArcTheory]

theorem D_price {f : K4 → KC} (hf : UniformZ w f)
    (hp : ∀ Y ∈ disc w X, Price p (f Y)) (j) : Price (p-w) (Cal.D j f X) := by
  have h : Price 0 (Pi.single j (1:K) : K4) := by
    intro k
    rw [Pi.single_apply]; split
    · exact Price.one
    · exact Price.zero
  simpa [Cal.D_zoom] using (hf.hol X).price_difZ_disc hp mem_disc_self h

theorem D_sub {f g : K4 → KC} (hf : Reg f) (hg : Reg g) (i X) :
    Cal.D i (fun Y => f Y - g Y) X = Cal.D i f X - Cal.D i g X :=
  ((D_has hf X i).sub (D_has hg X i)).difZ

omit [ArcTheory] in
theorem D_toric {f : K4 → KC} (hf : Still f) {j} (hj : toric j) (X) : Cal.D j f X = 0 := by
  rw [Cal.D_zoom, ← difZ_const (f X) X (0:K4)]
  apply difZ_congr_line
  refine .of_forall fun t => ?_
  rw [← hf.section_eq (X+_), ← hf.section_eq X]
  rcases hj with rfl|rfl <;> simp

omit [ArcTheory] in
theorem lie_eq (g : MF) (u : Motion) (X i j) :
    EE.Spot.lieCov u g X i j = ∑ a,
      (u X a * Cal.D a (fun Y => g Y i j) X +
        Cal.D i (fun Y => u Y a) X * g X a j +
        Cal.D j (fun Y => u Y a) X * g X i a) := rfl

theorem lie_sub {g k : MF} (hg : Reg g) (hk : Reg k) (u : Motion) :
    EE.Spot.lieCov u (g-k) = EE.Spot.lieCov u g - EE.Spot.lieCov u k := by
  funext X; apply Matrix.ext; intro i j
  simp only [Pi.sub_apply,Matrix.sub_apply,lie_eq,D_sub (hg.entry i j) (hk.entry i j),
    ← Finset.sum_sub_distrib,mul_sub]
  exact Finset.sum_congr rfl fun _ _ => by abel

theorem lie_cost {g : MF} (ug : UniformZ w g) (hg : Still g)
    (pg : ∀ Y ∈ disc w X, Price q (g Y)) (hu : UniformZ w u)
    (pc : PartCost p u X w) :
    Price (p+q-w) (EE.Spot.lieCov u g X) := by
  obtain ⟨c,d,h⟩ := pc
  refine price_matrix_iff.mpr fun i j => ?_
  rw [lie_eq]
  apply Price.sum
  intro a _
  have du k : Price (p-w) (Cal.D k (fun Y => u Y a) X) := by
    have e := D_price ((hu.apply a).sub' (.const (c a))) (fun Y hy => (h Y hy).apply a) k
    rw [D_sub (.of_uniform (hu.apply a)) (.const _),Cal.D_zoom _ (fun _ => c a),difZ_const,sub_zero] at e
    exact e
  have g0 := (pg X mem_disc_self).entry
  refine (Price.add ?_ (((du i).mul (g0 _ _)).mono (by linarith))).add
    (((du j).mul (g0 _ _)).mono (by linarith))
  by_cases t : toric a
  · rw [D_toric (hg.entry _ _) t,mul_zero]
    exact Price.zero
  have pu : Price p (u X a) := by simpa [d a t] using (h X mem_disc_self).apply a
  exact (pu.mul (D_price (ug.entry i j) (fun Y hy => (pg Y hy).entry i j) a)).mono (by linarith)

end Lie

theorem stays (hw : 0 ≤ w) {j} (hx : Price 0 (X j))
    {Y} (hy : Y ∈ disc w X) : Price 0 (Y j) := by
  simpa using ((((mem_disc.mp hy).apply j).price.mono hw).add hx)

namespace Facing

variable [ArcTheory] [ProfileTheory] {l' : Label}

theorem lie_price (F : Facing G l w) (hx : Price 0 (X 2))
    (hu : UniformZ w u) (pc : PartCost p u X w) :
    Price (p-w) (pullLie G u X) :=
  (lie_cost F.ugc F.valid.field.still_gc
    (fun Y hy => F.gc Y (stays F.nonneg hx hy)) hu pc).mono (by simp)

theorem lie_lip (F : Facing G l w) (B : Facing H l' w)
    (near : ∀ Y, Price 0 (Y 2) → Price q (G.g Y - H.g Y))
    (hx : Price 0 (X 2))
    (hu : UniformZ w u) (hv : UniformZ w v)
    (base : PartCost p v X w) (pc : PartCost (p+q) (u-v) X w) :
    Price (p+q-w) (pullLie G u X - pullLie H v X) := by
  rw [← sub_add_sub_cancel (pullLie G u X) (pullLie G v X) (pullLie H v X)]
  apply Price.add
  · simpa [pullLie_sub G (.of_uniform hu) (.of_uniform hv)] using F.lie_price (u := u-v) hx (hu.sub' hv) pc
  · rw [pullLie,pullLie,← Pi.sub_apply,
        ← lie_sub (.of_uniform F.ugc) (.of_uniform B.ugc)]
    refine lie_cost (g := G.gc-H.gc) (F.ugc.sub' B.ugc) (F.valid.field.still_gc.sub B.valid.field.still_gc)
      (fun Y hy => ?_) hv base
    refine price_matrix_iff.mpr fun i j => ?_
    change Price _ (↑(G.g Y i j) - ↑(H.g Y i j) : KC)
    rw [← KC.ofK_sub]
    exact ((near Y (stays F.nonneg hx hy)).entry i j).ofK

end Facing

namespace Facing

variable [Surface] {h : MF} {l' : Label}

theorem track_price (F : Facing G l w) (uh : UniformZ w h)
    (hp : ∀ X, Price 0 (X 2) → Price p (h X)) :
    Price (p - 100*w) (track l G 0 h) :=
  (F.mom.price (.of_uniform uh) F.nonneg F.marked (fun _ _ => uh.hol _)
    (fun _ hx => hp _ ((show High w _ from by simpa [disc] using hx).price.mono F.nonneg))).2 l

variable [GenericTheory] [IntegrationTheory]

theorem track_local (F : Facing G l w) (uh : UniformZ w h)
    (hp : ∀ X, Price 0 (X 2) → Price 0 (X 0) → Price p (h X)) :
    Price (p - 100*w) (track l G 0 h) := by
  refine price_pi_iff.mpr ?_
  rintro ⟨k,a,b⟩
  have ww : Price 0 a.weight := by
    unfold Pair.weight
    split
    · exact Price.one
    · exact exact_two_c.price
  have us : UniformZ w (fun X => slot G h X a b) := by
    cases b
    · exact uh.entry _ _
    · exact (UniformZ.const _).mul' ((F.mom.uniform F.uni uh).entry _ _)
  refine (price_coeff _ (slice_uniform us 0).lifts (price_pi_iff.mpr fun t => ?_)).apply k
  cases b
  · exact ((hp (section4 0 t) Price.zero Price.zero).mono (by linarith [F.nonneg])).entry _ _
  · exact left_small ww ((F.mom.price_local (.of_uniform uh) F.nonneg F.marked
      (X := section4 0 t) rfl (fun _ _ => uh.hol _)
      (fun _ hy => hp _ (stays F.nonneg Price.zero hy) (stays F.nonneg Price.zero hy))).entry _ _)

variable [Edge]

omit [Surface] [GenericTheory] [IntegrationTheory] in
theorem track_sub {k} (F : Facing G l w) (hh : Reg h) (hk : Reg k) :
    track l G 0 (h-k) = track l G 0 h - track l G 0 k :=
  eq_sub_of_add_eq ((F.rules.add _ _ (hh.sub hk) hk).symm.trans (by rw [sub_add_cancel]))

variable [ArcTheory] [ProfileTheory] [TransferTheory] [FilterTheory]

/-- A local estimate comparing responses (same twist) for nearby
shifts of a possibly huge input. -/
theorem compare (F : Facing G l w) (B : Facing H l' w) (e : l.ell = l'.ell)
    (near : ∀ X, Price 0 (X 2) → Price q (G.g X - H.g X))
    (hu : UniformZ w u) (hv : UniformZ w v)
    (pc : ∀ X, Price 0 (X 2) → PartCost p v X w)
    (diff : ∀ X, Price 0 (X 2) → Price 0 (X 0) → PartCost (p+q) (u-v) X w) :
    Price (p+q - 101*w) (track l G 0 (pullLie G u) - track l' H 0 (pullLie H v)) := by
  have hu' := F.pullLie_uniform hu
  have hv' := B.pullLie_uniform hv
  have e' : track l' H = track l H := by funext x f a; rw [track, track, e]
  rw [e', ← sub_add_sub_cancel _ (track l G 0 (pullLie H v)) _,
    ← F.track_sub (.of_uniform hu') (.of_uniform hv')]
  apply Price.add
  · exact (F.track_local (hu'.sub' hv') (fun X hx hx' =>
      F.lie_lip B near hx hu hv (pc X hx) (diff X hx hx'))).mono (by linarith)
  · have base {X : K4} (hx : X 2 ∈ disc w 0) : Price 0 (X 2) :=
      ((show High w _ from by simpa [disc] using hx).price.mono F.nonneg)
    exact ((F.mom.lip (.of_uniform hv') F.nonneg F.marked (fun _ _ => hv'.hol _)
      (fun _ hx => B.lie_price (base hx) hv (pc _ (base hx))) B.face B.marked
      (fun _ hx => near _ (base hx))).2 l).mono (by linarith)

end Facing

/-! ## The huge toric means -/

private theorem phase_sub_mul {a b : K} {c : KC} (h : Price p (↑(a-b) * c)) :
    Price p ((KC.phase a - KC.phase b) * c) := by
  by_cases e : a = b
  · rw [e,sub_self,zero_mul]; exact Price.zero
  obtain ⟨r,hr⟩ := exists_exact (sub_ne_zero.mpr e)
  have hc := h.div hr.ofK.low
  rw [mul_div_cancel_left₀ _ hr.ofK.low.ne_zero] at hc
  exact (hr.price.phase_sub.mul hc).mono (by linarith)

private theorem hum_osc {a b m : K} {c : KC}
    (h : Price p (↑m * c)) (hab : Price 0 (a-b)) :
    Price p (hum m c a - hum m c b) := by
  rw [hum_apply,hum_apply,← mul_sub,mul_comm]
  apply phase_sub_mul
  rw [← mul_sub,mul_comm m,KC.ofK_mul,mul_assoc]
  exact left_small hab.ofK h

variable [Request] [Design] [Forecast] {s : Stage} {i : Beat} {o : Option Rest} {M : Prop}

theorem winds_tint (s : Stage) (i : Beat) (Z X) :
    winds (tint s i) Z X = Z (X 3) := by
  funext j; simp [winds,paint,tint,Label.b,Label.q,part]

theorem Volume.tint_cost (h : Volume s i M p Z) (hw : 0 ≤ w) (X) :
    PartCost p (winds (tint s i) Z) X w := by
  choose c z hf hc using h
  refine ⟨fun j => hum (twist s i) (c j) (X 3), fun j hj => ?_, fun Y hy => ?_⟩
  · dsimp only; rw [z j (fun a => hj a.2),hum_zero]; rfl
  · rw [winds_tint]
    refine price_pi_iff.mpr fun j => ?_
    have hf' := (hf j).apply (Y 3)
    have hr := hf'.add (hum_osc (hc j) (((mem_disc.mp hy).apply 3).price.mono hw))
    rwa [Pi.sub_apply, sub_add_sub_cancel] at hr

private theorem lab_link (hs : s.Valid) (i : Beat) :
    ∃ t : K, Price (s.fy 0.3) t ∧ (lab s i).b = t * twist s i :=
  ⟨s.α * (s.ct * s.τ⁻¹),
   ((exactPrice_alpha s).price.mul (hs.frame.drift.ct_price.mul hs.frame.drift.τ_inv_price)).mono
      (by xpay s.weight_pos []),
   by rw [lab_b,twist,lab_ell,mul_assoc,mul_assoc,inv_mul_cancel_left₀ (show s.τ ≠ 0 from hs.frame.drift.τ_pos.ne')]⟩

theorem Volume.wind_correction (h : Volume s i M p Z) (hs : s.Valid) (hi : Tick s i)
    (o) (hx : Price 0 (X 0)) :
    Price (p + s.fy 0.3) (winds (toneAt s o i) Z X - winds (tint s i) Z X) := by
  cases o with
  | none => rw [toneAt_none,sub_self]; exact Price.zero
  | some G =>
    rw [winds_tint,toneAt_some]
    refine price_pi_iff.mpr fun j => ?_
    rw [Pi.sub_apply, winds, paint, lab_q, zero_mul, add_zero]
    change Price _ (KC.phase _ * part Z j _ - part Z j _)
    rw [← sub_one_mul, ← KC.phase_zero]
    apply phase_sub_mul
    rw [sub_zero,mul_comm (lab s i).b, KC.ofK_mul, mul_assoc]
    apply left_small hx.ofK
    obtain ⟨c,_,hf,hc⟩ := h j
    rw [← sub_add_cancel (part Z j) (hum (twist s i) c), Pi.add_apply,mul_add]
    apply Price.add
    · rw [add_comm p]
      exact ((lab_price hs hi).2.ofK.mono (by xpay s.weight_pos [])).mul (hf.apply _)
    · obtain ⟨t,ht,e⟩ := lab_link hs i
      rw [e,KC.ofK_mul,mul_assoc,hum_apply,← mul_assoc _ c]
      exact (ht.ofK.mul (hc.mul (Price.phase _))).mono (by linarith)

namespace Scene

theorem margin (C : Scene s o i w) :
    cost s w + s.fy 0.2 + 101*w ≤ s.fy 0.3 := by
  unfold cost
  xpay s.weight_pos [And.intro C.nonneg C.cap]

variable [ArcTheory] [TransferTheory] [FilterTheory] [ProfileTheory]
variable [ElemTheory] [Edge] [Surface] [GenericTheory] [IntegrationTheory] [PlaneTheory]

/-- The difference gains much more than the cost of inversion. -/
theorem correction (C : Scene s o i w) (hz : Voiced (twist s i) w Z)
    (hp : Volume s i M p Z) :
    Price (p+s.fy 0.3 - 101*w) (response s o i Z - response s none i Z) :=
  C.facing.compare C.plain.facing rfl C.near
    (unif_winds C.facing.lab hz) (unif_winds C.plain.facing.lab hz)
    (fun X _ => hp.tint_cost C.nonneg X)
    fun _ _ hx => partCost_plain fun _ hy =>
      hp.wind_correction C.stage C.tick o (stays C.nonneg hx hy)

theorem cost_response (C : Scene s o i w) (hz : Voiced (twist s i) w Z)
    (hp : Volume s i M p Z) :
    Price (p - 101*w) (response s o i Z) := by
  have B := C.plain.facing
  rw [← sub_add_cancel (response s o i Z) (response s none i Z)]
  refine ((C.correction hz hp).mono (by linarith [show 0 ≤ s.fy 0.3 by xpay s.weight_pos []])).add ?_
  exact (B.track_price (B.lieW_uniform hz) (fun X hx =>
    B.lie_price hx (unif_winds B.lab hz) (hp.tint_cost C.nonneg X))).mono (by linarith)

end Scene

/-! ## Inversion by contraction -/

/-- Pinned response. -/
def reading (s : Stage) (o : Option Rest) (i : Beat) (M : Prop) (Z : Song) :=
  trim s i M (response s o i Z)

variable {x y : Ribbon}

theorem Sheet.limit (h : Approach x (Sheet s i M w)) : Sheet s i M w x :=
  ⟨.limit (h.mono fun _ hx => hx.pad), mask_eq_iff.mpr fun a ha =>
    h.vanishes fun _ hx => mask_eq_iff.mp hx.fixed a ha⟩

section
omit [Request] [Design] [Forecast]

theorem above_sub (hx : Above r x) (hy : Above r y) : Above r (x-y) := by
  intro a ha
  rw [Pi.sub_apply,hx _ ha,hy _ ha,sub_self]

theorem above_mask (P : Mark → Prop) (hx : Above r x) : Above r (mask P x) := by
  intro a ha
  simp [mask,hx a ha]

end

namespace Scene

variable [ArcTheory] [TransferTheory] [FilterTheory] [ProfileTheory] [ElemTheory] [Edge]

theorem reading_add (C : Scene s o i w) (hz : Score s i M w Z)
    (hz' : Score s i M w Z') :
    reading s o i M (Z+Z') = reading s o i M Z + reading s o i M Z' :=
  (congrArg _ (C.facing.sway_add hz.voice hz'.voice)).trans (mask_add ..)

theorem reading_sub (C : Scene s o i w) (hz : Score s i M w Z)
    (hz' : Score s i M w Z') :
    reading s o i M (Z-Z') = reading s o i M Z - reading s o i M Z' :=
  (congrArg _ (C.facing.sway_sub hz.voice hz'.voice)).trans (mask_sub ..)

theorem reading_smul (C : Scene s o i w) (hz : Score s i M w Z) (c : KC) :
    reading s o i M (c • Z) = c • reading s o i M Z :=
  (congrArg _ (C.facing.sway_smul hz.voice c)).trans (mask_smul ..)

theorem reading_zero (C : Scene s o i w) (M : Prop) : reading s o i M 0 = 0 :=
  (congrArg _ C.facing.sway_zero).trans (mask_zero ..)

theorem sheet (C : Scene s o i w) (hz : Score s i M w Z) :
    Sheet s i M w (reading s o i M Z) :=
  .trim _ _ _ (C.facing.pad_sway hz.voice)

variable [PlaneTheory] [RoundKit]

private theorem traffic (C : Scene s o i w) (hz : Score s i M w Z) :
    Traffic s i M Z (reading s none i M Z) :=
  (C.dispatch hz.voice (AtPlane.dispatch C.plane hz.voice) (C.plain.sheet hz)).mp rfl

variable [GenericTheory] [IntegrationTheory]

private theorem discount (C : Scene s o i w) (hz : Score s i M w Z)
    (hp : Price p (reading s none i M Z)) : Volume s i M (p-cost s w) Z :=
  C.toFitsWidth.price hz (C.plain.sheet hz) (C.traffic hz) hp

variable [Surface]

private theorem gain (C : Scene s o i w) (hz : Score s i M w Z)
    (hp : Price p (reading s none i M Z)) :
    Price (p+s.fy 0.2) (reading s o i M Z - reading s none i M Z) := by
  unfold reading trim
  rw [← mask_sub]
  exact price_mask _ ((C.correction hz.voice (C.discount hz hp)).mono (by linarith [C.margin]))

theorem volume (C : Scene s o i w) (hz : Score s i M w Z)
    (hp : Price p (reading s o i M Z)) :
    Volume s i M (p-cost s w) Z := by
  apply C.discount hz
  by_contra hf
  obtain ⟨_,he⟩ := (C.plain.sheet hz).pad.exists_price
  obtain ⟨b,hb⟩ := between he (.of_not hf)
  have hl := hb.add ((C.gain hz hb.price).high
    (by linarith [show 0 < s.fy 0.2 by xpay s.weight_pos []]))
  rw [add_sub_cancel] at hl
  exact hf (hb.price_iff.mpr (hl.price_iff.mp hp))

theorem reading_inj (C : Scene s o i w) (hz : Score s i M w Z)
    (hz' : Score s i M w Z') (e : reading s o i M Z = reading s o i M Z') :
    Z = Z' := by
  apply eq_of_price
  intro p
  exact ((C.volume (hz.sub hz') (p := p+cost s w+huge s)
    (by rw [C.reading_sub hz hz', e, sub_self]; exact Price.zero)).price C.stage C.tick).mono (by linarith)

private theorem surj (C : Scene s o i w) (hy : Sheet s i M w y) :
    ∃ Z, Score s i M w Z ∧ reading s o i M Z = y ∧
      ∀ r, Scene s o i r → Above r y → HighVoice (twist s i) r Z := by
  classical
  let S : Set Ribbon :=
    {x | Sheet s i M w x ∧ ∀ r, Scene s o i r → Above r y → Above r x}
  -- Plane pre-inverse
  choose! P hv he hh using show ∀ x ∈ S, ∃ Z, Score s i M w Z ∧ reading s none i M Z = x ∧
      ∀ r, Scene s o i r → Above r y → HighVoice (twist s i) r Z from by
    intro x hx
    obtain ⟨Z,hz,t⟩ := C.toFitsWidth.solve hx.1
    exact ⟨Z,hz,(C.dispatch hz.voice (AtPlane.dispatch C.plane hz.voice) hx.1).mpr t,
      fun r B h => C.toFitsWidth.tall hz hx.1 t B.toFitsWidth (hx.2 r B h)⟩
  let F x := y - (reading s o i M (P x) - x)
  have h : BasinZ F S := by
    constructor
    · exact ⟨y,hy,fun _ _ => id⟩
    · apply CompleteZ.of_closed
      intro a x ha h
      have ha' : Approach x (· ∈ S) := fun p =>
        let ⟨n,hn⟩ := (h p).exists
        ⟨_,ha n,hn⟩
      exact ⟨.limit (ha'.mono fun _ h => h.1),
        fun r B h a k => ha'.vanishes fun _ hz => hz.2 r B h a k⟩
    · exact fun _ h _ k => (h.1.pad.sub k.1.pad).exists_price
    · intro x hx
      exact ⟨hy.sub ((C.sheet (hv x hx)).sub hx.1),
        fun r B h => above_sub h (above_sub (above_mask _
          (C.facing.above_sway (hv x hx).voice B.facing (hh x hx r B h))) (hx.2 r B h))⟩
    · refine ⟨s.fy 0.2, by xpay s.weight_pos [], fun x hx x' hx' p hp => ?_⟩
      have h := hv x hx
      have k := hv x' hx'
      have e : reading s none i M (P x-P x') = x-x' := by
        rw [C.plain.reading_sub h k, he _ hx, he _ hx']
      have t := C.gain (h.sub k) (e ▸ hp)
      rw [e,C.reading_sub h k] at t
      unfold F
      convert t.neg using 1
      abel
  obtain ⟨x,⟨hx,e⟩,_⟩ := h.existsUnique
  refine ⟨P x,hv x hx,?_,hh x hx⟩
  change y - (_ - x) = x at e
  rw [← sub_add,add_eq_right] at e
  exact (sub_eq_zero.mp e).symm

end Scene

/-- The unique displacement score at the top permitted width.
The same choice works at every permitted narrower width. -/
def dial (s : Stage) (o : Option Rest) (i : Beat) (M : Prop) (x : Ribbon) : Song :=
  Classical.epsilon fun Z =>
    Score s i M (2*s.bandN) Z ∧ reading s o i M Z = x

namespace Scene

variable [ArcTheory] [TransferTheory] [FilterTheory] [ProfileTheory]
variable [ElemTheory] [PlaneTheory] [RoundKit] [Edge] [Surface]
variable [GenericTheory] [IntegrationTheory]

theorem dial_of (C : Scene s o i w) (hz : Score s i M w Z) (e : reading s o i M Z = x) :
    dial s o i M x = Z :=
  have hz' := hz.mono C.cap
  have h := Classical.epsilon_spec
    (show ∃ Z, Score s i M (2*s.bandN) Z ∧ reading s o i M Z = x from ⟨_,hz',e⟩)
  C.top.reading_inj h.1 hz' (h.2.trans e.symm)

theorem dialed (C : Scene s o i w) (hx : Sheet s i M w x) :
    Score s i M w (dial s o i M x) ∧ reading s o i M (dial s o i M x) = x := by
  obtain ⟨_,hz,e,_⟩ := C.surj hx
  rw [C.dial_of hz e]
  exact ⟨hz,e⟩

theorem dial_volume (C : Scene s o i w) (hx : Sheet s i M w x) (hp : Price p x) :
    Volume s i M (p-cost s w) (dial s o i M x) :=
  C.volume (C.dialed hx).1 (by rw [(C.dialed hx).2]; exact hp)

theorem dial_high (C : Scene s o i w) (hx : Sheet s i M w x) (B : Scene s o i r) (h : Above r x) :
    HighVoice (twist s i) r (dial s o i M x) := by
  obtain ⟨_,hz,e,t⟩ := C.surj hx
  rw [C.dial_of hz e]
  exact t r B h

theorem dial_zero (C : Scene s o i w) (M) : dial s o i M 0 = 0 :=
  C.dial_of .zero (C.reading_zero _)

theorem dial_add (C : Scene s o i w) (hx : Sheet s i M w x) (hy : Sheet s i M w y) :
    dial s o i M (x+y) = dial s o i M x + dial s o i M y :=
  let a := C.dialed hx
  let b := C.dialed hy
  C.dial_of (a.1.add b.1) (by rw [C.reading_add a.1 b.1,a.2,b.2])

theorem dial_smul (C : Scene s o i w) (hx : Sheet s i M w x) (c : KC) :
    dial s o i M (c • x) = c • dial s o i M x :=
  let a := C.dialed hx
  C.dial_of (a.1.smul c) (by rw [C.reading_smul a.1,a.2])

end Scene

/-! ## Liftability by closed graph

To lift the displacement solution at width `w`, encode the
*candidate solutions* by compact codes, allowing a small increase
in width (up to top). We can still test the equation and we have
uniqueness, so we don't need compactness of the exact-width space.
-/

variable {z : Zed}

section
omit [Request] [Design] [Forecast]

theorem key_price (hz : Price (-w) z.val) {k : Zed} (hk : k ∈ z.set) :
    Price (-w) k.val := by
  change (|k|).val ≤ z.val at hk
  rw [Zed.val_abs] at hk
  exact hz.of_abs_le (hk.trans (le_abs_self _))

theorem cutoff (hw : 0 ≤ w) (h : w < r) :
    ∃ z : Zed, Covers w z ∧ Price (-r) z.val :=
  let ⟨z,hp,he⟩ := exists_cutoff (hw.trans h.le)
  ⟨z,covers h hp he.low,he.price⟩

end

namespace Reduce

open Classical in
/-- Window on Fourier coefficients and normalize. -/
def record (s : Stage) (i : Beat) (M : Prop) (z : Zed) (Z : Song) (j : Fin 4) (k : Zed) :=
  if k ∈ z.set ∧ ¬(dropMean i M ∧ toric j ∧ k = 0)
  then coeff (twist s i) (part Z j) k else 0

def decode (s : Stage) (i : Beat) (M : Prop) (z : Zed) (Z : Song) : Song :=
  fun u j => play (twist s i) (record s i M z Z j) u

variable {D R : Type} [Reps D R] {U : Set D}
variable [RoundKit]

private theorem rows_record (s : Stage) (z) (M) {b : D → Beat} {f : D → Song}
    (hb : LiftsOn b U) (hf : Rows f U) (j) :
    Rows (fun d => record s (b d) M z (f d) j) U :=
  by
    classical
    unfold Rows Function.uncurry record
    apply LiftsOn.if_then_else
    · have k := (LiftsOn.id (U := U ×ˢ (Set.univ : Set Zed))).snd
      have hd := Rows.ofLiftsOn (A := Zed) (liftsOn_dropMean M hb)
      exact (Zed.lifts_le (Zed.lifts_abs k) (.const z)).and
        (hd.and ((LiftsOn.const (toric j)).and (k.eq (.const 0)))).not
    · have hf' : Rows (fun d => part (f d) j) U := hf.rapply j
      exact (RoundKit.family.coeff (hb.post (twist_lifts s)) hf').uncurry
    · exact .const 0

private theorem bars (s : Stage) (i M) (hz : Price (-w) z.val) (hl : Lifts Z) (j) :
    Bars w (record s i M z Z j) := by
  constructor
  · exact (rows_record s z M (U := (Set.univ : Set K)) (.const i)
      (Rows.rconst hl) j).slice (d := 0) trivial
  · intro k hk
    unfold record at hk
    split at hk
    · rename_i h
      exact key_price hz h.1
    exact False.elim (hk rfl)

theorem score (C : Scene s o i w) (hz : Price (-w) z.val) (hl : Lifts Z) :
    Score s i M w (decode s i M z Z) :=
  ⟨fun j => Vocal.play (bars _ _ _ hz hl j) C.nonneg C.tone, fun h j hj =>
    (congrFun (RoundKit.play _ (bars _ _ _ hz hl j)).coeff 0).trans
      (ite_eq_right (fun e => e.2 ⟨h,hj,rfl⟩))⟩

theorem rows (s : Stage) (M) {b : D → Beat} {f : D → Song}
    (hz : Price (-w) z.val) (hb : LiftsOn b U) (hf : Rows f U) :
    Rows (fun d => decode s (b d) M z (f d)) U :=
  Rows.rpi fun j =>
    RoundKit.family.play (hb.post (twist_lifts s)) (rows_record s z M hb hf j)
      fun _ hd => bars _ _ _ hz (hf.slice hd) j

theorem fixed (C : Scene s o i w) (hz : Covers w z) (hv : Score s i M w Z) :
    decode s i M z Z = Z := by
  funext u j
  have r := RoundKit.coeff (hv.voice j).round
  have e : record s i M z Z j = coeff (twist s i) (part Z j) := by
    funext k
    unfold record
    split
    · rfl
    · rename_i h
      by_cases hk : k ∈ z.set
      · push Not at h
        obtain ⟨d,t,rfl⟩ := h hk
        exact (hv.normalized d j t).symm
      · exact ((r.bars C.nonneg C.tone (hv.voice j).uniform).trunc hz k hk).symm
  rw [decode,e,r.play]
  rfl

end Reduce

variable {D R : Type} [Reps D R] {U : Set D}

theorem rows_trim (s : Stage) (M) {b : D → Beat} {x : D → Ribbon}
    (hb : LiftsOn b U) (hx : Rows x U) :
    Rows (fun d => trim s (b d) M (x d)) U := by
  classical
  exact (liftsOn_seat s M (Rows.ofLiftsOn hb) LiftsOn.id.snd).if_then_else hx.uncurry (.const _)

omit [Request] [Design] [Forecast] in
theorem detect_ne {x y : D → Ribbon} (hx : Rows x U) (hy : Rows y U)
    (pd : ∀ d ∈ U, Pad w (x d-y d)) : DetectOn U (fun d => x d ≠ y d) := by
  obtain ⟨z,hz⟩ := exists_cover w
  have h := LiftsOn.id (U := U ×ˢ (Set.univ : Set (Mark.box z)))
  have hd := DetectOn.ne (hx.evalOn h.fst h.snd.val (fun _ h => h.1))
    (hy.evalOn h.fst h.snd.val (fun _ h => h.1))
  refine (hd.exists_compactZ compactZ_tabular).congr fun d hd => ?_
  simp only [ne_eq,Set.mem_univ,true_and]
  constructor
  · rintro ⟨a,h⟩ e
    rw [e] at h
    exact h rfl
  · contrapose!
    intro h
    funext a
    by_cases ha : a ∈ Mark.box z
    · exact h ⟨a,ha⟩
    · exact sub_eq_zero.mp ((pd d hd).trunc hz a ha)

section
variable [ArcTheory] [TransferTheory] [FilterTheory] [ProfileTheory] [ElemTheory] [Edge]

theorem rows_response {b : D → Beat} {f : D → Song}
    (hb : LiftsOn b U) (hf : Rows f U)
    (C : ∀ d ∈ U, Scene s o (b d) w)
    (hv : ∀ d ∈ U, Voiced (twist s (b d)) w (f d)) :
    Rows (fun d => response s o (b d) (f d)) U := by
  by_cases h : U.Nonempty
  · obtain ⟨d,hd⟩ := h
    exact (C d hd).facing.rows_sway (hb.post (toneAt_lifts s o)) hf
      (fun x hx => (C x hx).facing.lab) hv
  · exact (Rows.rzero).rcongr (fun d hd => (h ⟨d,hd⟩).elim)

variable [GenericTheory] [IntegrationTheory] [RoundKit] [Surface] [PlaneTheory]

theorem rows_dial {b : D → Beat} {x : D → Ribbon}
    (hb : LiftsOn b U) (hx : Rows x U)
    (C : ∀ d ∈ U, Scene s o (b d) w)
    (hs : ∀ d ∈ U, Sheet s (b d) M w (x d)) (hw : w < 2*s.bandN)
    (hp : ∀ d ∈ U, Price p (x d)) :
    Rows (fun d => dial s o (b d) M (x d)) U := by
  by_cases h : U.Nonempty
  swap
  · exact (Rows.rzero).rcongr (fun d hd => (h ⟨d,hd⟩).elim)
  obtain ⟨d,hd⟩ := h
  obtain ⟨z,hz,pz⟩ := cutoff (C d hd).nonneg hw
  obtain ⟨A,T,inst,⟨f⟩⟩ := exists_fieldCodec K (Fin 4 → KC) hw
    (sub_one_lt (p-cost s w-huge s))
  let U' : Set ((D × K) × A) := (U ×ˢ Set.univ) ×ˢ Set.univ
  let i (d : (D × K) × A) := b d.1.1
  let g (d : (D × K) × A) := Reduce.decode s (i d) M z (f.eval d.2)
  have hi : LiftsOn i U' := hb.comp LiftsOn.id.fst.fst (fun _ h => h.1.1)
  have hf : Rows (fun d => f.eval d.2) U' :=
    (LiftsOn.id.fst.snd.pair LiftsOn.id.snd).post f.lifts
  have hg : Rows g U' := Reduce.rows s M pz hi hf
  have top d (hd : d ∈ U') : Scene s o (i d) (2*s.bandN) := (C _ hd.1.1).top
  have ok d (hd : d ∈ U') : Score s (i d) M (2*s.bandN) (g d) :=
    Reduce.score (top d hd) pz (hf.slice hd)
  let P d := reading s o (i d) M (g d) = x d.1.1
  have rr : Rows (fun d => reading s o (i d) M (g d)) U' :=
    rows_trim _ _ hi (rows_response hi hg top (fun d hd => (ok d hd).voice))
  have dt : DetectOn U' (fun d => ¬P d) := detect_ne rr
    (hx.pull LiftsOn.id.fst.fst (fun _ h => h.1.1)) fun d hd =>
      ((top d hd).sheet (ok d hd)).pad.sub ((hs _ hd.1.1).pad.mono hw.le)
  apply LiftsOn.of_compact_closed f.compact dt
  · rintro ⟨d,u⟩ ⟨hd,_⟩
    have H := C d hd
    have S := hs d hd
    obtain ⟨hz',e⟩ := H.dialed S
    have r := hz'.voice.uniform
    obtain ⟨a,ea⟩ := f.encode r.lifts r.hol
      (fun _ => (H.dial_volume S (hp d hd)).price H.stage H.tick _)
    refine ⟨a,trivial,?_⟩
    change reading s o (b d) M (Reduce.decode s (b d) M z (f.eval a)) = x d
    rw [ea,Reduce.fixed H hz hz',e]
  · exact ((hg.eval LiftsOn.id.fst.snd).mono (Set.sep_subset _ P)).congr (fun d hd =>
      congrFun ((top d hd.1).dial_of (ok d hd.1) hd.2).symm _)

/-! ## Lipschitz variation for ordinary pins -/

theorem Scene.dial_lip (C : Scene s (some G) i w) (B : Scene s (some H) i w)
    (hc : ClosePilot G H q) (hx : Sheet s i False w x) (hp : Price p x) :
    Price (p+q - s.fy 2) (dial s (some G) i False x - dial s (some H) i False x) := by
  let Y := dial s (some H) i False x
  let a := C.dialed hx
  let b := B.dialed hx
  have hu := unif_winds B.facing.lab b.1.voice
  have hpc := price_winds (toneAt s (some H) i) (B.dial_volume hx hp).plain
  have h : Price (p-cost s w + (q - s.fy 1) - 101*w)
      (response s (some G) i Y - response s (some H) i Y) :=
    C.facing.compare B.facing rfl (fun _ _ => close_pen hc s _) hu hu
      (fun _ _ => partCost_plain fun _ _ => hpc.apply _)
      (by rw [toneAt_some,toneAt_some,sub_self]; exact fun _ _ _ => partCost_plain fun _ _ => Price.zero)
  have t := C.volume (a.1.sub b.1) (p := p-cost s w + (q - s.fy 1) - 101*w) (by
    rw [C.reading_sub a.1 b.1,a.2]
    exact (show Price _ (reading s (some G) i False Y - x) from
      (congrArg (fun m => reading s (some G) i False Y - m) b.2) ▸
        (by unfold reading trim; rw [← mask_sub]; exact price_mask _ h)).sub_symm)
  exact t.plain.mono (by
    linarith [show 2*cost s w+s.fy 1+101*w ≤ s.fy 2 by
      unfold cost; xpay s.weight_pos [And.intro C.nonneg C.cap]])

end

/-! ## Normalizing toric translations -/

omit [Request] [Design] [Forecast] in
theorem coeff_at_zero (f : K → KC) : coeff 0 f 0 = mean f := by
  simp [coeff,harmonic]

theorem normalize (hz : Voiced (twist s i) w Z) (he : dropMean i M → i = 0) :
    ∃ t, (i ≠ 0 → t = 0) ∧ Drift t ∧ Score s i M w (Z - fun _ => t) := by
  classical
  by_cases h : dropMean i M
  swap
  · refine ⟨0,fun _ => rfl,fun _ _ => rfl,hz.sub .zero,fun d => (h d).elim⟩
  obtain rfl := he h
  let t j := if toric j then mean (part Z j) else 0
  refine ⟨t,fun e => (e rfl).elim,fun _ hj => ite_eq_right hj,hz.sub ?_,fun _ j hj => ?_⟩
  · rw [twist_zero]; exact .make (.const _) (fun _ _ _ => by simp)
  · rw [twist_zero, part_sub, coeff_sub, Pi.sub_apply, coeff_at_zero, coeff_at_zero,
      show part (fun _ => t) j = _ from funext fun _ => ite_eq_left hj,
      mean_const,sub_self]

theorem trim_base (s : Stage) (i : Beat) : trim s i False = pins s i := by
  rw [trim,pins,seat_base _ False.elim]

omit [Request] [Design] [Forecast] in
theorem FrameOK.drift [ProfileTheory] (F : FrameOK G) {t} (ht : Drift t) :
    pullLie G (fun _ => t) = 0 := by
  funext X; apply Matrix.ext; intro i j
  rw [pullLie_eq]
  apply Finset.sum_eq_zero
  intro a _
  have d : ∀ j, Cal.D j (fun _ : K4 => t a) X = 0 := by simp [Cal.D_zoom]
  rw [d,d,zero_mul,zero_mul,add_zero,add_zero]
  by_cases h : toric a
  · rw [D_toric (F.valid.field.still_gc.entry _ _) h,mul_zero]
  · rw [ht a h,zero_mul]

variable [ArcTheory] [TransferTheory] [FilterTheory] [ProfileTheory]
variable [ElemTheory] [PlaneTheory] [RoundKit] [Edge] [Surface]
variable [GenericTheory] [IntegrationTheory]

theorem tether (hs : s.Valid) (hi : Tick s i) (h0 : i.2 = 0) : Tether s i := by
  have C := scene_low hs hi
  have F : Facing s.rest (tint s i) (freqLow s) := C.facing
  have cost_le : cost s (freqLow s) ≤ crumb s := by unfold cost; xpay s.weight_pos []
  constructor
  · intro v hv hm
    have h : Sheet s i False (freqLow s) v := ⟨hv,by rw [trim_base]; exact hm⟩
    let Y := dial s none i False v
    have a := C.dialed h
    refine ⟨winds (tint s i) Y, flo_winds a.1.voice, unif_winds F.lab a.1.voice,
      fun X x => by rw [winds_tint,winds_tint,Function.update_of_ne (by decide)],
      fun _ hp => price_winds _ ((C.dial_volume h hp).plain.mono (by linarith)), ?_⟩
    rw [← trim_base]; exact a.2
  · intro v p hf hu hp
    let Y u := v (section4 0 u)
    have hy : Voiced (twist s i) (freqLow s) Y := .make (slice_uniform hu _) (slice_twist hf _)
    obtain ⟨t,he,d,sc⟩ := normalize (M := False) hy (fun h => Prod.ext h.1 h0)
    have ft : Flo (tint s i) (fun _ => t) := by
      by_cases e : i = 0
      · rw [e, ← toneAt_none,toneAt_zero]; exact (Still.const _).flo
      · rw [he e]; exact Flo.zero
    have r := F.extends_sway (u := v - fun _ => t) sc.voice (hu.sub' (.const t)) (hf.sub ft) (fun _ => rfl)
    rw [pullLie_sub s.rest (.of_uniform hu) (.const _), F.drift d,sub_zero] at r
    have h : Price p (reading s none i False (Y - fun _ => t)) := by
      change Price _ (trim _ _ False (sway s.rest (tint s i) _))
      rw [← r,trim_base]; exact hp
    have a := (C.volume sc h).plain
    refine ⟨t,he,d 2 (by simp [toric]),d 3 (by simp [toric]),fun X hx => ?_⟩
    rw [hf.from_section X,hx]
    simpa [tint,ph,Label.b,Label.q] using (a.apply (X 3)).mono (show p - crumb s ≤ _ by linarith)
  · intro v hf hu h
    exact (F.extends_sway .zero hu hf (fun _ => h _ rfl)).trans F.sway_zero
  · exact fun hf hu => F.rules.pad F.nonneg F.uni hu hf F.ell
  · exact fun hu hp => (F.track_price hu hp).mono (sub_le_sub_left (by xpay s.weight_pos []) _)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Soft.PinProof
