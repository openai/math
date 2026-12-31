module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Det.TestRestTools
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Soft.Handbook

/-!
# Pinning the tests

ADS jfabric, "The trace measurements" (F E5). Fix the gauge at
the plane via the Darboux coordinates (pins), so our test can be
read locally modulo Lie and scale variations. We use a direct
valuation analogue of the gauge argument, not a quotient norm.

Here we work at a single site. The local splitting is designed
to extend polynomially in site by interpolation; the ambient
test has a different pinning in its own chart.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Det.Tailor

set_option autoImplicit false

@[expose] public section

noncomputable section

open ZoomCalc

open Soft

variable [Zoom] [Request] [Design] [Forecast]
variable {s : Stage} {i : Beat} {mirror : Prop}
variable {p q : ℝ} {d : ℕ} {Z W : Wind} {F G : MF}

abbrev ell (s : Stage) (i : Beat) := (lab s i).ell
abbrev index (i : Beat) := i.1.val

lemma lab_tag (hi : i.2 = 0) : lab s i = tag s (index i) := by
  simp [lab, Stage.sound, Clk.tone, hi, tag, index]

lemma ell_zero (s : Stage) : ell s 0 = 0 := by
  unfold ell
  rw [lab_tag rfl, show index 0 = 0 from rfl, tag_zero]; rfl

omit [Request] [Design] [Forecast] in
lemma zero_beat (hi : i.2 = 0) (hk : index i = 0) : i = 0 :=
  Prod.ext (Zed.ext hk) hi

/-- Pin reading of a plane field. -/
def mark (s : Stage) (i : Beat) (F : MF) : Ribbon := pins s i (pat s i F)

open Classical in
/-- Constant scaling read from one slot. -/
def sizeDial (i : Beat) : MF →ₗ[K] KC where
  toFun F := if i = 0 then Soft.mean (fun t => F (section4 0 t) 1 3) else 0
  map_add' _ _ := by split; exact integralZ_add ..; simp
  map_smul' _ _ := by split; exact integralZ_smul ..; simp

-- Internal lemmas below share the following ambient theories.

set_option linter.unusedSectionVars false
variable [ArcTheory] [TransferTheory] [FilterTheory] [GenericTheory] [IntegrationTheory]
variable [EE.Theory] [Cal.ZoomTheory] [PlaneTheory]
variable [ElemTheory]

private lemma dial_dc : sizeDial 0 F = Soft.mean (fun t => F (section4 0 t) 1 3) :=
  ite_eq_left rfl

theorem dial_fast (h : i ≠ 0) : sizeDial i F = 0 :=
  ite_eq_right h

theorem dial_gc {c : KC} (h : i ≠ 0 → c = 0) :
    sizeDial i (c • s.rest.gc) = c := by
  by_cases hi : i = 0
  · subst i
    simp [dial_dc, gc_apply, Plane.metric, Soft.mean, integralZ_const]
  · rw [h hi, zero_smul, map_zero]

private lemma mean_lifts {ℓ : K} {f : K4 → KC} (h : Twig s ℓ d f) (S : Set K) :
    LiftsOn (fun t => f (section4 0 (2*K.pi*t))) S :=
  (h.liftsT 0 Set.univ).comp (.mul (.const _) .id) (fun _ _ => trivial)

theorem dial_price {ℓ : K} (h : Twig s ℓ d F) (hb : Balm p F) :
    Price p (sizeDial i F) := by
  by_cases hi : i = 0
  · rw [hi, dial_dc, ← zero_add p]
    exact price_integralZ_finite (by rw [unitZ_mass]; exact .one)
      (mean_lifts (h.entry ..) _) (fun _ _ => hb _ Price.zero _ _)
  · rw [dial_fast hi]; exact .zero

private lemma mean_d {f : K4 → KC} (h : Twig s 0 d f) :
    Soft.mean (fun t => Cal.D 3 f (section4 0 t)) = 0 := by
  refine unitZ_dif (v := (2*K.pi)⁻¹) ?_ (mean_lifts h _) (mean_lifts (h.D _) _) ?_
  · intro x z hz; dsimp only
    rw [mul_add, h.twist _ _ _ (cartInt_k.mp hz), show mute 0 = 0 from rfl, ph_zero, one_mul]
  · intro x
    have e (r : K) : 2*K.pi * (x + r • (2*K.pi)⁻¹) = 2*K.pi*x + r • 1 := by
      rw [mul_add, mul_smul_comm, mul_inv_cancel₀ (mul_pos zero_lt_two K.pi_pos).ne']
    simpa only [HasDifZ, e] using h.dT 0 (2*K.pi*x)

theorem dial_pull (h : Twig s (ell s i) d Z) : sizeDial i (pullWind s Z) = 0 := by
  by_cases hi : i = 0
  · subst i
    rw [ell_zero] at h
    have c (X a) : s.rest.gc X 1 a = if a = 3 then 1 else 0 := by
      revert a; apply Plane.byFour <;> simp [gc_apply, Plane.metric]
    have u (X a) : Cal.D 1 (fun Y => Z Y a) X = 0 := by
      rw [(h.apply a).flo.D_U, show (mute 0).q = 0 from rfl,
        KC.ofK_zero, mul_zero, zero_smul]
    simpa only [dial_dc, pullWind_apply, c, Cal.D_const, u, zero_mul, mul_zero, add_zero,
      zero_add, mul_ite, mul_one, Finset.sum_ite_eq', Finset.mem_univ, ite_true] using
      mean_d (h.apply 3)
  · exact dial_fast hi

/-! ## The pin gauge -/

structure Loom (s : Stage) (i : Beat) (mirror : Prop) : Prop extends Workshop s where
  tick : Tick s i
  static : i.2 = 0
  dc : mirror → i = 0
  tether : Tether s i
  track : TrackRules s.rest
  pins_pad {v : Ribbon} : Pad (leafRate s) v → Pad (leafRate s) (pins s i v)

namespace Loom
variable (l : Loom s i mirror)
include l

lemma mark_add (hf : Reg F) (hg : Reg G) :
    mark s i (F+G) = mark s i F + mark s i G := by
  funext a
  simp only [Pi.add_apply, mark, pat, pins, mask, l.track.add _ _ hf hg]
  split <;> simp

lemma mark_sub (hf : Reg F) (hg : Reg G) :
    mark s i (F-G) = mark s i F - mark s i G := by
  rw [eq_sub_iff_add_eq, ← l.mark_add (hf.sub hg) hg, sub_add_cancel]

lemma mark_zero : mark s i 0 = 0 := by
  simpa only [sub_self] using l.mark_sub (F := 0) (G := 0) .zero .zero

lemma mark_scale (hf : Reg F) (c : K) :
    mark s i (c • F) = c • mark s i F := by
  rw [← IsScalarTower.algebraMap_smul KC c F]
  funext a
  simp only [Pi.smul_apply, mark, pat, pins, mask, l.track.smul _ _ _ hf]
  split
  · exact IsScalarTower.algebraMap_smul ..
  · exact (smul_zero c).symm

lemma mark_rev (hi : i = 0) (hf : Twig s (ell s i) d F) :
    mark s i (revF F) = revR (mark s i F) := by
  subst i
  have t : tint s 0 = 0 := congrArg mute (ell_zero s)
  rw [ell_zero] at hf
  have e : pat s 0 (revF F) = revR (pat s 0 F) := by
    rw [pat, t]
    simpa only [neg_zero] using l.track.rev (l := 0) l.reversible hf.reg hf.flo 0
  funext a
  simp only [mark, e, pins, revR, mask]
  split_ifs <;> simp

lemma mark_price (hf : Twig s (ell s i) d F) (hb : Balm p F) :
    Price (p - crumb s) (mark s i F) := by
  intro a
  simp only [mark, pins, mask]
  split
  · exact l.tether.pat_price hf.uniform hb a
  · exact .zero

private lemma pull_constant (v : Fin 4 → KC) (h2 : v 2 = 0) (h3 : v 3 = 0) :
    pullWind s (fun _ => v) = 0 := by
  funext X
  ext i j : 1
  have g := (l.gc i j).twig.flo
  simp only [pullWind_apply, Cal.D_const, zero_mul, add_zero, Fin.sum_univ_four,
    g.D_Y, g.D_U, show (mute 0).q = 0 from rfl, show (mute 0).b = 0 from rfl, KC.ofK_zero,
    mul_zero, zero_smul, h2, h3, Pi.zero_apply, Matrix.zero_apply]

/-- Peeling: quotient-price to full-price for a field already pinned. -/
lemma peel (hf : Twig s (ell s i) d F)
    (hg : NormalF F) (hm : mark s i F = 0)
    {e : ℕ} (hz : Twig s (ell s i) e Z)
    (hb : Balm p (F - pullWind s Z)) : Balm (p - 4*crumb s) F := by
  have t := l.twig_pull hz
  have h := Price.neg <| l.mark_price
    ((hf.mono (le_max_left ..)).sub (t.mono (le_max_right ..))) hb
  change Price _ (-mark _ _ (_ - _)) at h
  rw [l.mark_sub hf.reg t.reg, hm, zero_sub, neg_neg] at h
  obtain ⟨v, vn, v2, v3, edge⟩ := l.tether.tether hz.flo hz.uniform h
  have tv : Twig s (ell s i) e (fun _ => v) := by
    by_cases hi : i = 0
    · rw [hi, ell_zero]; exact .const v
    · rw [vn hi]; exact Twig.zero
  have E : pullWind s (Z - fun _ => v) = pullWind s Z := by
    rw [pullWind_sub _ hz.reg tv.reg, l.pull_constant v v2 v3, sub_zero]
  have W : Twig _ _ _ (Z - fun _ => v) := hz.sub tv
  have B := l.wind_rate W (l.wind_bound W (fun _ => edge _ rfl) (fun X hx j => by
    rw [E]
    have a := Price.neg <| hb X hx 2 j
    rw [Pi.sub_apply, Matrix.sub_apply, hg.row, zero_sub, neg_neg] at a
    exact a.mono (by eprice [s.weight_pos])))
  rw [E] at B
  rw [← sub_add_cancel F (pullWind s Z)]
  exact (hb.mono (by eprice [s.weight_pos])).add (B.mono (by eprice [s.weight_pos]))

/-- Solve axial and pin gauge by a Lie variation. -/
lemma align (hf : Twig s (ell s i) d F) (hb : Balm p F) (he : mirror → revF F = F) :
    ∃ Z : Wind, Twig s (ell s i) (d+4) Z ∧ Balm (p - 3*crumb s) Z ∧
      (mirror → windRev Z = Z) ∧
      (∀ X j, pullWind s Z X 2 j = F X 2 j) ∧
      mark s i (pullWind s Z) = mark s i F := by
  have hpin : pins s i (mark s i F) = mark s i F := by
    funext a
    simp only [pins, mask, mark]
    split <;> rfl
  obtain ⟨W, flo, unif, axial, bound, eq⟩ :=
    l.tether.solve (l.pins_pad (l.tether.pat_pad hf.flo hf.uniform)) hpin
  have tw : Twig s (ell s i) (d+4) W := by
    refine ⟨unif, flo, fun t => (LowDegree.const (W (section4 0 t))).congr fun x => ?_⟩
    refine (axial _ x).symm.trans (congrArg W ?_)
    funext j
    revert j
    apply Plane.byFour <;> simp [section4]
  obtain ⟨Z, tz, slot, edge⟩ := l.restore hf tw
  have bz : Balm (p - 3*crumb s) Z := by
    refine (l.wind_bound tz (p := p - crumb s - crumb s) ?_ ?_).mono ?_
    · intro t
      rw [edge]
      exact bound _ (l.mark_price hf hb) _
    · intro X hx j
      rw [slot]
      exact (hb X hx _ _).mono (by eprice [s.weight_pos])
    · eprice [s.weight_pos]
  have g := l.twig_pull tz
  have m : mark s i (pullWind s Z) = mark s i F := by
    change mark _ _ (pullWind _ _) = mark s i F at eq
    rw [← eq, ← sub_eq_zero, ← l.mark_sub g.reg (l.twig_pull tw).reg,
      ← pullWind_sub s tz.reg tw.reg]
    have t := tz.sub tw
    have zero : pat s i (pullWind s (Z-W)) = 0 := by
      apply l.tether.zero t.flo t.uniform
      intro X hx
      rw [tz.sect X, tw.sect X, hx, edge, sub_self]
    rw [mark, zero]
    funext a
    simp [pins, mask]
  by_cases mir : mirror
  swap
  · exact ⟨Z, tz, bz, fun h => (mir h).elim, slot, m⟩
  -- Evenization
  have hi := l.dc mir
  have tr : Twig s (ell s i) (d+4) (windRev Z) := by
    rw [hi, ell_zero] at tz ⊢
    exact tz.revWind
  refine ⟨(2:K)⁻¹ • (Z + windRev Z), (tz.add tr).scale (2:K)⁻¹,
    ((bz.add bz.reverseWind).scale half_price).mono (zero_add _).ge,
    fun _ => by rw [revWind_scale, revWind_add, rev_revWind, add_comm Z], ?_⟩
  rw [pullWind_scale _ (tz.reg.add tr.reg), pullWind_add _ tz.reg tr.reg,
    ← l.rev_pull tz.reg]
  have avg {B : Type} [AddCommGroup B] [Module K B] (b : B) :
      (2:K)⁻¹ • (b+b) = b := by rw [← two_smul K b, inv_smul_smul₀ (by norm_num : (2:K) ≠ 0)]
  constructor
  · intro X j
    rw [Pi.smul_apply, Matrix.smul_apply, Pi.add_apply, Matrix.add_apply, slot, revF_apply,
      slot, ← revF_apply, he mir, avg]
  · rw [l.mark_scale (g.reg.add g.reg.revF), l.mark_add g.reg g.reg.revF,
      l.mark_rev hi g, m, ← l.mark_rev hi hf, he mir, avg]

lemma twig_meter {c : KC} (hc : i ≠ 0 → c = 0) :
    Twig s (ell s i) 2 (c • s.rest.gc) := by
  by_cases hi : i = 0
  · rw [hi, ell_zero]
    exact l.twig_gc.scale c
  · rw [hc hi, zero_smul]
    exact .zero

lemma balm_meter {c : KC} (hc : Price p c) :
    Balm p (c • s.rest.gc) :=
  fun X hx => (hc.smul (l.balm_gc X hx)).mono (add_zero _).ge

end Loom

/-! ## Splitting -/

structure Anchored (s : Stage) (i : Beat) (F : MF) : Prop where
  twig : Twig s (ell s i) 32 F
  normal : NormalF F
  jacobi : s.rest.L F = 0
  mark : mark s i F = 0
  dial : sizeDial i F = 0

abbrev Splits := KC × MF × Wind

structure Fit (s : Stage) (i : Beat) (mirror : Prop) (F : MF) (x : Splits) : Prop where
  fast : i ≠ 0 → x.1 = 0
  wind : Twig s (ell s i) 32 x.2.2
  even : mirror → windRev x.2.2 = x.2.2
  anchor : Anchored s i x.2.1
  eqn : F = outline s x.2.2 x.1 + x.2.1

namespace Loom

variable (l : Loom s i mirror)
include l

/-- Nearly pure change-of-gauge forces the residual small. -/
theorem guard (hf : Anchored s i F) (hz : Twig s (ell s i) d Z)
    {c : KC} (hc : i ≠ 0 → c = 0)
    (hb : Balm p (F - outline s Z c)) : Balm (p - 4*crumb s) F := by
  let n := max 32 (d+2)
  have t : Twig s (ell s i) n (F - outline s Z c) :=
    (hf.twig.mono (le_max_left ..)).sub
      (((l.twig_pull hz).mono (le_max_right ..)).add ((l.twig_meter hc).mono (by omega)))
  have h := (dial_price (i := i) t hb).neg
  change Price p (-sizeDial i (F - (pullWind s Z + _))) at h
  rw [map_sub, map_add, dial_pull hz, dial_gc hc, hf.dial, zero_add, zero_sub, neg_neg] at h
  apply l.peel hf.twig hf.normal hf.mark hz
  rw [← sub_add_cancel (F - pullWind s Z) (c • s.rest.gc), sub_sub]
  exact hb.add (l.balm_meter h)

/-- Solve at one site. -/
theorem fit (hf : Twig s (ell s i) 12 F)
    (hs : SymF F) (hj : s.rest.L F = 0) (hb : Balm p F) (he : mirror → revF F = F) :
    ∃ x, Fit s i mirror F x ∧ Price p x.1 ∧
      Balm (p - 4*crumb s) x.2.1 ∧ Balm (p - 4*crumb s) x.2.2 := by
  let c := sizeDial i F
  let E := F - c • s.rest.gc
  have fast : i ≠ 0 → c = 0 := dial_fast
  have hc : Price p c := dial_price hf hb
  have t : Twig s (ell s i) 12 E := hf.sub ((l.twig_meter fast).mono (by decide))
  have b : Balm p E := hb.sub (l.balm_meter hc)
  obtain ⟨Z,tz,bz,even,slot,m⟩ := l.align t b (fun h => by
    rw [show E = _ - _ from rfl, revF_sub, revF_smul, he h, l.rev_gc])
  have g := l.twig_pull tz
  have a : Anchored s i (E - pullWind s Z) := by
    refine ⟨(t.mono (by decide)).sub (g.mono (by decide)),
      ⟨(hs.sub (l.laws.sym_gc.const_smul c)).sub (l.laws.sym_lie Z), fun X j => ?_⟩,
      ?_, ?_, ?_⟩
    · rw [Pi.sub_apply, Matrix.sub_apply, slot, sub_self]
    · rw [l.laws.L_sub t.reg g.reg, pullWind, l.L_lie tz.reg]
      unfold E
      rw [l.laws.L_sub hf.reg (l.twig_meter fast).reg, hj, l.laws.L_smul l.twig_gc.reg,
        l.L_gc, smul_zero, sub_self, sub_self]
    · rw [l.mark_sub t.reg g.reg, m, sub_self]
    · unfold E
      rw [map_sub, map_sub, dial_gc fast, dial_pull tz, sub_zero, sub_self]
  refine ⟨⟨c, E-pullWind s Z, Z⟩, ⟨fast, tz.mono (by decide), even, a, ?_⟩, hc,
    (b.mono (by eprice [s.weight_pos])).sub ((l.wind_rate tz bz).mono (by eprice [s.weight_pos])),
    bz.mono (by eprice [s.weight_pos])⟩
  change F = pullWind s Z + c • s.rest.gc + (_ - pullWind s Z)
  unfold E
  abel

lemma anchor_add (hf : Anchored s i F) (hg : Anchored s i G) : Anchored s i (F+G) :=
  ⟨hf.twig.add hg.twig, hf.normal.add hg.normal,
    by rw [l.laws.L_add hf.twig.reg hg.twig.reg, hf.jacobi, hg.jacobi, add_zero],
    by rw [l.mark_add hf.twig.reg hg.twig.reg, hf.mark, hg.mark, add_zero],
    by rw [map_add, hf.dial, hg.dial, add_zero]⟩

lemma jac_scale (hf : Reg F) (hj : s.rest.L F = 0) (c : K) : s.rest.L (c • F) = 0 := by
  rw [← IsScalarTower.algebraMap_smul KC c, l.laws.L_smul hf, hj, smul_zero]

lemma anchor_scale (hf : Anchored s i F) (c : K) : Anchored s i (c • F) :=
  ⟨hf.twig.scale c, hf.normal.const_smul c, l.jac_scale hf.twig.reg hf.jacobi c,
    by rw [l.mark_scale hf.twig.reg, hf.mark, smul_zero],
    by rw [map_smul, hf.dial, smul_zero]⟩

variable {x y : Splits}

lemma fit_add (hf : Fit s i mirror F x) (hg : Fit s i mirror G y) :
    Fit s i mirror (F+G) (x+y) := by
  refine ⟨fun h => by simp [hf.fast h, hg.fast h], hf.wind.add hg.wind,
    fun h => by simp [revWind_add, hf.even h, hg.even h], l.anchor_add hf.anchor hg.anchor, ?_⟩
  rw [hf.eqn, hg.eqn]
  simp only [outline, ← pullWind.eq_1, Prod.fst_add, Prod.snd_add, pullWind_add _ hf.wind.reg hg.wind.reg,
    add_smul]
  abel

lemma fit_scale (hf : Fit s i mirror F x) (c : K) : Fit s i mirror (c • F) (c • x) := by
  refine ⟨fun h => by simp [hf.fast h], hf.wind.scale c,
    fun h => by simp [revWind_scale, hf.even h], l.anchor_scale hf.anchor c, ?_⟩
  rw [hf.eqn]
  simp only [outline, ← pullWind.eq_1, Prod.smul_fst, Prod.smul_snd, pullWind_scale _ hf.wind.reg,
    smul_add, smul_assoc]

lemma fit_sum {α : Type} [Fintype α] [Nonempty α] {f : α → MF} {u : α → Splits}
    (h : ∀ a, Fit s i mirror (f a) (u a)) :
    Fit s i mirror (∑ a, f a) (∑ a, u a) := by
  classical
  generalize (Finset.univ : Finset α) = b
  induction b using Finset.induction_on with
  | empty =>
    inhabit α
    simpa only [Finset.sum_empty, zero_smul] using (l.fit_scale (h default) 0)
  | insert a b ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact l.fit_add (h a) ih

open LowDegree

/-- A polynomial family of local fields: interpolate the splitting
to keep all measurements polynomial in site. -/
theorem fit_family {f : K → MF} (hf : LowDegree d f)
    (h : ∀ z, Price 0 z →
      Twig s (ell s i) 12 (f z) ∧ SymF (f z) ∧ s.rest.L (f z) = 0 ∧ Balm p (f z) ∧
      (mirror → revF (f z) = f z)) :
    ∃ u, LowDegree d u ∧ (∀ z, Fit s i mirror (f z) (u z)) ∧
      ∀ z, Price 0 z → Price p (u z).1 ∧
        Balm (p - 4*crumb s) (u z).2.1 ∧ Balm (p - 4*crumb s) (u z).2.2 := by
  choose v fit c m w using fun j : Fin (d+1) =>
    let g := h (mesh d j) (roomy_mesh.price _)
    l.fit g.1 g.2.1 g.2.2.1 g.2.2.2.1 g.2.2.2.2
  refine ⟨fun z => ∑ j, lid (mesh d) j z • v j,
    LowDegree.sum fun _ _ => (lid_low mesh_inj _).smul_const _, fun z => ?_, fun z hz => ?_⟩
  · rw [hf.interpolate mesh_inj]
    exact l.fit_sum fun j => l.fit_scale (fit j) _
  · simp only [Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd]
    have H := fun j : Fin (d+1) => lid_price roomy_mesh j hz
    refine ⟨Price.sum fun j _ => ((H j).smul (c j)).mono (zero_add _).ge,
      fun X hx => ?_, fun X hx => ?_⟩
    · rw [Finset.sum_apply]
      exact Price.sum fun j _ => ((H j).smul (m j X hx)).mono (zero_add _).ge
    · rw [Finset.sum_apply]
      exact Price.sum fun j _ => ((H j).smul (w j X hx)).mono (zero_add _).ge

end Loom

/-! ## Translating the field to sites -/

section

variable {ℓ : K}

private def Jm (s : Stage) (y : K) (X : K4) (i j : Fin 4) : KC :=
  KC.ofK (Cal.Jac (s.site y) X i j)

private theorem site_apply (s : Stage) (y : K) (X : K4) (i j : Fin 4) (F : MF) :
    s.siteF y F X i j =
      ∑ b, (∑ a, Jm s y X a i * F (s.site y X) a b) * Jm s y X b j := rfl

variable (w : Workshop s)
include w

private lemma j_low {y : K → K} (hy : LowDegree 1 y) {X : K → K4}
    (hx : LowDegree 1 (fun z => X z 2)) {t : K} (ht : ∀ z, X z 3 = t)
    (i j : Fin 4) :
    LowDegree 2 (fun z => Jm s (y z) (X z) i j) := by
  refine LowDegree.map (f := fun z => Cal.Jac (s.site (y z)) (X z) i j)
    ?_ (Algebra.linearMap K KC)
  revert i j
  apply Plane.byFour <;> apply Plane.byFour <;>
    simp only [w.pv.geometry.site_jac, Plane.siteMatrix, Matrix.of_apply, Plane.getFour, ht]
  all_goals try exact .const _
  · exact (hy.mul_const _).mono (by decide)
  · exact hy.neg.mono (by decide)
  · exact (hy.neg.mul_const _).mono (by decide)
  · simp only [div_eq_mul_inv]
    exact ((hy.neg.mul_const _).mul hx).sub (((hy.pow 2).mul_const _).mul_const _)
  · exact (hy.mul_const _).mono (by decide)

private lemma j_price {y : K} {X : K4} (hy : Price 0 y) (hx : Price 0 (X 2))
    (i j : Fin 4) : Price 0 (Jm s y X i j) := by
  have f := (w.pv.bounds.f.value (X 3)).price
  have k := (w.pv.bounds.k.value (X 3)).price
  have ξ := (w.pv.bounds.ξ.value (X 3)).price
  have v := (w.pv.bounds.ξ.dif (X 3)).price
  have a := (w.pv.bounds.A_unit (X 3)).exactPrice.low
  apply Price.ofK
  rw [w.pv.geometry.site_jac]
  revert i j
  apply Plane.byFour <;> apply Plane.byFour <;>
    simp only [Plane.siteMatrix, Matrix.of_apply, Plane.getFour]
  all_goals first | exact .zero | exact .one | zprice [hy, hx, f, k, ξ, v, a]

private lemma j_twig (y : K) (i j : Fin 4) :
    Twig s 0 2 (fun X => Jm s y X i j) := by
  refine ⟨((((w.pv.geometry.site_uniform y).mono' (plane_rate s)).apply i).difZ_dir _).ofK,
    Still.flo (fun X a b k hk => ?_), fun t => j_low w (.const _) LowDegree.X (fun _ => rfl) i j⟩
  simp only [Jm, w.pv.geometry.site_jac_still y X a b k hk]

theorem site_twig (hf : Twig s ℓ 8 F) (y : K) :
    Twig s ℓ 12 (s.siteF y F) := by
  have tx : Twig s 0 1 (fun X => KC.ofK (s.site y X 2)) := by
    simp only [Plane.site, Plane.getFour, KC.ofK_add, KC.ofK_mul]
    exact Twig.axial.add (((Stem.reg w.pv.ξ_reg w.pv.bounds.ξ).twig.scale (y : KC)).mono
      (Nat.zero_le _))
  have t a b : Twig s ℓ 8 (fun X => F (s.site y X) a b) :=
    ((hf.entry a b).switch tx).cong fun _ => (hf.entry a b).proj rfl rfl
  refine Twig.matrix fun i j => ?_
  simp only [site_apply]
  exact Twig.sum fun b _ =>
    (Twig.sum fun a _ => (t a b).mul_left (j_twig w ..)).mul (j_twig w ..)

theorem site_poly (hf : Twig s ℓ 8 F) :
    LowDegree 12 (fun y => s.siteF y F) := by
  refine LowDegree.pi fun X => LowDegree.matrix_iff.mpr (fun i j => ?_)
  have t a b : LowDegree 8 (fun y => F (s.site y X) a b) :=
    (((hf.entry a b).low (X 3)).comp
      ((LowDegree.const (X 2)).add (LowDegree.X.mul_const (s.ξ (X 3))))).congr
        fun _ => (hf.entry a b).proj rfl rfl
  have jg := j_low w LowDegree.X (X := fun _ => X) (.const _) (fun _ => rfl)
  simp only [site_apply]
  exact LowDegree.sum fun b _ =>
    (LowDegree.sum fun a _ => (jg a i).mul (t a b)).mul (jg b j)

private lemma site_balm_unit (hb : Balm p F) {y : K} (hy : Price 0 y) :
    Balm p (s.siteF y F) := by
  intro X hx i j
  have g := hb (s.site y X) (hx.add ((hy.mul (w.pv.bounds.ξ.value _).price).mono (zero_add _).ge))
  rw [site_apply]
  exact Price.sum fun b _ => ((Price.sum fun a _ =>
    ((j_price w hy hx a i).mul (g a b)).mono (zero_add _).ge).mul
      (j_price w hy hx b j)).mono (add_zero _).ge

theorem site_balm (hf : Twig s ℓ 8 F) (hb : Balm p F) {z : K} (hz : Price 0 z) :
    Balm (12 * -s.ny s.R + p) (s.siteF (unseat s z) F) := by
  have y : Price (-s.ny s.R) (unseat s z) := by
    apply (sits_iff s).mp
    rwa [Sits, seat_unseat]
  intro X hx
  exact (((site_poly w hf).apply X).grow (fun _ hy => site_balm_unit w hb hy X hx)
    (by eprice [s.weight_pos]) y).mono (by norm_num)

theorem site_rest (y : K) : s.rest.site s.toPlane y = s.rest := by
  have g : s.siteF y s.rest.g = s.rest.g := by
    funext X
    simpa [Plane.siteF] using! w.pv.geometry.site_isometry y X
  rw [Rest.site, g]

theorem site_jacobi (hf : Reg F) (hs : SymF F) (hj : s.rest.L F = 0) (y : K) :
    s.rest.L (s.siteF y F) = 0 := by
  rw [← site_rest w y, w.laws.L_site w.pv _ hf hs, hj]
  funext X
  simp [Plane.siteDen]

end

lemma site_scale {A : Type} [CommRing A] [Algebra A KC] [SMulCommClass A KC KC]
    (y : K) (c : A) : s.siteF y (c • F) = c • s.siteF y F := by
  funext X
  rw [Plane.siteF, Pi.smul_apply, Matrix.mul_smul, Matrix.smul_mul]
  rfl

lemma site_sub (y : K) : s.siteF y (F-G) = s.siteF y F - s.siteF y G := by
  funext X
  rw [Plane.siteF, Pi.sub_apply, mul_sub, sub_mul]
  rfl

lemma site_dark (w : Workshop s) (y : K) : s.siteF y (dark F) = dark (s.siteF y F) := by
  unfold dark
  rw [site_scale, site_sub, w.site.rev_siteF]

/-! ## The plane part of a test, ready for normalization -/

/-- Restrict to measurement range. -/
def slice (F : MF) (X : {X : K4 // Price 0 (X 2)}) := F X.val

lemma price_slice : Price p (slice F) ↔ Balm p F :=
  ⟨fun h X hx => h ⟨X,hx⟩, fun h x => h x.1 x.2⟩

def front (x : Splits) := (x.1, slice x.2.1)

lemma price_front {x : Splits} : Price p (front x) ↔ Price p x.1 ∧ Balm p x.2.1 := by
  rw [← price_slice]; rfl

def fronts (u : K → Splits) (z : {z : K // Price 0 z}) := front (u z.1)

lemma price_fronts {u : K → Splits} :
    Price p (fronts u) ↔ ∀ z, Price 0 z → Price p (front (u z)) :=
  ⟨fun h z hz => h ⟨z,hz⟩, fun h z => h z.1 z.2⟩

/-- Raw estimates are relative to the valuation p of trace data.
After normalization `fronts u` has price 0, possibly much stronger. -/
structure Gauge (s : Stage) (i : Beat) (mirror : Prop) (p : ℝ)
    (H T : MF) (u : K → Splits) : Prop where
  twig : Twig s (ell s i) 8 T
  normal : NormalF T
  jacobi : s.rest.L T = 0
  balm : Balm (p - crumb s) T
  compare : ∀ x ∈ rink s, ∀ t, Price (p + s.fy 0.4) ((H-T) (section4 x t))
  fit (z : K) : Fit s i mirror (s.siteF (unseat s z) T) (u z)
  poly : LowDegree 12 u
  price : Price (p - s.ny (s.v 230.38)) (fronts u)
  low : Low (p + 5*crumb s) (fronts u)
  wind (z : K) : Price 0 z → Balm (p - s.ny (s.v 230.38)) (u z).2.2

variable {H T : MF} {u : K → Splits}

lemma Gauge.low_poly (h : Gauge s i mirror p H T u) :
    LowDegree (shadeDegree s) (fun z => front (u z)) :=
  (h.poly.map' front (fun _ _ => rfl) (fun _ _ => rfl)).mono (by
    exact_mod_cast (show (12:ℝ) ≤ s.v 230.085 by eprice []))

namespace Loom

variable (l : Loom s i mirror)
include l

lemma gauge_scale (h : Gauge s i mirror p H T u) {c : K} (hc : ExactPrice q c) :
    Gauge s i mirror (q+p) (c • H) (c • T) (c • u) := by
  refine ⟨h.twig.scale c, h.normal.const_smul c, l.jac_scale h.twig.reg h.jacobi c, ?_,
    fun x hx t => ?_, fun z => ?_, h.poly.const_smul c, ?_, ?_, fun z hz => ?_⟩
  · rw [add_sub_assoc]; exact h.balm.scale hc.price
  · rw [add_assoc, ← smul_sub]; exact hc.price.smul (h.compare x hx t)
  · rw [site_scale]; exact l.fit_scale (h.fit z) c
  · rw [add_sub_assoc]; exact hc.price.smul h.price
  · rw [add_assoc]; exact hc.low.smul h.low
  · rw [add_sub_assoc]; exact (h.wind z hz).scale hc.price

lemma gauge_exists (t : Twig s (ell s i) 8 T)
    (n : NormalF T) (j : s.rest.L T = 0) (m : mark s i T = 0)
    (e : mirror → revF T = T)
    (b : Balm (p - crumb s) T)
    (low : ∀ {q}, Balm q T → q ≤ p + crumb s)
    (c : ∀ x ∈ rink s, ∀ r, Price (p + s.fy 0.4) ((H-T) (section4 x r))) :
    ∃ u, Gauge s i mirror p H T u := by
  have un : LowDegree 1 (unseat s) := by
    unfold unseat
    simp only [ div_eq_mul_inv]
    exact LowDegree.X.mul_const _
  let w := l.toWorkshop
  obtain ⟨u,poly,fit,est⟩ := l.fit_family ((site_poly w t).comp un) fun _ hz =>
    ⟨site_twig w t _, w.site.sym_siteF n.sym _,
      site_jacobi w t.reg n.sym j _, site_balm w t b hz,
      fun h => (l.site.rev_siteF ..).trans (congrArg _ (e h))⟩
  have mono : p - s.ny (s.v 230.38) ≤ 12 * -s.ny s.R + (p - crumb s) - 4*crumb s := by
    eprice [s.weight_pos]
  refine ⟨u, t, n, j, b, c, fit, poly, price_fronts.mpr fun z hz => price_front.mpr
    ⟨(est z hz).1.mono (by eprice [s.weight_pos]), (est z hz).2.1.mono mono⟩, ?_,
    fun z hz => (est z hz).2.2.mono mono⟩
  rintro ⟨q,hq,g⟩
  have h := fit 0
  rw [unseat, zero_div, l.site.zero_siteF] at h
  have a := price_front.mp (price_fronts.mp g 0 Price.zero)
  suffices Balm q (T - pullWind s (u 0).2.2) by
    have k := low (l.peel t n m h.wind this)
    linarith only [k, hq]
  rw [h.eqn, outline, ← pullWind, add_assoc, add_sub_cancel_left]
  exact (l.balm_meter a.1).add a.2

end Loom

namespace Gauge

lemma lower (h : Gauge s i mirror p H T u) (unit : Price 0 (fronts u)) :
    -5*crumb s ≤ p := by
  linarith only [unit.le h.low]

lemma lawn (h : Gauge s i mirror p H T u) (l : Loom s i mirror)
    (unit : Price 0 (fronts u)) (hf : Scion s (index i) H) :
    Lawn s (index i) H T := by
  refine ⟨hf, ?_, h.normal, h.jacobi,
    h.balm.mono (by eprice [s.weight_pos, h.lower unit]), fun x hx t =>
      (h.compare x hx t).mono (by eprice [s.weight_pos, h.lower unit])⟩
  rw [← lab_tag l.static]
  exact h.twig

end Gauge

/-! ## Portraits -/

/-- Cleared responses. Unlike a single stamp, also takes normalized
position as an argument. -/
abbrev Stamps := K → Stamp

def blots (S : Stamps)
    (z : {z : K // Price 0 z}) (a : {a : K // SpinOK a})
    (q I : {z : K // Price 0 z}) := S z.1 a.1 q.1 I.1

lemma price_blots {S : Stamps} :
    Price p (blots S) ↔ ∀ z, Price 0 z → (S z).Blot p :=
  ⟨fun h _ hz _ _ _ ha hq hi => h ⟨_,hz⟩ ⟨_,ha⟩ ⟨_,hq⟩ ⟨_,hi⟩,
    fun h z a q i => h z.1 z.2 _ _ _ a.2 q.2 i.2⟩

/-- Our joint measurements for determining the size of a test. -/
def readings (u : K → Splits) (S : Stamps) := (fronts u, blots S)

/-- Frequency part of the normalized witness. -/
structure Prints (s : Stage) (k : K) (paint : Reed → KC) (dead : Prop) (S : Stamps) : Prop where
  poly (a q I : K) : SpinOK a → LowDegree (shadeDegree s) (fun z => S z a q I)
  valid {z} : Price 0 z → (S z).Valid s
  read {z} : Price 0 z → ∀ r, k = 0 → s.TestReed r → 0 < r.q →
    let a := asLeg s r
    near s z a.y → ExactPrice 0 a.q → Price 0 a.I →
    Price (tiny s) (paint r - (S z).read s r.spin a.q a.I)
  blank {z} : Price 0 z → k ≠ 0 ∨ dead → (S z).Blot (s.ny 0.001)

lemma nearby {z d : K} (hz : Price 0 z) (h : near s z d) : Price 0 (seat s d) := by
  rw [← sub_add_cancel (seat s d) z]
  exact (Price.mono h (by eprice [s.weight_pos])).add hz

namespace Loom
variable (l : Loom s i mirror)
include l

lemma posing (h : Gauge s i mirror p H T u) (unit : Price 0 (fronts u))
    {z : K} (hz : Price 0 z) {a : K} (ha : Size s a)
    (b : Balm 0 (a⁻¹ • (u z).2.1)) :
    Posing s (index i) T s.siteF mirror (unseat s z)
      a (u z).1 (a⁻¹ • (u z).2.1) (u z).2.2 := by
  have f := h.fit z
  have g := l.anchor_scale f.anchor a⁻¹
  have pose : Pose s (tag s (index i)).ell (s.siteF (unseat s z) T)
      (u z).2.2 (u z).1 a (a⁻¹ • (u z).2.1) := by
    rw [← lab_tag l.static]
    exact ⟨f.wind, (h.wind z hz).mono (by eprice [s.weight_pos, h.lower unit]),
      (price_front.mp (price_fronts.mp unit z hz)).1,
      fun hn => f.fast (fun hi => hn (hi ▸ ell_zero s)),
      ha, ⟨g.twig, g.normal, g.jacobi, b⟩,
      by rw [smul_inv_smul₀ ha.low.ne_zero]; exact f.eqn⟩
  refine ⟨pose, fun hk => ?_, f.even⟩
  rw [site_dark l.toWorkshop]
  rw [hk, tag_zero] at pose ⊢
  exact l.pose_dark pose

abbrev level (s : Stage) := s.ny (s.v 230.14)

/-- Choose amplitude by normalizing, unless we hit the floor. -/
private lemma amplitude (b : Balm 0 F) :
    ∃ a, Size s a ∧ Balm 0 (a⁻¹ • F) ∧
      (Low 0 (slice (a⁻¹ • F)) ∨ Price (level s) a) := by
  by_cases ht : Balm (level s) F
  · have ex := ExactPrice.mon (level s)
    exact ⟨_, ⟨ex.price.mono (by eprice [s.weight_pos]), ex.low⟩,
      (ht.scale ex.low.inv).mono (neg_add_cancel _).ge, .inr ex.price⟩
  · have hu : Low (level s) (slice F) := .of_not (mt price_slice.mp ht)
    have bp := price_slice.mpr b
    obtain ⟨q,hq⟩ := between bp hu
    have ex := ExactPrice.mon q
    have e := ex.inv.smul hq
    rw [neg_add_cancel] at e
    exact ⟨_, ⟨ex.price.mono (bp.le hq.low), ex.low.mono (hq.price.le hu)⟩,
      price_slice.mp e.price, .inl e.low⟩

variable {paint : Reed → KC} {dead : Prop} {S : Stamps}

private theorem seen (h : Gauge s i mirror p H T u) (unit : Price 0 (fronts u))
    (ht : Prints s (index i) paint dead S)
    {z : K} (hz : Price 0 z) :
    ∃ r : Portrait, r.Seen s (index i) T s.siteF mirror paint dead z ∧
      (r.Faint s → Price (s.ny 0.001) (front (u z)) ∧ (S z).Blot (s.ny 0.001)) := by
  have ub := price_fronts.mp unit
  obtain ⟨a,ha,b,n⟩ := l.amplitude (price_front.mp (ub z hz)).2
  refine ⟨⟨a, (u z).1, a⁻¹ • (u z).2.1, S z⟩, ⟨⟨_, l.posing h unit hz ha b⟩, ?_, ?_,
    ht.valid hz, ht.read hz, ht.blank hz⟩,
    fun r => ⟨price_front.mpr ⟨r.2.1, ?_⟩,r.2.2⟩⟩
  · intro d hn
    have hy := nearby hz hn
    have dff : Price (tiny s) (front (u (seat s d) - u z)) :=
      (h.low_poly.lip ub hy hz hn).mono (add_zero _).ge
    let L := a⁻¹ • (u (seat s d)).2.1
    have close : Balm (s.ny (s.v 230.20)) (L - a⁻¹ • (u z).2.1) := by
      rw [show L = _ • _ from rfl, ← smul_sub]
      exact ((price_front.mp dff).2.scale ha.low.inv).mono (by eprice [s.weight_pos])
    have bl : Balm 0 L := by
      rw [← sub_add_cancel L (a⁻¹ • (u z).2.1)]
      exact (close.mono (by eprice [s.weight_pos])).add b
    have g := l.posing h unit hy ha bl
    rw [unseat, seat, mul_div_cancel_left₀ _ (mon_pos _).ne'] at g
    exact ⟨_, L, _, g, dff.1, close⟩
  · intro d Z χ tz c e
    rw [← lab_tag l.static] at tz
    have g := l.guard (l.anchor_scale (h.fit z).anchor a⁻¹) tz
      (fun k => c (mt (zero_beat l.static) k)) e
    exact n.resolve_left (not_low_iff.mpr ((price_slice.mpr g).high (by eprice [s.weight_pos])))
  · simpa [ha.low.ne_zero] using b.scale r.1

theorem exhibition (h : Gauge s i mirror p H T u)
    (unit : ExactPrice 0 (readings u S))
    (ht : Prints s (index i) paint dead S) :
    Exhibition s (index i) T s.siteF mirror paint dead := by
  constructor
  · intro z hz
    obtain ⟨r,g,-⟩ := l.seen h unit.price.1 ht hz
    exact ⟨r,g⟩
  · intro z grid
    by_contra! hn
    choose r seen bold using fun j => l.seen h unit.price.1 ht (grid.price j)
    have b j := bold j (hn j _ (seen j))
    have : Price (s.ny 0.001) (readings u S) :=
      ⟨price_fronts.mpr (h.low_poly.price_grid grid (fun j => (b j).1)),
        price_blots.mpr fun z hz a q i ha hq hi =>
          (ht.poly a q i ha).price_grid grid (fun j => (b j).2 _ _ _ ha hq hi) z hz⟩
    exact unit.low (this.high (by eprice [s.weight_pos]))

end Loom

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Det.Tailor
