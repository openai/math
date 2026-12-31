module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Butterfly.Spin.Inflate

/-!
# Mixed coefficients in curvature

Proof of the vacuum and quadratic-form parts of `ButterflyTheory`.
The key is a relation moving from actual samples to formal series,
exactly on all squarefree coefficients (the mixed derivatives).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Butterfly.Spin

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

open ZoomCalc Raw

variable [Zoom] {σ : Type} [Finite σ]

/-! ## The relation -/

structure Refraction (a : Series σ KC) (f : Aux σ → KC) : Prop where
  hol : HolAt f 0
  matchEq (S : Finset σ) : mixed S f = a (MI.mark S)

namespace Refraction

variable {a b : Series σ KC} {f g : Aux σ → KC}

variable [ArcTheory]

theorem const (c : KC) : Refraction (σ := σ) (Series.C c) (fun _ => c) where
  hol := .const _
  matchEq S := by
    classical
    rcases S.eq_empty_or_nonempty with rfl | h
    · simp
    rw [mixed_const h, Series.C_apply, ite_eq_right]
    simpa only [← MI.mark_empty, MI.mark_inj] using h.ne_empty

theorem add (hf : Refraction a f) (hg : Refraction b g) : Refraction (a + b) (f + g) :=
  ⟨hf.hol.add hg.hol, fun S =>
    (mixed_add hf.hol hg.hol S).trans (congrArg₂ _ (hf.matchEq _) (hg.matchEq _))⟩

theorem neg (hf : Refraction a f) : Refraction (-a) (-f) :=
  ⟨hf.hol.neg, fun S => (mixed_neg hf.hol S).trans (congrArg _ (hf.matchEq _))⟩

theorem mul (hf : Refraction a f) (hg : Refraction b g) :
    Refraction (a * b) (fun z => f z * g z) where
  hol := hf.hol.mul hg.hol
  matchEq S := by
    classical
    rw [mixed_mul hf.hol hg.hol, Series.mul_mark]
    simp only [hf.matchEq, hg.matchEq]

omit [ArcTheory] in
theorem congr (hf : Refraction a f) (e : f =ᶠ[nhdsZ 0] g) : Refraction a g :=
  ⟨hf.hol.congr e, fun S => (mixed_congr e.symm S).trans (hf.matchEq _)⟩

theorem one : Refraction (1 : Series σ KC) 1 := by
  rw [← map_one Series.C]
  exact const _

def rel : EE.Rel (Series σ KC) (Aux σ → KC) where
  r _ := Refraction
  mono h _ := h
  add := add
  neg := neg
  mul := mul
  zero := by rw [← map_zero Series.C]; exact const _
  one := one
  half := by
    rw [← EE.map_half (Series.C (σ := σ) (R := KC))]
    convert const _ using 1
    funext z
    exact EE.map_half (Pi.evalRingHom (fun _ => KC) z)

/-! ## Inversion and square roots -/

section
omit [ArcTheory]

omit [Finite σ] in
theorem exists_of_hol (hf : HolAt f 0) : ∃ a, Refraction a f :=
  ⟨Series.squarefree (fun S => mixed S f), hf, fun _ => (Series.squarefree_mark ..).symm⟩

omit [Finite σ] in
theorem head (hf : Refraction a f) : a 0 = f 0 := by simpa using (hf.matchEq ∅).symm

theorem cancel {u : Series σ KC} (hu : IsUnit u)
    (h : ∀ S, (a * u) (MI.mark S) = (b * u) (MI.mark S)) (S) :
    a (MI.mark S) = b (MI.mark S) := by
  classical
  rcases hu with ⟨u, rfl⟩
  rw [← u.mul_inv_cancel_right a, ← u.mul_inv_cancel_right b,
    Series.mul_mark, Series.mul_mark (b * _)]
  simp only [h]

end

theorem inv (hf : Refraction a f) (h : ∀ᶠ z in nhdsZ 0, f z ≠ 0) :
    Refraction (Ring.inverse a) (fun z => (f z)⁻¹) := by
  have hz : f 0 ≠ 0 := (mem_nhdsZ.mp h).mem
  obtain ⟨b, hb⟩ := exists_of_hol (hf.hol.inv hz)
  refine ⟨hb.hol, fun S => (hb.matchEq S).trans ?_⟩
  have hu := Series.isUnit_iff.mpr (show IsUnit (a 0) by rw [hf.head]; exact hz.isUnit)
  refine cancel hu (fun T => ?_) _
  rw [Ring.inverse_mul_cancel _ hu]
  have hn : Refraction (b * a) 1 :=
    (hb.mul hf).congr (h.mono (fun _ hz => inv_mul_cancel₀ hz))
  rw [← hn.matchEq, one.matchEq]

omit [ArcTheory] in
theorem nz {z : KC} (h : 0 < z.re) : z ≠ 0 :=
  fun e => h.ne' (by simp [e])

theorem sqrt [ElemTheory] (hf : Refraction a f)
    (h : ∀ᶠ z in nhdsZ 0, 0 < (f z).re) (hb : b ^ 2 = a) (he : b 0 = (f 0).sqrt) :
    Refraction b (fun z => (f z).sqrt) := by
  have hp : 0 < (f 0).re := (mem_nhdsZ.mp h).mem
  have hol : HolAt (fun z => (f z).sqrt) 0 := by
    obtain ⟨p, hl⟩ := exists_low (nz hp)
    obtain ⟨t, ht⟩ := mem_nhdsZ.mp
      ((hf.hol.contAtZ.tendsto.eventually (disc_mem_nhdsZ p)).and h)
    obtain ⟨r, hr⟩ := hf.hol
    exact ⟨max t r, (hol_csqrt hl).comp (hr.mono (disc_anti (le_max_right ..)))
      (fun _ hz => ht (disc_anti (le_max_left ..) hz))⟩
  obtain ⟨u, hu⟩ := exists_of_hol hol
  refine ⟨hol, fun S => (hu.matchEq S).trans ?_⟩
  have unit : IsUnit (u + b) := by
    rw [Series.isUnit_iff, Series.add_apply, hu.head, he, ← two_mul]
    exact (mul_ne_zero two_ne_zero (fun e => nz hp (by rw [← KC.sq_sqrt hp, e]; ring))).isUnit
  refine cancel unit (fun T => ?_) _
  have sq : Refraction (u * u) f :=
    (hu.mul hu).congr (h.mono fun _ hz => (sq _).symm.trans (KC.sq_sqrt hz))
  rw [mul_add, mul_add, add_comm (b * u), mul_comm b u, ← pow_two b, hb,
    Series.add_apply, Series.add_apply, ← sq.matchEq, hf.matchEq]

end Refraction

/-! ## Series of fields -/

open EE.Formal Refraction

structure Cast (g : Series σ MF) (m : Aux σ → MF) : Prop where
  hol (x i j) : HolAt (fun z : Aux σ × K4 => m z.1 z.2 i j) (0, x)
  coeff (x i j S) : mixed S (fun z => m z x i j) = g (MI.mark S) x i j

namespace Cast

variable [ArcTheory] {g : Series σ MF} {m : Aux σ → MF}
variable (hg : Cast g m)
include hg

theorem refract (x) : rel.mat_pi 0 (packM g x) (fun z => m z x) :=
  fun i j => ⟨(hg.hol x i j).comp (f := fun z => (z, x)) (.pair .id (.const x)),
    hg.coeff x i j⟩

theorem diff (d) : Cast (dm g d) (fun z x => EE.Spot.dm (m z) x d) where
  hol x i j := by
    refine ((hg.hol x i j).holAt_difZ_const (0, Pi.single d 1)).congr ?_
    exact .of_forall (fun z =>
      difZ_congr_line (Filter.Eventually.of_forall (by simp)))
  coeff x i j S := by
    refine (mixed_difZ (hg.hol x i j) (Pi.single d 1) S).trans ?_
    simp only [hg.coeff]
    rfl

theorem det_matches (x) : Refraction (packM g x).det (fun z => (m z x).det) :=
  rel.det_pi (hg.refract x)

omit [ArcTheory] [Finite σ] in
theorem origin : g 0 = m 0 := by
  funext x
  apply Matrix.ext
  intro i j
  simpa using (hg.coeff x i j ∅).symm

variable {x : K4} (hp : ∀ᶠ z in nhdsZ 0, 0 < (-(m z x).det).re)
include hp

omit [ArcTheory] [Finite σ] in
theorem pos : 0 < (-(g 0 x).det).re := by
  rw [hg.origin]; exact (mem_nhdsZ.mp hp).mem

omit [ArcTheory] [Finite σ] in
theorem ne : (g 0 x).det ≠ 0 :=
  neg_ne_zero.mp (nz (hg.pos hp))

theorem upper_matches (i j) :
    Refraction (packM (upper g) x i j) (fun z => (m z x)⁻¹ i j) := by
  rw [upper_eq_inv (hg.ne hp)]
  simp only [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv]
  exact ((hg.det_matches x).inv (hp.mono (fun _ hz => neg_ne_zero.mp (nz hz)))).mul
    (rel.adjugate_pi (hg.refract x) i j)

theorem vol_matches [ElemTheory] :
    Refraction (EE.Formal.pack (EE.Formal.vol g (Raw.vol (g 0))) x)
      (fun z => Raw.vol (m z) x) :=
  (hg.det_matches x).neg.sqrt hp
    (pack_vol_sq (hg.ne hp) (KC.sq_sqrt (hg.pos hp)))
    (by rw [pack_apply, vol_zero, hg.origin]; rfl)

theorem density_matches [ElemTheory] (Λ : KC) :
    rel.mat_pi (9 * 0)
      (packM (density (Series.C Λ) (EE.Formal.vol g (Raw.vol (g 0))) g) x)
      (fun z => E Λ (m z) x) := by
  rw [packM_density]
  apply rel.density_pi
  · exact const _
  · exact hg.vol_matches hp
  · exact hg.refract x
  · exact hg.upper_matches hp
  · exact fun i => (hg.diff i).refract x
  · exact fun i j => ((hg.diff j).diff i).refract x

theorem Q (p : K4) (S : Finset σ) :
    mixed S (fun z => Score.Q (m z) (x, p)) = Score.form (upper g (MI.mark S) x) p := by
  have hh (i j) : HolAt (fun z => (m z x)⁻¹ i j * (p i : KC) * (p j : KC)) 0 :=
    ((hg.upper_matches hp i j).hol.mul (.const _)).mul (.const _)
  unfold Score.Q Score.form
  rw [mixed_sum (fun i _ => .sum (fun j _ => hh i j))]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [mixed_sum (fun j _ => hh i j)]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  let L := (LinearMap.mulRight K (p j : KC)).comp (LinearMap.mulRight K (p i : KC))
  exact (mixed_linear (hg.upper_matches hp i j).hol L S).trans
    (congrArg L ((hg.upper_matches hp i j).matchEq S))

end Cast

/-! ## Applying to the solve -/

variable [RawTheory] {i : Type} [Finite i]

private theorem patch {r : Oracle} (hr : r.Valid) {a : Air} {m : MF}
    (hm : r.Ready .bare a m) (x) : Patch r.w m x := by
  have p := hr.patch a x
  have q := RawTheory.patch_add p ((hm.width.hol x).sub p.hol)
    (fun y hy => (hm.symm y).sub (p.symm y hy)) (r := r.floor .bare)
    (fun y _ => hm.price y) (by linarith only [hr.floor_large .bare, hr.pos])
  change Patch _ (_ + (m - r.venue a)) _ at q
  rwa [add_sub_cancel] at q

public theorem glass [Axis.Theory] [HullTheory] [ElemTheory] [BoilerTheory] [ArcTheory]
    {h : Hearth i} {f : Furnace i} (hl : h.Lit f .bare)
    {k} {v : σ → Fuel i} (hk : h.Paid f .bare k) (hv : ∀ j, h.Wild (v j)) :
    Glass f.oracle.Λ k v (f.response .bare k v) := by
  obtain ⟨r, hr⟩ := (hl.scale_all hv).exists
  let u := affine k v
  let y := fun z => (f.solve .bare (u z)).y
  let m := fun a θ z => (u z).1 a + freeze (y z a) θ
  have patch' (a θ) {z} (hz : z ∈ disc r 0) (x) : Patch f.oracle.w (m a θ z) x :=
    patch hl.valid ((hl.ticket (hl.paid_disc hk hr hz)).ready a θ) x
  have hp (a θ x) : ∀ᶠ z in nhdsZ 0, 0 < (-(m a θ z x).det).re :=
    (disc_mem_nhdsZ r).mono (fun _ hz => (patch' a θ hz x).pos)
  have hg (a θ) : Cast (fullSeries k v (f.response .bare k v) a θ) (m a θ) := by
    have hk' (x b c) : Hol (fun z => (u z).1 a x b c) (disc r 0) :=
      hol_scaled hl ((plume_met b c).spark (Set.mem_univ (a, θ, x))) hk hr
    have hy (x b c) : Hol (fun z => y z a (θ, x) b c) (disc r 0) :=
      hol_scaled hl ((plume_y hl b c).spark (Set.mem_univ (a, θ, x))) hk hr
    constructor
    · intro x b c
      refine Hol.atZ (hol_prod ?_ (fun x _ => (hk' x b c).add (hy x b c)))
        (.prod (mem_nhdsZ.mp (disc_mem_nhdsZ _)) (mem_nhdsZ.mp (disc_mem_nhdsZ f.oracle.w)))
      intro z hz
      let L : KM →ₗ[K] KC := ⟨⟨fun t => t b c, fun _ _ => rfl⟩, fun _ _ => rfl⟩
      exact (patch' a θ hz x).hol.linear L
    intro x b c S
    rw [fullSeries, Series.squarefree_mark, Pi.add_apply, Matrix.add_apply]
    refine (mixed_add ⟨_, hk' x b c⟩ ⟨_, hy x b c⟩ S).trans (congrArg₂ _ ?_ ?_)
    · let L : Fuel i →ₗ[K] KC := ⟨⟨fun w => w.1 a x b c, fun _ _ => rfl⟩, fun _ _ => rfl⟩
      change mixed S (fun z => L (affine k v z)) = L _
      simp only [affine_map, mixed_affine, slot_map k v S (map_zero L)]
    · exact (variation_eq_mixed (fun k => (f.solve .bare k).y a (θ, x) b c) k v S).symm
  constructor
  · intro S a θ
    dsimp only
    funext x
    apply Matrix.ext
    intro b c
    change variation (fun k => freeze ((f.solve .bare k).F a) θ x b c) k v S = _
    rw [variation_eq_mixed]
    simp only [hl.bare_F]
    exact Refraction.matchEq ((hg a θ).density_matches (hp a θ x) _ b c) S
  · intro S a θ x p
    dsimp only
    change variation (fun k => freeze ((f.solve .bare k).H a) θ (x, p)) k v S = _
    rw [variation_eq_mixed]
    simp only [hl.bare_H]
    exact (hg a θ).Q (hp a θ x) p S

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Butterfly.Spin
