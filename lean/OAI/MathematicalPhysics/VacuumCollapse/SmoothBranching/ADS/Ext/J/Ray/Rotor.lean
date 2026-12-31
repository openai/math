module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.OpticK.Defs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseElementary

/-!
# Oscillator rotations and translations

The harmonic oscillator in the inner normal form has frequency action
`I = N (x² + y²)/2`, where `y` uses normalization by the axial momentum `N`.
Thus the rotational flow also affects the axial coordinate.
Here are the algebra and infinitesimal identities.

Action order `(E,N,L,I)`, with `L` the circuit momentum. Thus we use the same
order for angle increments and harmonic labels (last component the oscillator).
Coordinates are `(T,Z,X,a)`, so the oscillator position `X` remains index 2.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Ray.Rotor

set_option autoImplicit false

@[expose] public section

noncomputable section

open ZoomCalc

open OpticK

variable [Zoom]

abbrev Orbit := Phase 4
abbrev Actions := Fin 4 → K

abbrev xx (z : Orbit) := z.1 2
abbrev ax (z : Orbit) := z.2 1
def yy (z : Orbit) := z.2 2 / ax z

def osc (z : Orbit) := ax z * (xx z ^ 2 + yy z ^ 2) / 2
def action (z : Orbit) : Actions := ![z.2 0, ax z, z.2 3, osc z]

def rotx (θ : K) (z : Orbit) := θ.cos * xx z + θ.sin * yy z
def roty (θ : K) (z : Orbit) := θ.cos * yy z - θ.sin * xx z
def spin (θ : K) (z : Orbit) := (xx z * yy z - rotx θ z * roty θ z) / 2

def act (t : Actions) (z : Orbit) : Orbit :=
  (![z.1 0 + t 0, z.1 1 + t 1 + spin (t 3) z, rotx (t 3) z, z.1 3 + t 2],
   ![z.2 0, ax z, ax z * roty (t 3) z, z.2 3])

variable {z : Orbit}

theorem act_ax (t : Actions) (z : Orbit) : ax (act t z) = ax z := rfl
theorem act_xx (t : Actions) (z : Orbit) : xx (act t z) = rotx (t 3) z := rfl

theorem act_yy (hz : ax z ≠ 0) (t : Actions) : yy (act t z) = roty (t 3) z :=
  mul_div_cancel_left₀ _ hz

theorem rotx_zero (z : Orbit) : rotx 0 z = xx z := by simp [rotx]
theorem roty_zero (z : Orbit) : roty 0 z = yy z := by simp [roty]
theorem spin_zero (z : Orbit) : spin 0 z = 0 := by simp [spin, rotx_zero, roty_zero]

theorem act_zero (hz : ax z ≠ 0) : act 0 z = z := by
  have : ax z * yy z = z.2 2 := mul_div_cancel₀ _ hz
  ext i <;> fin_cases i <;> simp [act, spin_zero, rotx_zero, roty_zero, this]

theorem osc_act (hz : ax z ≠ 0) (t : Actions) : osc (act t z) = osc z := by
  unfold osc
  rw [act_ax, act_xx, act_yy hz]
  unfold rotx roty
  linear_combination ax z * (xx z^2 + yy z^2) / 2 * K.sin_sq_add_cos_sq (t 3)

theorem action_act (hz : ax z ≠ 0) (t : Actions) : action (act t z) = action z := by
  unfold action
  rw [osc_act hz]
  rfl

theorem act_add (hz : ax z ≠ 0) (s t : Actions) :
    act (s+t) z = act s (act t z) := by
  have ex : rotx (s 3) (act t z) = rotx (s 3+t 3) z := by
    rw [rotx, act_xx, act_yy hz]
    simp only [rotx, roty, K.cos_add, K.sin_add]
    ring
  have ey : roty (s 3) (act t z) = roty (s 3+t 3) z := by
    rw [roty, act_xx, act_yy hz]
    simp only [rotx, roty, K.cos_add, K.sin_add]
    ring
  rw [act, act]
  simp only [spin, act_ax, act_xx, act_yy hz, ex, ey]
  simp [act, spin]
  refine ⟨?_, ?_, ?_⟩ <;> ring

theorem act_neg (hz : ax z ≠ 0) (t : Actions) : act (-t) (act t z) = z := by
  rw [← act_add hz, neg_add_cancel, act_zero hz]

theorem act_shift (hz : ax z ≠ 0) (t : Actions) (h : IntK (t 3 / (2 * K.pi))) :
    act t z = (z.1 + ![t 0, t 1, 0, t 2], z.2) := by
  have e := h.wave_eq_one
  rw [KC.wave, mul_div_cancel₀ _ (mul_ne_zero two_ne_zero K.pi_ne_zero)] at e
  have c : K.cos (t 3) = 1 := by simpa using congr_arg KC.re e
  have s : K.sin (t 3) = 0 := by simpa using congr_arg KC.im e
  have : ax z * yy z = z.2 2 := mul_div_cancel₀ _ hz
  ext i <;> fin_cases i <;> simp [act, spin, rotx, roty, c, s, this]

theorem yy_scale {a : K} (ha : a ≠ 0) (z : Orbit) :
    yy (scale a z) = yy z := mul_div_mul_left _ _ ha

theorem act_scale {a : K} (ha : a ≠ 0) (t : Actions) (z : Orbit) :
    act t (scale a z) = scale a (act t z) := by
  rw [act, act]
  simp only [spin, rotx, roty, yy_scale ha]
  ext i <;> fin_cases i <;> simp [scale, ax, xx, mul_assoc]

theorem action_scale {a : K} (ha : a ≠ 0) (z : Orbit) :
    action (scale a z) = a • action z := by
  simp only [action, osc, yy_scale ha]
  ext i; fin_cases i <;> simp [scale, ax, xx, mul_assoc, mul_div_assoc]

section
variable {A R : Type} [Reps A R] {U : Set A} {f : A → Orbit} {g : A → Actions}

theorem liftsOn_action (hf : LiftsOn f U) (hn : ∀ s ∈ U, ax (f s) ≠ 0) :
    LiftsOn (fun s => action (f s)) U := by
  have n := hf.snd.apply 1
  have x := hf.fst.apply 2
  have y := (hf.snd.apply 2).div n hn
  have o : LiftsOn (fun s => osc (f s)) U := by
    simp only [osc, div_eq_mul_inv]
    exact (n.mul ((x.pow _).add (y.pow _))).mul (.const _)
  apply LiftsOn.pi
  intro i; fin_cases i
  · exact hf.snd.apply 0
  · exact n
  · exact hf.snd.apply 3
  · exact o

theorem liftsOn_act (hf : LiftsOn f U) (hn : ∀ s ∈ U, ax (f s) ≠ 0)
    (hg : LiftsOn g U) :
    LiftsOn (fun s => act (g s) (f s)) U := by
  have n := hf.snd.apply 1
  have x := hf.fst.apply 2
  have y := (hf.snd.apply 2).div n hn
  have c := (hg.apply 3).cos
  have s := (hg.apply 3).sin
  have X := (c.mul x).add (s.mul y)
  have Y := (c.mul y).sub (s.mul x)
  have b : LiftsOn (fun s => spin (g s 3) (f s)) U := by
    simp only [spin, div_eq_mul_inv]
    exact ((x.mul y).sub (X.mul Y)).mul (.const _)
  apply LiftsOn.pair
  · apply LiftsOn.pi
    intro i; fin_cases i
    · exact (hf.fst.apply 0).add (hg.apply 0)
    · exact ((hf.fst.apply 1).add (hg.apply 1)).add b
    · exact X
    · exact (hf.fst.apply 3).add (hg.apply 2)
  · apply LiftsOn.pi
    intro i; fin_cases i
    · exact hf.snd.apply 0
    · exact n
    · exact n.mul Y
    · exact hf.snd.apply 3
end

section
variable [ArcTheory] {p : ℝ} {f : K → Orbit} {g : K → Actions}

theorem arc_action (hf : Arc f)
    (hn : ∀ s ∈ delta, ExactPrice p (ax (f s))) :
    Arc (fun s => action (f s)) := by
  have n := hf.snd.apply 1
  have x := hf.fst.apply 2
  have y := (hf.snd.apply 2).div n (fun s hs => (hn s hs).price) (hn 0 zero_mem_delta).low
  have o : Arc (fun s => osc (f s)) := by
    simp only [osc, div_eq_mul_inv]
    exact (n.mul ((x.pow _).add (y.pow _))).mul (.const _)
  apply arc_pi_iff.mpr
  intro i; fin_cases i
  · exact hf.snd.apply 0
  · exact n
  · exact hf.snd.apply 3
  · exact o

theorem arc_act [ElemTheory] (hf : Arc f)
    (hn : ∀ s ∈ delta, ExactPrice p (ax (f s)))
    (hg : Arc g) (hd : ∀ s ∈ delta, Price 0 (g s 3 - g 0 3)) :
    Arc (fun s => act (g s) (f s)) := by
  have n := hf.snd.apply 1
  have x := hf.fst.apply 2
  have y := (hf.snd.apply 2).div n (fun s hs => (hn s hs).price) (hn 0 zero_mem_delta).low
  have c := (hg.apply 3).cos hd
  have s := (hg.apply 3).sin hd
  have X := (c.mul x).add (s.mul y)
  have Y := (c.mul y).sub (s.mul x)
  have b : Arc (fun s => spin (g s 3) (f s)) := by
    simp only [spin, div_eq_mul_inv]
    exact ((x.mul y).sub (X.mul Y)).mul (.const _)
  apply Arc.pair
  · apply arc_pi_iff.mpr
    intro i; fin_cases i
    · exact (hf.fst.apply 0).add (hg.apply 0)
    · exact ((hf.fst.apply 1).add (hg.apply 1)).add b
    · exact X
    · exact (hf.fst.apply 3).add (hg.apply 2)
  · apply arc_pi_iff.mpr
    intro i; fin_cases i
    · exact hf.snd.apply 0
    · exact n
    · exact n.mul Y
    · exact hf.snd.apply 3
end

variable [ArcTheory]

omit [ArcTheory] in
theorem ax_disc {p : ℝ} (hn : ExactPrice p (ax z)) {y : Orbit} (h : y ∈ disc p z) :
    ExactPrice p (ax y) := by
  have d : High p (ax y - ax z) := (mem_disc.mp h).snd.apply 1
  simpa using hn.add d

theorem hol_action {p : ℝ} (hn : ExactPrice p (ax z)) : Hol action (disc p z) :=
  fun _ hf h => arc_action hf fun _ hs => ax_disc hn (h hs)

theorem holAt_action (hz : ax z ≠ 0) : HolAt action z := by
  obtain ⟨p,hp⟩ := exists_exact hz
  exact ⟨p, hol_action hp⟩

variable [ElemTheory]

theorem hol_act {p : ℝ} (hn : ExactPrice p (ax z)) (t : Actions) :
    Hol (Function.uncurry act) (disc 0 t ×ˢ disc p z) := by
  intro f hf h
  refine arc_act hf.snd (fun _ hs => ax_disc hn (h hs).2) hf.fst ?_
  intro s hs
  have u := mem_disc.mp (h hs).1
  have v := mem_disc.mp (h zero_mem_delta).1
  simpa using ((u.sub v).apply 3).price

theorem holAt_act (hz : ax z ≠ 0) (t : Actions) :
    HolAt (Function.uncurry act) (t,z) := by
  obtain ⟨p,hp⟩ := exists_exact hz
  exact (hol_act hp t).atZ ((NearZ.disc ..).prod (NearZ.disc ..))

omit [ElemTheory] [ArcTheory] in
private theorem turn_area (x y dx dy c s t : K) (h : s^2+c^2=1) :
    let X := c*x+s*y
    let Y := c*y-s*x
    let dX := (-s*t*x+c*dx)+(c*t*y+s*dy)
    let dY := (-s*t*y+c*dy)-(c*t*x+s*dx)
    ((dx*y+x*dy)-(dX*Y+X*dY))/2 + Y*dX =
      y*dx+(x^2+y^2)/2*t := by
  dsimp
  linear_combination ((dx*y-dy*x)+(x^2+y^2)*t)/2 * h

omit [ArcTheory] in
private theorem turn_dif (hz : ax z ≠ 0) (t u : Actions) (v : Orbit) :
    ∃ dX ds, HasDifZ (fun w : Actions × Orbit => rotx (w.1 3) w.2) (t,z) (u,v) dX ∧
      HasDifZ (fun w : Actions × Orbit => spin (w.1 3) w.2) (t,z) (u,v) ds ∧
      ds + roty (t 3) z * dX =
        yy z * xx v + (xx z^2 + yy z^2)/2 * u 3 := by
  have i := HasDifZ.id (x:=(t,z)) (v:=(u,v))
  have hx := i.snd.fst.apply 2
  have hy := (i.snd.snd.apply 2).div (i.snd.snd.apply 1) hz
  have hc := (i.fst.apply 3).cos
  have hs := (i.fst.apply 3).sin
  have X := (hc.mul hx).add (hs.mul hy)
  have Y := (hc.mul hy).sub (hs.mul hx)
  have half : ∀ {f : Actions × Orbit → K} {d}, HasDifZ f (t,z) (u,v) d →
      HasDifZ (fun w => f w / 2) (t,z) (u,v) (d/2) := by
    intro f d h
    simpa [div_eq_mul_inv] using h.mul (.const 2⁻¹)
  exact ⟨_,_,X,half ((hx.mul hy).sub (X.mul Y)),turn_area _ _ _ _ _ _ _ (K.sin_sq_add_cos_sq (t 3))⟩

theorem pull (hz : ax z ≠ 0) (t u : Actions) (v : Orbit) :
    liouville (act t z) (difZ (Function.uncurry act) (t,z) (u,v)) =
      liouville z v + action z ⬝ᵥ u := by
  obtain ⟨dX,ds,hX,hs,e⟩ := turn_dif hz t u v
  have d := ((holAt_act hz t).hasDifZ (u,v)).fst
  have i := HasDifZ.id (x:=(t,z)) (v:=(u,v))
  have h0 := (d.apply 0).uniq ((i.snd.fst.apply 0).add (i.fst.apply 0))
  have h1 := (d.apply 1).uniq (((i.snd.fst.apply 1).add (i.fst.apply 1)).add hs)
  have h3 := (d.apply 3).uniq ((i.snd.fst.apply 3).add (i.fst.apply 2))
  have h2 := (d.apply 2).uniq hX
  simp only [liouville, dotProduct, Fin.sum_univ_four, h0, h1, h2, h3]
  simp [act, action, osc]
  have h : ax z * yy z = z.2 2 := mul_div_cancel₀ _ hz
  linear_combination ax z * e + v.1 2 * h

theorem omega_pull (hz : ax z ≠ 0) (t : Actions) (v w : Actions × Orbit) :
    omega (difZ (Function.uncurry act) (t,z) v) (difZ (Function.uncurry act) (t,z) w) =
      omega v.2 w.2 + difZ action z v.2 ⬝ᵥ w.1 - difZ action z w.2 ⬝ᵥ v.1 := by
  let F := Function.uncurry act
  have h : HolAt F (t,z) := holAt_act hz t
  have e (x y : Actions × Orbit) :
      liouville (difZ F (t,z) x) (difZ F (t,z) y) +
        liouville (F (t,z)) (difZ (fun a => difZ F a y) (t,z) x) =
      liouville x.2 y.2 + difZ action z x.2 ⬝ᵥ y.1 := by
    have d₁ := (h.hasDifZ x).bilinear ((h.holAt_difZ_const y).hasDifZ x) liouvilleₗ
    have i := (HasDifZ.id (x:=(t,z)) (v:=x)).snd
    have d₂ := (i.linear (liouvilleₗ.flip y.2)).add
      ((i.comp (holAt_action hz)).linear
        (⟨⟨(· ⬝ᵥ y.1), fun _ _ => add_dotProduct ..⟩, fun c u => smul_dotProduct c u y.1⟩ :
          Actions →ₗ[K] K))
    refine HasDifZ.uniq (d₁.congr ?_) d₂
    obtain ⟨p,hp⟩ := exists_exact hz
    exact mem_nhdsZ.mpr ⟨p, fun _ h => pull (ax_disc hp ((mem_disc.mp h).snd)).ne_zero _ y.1 y.2⟩
  rw [omega_eq_sub, omega_eq_sub]
  have a := e v w
  rw [h.difZ_comm] at a
  linear_combination a - e w v

omit [ArcTheory] [ElemTheory] in
theorem dif_act (t : Actions) (v : Orbit) :
    difZ (act t) z v = difZ (Function.uncurry act) (t,z) (0,v) :=
  difZ_congr_line (.of_forall fun _ => by simp [Function.uncurry])

theorem canon_act (hz : ax z ≠ 0) (t : Actions) : CanonAt (act t) z where
  hol := (holAt_act hz t).comp ((HolAt.const t).pair HolAt.id)
  symp u v := by
    rw [dif_act, dif_act, omega_pull hz]
    simp

/-- Angular speeds for an action Hamiltonian. -/
def rates (F : Actions → K) (a : Actions) : Actions :=
  fun i => difZ F a (Pi.single i 1)

omit [ElemTheory] in
theorem dif_rates {F : Actions → K} {a : Actions} (ha : HolAt F a) (v : Actions) :
    difZ F a v = v ⬝ᵥ rates F a := by
  have e : (∑ i, v i • (Pi.single i 1 : Actions)) = v := by
    ext j
    simp [Pi.single_apply]
  let f := ha.difZLinear
  change f v = _
  nth_rw 1 [← e]
  rw [map_sum]
  exact Finset.sum_congr rfl fun _ _ => map_smul f _ _

omit [ElemTheory] in
private theorem omega_X_local {f : Orbit → K} (hf : HolAt f z) (v : Orbit) :
    omega (X f z) v = -difZ f z v := by
  have e : difZ f z v = dx f z ⬝ᵥ v.1 + dp f z ⬝ᵥ v.2 := map_eq_dot hf.difZLinear v
  rw [e]
  simp [omega, X]; ring

/-- Infinitesimal rotation = action-Hamiltonian flow. -/
theorem rotation {F : Actions → K} (hz : ax z ≠ 0) (hF : HolAt F (action z)) :
    difZ (fun t => act t z) 0 (rates F (action z)) = X (fun z => F (action z)) z := by
  apply ext_omega
  intro v
  have e : difZ (act 0) z v = v := by
    refine HasDifZ.difZ (HasDifZ.id.congr ?_)
    obtain ⟨p,hp⟩ := exists_exact hz
    exact mem_nhdsZ.mpr ⟨p, fun _ h => (act_zero (ax_disc hp h).ne_zero).symm⟩
  have a := ((HasDifZ.id (x:=(0:Actions)) (v:=rates F (action z))).pair (.const z)).comp
    (holAt_act hz 0)
  rw [omega_X_local (hF.comp (holAt_action hz))]
  nth_rw 1 [← e]
  change HasDifZ (fun t => act t z) _ _ _ at a
  rw [dif_act, a.difZ, omega_pull hz]
  change _ = -difZ (fun y => F (action y)) z v
  rw [hF.difZ_comp (holAt_action hz), dif_rates hF]
  simp [omega]

/-- A function of actions gives an integral if the Hamiltonian on the orbit is
unchanged by rotation with those speeds. -/
theorem first_integral {F : Actions → K} {R : Orbit → K}
    (hz : ax z ≠ 0) (hF : HolAt F (action z)) (hR : HolAt R z)
    (e : ∀ t : K, R (act (t • rates F (action z)) z) = R z) :
    br R (fun z => F (action z)) z = 0 := by
  have f := hF.comp (holAt_action hz)
  have h : HolAt (fun t => act t z) 0 :=
    (holAt_act hz 0).comp (f := fun t => (t,z)) (HolAt.id.pair (.const z))
  have g : HolAt R (act 0 z) := by rwa [act_zero hz]
  rw [br, ← neg_eq_zero, ← omega_X_local f, omega_skew, omega_X_local hR,
    ← rotation hz hF]
  rw [neg_neg]
  have d := g.difZ_comp (f := fun t => act t z) h (rates F (action z))
  rw [act_zero hz] at d
  rw [← d]
  rw [difZ_congr_line (g := fun _ : K => R z) (y := 0) (w := 0) (.of_forall fun t => by
    rw [zero_add, e])]
  exact (HasDifZ.const _).difZ

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Ray.Rotor
