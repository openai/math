module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Reset
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.ZoomDiff
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Geometry
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMean

/-!
# Local density estimates and normal propagation for reset

Part of the proof of `ResetTheory`.

* Estimates on density increments by segments. In particular,
  comparison of the same increment at two different base metrics.
* For the actual propagation argument we need not have gauge:
  we use the density and its ordinary-divergence formulation.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Reset

set_option autoImplicit false

@[expose] public section

noncomputable section

open ZoomCalc
open EE.Spot
open EE (MatchPrice MatchDisc)
open scoped Matrix

variable [Zoom]

def push (A : Rest) (h : Metric) : Rest :=
  ⟨A.lam, A.g + h⟩

def source (A : Rest) : Metric :=
  density A.lam (vol A.g) A.g

def linear (A : Rest) (h : Metric) : Metric :=
  linDensity A.lam (vol A.g) A.g h

def step (A : Rest) (h : Metric) : Metric :=
  source (push A h) - source A

theorem push_zero (A : Rest) : push A 0 = A := Rest.ext rfl (add_zero _)

theorem push_add (A : Rest) (h k : Metric) :
    push (push A h) k = push A (h + k) :=
  Rest.ext rfl (add_assoc ..)

/-- Base values on a disc. Price for the metric field here, not jets. -/
abbrev AroundPrice (z : ℝ) (X : K4) (p : ℝ) (h : Metric) :=
  ∀ Y ∈ disc z X, Price p (h Y)

structure MatchAt (z : ℝ) (X : K4) (δ : ℝ) (A B : Rest) : Prop where
  lam : Price δ (A.lam - B.lam)
  g : AroundPrice z X δ (A.g - B.g)

/-- Base conditions common to all our metrics (including
interpolants). -/
structure Clear (z : ℝ) (A : Rest) : Prop where
  width : 0 ≤ z
  g : Price 0 A.g
  lam : Price 0 A.lam
  sym : SymF A.g
  neg (X : K4) : (A.g X).det < 0
  det (X : K4) : ExactPrice 0 (A.g X).det
  hol (X : K4) : Hol A.g (disc z X)

structure Direction (z r : ℝ) (h : Metric) : Prop where
  hol (X : K4) : Hol h (disc z X)
  sym : SymF h
  price : Price r h

variable {z p δ r : ℝ} {A B : Rest} {X : K4} {h : Metric}

theorem MatchAt.refl : MatchAt z X δ A A := by
  constructor
  · rw [sub_self]; exact .zero
  · rw [sub_self]; exact fun _ _ => .zero

theorem MatchAt.push_both (u : MatchAt z X δ A B) (h : Metric) :
    MatchAt z X δ (push A h) (push B h) :=
  ⟨u.lam, by simpa only [push, add_sub_add_right_eq_sub] using u.g⟩

theorem MatchAt.push_left (u : MatchAt z X δ A B) (hh : AroundPrice z X δ h) :
    MatchAt z X δ (push A h) B :=
  ⟨u.lam, fun Y hy => by
    change Price δ (A.g Y + h Y - B.g Y)
    rw [add_sub_right_comm]
    exact (u.g Y hy).add (hh Y hy)⟩

theorem Direction.smul (hh : Direction z r h) {t : K} (pt : Price p t) :
    Direction z (p + r) (t • h) :=
  ⟨fun Y => (Hol.const t).smul (hh.hol Y), fun Y => (hh.sym Y).smul t, pt.smul hh.price⟩

namespace Clear

variable (a : Clear z A)
include a

theorem metric (X : K4) : IsMetricAt A.g X :=
  ⟨Cal.niceM_zoom.mpr ⟨z, a.hol X⟩, Filter.Eventually.of_forall a.sym, (a.neg X).ne⟩

theorem after (hh : Direction z r h) (hr : 0 < r) : Clear z (push A h) := by
  have pg : Price 0 (push A h).g := a.g.add (hh.price.mono hr.le)
  have e (Y : K4) : High 0 (((push A h).g Y).det - (A.g Y).det) := by
    have m : MatchPrice r 0 ((push A h).g Y) (A.g Y) :=
      ⟨pg Y, a.g Y, by
        rw [zero_add]
        change Price _ (A.g Y + h Y - A.g Y)
        rw [add_sub_cancel_left]
        exact hh.price Y⟩
    exact m.det.diff.high (by rwa [zero_add])
  refine ⟨a.width, pg, a.lam, fun Y => (a.sym Y).add (hh.sym Y), ?_, ?_,
    fun Y => (a.hol Y).add (hh.hol Y)⟩
  · intro Y
    have lt := (le_abs_self _).trans_lt ((e Y).abs_lt (a.det Y).low)
    rwa [abs_of_neg (a.neg Y), sub_lt_iff_lt_add, neg_add_cancel] at lt
  · intro Y
    simpa only [add_sub_cancel] using (a.det Y).add (e Y)

variable (b : Clear z B)

section
variable (m : MatchAt z X δ A B)
include b m

theorem match_disc : MatchDisc z X δ 0 A.g B.g :=
  ⟨a.hol X, b.hol X, fun Y hy => ⟨a.g Y, b.g Y, by rw [zero_add]; exact m.g Y hy⟩⟩

theorem cosmo : MatchPrice δ (-2*z) A.lam B.lam :=
  (show MatchPrice δ 0 A.lam B.lam from
    ⟨a.lam, b.lam, by rw [zero_add]; exact m.lam⟩).mono (by linarith only [a.width])

variable [ArcTheory]

theorem value : MatchPrice δ (-2*z) (source A X) (source B X) :=
  (a.match_disc b m).density_at mem_disc_self (a.det X).low (b.det X).low (a.cosmo b m)

theorem compare_linear (hh : Direction z r h) (ph : AroundPrice z X p h) :
    Price (p + δ - 2*z) (linear A h X - linear B h X) := by
  rw [add_sub_right_comm]
  exact ((a.match_disc b m).linDensity_at mem_disc_self (a.det X).low (b.det X).low
    (a.cosmo b m) (.refl (hh.hol X) ph)).diff

end

variable [ArcTheory]

theorem priceChrist (X : K4) : Price (-z) (christ A.g X) :=
  ((a.match_disc a (X := X) (δ := 0) .refl).christ_at mem_disc_self (a.det X).low (a.det X).low).left

theorem priceSource (X : K4) : Price (-2*z) (source A X) :=
  (a.value a (X := X) (δ := 0) .refl).left

theorem priceStep (hh : Direction z r h) (hr : 0 < r) (ph : AroundPrice z X p h) :
    Price (p - 2*z) (step A h X) := by
  rw [show p - 2*z = -2*z + p by ring]
  exact ((a.after hh hr).value a (.push_left .refl ph)).diff

end Clear

/-! ## Segments in the density map -/

def path (A : Rest) (h : Metric) (t : K) : Rest :=
  push A (t • h)

theorem path_one : path A h 1 = push A h :=
  congrArg (push A) (one_smul K h)

theorem path_zero : path A h 0 = A := by
  rw [path, zero_smul, push_zero]

namespace Clear

variable {t : K}

theorem disc_one (hr : 0 < r) : (1 : K) ∈ disc (-r/4) 0 := by
  rw [mem_disc, sub_zero]
  exact Price.one.high (by linarith)

theorem in_path_disc (hh : Direction z r h) (ht : t ∈ disc (-r/4) 0) :
    Direction z (3*r/4) (t • h) := by
  rw [mem_disc, sub_zero] at ht
  rw [show 3*r/4 = -r/4 + r by ring]
  exact hh.smul ht.price

variable (a : Clear z A) (hh : Direction z r h) (hr : 0 < r)
include a hh hr

theorem along (ht : t ∈ disc (-r/4) 0) : Clear z (path A h t) :=
  a.after (in_path_disc hh ht) (by linarith only [hr])

variable [ArcTheory]

theorem path_dif [Cal.ZoomTheory] (X : K4) (ht : t ∈ disc (-r/4) 0) :
    difZ (fun s => source (path A h s) X) t 1 = linear (path A h t) h X := by
  let f (s : K) : Metric := A.g + s • h
  have nice : Cal.niceJointM f t X := by
    have first : HolAt Prod.fst (t, X) := ⟨z, .fst .id⟩
    have second : HolAt Prod.snd (t, X) := ⟨z, .snd .id⟩
    have p : HolAt (fun v => A.g v.2) (t, X) :=
      .comp ⟨z, a.hol X⟩ second
    have q : HolAt (fun v => h v.2) (t, X) :=
      .comp ⟨z, hh.hol X⟩ second
    exact Cal.niceJointM_zoom.mpr (p.add (first.smul q))
  have df : (fun Y => difZ (fun s => f s Y) t 1) = h := by
    funext Y
    have d := ((HasDifZ.const (x := t) (v := 1) (A.g Y)).add
      (.smul .id (.const (h Y)))).difZ
    rw [zero_add, one_smul, smul_zero, add_zero] at d
    exact d
  have d := difZ_density nice ((a.along hh hr ht).metric X).isMetric A.lam
  rw [df] at d
  exact d

variable [ElemTheory]

theorem path_hol (X : K4) : Hol (fun s => source (path A h s) X) (disc (-r/4) 0) := by
  intro s u v
  have family : ArcFamily (fun t => (path A h (s t)).g) (disc z X) :=
    ⟨fun _ ht => (a.along hh hr (v ht)).hol X,
      fun Y _ => (Arc.const (A.g Y)).add (u.smul (.const (h Y)))⟩
  exact (family.at_point (.disc ..)).density
    (fun t ht => (a.along hh hr (v ht)).det X) (.const A.lam)

variable [Cal.ZoomTheory]

/-- Price the error in a density increment by comparison with a
second metric `B`, used to linearize. -/
theorem error (b : Clear z B) (m : MatchAt z X (3*r/4) A B) (ph : AroundPrice z X p h) :
    Price (p + 3*r/4 - 2*z) (step A h X - linear B h X) := by
  let v := linear B h X
  have l := a.path_hol hh hr X
  have k : Hol (fun t => t • v) (disc (-r/4) (0 : K)) := .smul .id (.const _)
  have cmp : Price (p + 3*r/4 - 2*z)
      (source (path A h 1) X - (1 : K) • v - (source (path A h 0) X - (0 : K) • v)) := by
    refine (l.sub k).price_sub_disc_of_dir ?_ (disc_one hr) mem_disc_self
    intro t ht
    have dm : MatchAt z X (3*r/4) (path A h t) B :=
      m.push_left (fun Y _ => (in_path_disc hh ht).price Y)
    rw [sub_zero, (l.at_disc ht).difZ_sub (k.at_disc ht), a.path_dif hh hr X ht,
      (HasDifZ.id.smul (.const v)).difZ, one_smul, smul_zero, add_zero]
    exact (a.along hh hr ht).compare_linear b dm hh ph
  rw [one_smul, zero_smul, sub_zero, path_one, path_zero, sub_right_comm] at cmp
  exact cmp

theorem compare_steps (b : Clear z B) (m : MatchAt z X δ A B) (ph : AroundPrice z X p h) :
    Price (p + δ - 2*z) (step A h X - step B h X) := by
  have l := a.path_hol hh hr X
  have k := b.path_hol hh hr X
  have cmp : Price (p + δ - 2*z)
      (source (path A h 1) X - source (path B h 1) X -
       (source (path A h 0) X - source (path B h 0) X)) := by
    refine (l.sub k).price_sub_disc_of_dir ?_ (disc_one hr) mem_disc_self
    intro t ht
    rw [sub_zero, (l.at_disc ht).difZ_sub (k.at_disc ht),
      a.path_dif hh hr X ht, b.path_dif hh hr X ht]
    exact (a.along hh hr ht).compare_linear (b.along hh hr ht) (m.push_both _) hh ph
  rw [path_one, path_one, path_zero, path_zero, sub_sub_sub_comm] at cmp
  exact cmp

end Clear

/-! ## Vacuum as a density equation -/

namespace Clear

variable [Cal.ZoomTheory] (a : Clear z A)
include a

theorem source_sym : SymF (source A) :=
  fun Y => (a.metric Y).isSymmAt.density_isSymm _ _

theorem vacuum_iff : source A X = 0 ↔ A.Vacuum X :=
  (a.metric X).isMetric.density_zero_iff _ (a.metric X).vol_ne.isUnit _ _

theorem vacuum_iff_ricci : source A X = 0 ↔ ricci A.g X = A.lam • A.g X :=
  a.vacuum_iff.trans ((a.metric X).isMetric.einstein_zero_iff (Fintype.card_fin _) _ _ _)

theorem of_residual (h : Price p (ricci A.g X - A.lam • A.g X)) :
    Price p (source A X) := by
  have g := a.g.apply X
  have l := (a.det X).low
  have m := MatchPrice.refl (w := 0) g
  have mu : Price 0 (vol A.g X) := (m.vol l).left
  have u := (m.invM l l).left
  have pair : Price (0+p) (EE.pair (A.g X)⁻¹ (ricci A.g X - A.lam • A.g X)) :=
    .sum fun i _ => .sum fun j _ => (u.entry i j).mul (h.entry i j)
  have e : Price p (einstein A.lam A.g X) := by
    rw [einstein, (a.metric X).isMetric.einstein_eq (Fintype.card_fin _)]
    refine h.sub ?_
    simpa only [zero_add, add_zero] using! (MatchPrice.price_half.mul pair).smul g
  simpa only [zero_add, add_zero] using!
    ((Price.ofNat 2).mul mu).smul ((u.mul e).mul u)

end Clear

/-! ## Propagation by the Bianchi identity -/

theorem sleeve_anti (h : z ≤ r) : sleeve r ⊆ sleeve z :=
  fun _ e => High.mono e h

theorem sleeve_disc (e : X ∈ sleeve r) : disc r X ⊆ sleeve r := by
  intro Y hy
  have d : High r (Y 2 - X 2) := (mem_disc.mp hy).apply 2
  simpa only [sub_add_cancel] using! d.add (show High r (X 2) from e)

theorem price_single (i : Fin 4) : Price 0 (Pi.single i 1 : K4) := by
  intro j
  rw [Pi.single_apply]
  split
  · exact .one
  · exact .zero

section
variable [ArcTheory] {f : K4 → K}

/-- Price of a tangential derivative on a sleeve. Note the cost
`z`, not `r`. -/
theorem price_deriv (hx : X ∈ sleeve r) (hol : Hol f (disc z X))
    (pf : ∀ Y ∈ sleeve r, Price p (f Y)) {i : Fin 4} (hi : i ≠ 2) :
    Price (p-z) (Cal.D i f X) := by
  let v : K4 := mon z • Pi.single i 1
  have pv : Price z v := by simpa using (Price.mon z).smul (price_single i)
  have a : Price p (difZ f X v) := by
    refine (hol.mono (Set.inter_subset_left (t := sleeve r))).price_difZ_line
      (fun Y hy => pf Y hy.2) ?_
    intro t ht
    constructor
    · rw [mem_disc, add_sub_cancel_left]
      simpa only [zero_add] using (mem_delta.mp ht).smul_price pv
    · show High r (X 2 + t • v 2)
      rw [show v 2 = 0 by simp [v, Ne.symm hi], smul_zero, add_zero]
      exact hx
  unfold v at a
  rw [(hol.at_disc mem_disc_self).difZ_dir_smul, smul_eq_mul] at a
  simpa only [mul_div_cancel_left₀ _ (ExactPrice.mon z).low.ne_zero] using!
    a.div (ExactPrice.mon z).low

/-- Recovery in the normal direction. -/
theorem price_normal (hx : X ∈ sleeve r) (hol : Hol f (disc r X))
    (mid : ∀ Y : K4, Y 2 = 0 → f Y = 0)
    (pf : ∀ Y ∈ sleeve r, Price p (Cal.D 2 f Y)) :
    Price (r+p) (f X) := by
  have x2 : High r (X 2) := hx
  let v : K4 := X 2 • Pi.single 2 1
  have e : X - v ∈ disc r X := by
    rw [mem_disc, sub_right_comm, sub_self, zero_sub]
    simpa using (x2.smul_price (price_single 2)).neg
  have e0 : f (X - v) = 0 := mid _ (by simp [v])
  rw [← sub_zero (f X), ← e0]
  refine hol.price_sub_disc_of_dir ?_ mem_disc_self e
  intro Y hy
  rw [sub_sub_cancel, (hol.at_disc hy).difZ_dir_smul]
  exact x2.price.smul (pf Y (sleeve_disc hx hy))

end

namespace Clear

variable [ArcTheory] [ElemTheory] (a : Clear z A)
include a

theorem hol_source (X : K4) : Hol (source A) (disc z X) :=
  hol_density (a.hol X) (.disc ..) (fun Y _ => a.det Y) _

theorem hol_entry (X : K4) (i j : Fin 4) :
    Hol (fun Y => source A Y i j) (disc z X) :=
  fun _ h u => a.hol_source X h u i j

variable [Cal.ZoomTheory] [EE.Theory]

theorem price_radial_deriv (pf : ∀ Y ∈ sleeve r, Price p (source A Y))
    (hx : X ∈ sleeve r) (j : Fin 4) :
    Price (p-z) (Cal.D 2 (fun Y => source A Y 2 j) X) := by
  let d (i : Fin 4) := Cal.D i (fun Y => source A Y i j) X
  let u := ∑ k, ∑ l, christ A.g X j k l * source A X k l
  have hm := a.metric X
  have eq : (∑ i, d i) + u = 0 :=
    congrFun (hm.divDen_density A.lam hm.isVolumeAt) j
  have pu : Price (p-z) u := by
    rw [sub_eq_add_neg, add_comm]
    exact .sum fun k _ => .sum fun l _ => Price.mul (a.priceChrist X j k l) (pf X hx k l)
  show Price _ (d 2)
  rw [← Finset.add_sum_erase _ d (Finset.mem_univ 2), add_assoc,
    add_eq_zero_iff_eq_neg] at eq
  rw [eq]
  refine (Price.add (.sum ?_) pu).neg
  intro i hi
  exact price_deriv hx (a.hol_entry X i j) (fun Y hy => pf Y hy i j)
    (Finset.mem_erase.mp hi).1

/-- If the tangential and middle equations hold, the density
vanishes on the sleeve. We bootstrap on narrower sleeves so that
normal integration gains `r` whereas tangential differentiation
still costs only `z`. -/
theorem propagation
    (tan : ∀ Y ∈ sleeve z, ∀ i j, i ≠ 2 → j ≠ 2 → source A Y i j = 0)
    (mid : ∀ Y : K4, Y 2 = 0 → source A Y = 0)
    (hx : X ∈ sleeve z) :
    source A X = 0 := by
  obtain ⟨q, hq, hx⟩ := hx
  obtain ⟨r, hr, rq⟩ := exists_between hq
  let P (p : ℝ) := ∀ Y ∈ sleeve r, Price p (source A Y)
  have base : P (-2*z) := fun Y _ => a.priceSource Y
  have step (p : ℝ) (pf : P p) : P (p + (r-z)) := by
    intro Y hy
    rw [show p + (r-z) = r + (p-z) by ring]
    have row (j : Fin 4) : Price (r+(p-z)) (source A Y 2 j) :=
      price_normal hy ((a.hol_entry Y 2 j).mono (disc_anti hr.le))
        (fun W hz => by rw [mid W hz, Matrix.zero_apply])
        (fun _ hw => a.price_radial_deriv pf hw j)
    intro i j
    by_cases hi : i = 2
    · exact hi.symm ▸ row j
    by_cases hj : j = 2
    · rw [(a.source_sym Y).apply, hj]
      exact row i
    rw [tan Y (sleeve_anti hr.le hy) i j hi hj]
    exact .zero
  have seq (n : ℕ) : P (-2*z + n * (r-z)) := by
    induction n with
    | zero => simpa using base
    | succ n ih => simpa only [Nat.cast_succ, add_mul, one_mul, ← add_assoc] using step _ ih
  refine zero_of_price fun p => ?_
  obtain ⟨n, hn⟩ := exists_nat_gt ((p + 2*z)/(r-z))
  rw [div_lt_iff₀ (sub_pos.mpr hr)] at hn
  exact (seq n X (hx.high rq)).mono (by linarith only [hn])

end Clear

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Reset
