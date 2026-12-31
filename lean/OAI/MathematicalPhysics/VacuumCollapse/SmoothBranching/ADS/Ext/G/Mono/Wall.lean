module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Mono.Neumann
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.FringeSpool
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.WavesLocal

/-!
# Second-order problems at the wall

* We start with the leading model problems in a collar, both
  scaled so that the inverse is price preserving. The key operation
  is radial integration.
* To get the gain for the remainders, we also prove improved
  estimates when there is at least one tangential derivative.
* We relate the actual problems to versions with scaled operators
  on W.
* In the end we put these pieces together to give all the
  single-mode collar solves, based on coarse operator bounds.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Mono

set_option autoImplicit false

@[expose] public section

noncomputable section

open ZoomCalc AxK
open scoped FastAdd

-- This file is internal to the proof of Mono.Theory. As we are working
-- with the same setting throughout (e.g., Cartesian zoom vector spaces),
-- we carry along assumptions internally even for lemmas not needing them.

set_option linter.unusedSectionVars false

open Set

variable [Zoom] {I I₀ : Type} [Reps I I₀]
variable {Y Y₀ : Type} [AddCommGroup Y] [Module K Y] [Prices Y] [Arcs Y] [Cart Y]
  [Reps Y Y₀] [AddCommGroup Y₀] [Module ℝ Y₀] [RepsCart Y Y₀]
variable {D : Desk I (KV 4)} {p q r c : ℝ}

namespace Collar
variable [SpoolTheory] (k : Collar D r c)
include k

theorem width_pos : 0 < c := k.rate.1.trans k.rate.2

theorem yard : D.M.s = YardAt c := by rw [k.mesh]; rfl

theorem cost : D.M.cost = c := by rw [k.mesh]; rfl

theorem cord : D.M = Mesh.cord r c D.M.s := by rw [k.mesh]; rfl

theorem belt : Belt r c D.M.s := by
  rw [k.yard]; exact SpoolTheory.belt_yard k.width_pos (Ioo_subset_Icc_self k.rate)

theorem anchor : 0 ∈ z '' D.M.s := by rw [k.yard]; exact anchor_zero k.width_pos

theorem width : ∀ x ∈ D.M.s, Price c (z x - 0) := by rw [k.yard]; exact yard_width

theorem ready : D.Ready :=
  ⟨k.lined, by rw [k.cord]; exact k.belt.cozy⟩

theorem normal_has : D.Has 0 fun _ x => dr x := by
  unfold Desk.Has
  rw [k.cord]
  exact k.belt.fringe_dr.right.cut

theorem wick (w : Wick D c)
    {i : I} {x} {t} (hi : i ∈ D.P.s) (hx : x ∈ D.M.s) (ht : t ∈ z '' D.M.s) :
    (i,setZ t x) ∈ D.W ↔ (i,x) ∈ D.W := by
  rw [k.yard] at hx ht
  obtain ⟨y,hy,rfl⟩ := ht
  exact w hi hx hy

theorem draw_support (w : Wick D c) : DrawSupport D.P D.M.s 0 D.W :=
  fun _ _ hi hx _ ht => (k.wick w hi hx (k.belt.seg k.anchor (mem_image_of_mem z hx) ht)).mp

/-- A coefficient constant along the normal has zero normal derivative. -/
theorem radial_const {f : KV 4 → Y} {x} (hx : x ∈ D.M.s)
    (e : ∀ t ∈ z '' D.M.s, f (setZ t x) = f x) :
    difZ f x (-dr x) = 0 := by
  have s : ∀ᶠ t in nhdsZ (0 : K), f (x + t • (-dr x)) = f x :=
    Filter.eventually_of_mem (disc_mem_nhdsZ c) fun t ht => by
      rw [← setZ_line]
      exact e _ (k.belt.disc_image hx (mem_disc.mpr (by
        simpa only [add_sub_cancel_left, sub_zero] using mem_disc.mp ht)))
  exact (difZ_congr_line (g := fun _ => f x) s).trans (difZ_const _ x 0)

theorem radial_dr {x} (hx : x ∈ D.M.s) : difZ dr x (-dr x) = 0 :=
  k.radial_const hx fun _ ht => k.belt.dr_set hx ht

end Collar

/-- Normal derivative on the collar. -/
def wet (h : I → KV 4 → Y) (i : I) (x : KV 4) :=
  difZ (h i) x (-dr x)

namespace Collar
variable [SpoolTheory] [ArcTheory] (k : Collar D r c)
  {f g : I → KV 4 → Y}
include k

theorem wet_runs (u : D.Runs p f) : D.Runs (p-c) (wet f) := by
  have h : D.Runs (p+0-D.M.cost) (wet f) :=
    u.diff_right_var k.ready.cozy k.lined k.normal_has.neg
  simpa only [k.cost, add_zero] using h

theorem wet_runner (u : D.Runner f) : D.Runner (wet f) :=
  (k.wet_runs u.choose_spec).runner

theorem wet_sub (u : D.Runner f) (v : D.Runner g) :
    D.Same (wet (f-g)) (wet f - wet g) :=
  fun _ hi _ hx _ => (u.holAt k.ready hi hx).difZ_sub (v.holAt k.ready hi hx) _

theorem wet_bounded : Bounded D (-c) (wet (Y := Y)) :=
  ⟨fun s => k.wet_runs s, fun s t => k.wet_sub s t⟩

theorem wall_runs (w : Wick D c) (u : D.Runs p f) :
    D.Runs p (fun i x => f i (setZ 0 x)) := by
  have m : D.M.pad.Map D.M.pad (setZ 0) := by rw [k.cord]; exact k.belt.map_setZ k.anchor
  refine ⟨u.toFringe.comp (Pad.Map.left.pair (m.comp .right)),?_⟩
  rintro ⟨i,x⟩ ⟨hi,hx⟩ hw
  exact u.vanish (x := (i,setZ 0 x)) ⟨hi,m.maps hx⟩ (mt (k.wick w hi hx k.anchor).mp hw)

variable [IntegrationTheory] [GenericTheory]

theorem draw_runs (w : Wick D c) (u : D.Runs (p-c) f) :
    D.Runs p (fun i => draw 0 (f i)) := by
  unfold Desk.Runs at *
  rw [k.cord] at u ⊢
  exact (u.draw_right_gain k.belt k.anchor k.width (k.draw_support w)).mono (by rw [sub_add_cancel])

theorem integrate (w : Wick D c) (u : D.Runs (p-c) f) (v : D.Runs p g) :
    ∃ h, D.Runs p h ∧ D.Same (wet h) f ∧
      D.On (fun i x => z x = 0 → h i x = g i x) := by
  have s := k.draw_runs w u
  have t := k.wall_runs w v
  refine ⟨_,s.add t,fun i hi x hx _ => ?_, fun i hi x hx _ hx0 => ?_⟩
  · change difZ (fun y => draw 0 (f i) y + g i (setZ 0 y)) x (-dr x) = _
    have d : difZ (fun y => g i (setZ 0 y)) x (-dr x) = 0 :=
      k.radial_const hx (fun _ ht => congrArg (g i) (k.belt.setZ_set hx ht 0))
    rw [(s.runner.holAt k.ready hi hx).difZ_add (t.runner.holAt k.ready hi hx), d, add_zero]
    exact (k.belt.hasDifZ_draw k.anchor hx (u.slice hi).lift).difZ
  · change draw 0 (f i) x + g i (setZ 0 x) = _
    have ex : setZ 0 x = x := by rw [← hx0]; exact setZ_self _
    have a := k.belt.draw_at k.anchor hx (u.slice hi).lift
    rw [ex] at a ⊢; rw [a, zero_add]

theorem control (w : Wick D c) (u : D.Runner f) (v : D.Runner g)
    (d : D.Close (p-c) (wet f) (wet g))
    (b : D.On fun i x => z x = 0 → Price p (f i x - g i x)) :
    D.Close p f g := by
  have h : D.Runner (f-g) := u.sub v
  have r : D.Runs (p-c) (wet (f-g)) := by
    refine (k.wet_runner h).runs (((k.wet_sub u v).close _).trans ?_)
    intro i hi x hx hw
    rw [Pi.zero_apply, Pi.zero_apply, sub_zero]
    exact d i hi x hx hw
  intro i hi x hx hw
  obtain ⟨_,hb⟩ := h
  have t := (hb.slice hi).toFringe
  rw [k.cord] at t
  have e := t.draw_difZ k.belt k.anchor hx
  have s : Price p ((f-g) i x - (f-g) i (setZ 0 x)) :=
    e ▸ (((k.draw_runs w r).slice hi).price hx)
  have y : Price p ((f-g) i (setZ 0 x)) :=
    b i hi _ (k.belt.setZ_mem hx k.anchor) ((k.wick w hi hx k.anchor).mpr hw)
      (k.belt.z_set hx k.anchor)
  simpa only [Pi.sub_apply, sub_add_cancel] using s.add y

end Collar

/-! ## Perturbing operators with wall data -/

section
variable {Z Z₀ : Type} [AddCommGroup Z] [Module K Z] [Prices Z] [Arcs Z] [Cart Z]
  [Reps Z Z₀] [AddCommGroup Z₀] [Module ℝ Z₀] [RepsCart Z Z₀]

/-- Equation with bulk row and wall row. -/
structure WallEq (D : Desk I (KV 4))
    (A : (I → KV 4 → Y) → I → KV 4 → Y × Z)
    (f : I → KV 4 → Y × Z) (h : I → KV 4 → Y) : Prop where
  bulk : ∀ i ∈ D.P.s, ∀ x ∈ D.M.s, (i,x) ∈ D.W →
    (A h i x).1 = (f i x).1
  wall : ∀ i ∈ D.P.s, ∀ x ∈ D.M.s, (i,x) ∈ D.W → z x = 0 →
    (A h i x).2 = (f i x).2

theorem Returns.wall_perturb {A A' B : (I → KV 4 → Y) → I → KV 4 → Y × Z}
    (a : Returns D 0 (WallEq D A)) (b : Bounded D p B) (gain : 0 < p)
    (e : ∀ ⦃h⦄, D.Runner h → D.Same (A' h) (A h + B h)) :
    Returns D 0 (WallEq D A') := by
  apply a.perturb b (by rwa [add_zero])
  · intro f g h _ k s t
    refine ⟨fun i hi x hx hw => ?_,fun i hi x hx hw hz => ?_⟩
    · rw [e k i hi x hx hw,Pi.add_apply,Pi.add_apply,Prod.fst_add,t.bulk i hi x hx hw,
        ← s i hi x hx hw]
      exact sub_add_cancel _ _
    · rw [e k i hi x hx hw,Pi.add_apply,Pi.add_apply,Prod.snd_add,t.wall i hi x hx hw hz,
        ← s i hi x hx hw]
      exact sub_add_cancel _ _
  · intro f h k t
    exact ⟨fun i hi x hx hw =>
      eq_sub_of_add_eq ((congrArg Prod.fst (e k i hi x hx hw).symm).trans (t.bulk i hi x hx hw)),
      fun i hi x hx hw hz =>
      eq_sub_of_add_eq ((congrArg Prod.snd (e k i hi x hx hw).symm).trans (t.wall i hi x hx hw hz))⟩

end

/-! ## Invertible scalar coefficients -/

structure UnitCost (D : Desk I (KV 4)) (c : ℝ) (a : I → KV 4 → KC) : Prop where
  nz : ∀ i ∈ D.P.s, ∀ x ∈ D.M.s, (i,x) ∈ D.W → a i x ≠ 0
  has : D.Has (-c) (fun i x => (a i x)⁻¹)

/-- Collar-width monomial. -/
abbrev factor (c : ℝ) := KC.ofK (mon c)

theorem factor_ne (c : ℝ) : factor c ≠ 0 :=
  (KC.ofK_eq_zero _).not.mpr ((mon_pos _).ne')

theorem factor_has (c : ℝ) : D.Has c (fun _ _ => factor c) := Fringe.const (Price.mon c).ofK

variable [Module KC Y] [IsScalarTower K KC Y] [SMulCommClass K KC Y] [PriceSMul KC Y]

namespace UnitCost

theorem factor_unit : UnitCost D c (fun _ _ => factor c) where
  nz := fun _ _ _ _ _ => factor_ne _
  has := Fringe.const ((ExactPrice.mon c).ofK.inv.price)

variable {a b : I → KV 4 → KC}

theorem mul (h : UnitCost D p a) (k : UnitCost D q b) :
    UnitCost D (p+q) (fun i x => a i x * b i x) where
  nz i hi x hx hw := mul_ne_zero (h.nz i hi x hx hw) (k.nz i hi x hx hw)
  has := by
    simp only [mul_inv, neg_add]
    exact h.has.mul k.has

theorem const {v : KC} (ne : v ≠ 0) (hv : Price (-c) v⁻¹) :
    UnitCost D c (fun _ _ => v) :=
  ⟨fun _ _ _ _ _ => ne, Fringe.const hv⟩

theorem ofK {g} (h : Reciprocal D 0 g) : UnitCost D 0 (fun i x => KC.ofK (g i x)) where
  nz i hi x hx hw := (KC.ofK_eq_zero _).not.mpr (h.nonzero i hi x hx hw)
  has := by
    simp only [neg_zero, ← KC.ofK_inv]
    exact h.has.ofK

theorem solve (h : UnitCost D c a) (l : D.Lined) {f : I → KV 4 → Y}
    (u : D.Runs p f) :
    ∃ g, D.Runs (p-c) g ∧ D.Same (fun i x => a i x • g i x) f :=
  ⟨_,u.smul h.has l,fun i hi x hx hw => smul_inv_smul₀ (h.nz i hi x hx hw) _⟩

theorem price (h : UnitCost D c a) {i x} (hi : i ∈ D.P.s) (hx : x ∈ D.M.s)
    (hw : (i,x) ∈ D.W) {u v : Y} (g : Price p (a i x • u - a i x • v)) :
    Price (p-c) (u-v) := by
  rw [← smul_sub] at g
  have t : Price (-c) ((a i x)⁻¹) := h.has.on hi hx hw
  have s := t.smul g
  rwa [inv_smul_smul₀ (h.nz i hi x hx hw), add_comm, ← sub_eq_add_neg] at s

end UnitCost

/-! ## Unmodulated wave, leading part -/

/-- The model for the normal second order equation. Cauchy rows on wall. -/
def softLead (c : ℝ) (a : I → KV 4 → KC)
    (h : I → KV 4 → Y) (i : I) (x : KV 4) : Y × Y × Y :=
  (a i x • wet (wet h) i x, h i x, factor c • wet h i x)

theorem soft_lead [SpoolTheory] [IntegrationTheory] [GenericTheory] [ArcTheory]
    (k : Collar D r c) (w : Wick D c)
    {a} (u : UnitCost D (c+c) a) :
    Returns D 0 (WallEq D (softLead (Y := Y) c a)) where
  solve {p f} hf := by
    -- Invert the leading coefficient and unscale the normal data.
    obtain ⟨_,vg,eg⟩ := u.solve k.lined hf.fst
    rw [← sub_sub] at vg
    obtain ⟨_,vn,en⟩ := (UnitCost.factor_unit (c := c)).solve k.lined hf.snd.snd
    -- Integrate twice.
    obtain ⟨j,vj,ej,bj⟩ := k.integrate w vg vn
    obtain ⟨h,vh,eh,bh⟩ := k.integrate w vj hf.snd.fst
    rw [add_zero]
    have e₂ := (k.wet_bounded.same (k.wet_runner vh.runner) vj.runner eh).trans ej
    refine ⟨h,vh,fun i hi x hx hw => ?_,fun i hi x hx hw hz => ?_⟩
    · change a i x • _ = _
      rw [e₂ i hi x hx hw]
      exact eg i hi x hx hw
    · refine Prod.ext (bh i hi x hx hw hz) ?_
      change factor c • _ = _
      rw [eh i hi x hx hw,bj i hi x hx hw hz]
      exact en i hi x hx hw
  compare {p f g h j} vh vj e t s := by
    have b : D.On fun i x => z x = 0 →
        Price p ((softLead c a h i x).2 - (softLead c a j i x).2) := by
      intro i hi x hx hw hz
      rw [e.wall i hi x hx hw hz, t.wall i hi x hx hw hz]
      exact (s i hi x hx hw).snd
    rw [add_zero]
    apply k.control w vh vj _ (fun i hi x hx hw hz => (b i hi x hx hw hz).fst)
    refine k.control w (k.wet_runner vh) (k.wet_runner vj) ?_ (fun i hi x hx hw hz =>
      UnitCost.factor_unit.price hi hx hw (b i hi x hx hw hz).snd)
    rw [sub_sub]
    intro i hi x hx hw
    have bulk : Price p ((softLead c a h i x).1 - (softLead c a j i x).1) := by
      rw [e.bulk i hi x hx hw, t.bulk i hi x hx hw]
      exact (s i hi x hx hw).fst
    exact u.price hi hx hw bulk

/-! ## Pair of pure waves, leading part

Boundary data are inverted by a two-by-two matrix using
the gap between the two legs.
-/

/-- Total value and a weighted sum, with coefficients b. -/
def tracePair (b : Bool → KC) (h : Bool → Y) : Y × Y :=
  (h true + h false, b true • h true + b false • h false)

/-- Elementary elimination. -/
theorem tracePair_iff {b : Bool → KC} {h : Bool → Y} {g : Y × Y} :
    tracePair b h = g ↔
      (b true - b false) • h true = g.2 - b false • g.1 ∧ h false = g.1 - h true := by
  have e : (tracePair b h).2 - b false • (tracePair b h).1 =
      (b true - b false) • h true := by
    simp only [tracePair,smul_add,sub_smul]
    rw [add_sub_add_right_eq_sub]
  constructor
  · rintro rfl
    exact ⟨e.symm,(add_sub_cancel_left ..).symm⟩
  · rintro ⟨u,v⟩
    have a : (tracePair b h).1 = g.1 := by
      simp only [tracePair, v, add_sub_cancel]
    rw [a,u] at e
    exact Prod.ext a (sub_left_inj.mp e)

structure Distinct (D : Desk I (KV 4)) (b : I → KV 4 → Bool → KC) : Prop where
  has (s) : D.Has 0 (fun i x => b i x s)
  gap : UnitCost D 0 (fun i x => b i x true - b i x false)

theorem Distinct.solve {b} (t : Distinct D b) (l : D.Lined)
    {g : I → KV 4 → Y × Y} (vg : D.Runs p g) :
    ∃ h, D.Runs p h ∧ D.Same (fun i x => tracePair (b i x) (h i x)) g := by
  obtain ⟨u,vu,eu⟩ := t.gap.solve l (vg.snd.sub (vg.fst.smul_zero (t.has false) l))
  rw [sub_zero] at vu
  refine ⟨fun i x s => if s then u i x else (g i x).1 - u i x,
    .pi ?_, fun i hi x hx hw => tracePair_iff.mpr ⟨eu i hi x hx hw,rfl⟩⟩
  rintro (_|_)
  · exact vg.fst.sub vu
  · exact vu

theorem Distinct.price {b} (t : Distinct D b)
    {i x} (hi : i ∈ D.P.s) (hx : x ∈ D.M.s) (hw : (i,x) ∈ D.W)
    {h k : Bool → Y} (g : Price p (tracePair (b i x) h - tracePair (b i x) k)) :
    ∀ s, Price p (h s - k s) := by
  obtain ⟨u,v⟩ := tracePair_iff.mp (rfl : tracePair (b i x) h = _)
  obtain ⟨w,z⟩ := tracePair_iff.mp (rfl : tracePair (b i x) k = _)
  have a : Price p (h true - k true) := by
    rw [← sub_zero p]
    apply t.gap.price hi hx hw
    rw [u,w,sub_sub_sub_comm,← smul_sub]
    exact g.snd.sub ((((t.has false).on hi hx hw).smul g.fst).mono (by rw [zero_add]))
  rintro (_|_)
  · rw [v,z,sub_sub_sub_comm]
    exact g.fst.sub a
  · exact a

/-- The model first order pair. -/
def pureLead (a : Bool → I → KV 4 → KC) (b : I → KV 4 → Bool → KC)
    (h : I → KV 4 → Bool → Y) (i : I) (x : KV 4) : (Bool → Y) × Y × Y :=
  (fun s => a s i x • wet (fun j y => h j y s) i x, tracePair (b i x) (h i x))

theorem pure_lead [SpoolTheory] [IntegrationTheory] [GenericTheory] [ArcTheory]
    (k : Collar D r c) (w : Wick D c)
    {a : Bool → I → KV 4 → KC} (u : ∀ s, UnitCost D c (a s))
    {b} (t : Distinct D b) :
    Returns D 0 (WallEq D (pureLead (Y := Y) a b)) where
  solve {p f} hf := by
    obtain ⟨g,vg,eg⟩ := t.solve k.lined hf.snd
    choose v vv ev using fun s => (u s).solve k.lined (hf.fst.apply s)
    choose h vh d e using fun s => k.integrate w (vv s) (vg.apply s)
    rw [add_zero]
    refine ⟨fun i x s => h s i x,.pi vh,fun i hi x hx hw => ?_,fun i hi x hx hw hz => ?_⟩
    · funext s
      change a s i x • wet (h s) i x = _
      rw [d s i hi x hx hw]
      exact ev s i hi x hx hw
    · change tracePair _ (fun s => h s i x) = _
      have z : (fun s => h s i x) = g i x := funext fun s => e s i hi x hx hw hz
      rw [z]; exact eg i hi x hx hw
  compare {p f f' h h'} v v' e e' d := by
    rw [add_zero]
    refine Desk.Close.pi fun s => k.control w (v.apply s) (v'.apply s) ?_ ?_
    · intro i hi x hx hw
      apply (u s).price hi hx hw
      change Price p ((pureLead a b h i x).1 s - (pureLead a b h' i x).1 s)
      rw [e.bulk i hi x hx hw, e'.bulk i hi x hx hw]
      exact d.fst.apply s i hi x hx hw
    · intro i hi x hx hw hz
      apply t.price (h := h i x) (k := h' i x) hi hx hw
      change Price p ((pureLead a b h i x).2 - (pureLead a b h' i x).2)
      rw [e.wall i hi x hx hw hz, e'.wall i hi x hx hw hz]
      exact d.snd i hi x hx hw

/-! ## Gain in the remainders: tangential differentiation

After the models have been subtracted, the apparently most
costly differentiations only occur with at least one derivative
tangential. Here are the sharper pointwise estimates.
-/

open scoped Matrix

namespace Collar

variable [ArcTheory] [SpoolTheory] (k : Collar D r c)

abbrev basis (j : Fin 4) : KV 4 := Pi.single j 1

private theorem basis_price (j : Fin 4) : Price 0 (basis j) := by
  apply price_pi_iff.mpr
  intro l
  rw [basis,Pi.single_apply]
  split
  · exact .one
  · exact .zero

/-- The first derivative in coordinate direction j. -/
abbrev part (j : Fin 4) (f : KV 4 → KC) (x : KV 4) :=
  difZ f x (basis j)

/-- The inward normal in KC coords. -/
abbrev inward (x : KV 4) (j : Fin 4) : KC := KC.ofK (-dr x j)

include k
variable {x : KV 4} {f : KV 4 → KC}

theorem dr_fringe : Fringe D.M.pad 0 dr := by
  rw [k.cord]; exact k.belt.fringe_dr

theorem inward_price (hx : x ∈ D.M.s) (j) : Price 0 (inward x j) :=
  ((k.dr_fringe.price hx).apply j).neg.ofK

theorem part_tang (hx : x ∈ D.M.s) (h : Fringe D.M.pad p f) (j) :
    Price (p-r) (part j f x - inward x j * difZ f x (-dr x)) := by
  have a := h.holAt k.ready.cozy hx
  rw [k.cord] at h
  have t := h.price_diff_tang k.belt hx (basis_price j)
  simp only [tangent,add_zero,a.difZ_dir_sub,a.difZ_dir_smul,
    basis,dotProduct_single,mul_one,KC.smul_def] at t
  rw [inward, KC.ofK_neg, a.difZ_dir_neg, neg_mul_neg]
  exact t

theorem diff_fringe (h : Fringe D.M.pad p f) {v} (hv : Price 0 v) :
    Fringe D.M.pad (p-c) (fun y => difZ f y v) := by
  simpa only [k.cost, add_zero] using h.diff k.ready.cozy hv

theorem part_fringe (h : Fringe D.M.pad p f) (j) : Fringe D.M.pad (p-c) (part j f) :=
  k.diff_fringe h (basis_price j)

theorem hessian_tang (hx : x ∈ D.M.s) (h : Fringe D.M.pad p f) (j l) :
    Price (p-c-r) (part j (part l f) x - inward x j * inward x l *
      difZ (fun y => difZ f y (-dr x)) x (-dr x)) := by
  have a := h.holAt k.ready.cozy hx
  have t := k.part_tang hx (k.diff_fringe h (k.dr_fringe.price hx).neg) l
  have s := (k.inward_price hx j).mul t
  unfold part at s
  rw [zero_add, mul_sub, ← mul_assoc, a.difZ_comm (basis l)] at s
  exact (k.part_tang hx (k.part_fringe h l) j).sub_trans s

variable [Bins Y] [Binned Y] [Racked Y] {h : I → KV 4 → Y}
variable {i : I}

omit k in
theorem bin_fringe (hf : D.Runs p h) (hi : i ∈ D.P.s) (j) :
    Fringe D.M.pad p (fun y => bin j (h i y)) :=
  (hf.slice hi).toFringe.linearMap (binL j) fun _ a => Racked.price_iff.mp a j

theorem bin_wet (hf : D.Runner h) (hi : i ∈ D.P.s) (hx : x ∈ D.M.s) (j) :
    bin j (wet h i x) = difZ (fun y => bin j (h i y)) x (-dr x) :=
  (difZ_bin (hf.holAt k.ready hi hx) j _).symm

theorem bin_wet₂ (hf : D.Runner h) (hi : i ∈ D.P.s) (hx : x ∈ D.M.s) (j) :
    bin j (wet (wet h) i x) =
      difZ (fun y => difZ (fun u => bin j (h i u)) y (-dr x)) x (-dr x) := by
  rw [k.bin_wet (k.wet_runner hf) hi hx]
  apply difZ_congr_line
  refine Filter.eventually_of_mem (disc_mem_nhdsZ c) fun t ht => ?_
  have s : z x+t ∈ z '' D.M.s := k.belt.disc_image hx (mem_disc.mpr (by
    simpa only [add_sub_cancel_left, sub_zero] using mem_disc.mp ht))
  rw [← setZ_line,k.bin_wet hf hi (k.belt.setZ_mem hx s),k.belt.dr_set hx s]

end Collar

/-- Principal normal-normal coefficient. -/
abbrev normal (g : KV 4 → Sq 4 K) (x : KV 4) : KC :=
  KC.ofK (dr x ⬝ᵥ (g x *ᵥ dr x))

/-- Coefficient of normal derivative in transport (before multiplying by i). -/
abbrev cross (g : KV 4 → Sq 4 K) (θ : KV 4 → KV 4) (x : KV 4) : KC :=
  -2 * KC.ofK (dr x ⬝ᵥ (g x *ᵥ θ x))

namespace Collar

theorem normal_sum (g : KV 4 → Sq 4 K) (x : KV 4) :
    normal g x = ∑ j, ∑ l, colorM g x j l * (inward x j * inward x l) := by
  simp only [normal,Matrix.mulVec,dotProduct, Finset.mul_sum, KC.ofK_sum,
    KC.ofK_mul, colorM,Matrix.map_apply, inward, KC.ofK_neg, neg_mul_neg]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm ..

theorem cross_sum (g : KV 4 → Sq 4 K) (θ : KV 4 → KV 4) (x : KV 4) (hs : (g x).IsSymm) :
    cross g θ x = 2 * ∑ j, ∑ l, colorM g x j l * colorV θ x j * inward x l := by
  simp only [cross,Matrix.mulVec,dotProduct, Finset.mul_sum,KC.ofK_sum, KC.ofK_mul,
    colorM,colorV,Matrix.map_apply,inward,KC.ofK_neg]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
  rw [hs.apply j l]; ring

private theorem price_finsum {J : Type} [Finite J] {f : J → KC} (t : ∀ j, Price p (f j)) :
    Price p (∑ᶠ j, f j) := by
  let := Fintype.ofFinite J
  rw [finsum_eq_sum_of_fintype]; exact .sum fun j _ => t j

variable [Bins Y] [Binned Y] [Racked Y] {h : I → KV 4 → Y}
variable [ArcTheory] [SpoolTheory] (k : Collar D r c)
include k

/-- Unscaled unmodulated wave minus the normal model. -/
theorem yy_remainder (hf : D.Runs p h) {a} {L : I → Coeff Y}
    (ha : a ≤ c) (b : CollarBound D a L) :
    D.On fun i x =>
      Price (p-c-max r a) ((L i).yy (h i) x - normal (L i).g x • wet (wet h) i x) := by
  intro i hi x hx hw
  apply Racked.price_iff.mpr; intro j
  have f n := bin_fringe hf hi n
  rw [bin_sub,Coeff.yy,Waves.YY,Bins.bin_rebin,bin_smul,k.bin_wet₂ hf.runner hi hx,
    normal_sum,Waves.Yrow,add_sub_right_comm,add_sub_right_comm]
  refine .add (.add ?_ ?_) ?_
  · rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    apply Price.sum; intro u _
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    apply Price.sum; intro v _
    rw [mul_assoc, ← mul_sub]
    exact (((b.g.on hi hx hw).entry u v).ofK.mul (k.hessian_tang hx (f j) u v)).mono
      (by linarith only [le_max_left r a])
  · exact .sum fun u _ => price_finsum fun n =>
      (((b.j u j n).on hi hx hw).mul ((k.part_fringe (f n) u).price hx)).mono
      (by linarith only [le_max_right r a])
  · exact price_finsum fun n =>
      (((b.k j n).on hi hx hw).mul ((f n).price hx)).mono
      (by linarith only [ha,le_max_right r a])

/-- Pure transport minus its normal model. -/
theorem tr_remainder (hf : D.Runs p h) {a} {L : I → Coeff Y} (b : CollarBound D a L)
    {i : I} {x} (hi : i ∈ D.P.s) (hx : x ∈ D.M.s) (hw : (i,x) ∈ D.W)
    {θ : KV 4 → KV 4} (hθ : HolAt θ x) (hp : Price 0 (θ x))
    (hd : ∀ j, Price (-a) (difZ θ x (basis j))) :
    Price (p-max r a) (Waves.trY (colorM (L i).g) (L i).j (colorV θ) (h i) x -
      cross (L i).g θ x • wet h i x) := by
  have g u v : Price 0 (colorM (L i).g x u v) := ((b.g.on hi hx hw).entry u v).ofK
  have t u : Price 0 (colorV θ x u) := (hp.apply u).ofK
  have d u v : Price (-a) (part u (fun y => colorV θ y v) x) := by
    unfold part colorV
    change Price _ (difZ (fun y => (Algebra.linearMap K KC) (θ y v)) x _)
    rw [(hθ.apply v).difZ_linear, hθ.difZ_apply]
    exact ((hd u).apply v).ofK
  have bend : Price (-a) (Waves.bendY (colorM (L i).g) (colorV θ) x) :=
    .sum fun u _ => .sum fun v _ => ((g u v).mul (d u v)).mono (by rw [zero_add])
  have f n := bin_fringe hf hi n
  rw [Waves.trY, add_sub_right_comm, add_sub_right_comm]
  refine .add (.add ?_ ?_) ?_
  · apply Racked.price_iff.mpr; intro j
    rw [bin_sub,Waves.walkY,Bins.bin_rebin,bin_smul,k.bin_wet hf.runner hi hx,
      cross_sum _ _ _ (b.symm i hi x hx hw), mul_assoc, ← mul_sub]
    refine (Price.mul (.ofNat 2) (q := p-r) ?_).mono (by linarith only [le_max_left r a])
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    apply Price.sum; intro u _
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    apply Price.sum; intro v _
    rw [mul_assoc (_ * colorV θ x u) (inward x v), ← mul_sub]
    exact (((g u v).mul (t u)).mul (k.part_tang hx (f j) v)).mono (by simp)
  · exact (bend.smul ((hf.slice hi).price hx)).mono (by linarith only [le_max_right r a])
  · apply Racked.price_iff.mpr; intro j
    rw [Waves.driftY,Bins.bin_rebin]
    exact .sum fun u _ => price_finsum fun n =>
      ((((b.j u j n).on hi hx hw).mul (t u)).mul ((f n).price hx)).mono
        (by linarith only [le_max_right r a])

end Collar

/-! ## Normalized equations on W

In both Cauchy problems the bulk row and second boundary row
receive scale factors. Normalize on W; solve there and
observe the raw equations off W are automatic by locality.
-/

variable [Bins Y] [Binned Y] [Racked Y]

open Filter

theorem Coeff.yy_zero (L : Coeff Y) {f : KV 4 → Y} {x}
    (h : f =ᶠ[nhdsZ x] 0) : L.yy f x = 0 := by
  let o : Oven Unit (KV 4) :=
    { cost := 0, Holds := fun _ _ => True, mono := fun _ _ => trivial,
      const := fun _ => trivial, add := fun _ _ => trivial, mul := fun _ _ => trivial,
      diff := fun _ _ => trivial }
  exact (Waves.cooks_YY (p := 0) (q := 0) (r := 0) (o := o) (g := fun _ => colorM L.g)
    (j := fun _ => L.j) (k := fun _ => L.k)
    (fun _ => trivial) (fun _ _ _ => trivial) (fun _ _ => trivial)).of_eventually_zero () h

theorem trace_zero {f : KV 4 → Y} {x} (h : f =ᶠ[nhdsZ x] 0) : Cache.traceZ f x = 0 :=
  Prod.ext (eq_of_eventuallyEq_nhdsZ h) ((difZ_congr h _).trans (difZ_const ..))

/-- Unmodulated wave in normal scaling. -/
def softOp (c : ℝ) (L : I → Coeff Y) (h : I → KV 4 → Y)
    (i : I) (x : KV 4) : Y × Y × Y :=
  (factor (c+c) • (L i).yy (h i) x, h i x, factor c • wet h i x)

theorem Returns.soft {L : I → Coeff Y} (w : Returns D 0 (WallEq D (softOp c L)))
    (d : D.Ready) (hc : 0 ≤ c) :
    ReturnsRaw D (fun i => SoftWall D.M.s (L i)) := by
  have a := (factor_has (D := D) c).mono hc
  have b := (factor_has (D := D) (c+c)).mono (add_nonneg hc hc)
  apply w.raw (by norm_num) (fun f i x =>
    (factor (c+c) • (f i x).1, (f i x).2.1, factor c • (f i x).2.2))
  · exact fun _ _ k => .pair (k.fst.smul_zero b d.lined)
      (.pair k.snd.fst (k.snd.snd.smul_zero a d.lined))
  · exact fun _ _ _ k => .pair (k.fst.smul_zero b) (.pair k.snd.fst (k.snd.snd.smul_zero a))
  · intro f h u v e i hi
    constructor
    · intro x hx
      by_cases hw : (i,x) ∈ D.W
      · exact (smul_right_inj (factor_ne _)).mp (e.bulk i hi.1 x hx hw)
      · rw [(L i).yy_zero (v.out d hi.1 hx hw),u.vanish hi.1 hx hw]; rfl
    · intro x hx hz
      by_cases hw : (i,x) ∈ D.W
      · have t := e.wall i hi.1 x hx hw hz
        exact Prod.ext (congrArg Prod.fst t : h i x = _)
          ((smul_right_inj (factor_ne _)).mp (congrArg Prod.snd t))
      · rw [trace_zero (v.out d hi.1 hx hw),u.vanish hi.1 hx hw]; rfl
  · intro f h _ _ e
    exact ⟨fun i hi x hx _ => congrArg (factor (c+c) • ·) ((e i hi).1 x hx),
      fun i hi x hx _ hz => congrArg (fun t => (t.1,factor c • t.2)) ((e i hi).2 x hx hz)⟩

/-! ## Genuine modes on regular fibers -/

variable [ArcTheory] [ElemTheory]

/-- At a regular parameter we verify conjugation on this open set. -/
abbrev Desk.sheet (D : Desk I (KV 4)) (i : I) :=
  D.M.s ∩ {x | (i,x) ∈ D.W}

theorem Desk.Ready.room (d : D.Ready) {i} (hi : i ∈ D.P.s) : Waves.Room (D.sheet i) :=
  fun _ hx => mem_of_superset (d.nhds hi hx.1) fun _ h => ⟨h.1,h.2.mpr hx.2⟩

theorem Desk.Runner.nice {h : I → KV 4 → Y} (k : D.Runner h) (d : D.Ready)
    {i} (hi : i ∈ D.P.s) :
    Waves.Nice (D.sheet i) (h i) :=
  fun _ hx => k.holAt d hi hx.1

theorem Desk.Has.colorV {g : I → KV 4 → KV 4} (k : D.Has p g) :
    D.Has p (fun i => Mono.colorV (g i)) :=
  Fringe.pi fun _ => (k.apply _).ofK

theorem Desk.Has.colorM {g : I → KV 4 → Sq 4 K} (k : D.Has p g) :
    D.Has p (fun i => Mono.colorM (g i)) :=
  Fringe.matrix fun _ _ => (k.entry _ _).ofK

section
variable {φ : I → KV 4 → K} {μ : I → K} {θ : I → KV 4 → KV 4}

theorem Tone.live_ne (t : Tone D φ μ) :
    D.Live fun i _ => KC.ofK (μ i) ≠ 0 :=
  fun i hi x hx hw => (KC.ofK_eq_zero _).not.mpr (t.valid i hi x hx hw).1

theorem Mode.genuine {i} (m : Mode D φ μ θ) (d : D.Ready)
    (hi : i ∈ D.Reg) (ne : (D.sheet i).Nonempty)
    {ρ : KC} (hr : ρ ≠ 0) {g : KV 4 → Waves.M} {δ : KV 4 → KC}
    (defect : ∀ x ∈ D.sheet i, δ x =
      KC.ofK (μ i) * ρ * (colorV (waveK (φ i)) x ⬝ᵥ (g x *ᵥ colorV (waveK (φ i)) x))) :
    Waves.Genuine (D.sheet i) g (KC.ofK (μ i)) ρ (colorV (θ i)) δ
      (fun x => KC.wave (φ i x)) (colorV (waveK (φ i))) where
  mu := let ⟨x,h⟩ := ne; m.live_ne i hi x h.1 h.2
  rho := hr
  theta x hx := by
    funext j
    rw [colorV,m.covector i hi x hx.1 hx.2,Pi.smul_apply,smul_eq_mul,KC.ofK_mul]
    rfl
  theta_regular _ hx := m.theta.colorV.holAt d hi.1 hx.1 hx.2
  defect := defect
  valid _ _ := KC.wave_ne_zero _
  regular x hx := hol_wave_at (m.valid i hi x hx.1 hx.2).2
  diff x j hx := by
    change difZ (fun y => KC.wave (φ i y)) x (Pi.single j 1) = _
    rw [dif_wave_at (m.valid i hi x hx.1 hx.2).2, mul_comm _ KC.I]
    rfl

theorem SquareLaw.color {g} {ρ : I → K} {Δ}
    (s : SquareLaw D g φ μ ρ Δ) {i} (hi : i ∈ D.Reg) :
    ∀ x ∈ D.sheet i, KC.ofK (Δ i x) =
      KC.ofK (μ i) * KC.ofK (ρ i) * (colorV (waveK (φ i)) x ⬝ᵥ
        (colorM (g i) x *ᵥ colorV (waveK (φ i)) x)) := by
  intro x hx
  rw [s i hi x hx.1 hx.2]
  simp only [Matrix.mulVec, dotProduct, colorM, colorV, Matrix.map_apply, KC.ofK_sum, KC.ofK_mul]

abbrev Coeff.tr (l : Coeff Y) (θ : KV 4 → KV 4) :=
  Waves.trY (colorM l.g) l.j (colorV θ)

/-- The μρ-scaled wave. -/
abbrev Coeff.n (l : Coeff Y) (μ : K) (ρ : KC) (θ : KV 4 → KV 4) (Δ : KV 4 → K) :=
  Waves.nY (colorM l.g) l.j l.k (KC.ofK μ) ρ (colorV θ) (fun x => KC.ofK (Δ x))

theorem CollarBound.rot [Waves.GaugeTheory] {L : I → Coeff Y} {a}
    (b : CollarBound D a L) (m : Mode D φ μ θ) (d : D.Ready)
    {ρ} (nz : D.Live fun i _ => ρ i ≠ 0)
    {Δ} (s : SquareLaw D (fun i => (L i).g) φ μ ρ Δ)
    {h} (v : D.Runner h) :
    D.Live fun i x => (KC.ofK (μ i) * KC.ofK (ρ i)) • (L i).yy (modulate φ h i) x =
      KC.wave (φ i x) • (L i).n (μ i) (KC.ofK (ρ i)) (θ i) (Δ i) (h i) x := by
  intro i hi x hx hw
  have g := m.genuine d hi ⟨x,hx,hw⟩ ((KC.ofK_eq_zero _).not.mpr (nz i hi x hx hw)) (s.color hi)
  exact Waves.GaugeTheory.y_rot (d.room hi.1)
    (fun y hy => (b.symm i hi.1 y hy.1 hy.2).map _) g _ _
    (v := h i) (fun j y hy => Racked.holAt_iff.mp (v.nice d hi.1 y hy) j) x ⟨hx,hw⟩

end

/-- Symbol in the boundary derivative row. -/
abbrev boundary (θ : KV 4 → KV 4) (x : KV 4) : KC :=
  -KC.I * KC.ofK (dr x ⬝ᵥ θ x)

theorem boundary_symbol {θ : KV 4 → KV 4} {x μ} {φ : KV 4 → K}
    (hp : HolAt φ x) (h : θ x = μ • waveK φ x) :
    KC.ofK μ * difZ (fun y => KC.wave (φ y)) x (-dr x) =
      KC.wave (φ x) * boundary θ x := by
  have e : dr x ⬝ᵥ waveK φ x = 2 * K.pi * difZ φ x (dr x) := by
    conv => rhs; rw [← expandKV (dr x)]
    rw [hp.difZ_dir_sum, Finset.mul_sum]
    simp only [waveK,dotProduct,Pi.smul_apply,smul_eq_mul,hp.difZ_dir_smul]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm ..
  rw [dif_wave_at hp, hp.difZ_dir_neg, mul_neg, KC.ofK_neg, boundary, h, dotProduct_smul,
    smul_eq_mul,e,KC.ofK_mul μ]
  ring

theorem boundary_trace {θ : KV 4 → KV 4} {x μ} {φ : KV 4 → K}
    (hp : HolAt φ x) (h : θ x = μ • waveK φ x) {f : KV 4 → Y} (hf : HolAt f x) :
    KC.ofK μ • difZ (fun y => KC.wave (φ y) • f y) x (-dr x) =
      KC.wave (φ x) • (boundary θ x • f x + KC.ofK μ • difZ f x (-dr x)) := by
  rw [(hol_wave_at hp).difZ_smul' hf,smul_add,smul_smul,boundary_symbol hp h,
    smul_add,smul_smul (KC.wave _),smul_comm (KC.ofK μ)]

/-! ## Normalized pure pair -/

abbrev leg (h : I → KV 4 → Bool → Y) (s : Bool) (i : I) (x : KV 4) := h i x s

/-- Normalized pure pair. -/
def pureOp (c : ℝ) (L : I → Coeff Y) (μ : I → K)
    (θ : Bool → I → KV 4 → KV 4) (Δ : Bool → I → KV 4 → K)
    (h : I → KV 4 → Bool → Y) (i : I) (x : KV 4) : (Bool → Y) × Y × Y :=
  (fun s => factor c • (L i).n (μ i) 1 (θ s i) (Δ s i) (leg h s i) x,
   h i x true + h i x false,
   (boundary (θ true i) x • h i x true + KC.ofK (μ i) • wet (leg h true) i x) +
    (boundary (θ false i) x • h i x false + KC.ofK (μ i) • wet (leg h false) i x))

variable [Waves.GaugeTheory]
section
variable {c a : ℝ} {L : I → Coeff Y} {μ : I → K}
    {φ : Bool → I → KV 4 → K} {θ : Bool → I → KV 4 → KV 4} {Δ : Bool → I → KV 4 → K}

namespace Bounce
variable (t : Bounce D (fun i => (L i).g) φ μ θ Δ) (d : D.Ready)
    (b : CollarBound D a L)
    {h : I → KV 4 → Bool → Y} (v : D.Runner h)
    {i x} (hi : i ∈ D.Reg) (hx : x ∈ D.M.s) (hw : (i,x) ∈ D.W)
include t d v hi hx hw

include b in
theorem bulk_link (s : Bool) (u : Y) :
    (pureOp c L μ θ Δ h i x).1 s = (factor c * KC.ofK (μ i)) • u ↔
      (L i).yy (modulate (φ s) (leg h s) i) x = KC.wave (φ s i x) • u := by
  let y := (L i).yy (modulate (φ s) (leg h s) i) x
  let n := (L i).n (μ i) 1 (θ s i) (Δ s i) (leg h s i) x
  have e : KC.ofK (μ i) • y = KC.wave (φ s i x) • n := by
    have g := b.rot (t.pure s).toMode d (fun _ _ _ _ _ => one_ne_zero)
      (t.pure s).square (v.apply s) i hi x hx hw
    rw [KC.ofK_one,mul_one] at g
    exact g
  change factor c • n = _ ↔ y = _
  rw [← smul_smul, smul_right_inj (factor_ne c), ← smul_right_inj (KC.wave_ne_zero (φ s i x)),
    ← e, smul_comm (KC.wave _), smul_right_inj ((t.pure s).live_ne i hi x hx hw)]

theorem wall_link (hz : z x = 0) (u : Y × Y) :
    (pureOp c L μ θ Δ h i x).2 = (u.1, KC.ofK (μ i) • u.2) ↔
      Cache.traceZ (modulate (φ true) (leg h true) i) x +
      Cache.traceZ (modulate (φ false) (leg h false) i) x = KC.wave (φ true i x) • u := by
  rw [Prod.ext_iff, Prod.ext_iff (x := _ + _)]
  apply and_congr
  · simp only [pureOp,Cache.traceZ,modulate,leg,Prod.fst_add,Prod.smul_fst,
      t.meet i hi x hx hw hz, ← smul_add, smul_right_inj (KC.wave_ne_zero _)]
  · have m s : KC.ofK (μ i) • (Cache.traceZ (modulate (φ s) (leg h s) i) x).2 =
        KC.wave (φ s i x) • (boundary (θ s i) x • h i x s +
          KC.ofK (μ i) • wet (leg h s) i x) :=
      boundary_trace ((t.pure s).valid i hi x hx hw).2
        ((t.pure s).covector i hi x hx hw) ((v.apply s).holAt d hi.1 hx)
    conv =>
      rhs
      rw [← smul_right_inj ((t.pure true).live_ne i hi x hx hw), Prod.snd_add, Prod.smul_snd,
        smul_add, m, m, smul_comm (KC.ofK (μ i)) (KC.wave _),
        t.meet i hi x hx hw hz, ← smul_add,smul_right_inj (KC.wave_ne_zero _)]
    rfl

end Bounce

theorem Returns.pure
    (w : Returns D 0 (WallEq D (pureOp c L μ θ Δ)))
    (t : Bounce D (fun i => (L i).g) φ μ θ Δ)
    (d : D.Ready) (b : CollarBound D a L) (hc : 0 ≤ c) :
    ReturnsRaw D (fun i => PureWall D.M.s (L i) (fun s => φ s i)) := by
  have m := (t.pure true).scale.ofK.mono (show (0:ℝ) ≤ 0.09 by norm_num)
  have n : D.Has 0 (fun i _ => factor c * KC.ofK (μ i)) :=
    ((factor_has c).mul m).mono (by rwa [add_zero])
  apply w.raw (by norm_num) (fun f i x =>
    ((factor c * KC.ofK (μ i)) • (f i x).1, (f i x).2.1, KC.ofK (μ i) • (f i x).2.2))
  · exact fun _ _ k => .pair (k.fst.smul_zero n d.lined)
      (.pair k.snd.fst (k.snd.snd.smul_zero m d.lined))
  · exact fun _ _ _ k => .pair (k.fst.smul_zero n) (.pair k.snd.fst (k.snd.snd.smul_zero m))
  · intro f h u v e i hi
    constructor
    · intro s x hx
      by_cases hw : (i,x) ∈ D.W
      · apply (t.bulk_link (c := c) d b v hi hx hw s _).mp
        rw [e.bulk i hi.1 x hx hw]; rfl
      · change (L i).yy (modulate (φ s) (leg h s) i) x = KC.wave (φ s i x) • (f i x).1 s
        rw [(L i).yy_zero ((v.apply s).mod_out d _ hi.1 hx hw), u.vanish hi.1 hx hw]
        exact (smul_zero _).symm
    · intro x hx hz
      by_cases hw : (i,x) ∈ D.W
      · exact (t.wall_link (c := c) d v hi hx hw hz _).mp (e.wall i hi.1 x hx hw hz)
      · rw [u.vanish hi.1 hx hw]
        have z s := trace_zero ((v.apply s).mod_out d (φ s) hi.1 hx hw)
        exact (congrArg₂ (· + ·) (z true) (z false)).trans
          (by rw [zero_add]; exact (smul_zero _).symm)
  · intro f h v one e
    constructor
    · intro i hi x hx hw
      funext s
      exact (t.bulk_link d b v (one.reg hi) hx hw s ((f i x).1 s)).mpr ((e i hi).1 s x hx)
    · intro i hi x hx hw hz
      exact (t.wall_link d v (one.reg hi) hx hw hz (f i x).2).mpr ((e i hi).2 x hx hz)

end

/-! ## Perturbation

Finish the collar solves using also coarse operator bounds
(verified independently).
-/

structure Coarse (D : Desk I (KV 4)) (L : I → Coeff Y) : Prop where
  yy : Bounded D (-0.006) (fun h i => (L i).yy (h i))
  tr {θ} : D.Has (-0.005) θ →
    Bounded D (-0.006) (fun h i => (L i).tr (θ i) (h i))

variable [SpoolTheory] [IntegrationTheory] [GenericTheory]
variable {L : I → Coeff Y}

theorem soft_returns {a} (k : Collar D r c) (w : Wick D c)
    (ha : a < c) (b : CollarBound D a L)
    (nz : Normal D (fun i => (L i).g)) (coarse : Coarse D L) :
    ReturnsRaw D (fun i => SoftWall D.M.s (L i)) := by
  let n (i : I) := normal (L i).g
  have hn : D.Has 0 n :=
    (k.normal_has.dot (b.g.mulVec k.normal_has)).ofK.mono (by simp)
  have wetB := k.wet_bounded (Y := Y)
  have e : Bounded D (-c-max r a)
      (fun h i x => (L i).yy (h i) x - n i x • wet (wet h) i x) := by
    have s := (wetB.comp wetB).smul hn k.lined
    have coarse_error := (coarse.yy.mono (min_le_left ..)).sub (s.mono (min_le_right ..))
    apply coarse_error.reprice
    intro p h k'
    rw [show p + (-c - max r a) = p-c-max r a by ring]
    exact k.yy_remainder k' ha.le b
  have unit : UnitCost D (c+c) (fun i x => factor (c+c) * n i x) := by
    simpa only [add_zero] using
      (UnitCost.factor_unit (c := c+c)).mul (.ofK nz)
  have pos : 0 < -c-max r a + (c+c) := by
    linarith only [max_lt k.rate.2 ha]
  apply Returns.soft (c := c) _ k.ready k.width_pos.le
  apply (soft_lead k w unit).wall_perturb ((e.smul (factor_has _) k.lined).pair .zero) pos
  intro h _ i _ x _ _
  simp only [Pi.add_apply,softLead,softOp,Pi.zero_apply]
  refine Prod.ext ?_ (add_zero _).symm
  simp only [Prod.fst_add,← smul_smul,← smul_add,add_sub_cancel]

theorem UnitCost.invertible (l : D.Lined) {a} (k : UnitCost D p a) :
    Invertible D (-p) (fun (h : I → KV 4 → Y) i x => a i x • h i x) :=
  Invertible.scalar l k.has fun i hi x hx hw => mul_inv_cancel₀ (k.nz i hi x hx hw)

theorem UnitCost.neg {a} (k : UnitCost D p a) :
    UnitCost D p (fun i x => -a i x) :=
  ⟨fun i hi x hx hw => neg_ne_zero.mpr (k.nz i hi x hx hw),
   by simp only [inv_neg]; exact k.has.neg⟩

theorem mixed_returns (k : Collar D r wallFee)
    (b : CollarBound D (3*σG) L) {φ μ θ ρ Δ}
    (m : Mixed D (fun i => (L i).g) φ μ θ ρ Δ) (coarse : Coarse D L) :
    ReturnsRaw D (fun i => Phased D.M.s (φ i) (L i).yy) := by
  have nz : UnitCost D 0.005 (fun i x => KC.ofK (Δ i x)) :=
    ⟨fun i hi x hx hw => (KC.ofK_eq_zero _).not.mpr (m.inverse.nonzero i hi x hx hw),
     by simp only [← KC.ofK_inv]; exact m.inverse.has.ofK⟩
  have a : D.Has 0.09 (fun i _ => KC.ofK (μ i) * KC.ofK (ρ i)) :=
    (m.scale.ofK.mul m.spacing.ofK).mono (by norm_num)
  have e : D.Has 0.09 (fun i _ => KC.I * KC.ofK (ρ i)) :=
    ((Fringe.const Price.I).mul m.spacing.ofK).mono (by norm_num)
  have err := (coarse.yy.smul a k.lined).add ((coarse.tr m.theta).smul e k.lined)
  have w : Invertible D (-0.005) (fun h i =>
      (L i).n (μ i) (KC.ofK (ρ i)) (θ i) (Δ i) (h i)) := by
    apply (nz.neg.invertible k.lined).perturb err (by norm_num)
    intro h _ i _ x _ _
    simp only [Pi.add_apply,Coeff.n,Waves.nY,neg_smul]
    rw [sub_eq_add_neg,add_comm]
  apply w.phased (by norm_num) k.ready (a.mono (by norm_num))
  · exact fun i hi x hx hw => mul_ne_zero (m.live_ne i hi x hx hw)
      ((KC.ofK_eq_zero _).not.mpr (m.valid_spacing i hi x hx hw))
  · exact fun _ => b.rot m.toMode k.ready m.valid_spacing m.square
  · exact fun i _ _ => (L i).yy_zero

theorem i_unit : UnitCost D 0 (fun _ _ => KC.I) :=
  UnitCost.const ExactPrice.I.low.ne_zero ExactPrice.I.inv.price

theorem two_unit : UnitCost D 0 (fun _ _ => 2) :=
  have e : ExactPrice 0 (2:KC) := by
    simpa only [map_ofNat,KC.ofK_ofNat] using (ExactPrice.real (by norm_num : (2:ℝ) ≠ 0)).ofK
  UnitCost.const e.low.ne_zero e.inv.price

namespace Bounce
variable {φ : Bool → I → KV 4 → K} {μ : I → K}
    {θ : Bool → I → KV 4 → KV 4} {Δ : Bool → I → KV 4 → K}
    (t : Bounce D (fun i => (L i).g) φ μ θ Δ)
include t

theorem has_theta (s) : D.Has 0 (θ s) :=
  (t.pure s).theta.reprice fun _ hx => t.size s _ hx.1.1 _ hx.1.2 hx.2

theorem distinct (k : Collar D r c) :
    Distinct D (fun i x s => boundary (θ s i) x) where
  has s :=
    ((Fringe.const Price.I.neg).mul (k.normal_has.dot (t.has_theta s)).ofK).mono (by simp)
  gap := by
    simpa only [dotProduct_sub,KC.ofK_sub,mul_sub,boundary,add_zero] using
      (i_unit.neg.mul (.ofK t.gap))

theorem principal (c : ℝ) (s) :
    UnitCost D c (fun i x => factor c * (KC.I * Mono.cross (L i).g (θ s i) x)) := by
  simpa only [Mono.cross,add_zero] using
    ((UnitCost.factor_unit (c := c)).mul (i_unit.mul (two_unit.neg.mul (.ofK (t.cross s)))))

variable (k : Collar D r wallFee) (b : CollarBound D (3*σG) L) (coarse : Coarse D L)
include k b coarse

theorem tang (s) : Bounded D (-max r (3*σG)) (fun h i x =>
    (L i).tr (θ s i) (h i) x - Mono.cross (L i).g (θ s i) x • wet h i x) := by
  have z : D.Has 0 (fun i x => Mono.cross (L i).g (θ s i) x) :=
    ((Fringe.const (Price.ofNat 2).neg).mul
      (k.normal_has.dot (b.g.mulVec (t.has_theta s))).ofK).mono (by simp)
  have e := k.wet_bounded (Y := Y) |>.smul z k.lined
  have a := coarse.tr (t.pure s).theta
  apply ((a.mono (min_le_left ..)).sub (e.mono (min_le_right ..))).reprice
  intro p h u i hi x hx hw
  rw [← sub_eq_add_neg]
  exact k.tr_remainder u b hi hx hw
    ((t.has_theta s).holAt k.ready hi hx hw) (t.size s i hi x hx hw)
    (fun j => by rw [← neg_mul]; exact t.slope s j i hi x hx hw)

end Bounce

/-- Pure remainder. -/
def pureError (c : ℝ) (L : I → Coeff Y) (μ : I → K) (θ : Bool → I → KV 4 → KV 4)
    (Δ : Bool → I → KV 4 → K) (h : I → KV 4 → Bool → Y) (i : I) (x : KV 4) : (Bool → Y) × Y × Y :=
  (fun s => factor c •
     (KC.ofK (μ i) • (L i).yy (leg h s i) x +
      KC.I • ((L i).tr (θ s i) (leg h s i) x - cross (L i).g (θ s i) x • wet (leg h s) i x)
      - KC.ofK (Δ s i x) • h i x s),
   0, KC.ofK (μ i) • (wet (leg h true) i x + wet (leg h false) i x))

variable {μ : I → K} {θ : Bool → I → KV 4 → KV 4} {Δ : Bool → I → KV 4 → K}

theorem pureOp_eq (h : I → KV 4 → Bool → Y) :
    pureOp c L μ θ Δ h =
      pureLead (fun s i x => factor c * (KC.I * cross (L i).g (θ s i) x))
        (fun i x s => boundary (θ s i) x) h + pureError c L μ θ Δ h := by
  funext i x
  refine Prod.ext (funext fun s => ?_) (Prod.ext ?_ ?_)
  · simp only [pureOp,Pi.add_apply,pureLead,pureError,Coeff.n,Waves.nY,mul_one,Prod.fst_add]
    rw [← smul_smul, ← smul_add, ← smul_smul, ← add_sub_assoc,
      smul_sub KC.I, ← add_sub_assoc, add_sub_cancel]
  · exact (add_zero _).symm
  · simp only [pureOp, pureError, pureLead, Pi.add_apply, tracePair, Prod.snd_add, smul_add]
    exact add_add_add_comm ..

theorem pure_returns (k : Collar D r wallFee) (w : Wick D wallFee)
    (b : CollarBound D (3*σG) L)
    {φ} (t : Bounce D (fun i => (L i).g) φ μ θ Δ) (coarse : Coarse D L) :
    ReturnsRaw D (fun i => PureWall D.M.s (L i) (fun s => φ s i)) := by
  let a := max r (3*σG)
  have pos : 0 < -a + wallFee := by
    rw [neg_add_eq_sub, sub_pos]
    exact max_lt k.rate.2 (by norm_num [wallFee])
  have ap : 0 < a := lt_of_lt_of_le k.rate.1 (le_max_left ..)
  apply Returns.pure _ t k.ready b k.width_pos.le
  apply (pure_lead k w (t.principal wallFee) (t.distinct k)).wall_perturb
    (B := pureError wallFee L μ θ Δ) _ pos
  · intro h _
    rw [pureOp_eq]
    exact .refl
  have m := (t.pure true).scale.ofK
  unfold pureError
  refine .pair (.pi fun s => ?_) (.pair .zero ?_)
  · have y := (coarse.yy.smul m k.lined).mono (show -a ≤ _ by linarith only [ap])
    have i : D.Has 0 (fun _ _ => KC.I) := Fringe.const Price.I
    have z := ((t.tang k b coarse s).smul i k.lined).mono
      (show -a ≤ _ by rw [add_zero])
    have u := (Bounded.input (Y := Y)).smul (t.pure s).delta.ofK k.lined
    exact (((y.add z).sub (u.mono (by linarith only [ap]))).smul
      (factor_has wallFee) k.lined).on_pi s
  · have e := k.wet_bounded (Y := Y)
    exact (((e.on_pi true).add (e.on_pi false)).smul m k.lined).mono
      (by unfold wallFee; linarith only [ap])

/-! ## The collar keys -/

theorem Collar.narrow (k : Collar D r c) {P} (s : P ≤ D.P) : Collar (D.narrow P) r c :=
  ⟨k.mesh,k.lined.narrow s,k.rate,k.fee⟩

theorem Wick.narrow (w : Wick D c) {P} (s : P ≤ D.P) : Wick (D.narrow P) c :=
  fun _ _ _ hi => w (Pad.subset s hi)

theorem Coeff.smul (l : Coeff Y) {h : KV 4 → Y} {x} (v : HolAt h x) (c : KC) :
    l.yy (c • h) x = c • l.yy h x :=
  (Waves.cooks_YY (p := 0) (q := 0) (r := 0) (o := Oven.germ x)
    (g := fun _ _ => colorM l.g x) (j := fun _ a i j _ => l.j a i j x)
    (k := fun _ i j _ => l.k i j x) (fun _ => HolAt.const _)
    (fun _ _ _ => HolAt.const _) (fun _ _ => HolAt.const _)).map_smul (Oven.germ_tame x) c v

theorem trace_smul {h : KV 4 → Y} {x} (v : HolAt h x) (c : KC) :
    Cache.traceZ (c • h) x = c • Cache.traceZ h x := by
  refine Prod.ext rfl ?_
  change difZ (fun y => c • h y) x _ = c • difZ h x _
  rw [(HolAt.const _).difZ_smul' v, difZ_const, zero_smul, zero_add]

theorem soft_scales (d : D.Ready) :
    Scales D (fun i => SoftWall D.M.s (L i)) := by
  intro i _ f q h r e c
  constructor
  · intro x hx
    rw [(L i).smul (r.holAt d.cozy hx),e.1 x hx]; rfl
  · intro x hx hz
    rw [trace_smul (r.holAt d.cozy hx),e.2 x hx hz]; rfl

theorem yy_scales (d : D.Ready) {φ} (m : Tone D φ μ) :
    Scales D (fun i => Phased D.M.s (φ i) (L i).yy) :=
  .phased d m (fun i _ _ _ _ _ v => (L i).smul v) (fun i _ _ => (L i).yy_zero)

theorem pure_scales (d : D.Ready) {φ} (t : Bounce D (fun i => (L i).g) φ μ θ Δ) :
    Scales D (fun i => PureWall D.M.s (L i) (fun s => φ s i)) := by
  intro i hi f q h r e c
  have l s : D.Run i q (fun x => h x s) := r.apply s
  refine ⟨fun s => yy_scales d (t.pure s).toTone hi (l s) (e.1 s) c, ?_⟩
  intro x hx hz
  have u s : HolAt (fun y => KC.wave (φ s i y) • h y s) x := by
    by_cases w : (i,x) ∈ D.W
    · exact (hol_wave_at ((t.pure s).valid i hi x hx w).2).smul' ((l s).holAt d.cozy hx)
    · exact (HolAt.const 0).congr (((l s).out d hi.1 hx w).mono
        fun y (hy : h y s = 0) => by simp [hy])
  have v s : (fun y => KC.wave (φ s i y) • (c • h) y s) = _ :=
    commute c (φ s i) (fun y => h y s)
  rw [v,v,trace_smul (u _),trace_smul (u _),← smul_add,e.2 x hx hz]
  exact smul_comm ..

/-- Finishes the collar argument, except for coarse estimates. -/
theorem collar_keys
    (coarse : ∀ ⦃F r c a⦄, Collar F r c → a ≤ c → CollarBound F a L → Coarse F L) :
    CollarKeys D L where
  soft k w a b nz :=
    Key.of_narrow (soft_scales k.ready) fun _ s =>
      have h := k.narrow s
      have f := Desk.pull_narrow s
      have g := b.pull f
      soft_returns h (w.narrow s) a.2 g (nz.pull f) (coarse h a.2.le g)
  pure k w b t :=
    Key.of_narrow (pure_scales k.ready t) fun _ s =>
      have h := k.narrow s
      have f := Desk.pull_narrow s
      have g := b.pull f
      pure_returns h (w.narrow s) g (t.pull f) (coarse h (by norm_num [wallFee]) g)
  mixed k b m :=
    Key.of_narrow (yy_scales k.ready m.toTone) fun _ s =>
      have h := k.narrow s
      have f := Desk.pull_narrow s
      have g := b.pull f
      mixed_returns h g (m.pull f) (coarse h (by norm_num [wallFee]) g)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Mono
