module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.FringeBasic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseElementary
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationDisc
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastAdd
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Differential calculus of fringes

* Families with analytic dependence on a parameter. Taylor coefficients
  as fringes.
* Differentiating in a mesh variable.
* Working with supports.
* Toolbox: inverses, elementary functions, matrices, integration.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open ZoomCalc Set
open scoped FastAdd

variable [Zoom]
variable {A A₀ B B₀ C C₀ : Type} [Reps A A₀] [Reps B B₀] [Reps C C₀]
  [Prices B] [Arcs B]
variable {P P' : Pad A} {Q : Pad C} {p q r : ℝ}

section Arc

variable [ArcTheory] [AddCommGroup B] [Module K B] [Cart B]

namespace Fringe

theorem of_sections {f : A × C → B} (l : LiftsOn f (P.s ×ˢ Q.s))
    (h : ∀ a ∈ P.s, Fringe Q p (fun c => f (a,c)))
    (k : ∀ c ∈ Q.s, Fringe P p (fun a => f (a,c))) :
    Fringe (P.prod Q) p f where
  lift := l
  price hx := (h _ hx.1).price hx.2
  arc {g} hg := arc_diag (fun t u => f ((g t).1,(g u).2))
    (fun _ ht => (h _ (hg.maps ht).1).arc hg.snd)
    (fun _ hu => (k _ (hg.maps hu).2).arc hg.fst)

variable {f : A → B} {g : K → A} {t u : K}

theorem high_sub (h : Fringe P p f) (hg : P.Path g)
    (ht : t ∈ delta) (hu : u ∈ delta) :
    High p (f (g t) - f (g u)) :=
  (h.arc hg).high_sub (fun _ ht => h.price (hg.maps ht)) ht hu

theorem high_sub_zero (h : Fringe P p f) (hg : P.Path g) (ht : t ∈ delta) :
    High p (f (g t) - f (g 0)) :=
  h.high_sub hg ht zero_mem_delta

theorem price_sub (h : Fringe P p f) (hg : P.Path g)
    (ht : t ∈ delta) (hu : u ∈ delta) (d : Price q (t-u)) :
    Price (p+q) (f (g t) - f (g u)) :=
  (h.arc hg).price_sub (fun _ ht => h.price (hg.maps ht)) ht hu d

theorem map_disc (h : Fringe P p f) {S} (k : MapsTo f P.s S) :
    P.Map (Mesh.disc p S).pad f :=
  h.map_mesh k (fun _ hg _ ht => h.high_sub_zero hg ht)

theorem map_cozy {M : Mesh B} (h : Fringe P M.cost f) (c : M.Cozy)
    (k : MapsTo f P.s M.s) : P.Map M.pad f :=
  (h.map_disc k).mono_right (Mesh.pad_mono c.disc_le)

variable [AddCommGroup B₀] [Module ℝ B₀] [RepsCart B B₀]

/-- Parameter dependence of a Taylor coefficient under the simultaneous
estimate. Uniform interpolation by a linear combination of evaluations,
then pass to the limit. -/
theorem coeff {f : A → K → B}
    (h : ∀ t ∈ delta, Fringe P p (fun a => f a t))
    (k : ∀ a ∈ P.s, Arc (f a)) (m : ℕ) :
    Fringe P p (fun a => coeffZ (f a) m) := by
  refine Fringe.reprice (p := -(m * 1 : ℝ) + p) (Fringe.limit fun q => ?_)
    (fun a ha => (k a ha).price_coeffZ (fun _ ht => (h _ ht).price ha) m)
  obtain ⟨n,u,c,hu,hc,e⟩ := arc_interp_coeffZ (fun i : P.s => k i i.2)
    (fun _ ht => ⟨p, fun i => (h _ ht).price i.2⟩) zero_lt_one q m
  exact ⟨fun a => ∑ i, c i • f a (u i),
    .sum (fun i _ => (Fringe.const (hc i)).smul (h _ ((hu i).high zero_lt_one))),
    fun a ha => (e ⟨a,ha⟩).sub_symm⟩

theorem deriv_zero {f : A → K → B}
    (h : ∀ t ∈ delta, Fringe P p (fun a => f a t))
    (k : ∀ a ∈ P.s, Arc (f a)) :
    Fringe P p (fun a => difZ (f a) 0 1) :=
  (coeff h k 1).congr fun _ _ => coeffZ_one _

theorem shift {f : A → K → B}
    (h : ∀ t ∈ delta, Fringe P p (fun a => f a t))
    (k : ∀ a ∈ P.s, Arc (f a)) (ht : t ∈ delta) :
    Fringe P p (fun a => shiftZ (f a) t) := by
  rcases eq_or_ne t 0 with rfl|hn
  · exact (deriv_zero h k).congr fun _ _ => (slopeZ_zero _ _ _).symm
  · obtain ⟨_,hq⟩ := exists_price t⁻¹
    refine (((Fringe.const hq).smul ((h _ ht).sub (h _ zero_mem_delta))).congr
      (fun _ _ => (inv_smul_eq_iff₀ hn).mpr (smul_shiftZ _ _).symm)).reprice ?_
    exact fun a ha => (k a ha).price_shift (fun _ ht => (h _ ht).price ha) _ ht

end Fringe

end Arc

variable {X X₀ : Type}

section Line

variable [ArcTheory] [AddCommGroup B] [Module K B] [Cart B]
  [AddCommGroup B₀] [Module ℝ B₀] [RepsCart B B₀]
  [AddCommGroup X] [Module K X]

/-- Directional derivative estimate from a family of lines, scaled for
the desired price. The base points and directions can both depend on
the indexing parameter A. -/
theorem Fringe.diff_of_lines {f : A → X → B} {x v : A → X}
    (h : ∀ t ∈ delta, Fringe P p (fun a => f a (x a + t • mon (-q) • v a)))
    (k : ∀ a ∈ P.s, Arc (fun t => f a (x a + t • mon (-q) • v a))) :
    Fringe P (p+q) (fun a => difZ (f a) (x a) (v a)) := by
  rw [add_comm]
  refine ((Fringe.const (Price.mon q)).smul (deriv_zero h k)).congr fun a ha => ?_
  have e := ((hasDifZ_of_arc (k a ha)).dir_smul (mon q)).difZ
  rw [mon_neg, smul_inv_smul₀ (mon_pos q).ne', ← mon_neg] at e
  beta_reduce
  rw [difZ_line, e]

end Line

/-! ## Moving within hoods -/

section Move

variable [Reps X X₀] [Prices X] [Arcs X] {M : Mesh X} {x v : A → X}

namespace Pad.Map

theorem move [Sub X] (h : P.Map M.pad x) (c : M.Cozy)
    {y : A → X} (l : LiftsOn y P.s)
    (k : ∀ ⦃g⦄, P.Path g → Arc (fun t => y (g t)))
    (s : ∀ a ∈ P.s, y a ∈ M.hood (x a)) :
    P.Map M.pad y where
  lift := l
  path hg := by
    have j := h.path hg
    refine c.path j.zero (k hg) fun _ ht => ?_
    rw [← c.eq j.zero (j.plot.2 ht)]
    exact s _ (hg.maps ht)

variable [AddCommGroup X] [Module K X] [Cart X]
  [AddCommGroup X₀] [Module ℝ X₀] [RepsCart X X₀]

theorem move_add (h : P.Map M.pad x) (c : M.Cozy)
    (k : Fringe P q v) (s : ∀ a ∈ P.s, x a + v a ∈ M.hood (x a)) :
    P.Map M.pad (fun a => x a + v a) :=
  h.move c (h.lift.add k.lift) (fun _ hg => (h.path hg).plot.1.add (k.arc hg)) s

theorem move_disc (h : P.Map M.pad x) (c : M.Cozy)
    (k : Fringe P q v) (s : ∀ a ∈ P.s, High M.cost (v a)) :
    P.Map M.pad (fun a => x a + v a) :=
  h.move_add c k fun _ ha => c.disc (h.maps ha) (mem_disc.mpr (by
    rw [add_sub_cancel_left]; exact s _ ha))

theorem line (h : P.Map M.pad x) (c : M.Cozy)
    (k : Fringe P M.cost v) {t} (ht : t ∈ delta) :
    P.Map M.pad (fun a => x a + t • v a) :=
  h.move_add c ((Fringe.const (show High 0 t from ht).price).smul k) fun _ ha =>
    c.disc (h.maps ha) (mapsTo_line_disc _ (k.price ha) ht)

end Pad.Map
end Move

/-! ## Slices of families -/

section Slice

variable [Arcs X] {M : Mesh X} {T : Set (A × X)} {a : A} {x : X}

omit [Reps A A₀] in
theorem Mesh.Lined.sat (h : M.Lined P T) (ha : a ∈ P.s) :
    M.Sat {x | (a,x) ∈ T} :=
  fun _ _ => h.hood ha

variable [Reps X X₀] {f : A × X → B}

namespace Fringe

theorem slice (h : Fringe ((P.prod M.pad).cut T) p f) (ha : a ∈ P.s) :
    Fringe (M.cut {x | (a,x) ∈ T}).pad p (fun x => f (a,x)) :=
  h.comp ((Pad.Map.pair (.const ha) (.of_le (Mesh.pad_mono Mesh.cut_le))).cut
    (fun _ hx => hx.2))

variable [Prices X] [Sub X]

theorem hol_right_cut (h : Fringe ((P.prod M.pad).cut T) p f)
    (c : M.Cozy) (l : M.Lined P T) (hx : (a,x) ∈ ((P.prod M.pad).cut T).s) :
    Hol (fun y => f (a,y)) (M.hood x) :=
  (h.slice hx.1.1).hol (c.cut (l.sat hx.1.1)) ⟨hx.1.2,hx.2⟩

theorem holAt_right_cut (h : Fringe ((P.prod M.pad).cut T) p f)
    (c : M.Cozy) (l : M.Lined P T) (hx : (a,x) ∈ ((P.prod M.pad).cut T).s) :
    HolAt (fun y => f (a,y)) x :=
  ⟨_, (h.hol_right_cut c l hx).mono (c.disc hx.1.2)⟩

end Fringe

end Slice

/-! ## Differentiation -/

variable [Reps X X₀] [Prices X] [Arcs X] [AddCommGroup X] [Module K X] [Cart X]
  {M : Mesh X}

section Diff

variable [AddCommGroup X₀] [Module ℝ X₀] [RepsCart X X₀]
variable [ArcTheory] [AddCommGroup B] [Module K B] [Cart B]
  [AddCommGroup B₀] [Module ℝ B₀] [RepsCart B B₀]

namespace Fringe

theorem diff_of_mesh (c : M.Cozy) {x v} {f : A → X → B}
    (hx : P.Map M.pad x) (hv : Fringe P q v)
    (h : ∀ a ∈ P.s, Hol (f a) (M.hood (x a)))
    (k : ∀ y, P.Map M.pad y → (∀ a ∈ P.s, y a ∈ M.hood (x a)) →
      Fringe P p (fun a => f a (y a))) :
    Fringe P (p+q-M.cost) (fun a => difZ (f a) (x a) (v a)) := by
  have d : Fringe P M.cost (fun a => mon (-(q-M.cost)) • v a) :=
    ((Fringe.const (Price.mon _)).smul hv).mono (by rw [neg_sub, sub_add_cancel])
  rw [add_sub_assoc]
  exact diff_of_lines
    (fun _ ht => k _ (hx.line c d ht) (fun _ ha =>
      c.disc (hx.maps ha) (mapsTo_line_disc _ (d.price ha) ht)))
    (fun a ha => ((h a ha).mono (c.disc (hx.maps ha))).line (d.price ha))

theorem diff_comp {f : X → B} (h : Fringe M.pad p f) (c : M.Cozy)
    {x v} (hx : P.Map M.pad x) (hv : Fringe P q v) :
    Fringe P (p+q-M.cost) (fun a => difZ f (x a) (v a)) :=
  diff_of_mesh c hx hv (fun _ ha => h.hol c (hx.maps ha)) (fun _ hy _ => h.comp hy)

theorem diff_var {f : X → B} (h : Fringe M.pad p f) (c : M.Cozy)
    {v} (hv : Fringe M.pad q v) :
    Fringe M.pad (p+q-M.cost) (fun x => difZ f x (v x)) :=
  h.diff_comp c .id hv

theorem diff {f : X → B} (h : Fringe M.pad p f) (c : M.Cozy)
    {v} (hv : Price 0 v) :
    Fringe M.pad (p-M.cost) (fun x => difZ f x v) :=
  (h.diff_var c (.const hv)).mono (by rw [add_zero])

variable {f : A × X → B} {T : Set (A × X)}

theorem diff_right_comp (h : Fringe (P.prod M.pad) p f) (c : M.Cozy)
    {j} (hj : Q.Map (P.prod M.pad) j) {v} (hv : Fringe Q q v) :
    Fringe Q (p+q-M.cost) (fun b => difZ (fun y => f ((j b).1,y)) (j b).2 (v b)) :=
  diff_of_mesh c hj.snd hv
    (fun _ hb => (h.fixLeft (hj.maps hb).1).hol c (hj.maps hb).2)
    (fun _ hy _ => h.comp (hj.fst.pair hy))

theorem diff_right_var (h : Fringe (P.prod M.pad) p f) (c : M.Cozy)
    {v} (hv : Fringe (P.prod M.pad) q v) :
    Fringe (P.prod M.pad) (p+q-M.cost) (fun b => difZ (fun y => f (b.1,y)) b.2 (v b)) :=
  h.diff_right_comp c .id hv

theorem diff_right (h : Fringe (P.prod M.pad) p f) (c : M.Cozy)
    {v} (hv : Price 0 v) :
    Fringe (P.prod M.pad) (p-M.cost) (fun b => difZ (fun y => f (b.1,y)) b.2 v) :=
  (h.diff_right_var c (.const hv)).mono (by rw [add_zero])

theorem diff_right_cut_comp (h : Fringe ((P.prod M.pad).cut T) p f)
    (c : M.Cozy) (l : M.Lined P T)
    {j} (hj : Q.Map ((P.prod M.pad).cut T) j) {v} (hv : Fringe Q q v) :
    Fringe Q (p+q-M.cost) (fun b => difZ (fun y => f ((j b).1,y)) (j b).2 (v b)) :=
  let k := hj.mono_right Pad.cut_le
  diff_of_mesh c k.snd hv
    (fun _ hb => h.hol_right_cut c l (hj.maps hb))
    (fun _ hy s => h.comp ((k.fst.pair hy).cut fun _ hb =>
      (l.hood (k.maps hb).1 (k.maps hb).2 (s _ hb)).mpr (hj.maps hb).2))

theorem diff_right_cut_var (h : Fringe ((P.prod M.pad).cut T) p f)
    (c : M.Cozy) (l : M.Lined P T)
    {v} (hv : Fringe ((P.prod M.pad).cut T) q v) :
    Fringe ((P.prod M.pad).cut T) (p+q-M.cost)
      (fun b => difZ (fun y => f (b.1,y)) b.2 (v b)) :=
  h.diff_right_cut_comp c l .id hv

theorem diff_right_cut (h : Fringe ((P.prod M.pad).cut T) p f)
    (c : M.Cozy) (l : M.Lined P T) {v} (hv : Price 0 v) :
    Fringe ((P.prod M.pad).cut T) (p-M.cost)
      (fun b => difZ (fun y => f (b.1,y)) b.2 v) :=
  (h.diff_right_cut_var c l (.const hv)).mono (by rw [add_zero])

theorem diff_left_var {f : X × A → B} (h : Fringe (M.pad.prod P) p f)
    (c : M.Cozy) {v} (hv : Fringe (M.pad.prod P) q v) :
    Fringe (M.pad.prod P) (p+q-M.cost) (fun b => difZ (fun y => f (y,b.2)) b.1 (v b)) :=
  diff_of_mesh c .left hv (fun _ hb => (h.fixRight hb.2).hol c hb.1)
    (fun _ hy _ => h.comp (hy.pair .right))

theorem diff_left {f : X × A → B} (h : Fringe (M.pad.prod P) p f)
    (c : M.Cozy) {v} (hv : Price 0 v) :
    Fringe (M.pad.prod P) (p-M.cost) (fun b => difZ (fun y => f (y,b.2)) b.1 v) :=
  (h.diff_left_var c (.const hv)).mono (by rw [add_zero])

end Fringe

end Diff

/-! ## Differentiation with support -/

section Support

omit [Zoom] in
theorem Mesh.Cozy.nhds [Prices C] [Sub C] {N : Mesh C}
    (c : N.Cozy) {x} (hx : x ∈ N.s) : N.hood x ∈ nhdsZ x :=
  Filter.mem_of_superset (disc_mem_nhdsZ _) (c.disc hx)

namespace Hem

theorem fixLeft [Zero B] {T : Set (A × C)} {f : A × C → B}
    (h : Hem (P.prod Q) T p f) {a} (ha : a ∈ P.s) :
    Hem Q {x | (a,x) ∈ T} p (fun x => f (a,x)) :=
  h.comp (.pair (.const ha) .id)

theorem fixRight [Zero B] {T : Set (A × C)} {f : A × C → B}
    (h : Hem (P.prod Q) T p f) {x} (hx : x ∈ Q.s) :
    Hem P {a | (a,x) ∈ T} p (fun a => f (a,x)) :=
  h.comp (.pair .id (.const hx))

variable [AddCommGroup B] [Module K B] [Cart B]
  {f : X → B} {T : Set X}

theorem difZ_vanish (h : Hem M.pad T p f)
    (c : M.Cozy) (l : M.Sat T) {x} (hx : x ∈ M.s) (hn : x ∉ T) (v : X) :
    difZ f x v = 0 :=
  (difZ_congr (Filter.eventuallyEq_of_mem (c.nhds hx)
    (fun _ hy => h.vanish (c.sub hx hy) (mt (l hx hy).mp hn))) v).trans
      (difZ_const 0 x v)

variable [AddCommGroup B₀] [Module ℝ B₀] [RepsCart B B₀]

theorem coord {f : A → B} {S} (h : Hem P S p f) :
    Hem P S p (fun a => Cart.coord (f a)) :=
  ⟨h.toFringe.coord, fun ha hn => by rw [h.vanish ha hn, map_zero]⟩

variable [ArcTheory] [AddCommGroup X₀] [Module ℝ X₀] [RepsCart X X₀]

theorem diff (h : Hem M.pad T p f) (c : M.Cozy) (l : M.Sat T)
    {v} (hv : Price 0 v) :
    Hem M.pad T (p-M.cost) (fun x => difZ f x v) :=
  ⟨h.toFringe.diff c hv, fun hx hn => h.difZ_vanish c l hx hn v⟩

theorem diff_right {S} {g : A × X → B} (h : Hem (P.prod M.pad) S p g)
    (c : M.Cozy) (l : M.Lined P S) {v} (hv : Price 0 v) :
    Hem (P.prod M.pad) S (p-M.cost) (fun b => difZ (fun y => g (b.1,y)) b.2 v) :=
  ⟨h.toFringe.diff_right c hv, fun hx hn =>
    (h.fixLeft hx.1).difZ_vanish c (l.sat hx.1) hx.2 hn v⟩

theorem of_dir {S} {g : A → X → B} {x v : A → X}
    (h : ∀ w, Price 0 w → Hem P S p (fun a => difZ (g a) (x a) w))
    (k : ∀ a ∈ P.s, HolAt (g a) (x a))
    (l : P.Still S) (hv : Fringe (P.cut S) q v) :
    Hem P S (p+q) (fun a => difZ (g a) (x a) (v a)) := by
  let := Fintype.ofFinite (Cart.Index X)
  rw [add_comm]
  have s : Hem P S (q+p)
      (fun a => ∑ i, Cart.coord (v a) i • difZ (g a) (x a) (Cart.unit i)) :=
    .sum fun i _ => (hv.coord.apply i).smul_cut (h _ (Cart.price_unit i)) l
  exact s.congr fun a ha => ((k a ha).difZ_eq_sum _).symm

theorem of_dir' {S} {g : A → X → B} {x v : A → X}
    (h : ∀ w, Price 0 w → Fringe (P.cut S) p (fun a => difZ (g a) (x a) w))
    (k : ∀ a ∈ (P.cut S).s, HolAt (g a) (x a))
    (l : P.Still S) (hv : Hem P S q v) :
    Hem P S (p+q) (fun a => difZ (g a) (x a) (v a)) := by
  let := Fintype.ofFinite (Cart.Index X)
  rw [add_comm]
  have s : Hem P S (q+p)
      (fun a => ∑ i, Cart.coord (v a) i • difZ (g a) (x a) (Cart.unit i)) :=
    .sum fun i _ => (hv.coord.apply i).smul_cut (h _ (Cart.price_unit i)) l
  refine s.congr fun a ha => ?_
  by_cases hn : a ∈ S
  · exact ((k a ⟨ha,hn⟩).difZ_eq_sum _).symm
  · exact (s.vanish ha hn).trans (by rw [hv.vanish ha hn, difZ_dir_zero])

theorem diff_var (h : Hem M.pad T p f) (c : M.Cozy) (l : M.Sat T)
    {v} (hv : Fringe (M.pad.cut T) q v) :
    Hem M.pad T (p+q-M.cost) (fun x => difZ f x (v x)) := by
  rw [add_sub_right_comm]
  exact .of_dir (fun _ => h.diff c l)
    (fun _ hx => h.holAt c hx) l.still hv

theorem diff_right_var {S} {g : A × X → B} (h : Hem (P.prod M.pad) S p g)
    (c : M.Cozy) (l : M.Lined P S)
    {v} (hv : Fringe ((P.prod M.pad).cut S) q v) :
    Hem (P.prod M.pad) S (p+q-M.cost)
      (fun b => difZ (fun y => g (b.1,y)) b.2 (v b)) := by
  rw [add_sub_right_comm]
  exact .of_dir (fun _ => h.diff_right c l)
    (fun _ hb => (h.fixLeft hb.1).holAt c hb.2) l.still hv

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Fringe.diff_hem (h : Fringe (M.pad.cut T) p f)
    (c : M.Cozy) (l : M.Sat T) {v} (hv : Hem M.pad T q v) :
    Hem M.pad T (p+q-M.cost) (fun x => difZ f x (v x)) := by
  rw [add_sub_right_comm]
  have k : Fringe (M.cut T).pad p f := h
  exact .of_dir' (fun _ => k.diff (c.cut l))
    (fun _ hx => k.holAt (c.cut l) hx) l.still hv

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Fringe.diff_right_hem {S} {g : A × X → B}
    (h : Fringe ((P.prod M.pad).cut S) p g)
    (c : M.Cozy) (l : M.Lined P S)
    {v} (hv : Hem (P.prod M.pad) S q v) :
    Hem (P.prod M.pad) S (p+q-M.cost)
      (fun b => difZ (fun y => g (b.1,y)) b.2 (v b)) := by
  rw [add_sub_right_comm]
  exact .of_dir' (fun _ => h.diff_right_cut c l)
    (fun _ hb => h.holAt_right_cut c l hb) l.still hv

end Hem

end Support

/-! ## Families on a product with a disc -/

section Joint
variable [ArcTheory] [AddCommGroup B] [Module K B] [Cart B]
  [AddCommGroup B₀] [Module ℝ B₀] [RepsCart B B₀]
  [AddCommGroup X₀] [Module ℝ X₀] [RepsCart X X₀]

namespace Fringe

theorem of_disc {x : X} {f : X × A → B}
    (h : ∀ y ∈ disc r x, Fringe P p (fun a => f (y,a)))
    (k : ∀ a ∈ P.s, Hol (fun y => f (y,a)) (disc r x)) :
    Fringe ((Pad.whole (disc r x)).prod P) p f :=
  .of_sections
    (liftsOn_disc_prod k (fun _ hy => ⟨p, fun _ => (h _ hy).price⟩)
      (fun _ hy => (h _ hy).lift)) h
    (fun a ha => .whole (k a ha).lifts_disc (fun _ hy => (h _ hy).price ha) (k a ha))

theorem of_delta {f : K × A → B}
    (h : ∀ t ∈ delta, Fringe P p (fun a => f (t,a)))
    (k : ∀ a ∈ P.s, Arc (fun t => f (t,a))) :
    Fringe ((Pad.whole delta).prod P) p f :=
  .of_sections
    (liftsOn_delta_prod k (fun _ ht => ⟨p, fun _ => (h _ ht).price⟩)
      (fun _ ht => (h _ ht).lift)) h
    (fun a ha => .whole (k a ha).lifts_delta (fun _ ht => (h _ ht).price ha) (k a ha).hol)

theorem eval_delta {f : A → K → B}
    (h : ∀ t ∈ delta, Fringe P p (fun a => f a t))
    (k : ∀ a ∈ P.s, Arc (f a))
    {t} (m : P.Map (Pad.whole delta) t) :
    Fringe P p (fun a => f a (t a)) :=
  (of_delta (f := fun b => f b.2 b.1) h k).comp (m.pair .id)

theorem eval_shift {f : A → K → B}
    (h : ∀ t ∈ delta, Fringe P p (fun a => f a t))
    (k : ∀ a ∈ P.s, Arc (f a))
    {t} (m : P.Map (Pad.whole delta) t) :
    Fringe P p (fun a => shiftZ (f a) (t a)) :=
  .eval_delta (fun _ => shift h k) (fun a ha => (k a ha).shift) m

end Fringe
end Joint

/-! ## Denominator conditions -/

section Denom
omit [Arcs B]

namespace Pad

/-- Nonvanishing with price ≤ q, and constant exact price along
each path. For analyticity of inverses the latter clause matters;
a two-sided price bound with slack is not sufficient. -/
def Locked (P : Pad A) (q : ℝ) (f : A → B) : Prop :=
  ∀ ⦃g⦄, P.Path g → ∃ r ≤ q, ∀ t ∈ delta, ExactPrice r (f (g t))

namespace Locked
variable {f f' : A → B}

theorem exactPrice (h : ∀ a ∈ P.s, ExactPrice q (f a)) : P.Locked q f :=
  fun _ hg => ⟨_,le_rfl,fun _ ht => h _ (hg.maps ht)⟩

theorem low (h : P.Locked q f) {a} (ha : a ∈ P.s) : Low q (f a) :=
  let ⟨_,l,k⟩ := h (.const ha)
  (k _ zero_mem_delta).low.mono l

theorem mono (h : P.Locked p f) (k : p ≤ q) : P.Locked q f :=
  fun _ hg =>
    let ⟨_,l,j⟩ := h hg
    ⟨_,l.trans k,j⟩

theorem restrict (h : P.Locked q f) (k : P' ≤ P) : P'.Locked q f :=
  fun _ hg => h (k hg)

theorem comp {g} (h : P.Locked q f) (k : Q.Map P g) :
    Q.Locked q (fun b => f (g b)) :=
  fun _ hi => h (k.path hi)

section
variable [AddCommGroup B] [PriceGroup B]

theorem ne (h : P.Locked q f) {a} (ha : a ∈ P.s) : f a ≠ 0 :=
  (h.low ha).ne_zero

theorem perturb (h : P.Locked q f) (k : ∀ a ∈ P.s, High q (f' a - f a)) :
    P.Locked q f' := by
  intro g hg
  obtain ⟨r,l,j⟩ := h hg
  refine ⟨_,l,fun _ ht => ?_⟩
  simpa only [add_sub_cancel] using (j _ ht).add ((k _ (hg.maps ht)).mono l)

end

theorem mul [Field B] [PriceGroup B] [PriceMul B] [PriceInv B]
    (h : P.Locked p f) (k : P.Locked q f') :
    P.Locked (p+q) (fun a => f a * f' a) := by
  intro g hg
  obtain ⟨_,l,e⟩ := h hg
  obtain ⟨_,m,d⟩ := k hg
  exact ⟨_, add_le_add l m, fun _ ht => (e _ ht).mul (d _ ht)⟩

end Locked
end Pad
end Denom

section Lock
variable {f : A → B}

theorem Fringe.locked (h : Fringe P p f) (k : ∀ a ∈ P.s, Low p (f a)) :
    P.Locked p f :=
  .exactPrice fun a ha => ⟨h.price ha,k a ha⟩

variable [AddCommGroup B] [Module K B] [Cart B]

theorem Pad.locked_of_sub [ArcTheory]
    (h : ∀ ⦃g⦄, P.Path g → Arc (fun t => f (g t)))
    (k : ∀ ⦃g⦄, P.Path g → ∃ r ≤ q, Low r (f (g 0)) ∧
      ∀ t ∈ delta, Price r (f (g t) - f (g 0))) :
    P.Locked q f := by
  intro g hg
  obtain ⟨r,l,a,d⟩ := k hg
  obtain ⟨s,e⟩ := exists_exact a.ne_zero
  have m := e.low_iff.mp a
  exact ⟨s,m.trans l,fun _ ht => by
    simpa only [add_sub_cancel] using e.add (((h hg).high_sub_zero d ht).mono m)⟩

end Lock

section Inv

variable [ArcTheory] [Field B] [Module K B] [Cart B]
  [IsScalarTower K B B] [SMulCommClass K B B]
  [PriceOne B] [PriceMul B] [PriceInv B] [Inv B₀] [RepsInv B B₀]
variable {f g : A → B}

namespace Fringe

theorem inv_locked (h : Fringe P p f) (k : P.Locked q f) :
    Fringe P (-q) (fun a => (f a)⁻¹) where
  lift := h.lift.inv fun _ => k.ne
  price ha := (k.low ha).inv
  arc hg :=
    let ⟨_,_,j⟩ := k hg
    (h.arc hg).inv (fun _ ht => (j _ ht).price) (j _ zero_mem_delta).low

theorem inv (h : Fringe P p f) (k : ∀ a ∈ P.s, Low p (f a)) :
    Fringe P (-p) (fun a => (f a)⁻¹) :=
  h.inv_locked (h.locked k)

variable [AddCommGroup B₀] [Module ℝ B₀] [RepsCart B B₀]

theorem div_locked (h : Fringe P p f) (k : Fringe P q g) (j : P.Locked r g) :
    Fringe P (p-r) (fun a => f a / g a) :=
  (h.mul (k.inv_locked j)).congr fun _ _ => (div_eq_mul_inv _ _).symm

theorem div (h : Fringe P p f) (k : Fringe P q g)
    (j : ∀ a ∈ P.s, Low q (g a)) :
    Fringe P (p-q) (fun a => f a / g a) :=
  h.div_locked k (k.locked j)

end Fringe
end Inv

/-! ## Elementary functions -/

section Elem
variable [ElemTheory]

theorem fringe_sin :
    Fringe (Mesh.disc 0 univ).pad 0 K.sin :=
  .mesh LiftsOn.id.sin (fun _ _ => .sin _) (fun _ _ => hol_sin _)

theorem Fringe.sin [ArcTheory] {f : A → K} (h : Fringe P 0 f) :
    Fringe P 0 (fun a => K.sin (f a)) :=
  fringe_sin.comp (h.map_disc (mapsTo_univ ..))

theorem fringe_cos :
    Fringe (Mesh.disc 0 univ).pad 0 K.cos :=
  .mesh LiftsOn.id.cos (fun _ _ => .cos _) (fun _ _ => hol_cos _)

theorem Fringe.cos [ArcTheory] {f : A → K} (h : Fringe P 0 f) :
    Fringe P 0 (fun a => K.cos (f a)) :=
  fringe_cos.comp (h.map_disc (mapsTo_univ ..))

theorem fringe_phase :
    Fringe (Mesh.disc 0 univ).pad 0 KC.phase :=
  .mesh LiftsOn.id.phase (fun _ _ => .phase _) (fun _ _ => hol_phase _)

theorem Fringe.phase [ArcTheory] {f : A → K} (h : Fringe P 0 f) :
    Fringe P 0 (fun a => KC.phase (f a)) :=
  fringe_phase.comp (h.map_disc (mapsTo_univ ..))

theorem fringe_wave :
    Fringe (Mesh.disc 0 univ).pad 0 KC.wave :=
  .mesh LiftsOn.id.wave (fun _ _ => .wave _) (fun _ _ => hol_wave _)

theorem Fringe.wave [ArcTheory] {f : A → K} (h : Fringe P 0 f) :
    Fringe P 0 (fun a => KC.wave (f a)) :=
  fringe_wave.comp (h.map_disc (mapsTo_univ ..))

theorem fringe_flatGlue :
    Fringe (Mesh.disc 0 univ).pad 0 K.flatGlue :=
  .mesh LiftsOn.id.flatGlue (fun _ _ => .flatGlue _) (fun _ _ => hol_flatGlue _)

theorem Fringe.flatGlue [ArcTheory] {f : A → K} (h : Fringe P 0 f) :
    Fringe P 0 (fun a => K.flatGlue (f a)) :=
  fringe_flatGlue.comp (h.map_disc (mapsTo_univ ..))

theorem fringe_smoothTransition :
    Fringe (Mesh.disc 0 univ).pad 0 K.smoothTransition :=
  .mesh LiftsOn.id.smoothTransition (fun _ _ => .smoothTransition _) (fun _ _ => hol_smoothTransition _)

theorem Fringe.smoothTransition [ArcTheory] {f : A → K} (h : Fringe P 0 f) :
    Fringe P 0 (fun a => K.smoothTransition (f a)) :=
  fringe_smoothTransition.comp (h.map_disc (mapsTo_univ ..))

namespace Fringe

theorem sqrt_locked {f : A → K} (h : Fringe P p f) (k : P.Locked q f) :
    Fringe P (p/2) (fun a => K.sqrt (f a)) where
  lift := h.lift.sqrt
  price ha := (h.price ha).sqrt
  arc hg :=
    let ⟨_,_,e⟩ := k hg
    ElemTheory.arc_sqrt (h.arc hg) (e _ zero_mem_delta).low
      (fun _ ht => (e _ ht).price.sub (e _ zero_mem_delta).price)

theorem sqrt {f : A → K} (h : Fringe P p f) (k : ∀ a ∈ P.s, Low p (f a)) :
    Fringe P (p/2) (fun a => K.sqrt (f a)) :=
  h.sqrt_locked (h.locked k)

theorem log_locked {f : A → K} (h : Fringe P p f) (k : P.Locked q f) :
    Fringe P 0 (fun a => K.log (f a)) where
  lift := h.lift.log fun _ => k.ne
  price _ := Price.log _
  arc hg :=
    let ⟨_,_,e⟩ := k hg
    ElemTheory.arc_log (h.arc hg) (e _ zero_mem_delta).low
      (fun _ ht => (e _ ht).price.sub (e _ zero_mem_delta).price)

theorem log {f : A → K} (h : Fringe P p f) (k : ∀ a ∈ P.s, Low p (f a)) :
    Fringe P 0 (fun a => K.log (f a)) :=
  h.log_locked (h.locked k)

theorem norm_locked {f : A → KC} (h : Fringe P p f) (k : P.Locked q f) :
    Fringe P p (fun a => KC.abs (f a)) where
  lift := h.lift.norm
  price ha := (h.price ha).norm
  arc hg :=
    let ⟨_,_,e⟩ := k hg
    ElemTheory.arc_norm (h.arc hg) (e _ zero_mem_delta).low
      (fun _ ht => (e _ ht).price.sub (e _ zero_mem_delta).price)

theorem norm {f : A → KC} (h : Fringe P p f) (k : ∀ a ∈ P.s, Low p (f a)) :
    Fringe P p (fun a => KC.abs (f a)) :=
  h.norm_locked (h.locked k)

end Fringe
end Elem

/-! ## Matrices -/

section Matrices

variable {l m n o : Type} {T : Set A}
variable {a : A → Matrix l m B} {b : A → Matrix m n B} {c : A → Matrix m m B}
variable {u v : A → m → B}

section

theorem Fringe.row (h : Fringe P p a) (i : l) :
    Fringe P p (fun x => a x i) :=
  .pi fun j => h.entry i j

theorem Fringe.col (h : Fringe P p a) (j : m) :
    Fringe P p (fun x i => a x i j) :=
  .pi fun i => h.entry i j

theorem Fringe.transpose (h : Fringe P p a) :
    Fringe P p (fun x => (a x).transpose) :=
  .matrix fun i j => h.entry j i

theorem Fringe.diag (h : Fringe P p c) :
    Fringe P p (fun x => (c x).diag) :=
  .pi fun i => h.entry i i

theorem Fringe.submatrix (h : Fringe P p a) (r : n → l) (s : o → m) :
    Fringe P p (fun x => (a x).submatrix r s) :=
  .matrix fun i j => h.entry (r i) (s j)

variable [Zero B]

theorem Hem.row (h : Hem P T p a) (i : l) :
    Hem P T p (fun x => a x i) :=
  .pi fun j => h.entry i j

theorem Hem.col (h : Hem P T p a) (j : m) :
    Hem P T p (fun x i => a x i j) :=
  .pi fun i => h.entry i j

theorem Hem.transpose (h : Hem P T p a) :
    Hem P T p (fun x => (a x).transpose) :=
  .matrix fun i j => h.entry j i

theorem Hem.diag (h : Hem P T p c) :
    Hem P T p (fun x => (c x).diag) :=
  .pi fun i => h.entry i i

theorem Hem.submatrix (h : Hem P T p a) (r : n → l) (s : o → m) :
    Hem P T p (fun x => (a x).submatrix r s) :=
  .matrix fun i j => h.entry (r i) (s j)

end

section
variable [AddCommGroup B] [Module K B] [Cart B]
  [AddCommGroup B₀] [RepsGroup B B₀] [Fintype m]

theorem Fringe.trace (h : Fringe P p c) :
    Fringe P p (fun x => (c x).trace) :=
  .sum fun i _ => h.entry i i

theorem Hem.trace (h : Hem P T p c) :
    Hem P T p (fun x => (c x).trace) :=
  .sum fun i _ => h.entry i i

end

section
variable [Ring B] [Module K B] [Cart B] [IsScalarTower K B B]
  [SMulCommClass K B B] [PriceMul B]
  [AddCommGroup B₀] [Module ℝ B₀] [RepsCart B B₀]
variable {w : A → n → B}

theorem Fringe.vecMulVec (h : Fringe P p u) (k : Fringe P q w) :
    Fringe P (p+q) (fun x => Matrix.vecMulVec (u x) (w x)) :=
  .matrix fun i j => (h.apply i).mul (k.apply j)

theorem Hem.vecMulVec_cut (h : Hem P T p u) (k : Fringe (P.cut T) q w)
    (hs : P.Still T) :
    Hem P T (p+q) (fun x => Matrix.vecMulVec (u x) (w x)) :=
  .matrix fun i j => (h.apply i).mul_cut (k.apply j) hs

theorem Fringe.vecMulVec_cut (h : Fringe (P.cut T) p u) (k : Hem P T q w)
    (hs : P.Still T) :
    Hem P T (p+q) (fun x => Matrix.vecMulVec (u x) (w x)) :=
  .matrix fun i j => (h.apply i).mul_cut (k.apply j) hs

variable [Fintype m]

theorem Fringe.dot (h : Fringe P p u) (k : Fringe P q v) :
    Fringe P (p+q) (fun x => u x ⬝ᵥ v x) :=
  .sum fun i _ => (h.apply i).mul (k.apply i)

theorem Hem.dot_cut (h : Hem P T p u) (k : Fringe (P.cut T) q v)
    (hs : P.Still T) :
    Hem P T (p+q) (fun x => u x ⬝ᵥ v x) :=
  .sum fun i _ => (h.apply i).mul_cut (k.apply i) hs

theorem Fringe.dot_cut (h : Fringe (P.cut T) p u) (k : Hem P T q v)
    (hs : P.Still T) :
    Hem P T (p+q) (fun x => u x ⬝ᵥ v x) :=
  .sum fun i _ => (h.apply i).mul_cut (k.apply i) hs

theorem Fringe.mulVec (h : Fringe P p a) (k : Fringe P q u) :
    Fringe P (p+q) (fun x => (a x).mulVec (u x)) :=
  .pi fun i => (h.row i).dot k

theorem Hem.mulVec_cut (h : Hem P T p a) (k : Fringe (P.cut T) q u)
    (hs : P.Still T) :
    Hem P T (p+q) (fun x => (a x).mulVec (u x)) :=
  .pi fun i => (h.row i).dot_cut k hs

theorem Fringe.mulVec_cut (h : Fringe (P.cut T) p a) (k : Hem P T q u)
    (hs : P.Still T) :
    Hem P T (p+q) (fun x => (a x).mulVec (u x)) :=
  .pi fun i => (h.row i).dot_cut k hs

theorem Fringe.vecMul (h : Fringe P p u) (k : Fringe P q b) :
    Fringe P (p+q) (fun x => Matrix.vecMul (u x) (b x)) :=
  .pi fun j => h.dot (k.col j)

theorem Hem.vecMul_cut (h : Hem P T p u) (k : Fringe (P.cut T) q b)
    (hs : P.Still T) :
    Hem P T (p+q) (fun x => Matrix.vecMul (u x) (b x)) :=
  .pi fun j => h.dot_cut (k.col j) hs

theorem Fringe.vecMul_cut (h : Fringe (P.cut T) p u) (k : Hem P T q b)
    (hs : P.Still T) :
    Hem P T (p+q) (fun x => Matrix.vecMul (u x) (b x)) :=
  .pi fun j => h.dot_cut (k.col j) hs

theorem Fringe.matMul (h : Fringe P p a) (k : Fringe P q b) :
    Fringe P (p+q) (fun x => a x * b x) :=
  .matrix fun i j => (h.row i).dot (k.col j)

theorem Hem.matMul_cut (h : Hem P T p a) (k : Fringe (P.cut T) q b)
    (hs : P.Still T) :
    Hem P T (p+q) (fun x => a x * b x) :=
  .matrix fun i j => (h.row i).dot_cut (k.col j) hs

theorem Fringe.matMul_cut (h : Fringe (P.cut T) p a) (k : Hem P T q b)
    (hs : P.Still T) :
    Hem P T (p+q) (fun x => a x * b x) :=
  .matrix fun i j => (h.row i).dot_cut (k.col j) hs

end

section
omit [Zoom] [Arcs B]
variable [Fintype m] [DecidableEq m] {D : Matrix m m B}

theorem price_det [CommRing B] [PriceGroup B] [PriceMul B] [PriceOne B]
    (h : Price p D) : Price (Fintype.card m * p) D.det := by
  rw [Matrix.det_apply']
  exact .sum fun _ _ => ((Price.intCast _).mul (.prod (P := fun _ => p) (fun i _ => h _ i))).mono
    (by simp)

theorem low_det_of_inv [Field B] [PriceGroup B] [PriceMul B] [PriceOne B]
    (hn : D.det ≠ 0) (h : Price 0 D⁻¹) : Low 0 D.det := by
  have d := price_det h
  rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv, mul_zero] at d
  simpa only [neg_zero, inv_inv] using d.inv (inv_ne_zero hn)

end

namespace Fringe

variable [AddCommGroup B₀] [Module ℝ B₀]

section Determinant
variable [CommRing B] [Module K B] [Cart B] [RepsCart B B₀]
  [IsScalarTower K B B] [PriceMul B] [PriceOne B]

theorem prod {ι : Type*} {s : Finset ι} {f : A → ι → B} {w : ι → ℝ}
    (h : ∀ i ∈ s, Fringe P (w i) (fun a => f a i)) :
    Fringe P (∑ i ∈ s, w i) (fun a => ∏ i ∈ s, f a i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.sum_empty]
    exact .const .one
  | insert i s hi ih =>
    simp only [Finset.prod_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).mul
      (ih fun j hj => h _ (Finset.mem_insert_of_mem hj))

variable [Fintype m] [DecidableEq m] {w : m → ℝ}

theorem det_cols (h : ∀ i j, Fringe P (w j) (fun a => c a i j)) :
    Fringe P (∑ j, w j) (fun a => (c a).det) := by
  simp only [Matrix.det_apply']
  exact .sum fun _ _ => ((const (.intCast _)).mul (.prod fun j _ => h _ j)).mono
    (le_of_eq (zero_add _).symm)

theorem det_rows (h : ∀ i j, Fringe P (w i) (fun a => c a i j)) :
    Fringe P (∑ i, w i) (fun a => (c a).det) :=
  (det_cols (c := fun a => (c a).transpose) (fun i j => h j i)).congr
    fun _ _ => Matrix.det_transpose _

theorem det (h : Fringe P p c) :
    Fringe P (Fintype.card m * p) (fun a => (c a).det) :=
  (det_rows (w := fun _ => p) h.entry).mono (by simp)

theorem adjugate_rows (h : ∀ i j, Fringe P (w i) (fun a => c a i j)) (i j : m) :
    Fringe P ((∑ k, w k) - w j) (fun a => (c a).adjugate i j) := by
  simp only [Matrix.adjugate_apply]
  have e : (∑ k, w k) - w j = ∑ k, (w k - (if k = j then w j else 0)) := by
    simp [Finset.sum_sub_distrib]
  rw [e]
  apply det_rows
  intro k l
  simp only [Matrix.updateRow_apply]
  by_cases hk : k = j
  · by_cases hl : l = i
    · simp only [hk, ↓reduceIte, sub_self, hl, Pi.single_eq_same]
      exact .const .one
    · simp only [hk, ↓reduceIte, sub_self, Pi.single_eq_of_ne hl]
      exact .zero
  · simp only [ite_eq_right hk, sub_zero]
    exact h k l

theorem adjugate (h : Fringe P p c) :
    Fringe P (Fintype.card m * p - p) (fun a => (c a).adjugate) :=
  .matrix fun i j => (adjugate_rows (w := fun _ => p) h.entry i j).mono (by simp)

end Determinant

variable [ArcTheory] [Field B] [Module K B] [Cart B] [RepsCart B B₀]
  [IsScalarTower K B B] [PriceMul B] [PriceInv B] [PriceOne B]
  [Inv B₀] [RepsInv B B₀]
  [Fintype m] [DecidableEq m]

theorem invMatrix_rows {w : m → ℝ}
    (h : ∀ i j, Fringe P (w i) (fun a => c a i j))
    (k : P.Locked q (fun a => (c a).det)) (i j : m) :
    Fringe P ((∑ l, w l) - w j - q) (fun a => (c a)⁻¹ i j) := by
  rw [sub_eq_add_neg _ q, add_comm]
  refine (((det_rows h).inv_locked k).mul (adjugate_rows h i j)).congr fun a _ => ?_
  rw [Matrix.inv_def, Ring.inverse_eq_inv]
  rfl

theorem invMatrix_locked (h : Fringe P p c) (k : P.Locked q (fun a => (c a).det)) :
    Fringe P (Fintype.card m * p - p - q) (fun a => (c a)⁻¹) :=
  .matrix fun i j => (invMatrix_rows (w := fun _ => p) h.entry k i j).mono (by simp)

theorem invMatrix_scaled (h : Fringe P p c)
    (k : ∀ a ∈ P.s, Low (Fintype.card m * p) (c a).det) :
    Fringe P (-p) (fun a => (c a)⁻¹) :=
  (h.invMatrix_locked (h.det.locked k)).mono (by rw [sub_right_comm, sub_self, zero_sub])

theorem invMatrix (h : Fringe P 0 c)
    (k : ∀ a ∈ P.s, Low 0 (c a).det) :
    Fringe P 0 (fun a => (c a)⁻¹) := by
  simpa only [neg_zero] using h.invMatrix_scaled (by rw [mul_zero]; exact k)

theorem invMatrix_of_inv (h : Fringe P 0 c)
    (hn : ∀ a ∈ P.s, (c a).det ≠ 0) (k : ∀ a ∈ P.s, Price 0 (c a)⁻¹) :
    Fringe P 0 (fun a => (c a)⁻¹) :=
  h.invMatrix fun a ha => low_det_of_inv (hn a ha) (k a ha)

end Fringe
end Matrices

/-! ## Integration -/

section Integration

variable [IntegrationTheory]
variable [AddCommGroup B] [Module K B] [Cart B]
  [AddCommGroup B₀] [Module ℝ B₀] [RepsCart B B₀] {μ : MeasureZ C}

theorem Fringe.difZ_integral [μ.Finite] {f : X × C → B}
    (h : Fringe (M.pad.prod (.loose μ.set)) p f)
    (c : M.Cozy) {x : X} (hx : x ∈ M.s) (v : X) :
    difZ (fun y => ∫ᶻ a, f (y,a) ∂μ) x v =
      ∫ᶻ a, difZ (fun y => f (y,a)) x v ∂μ :=
  (hasDifZ_integralZ_finite_hol
    (fun _ ha => (h.fixRight ha).hol c hx)
    (fun _ hy => (h.fixLeft (c.sub hx hy)).lift)
    ⟨_,c.disc hx⟩ v).difZ

variable [GenericTheory]

/-- Fixed finite measure; the integrand needn't be analytic in the
integration variable (`loose`). -/
theorem Fringe.integral [μ.Finite] {f : A × C → B}
    (h : Fringe (P.prod (.loose μ.set)) p f)
    (m : Price q μ.mass) :
    Fringe P (q+p) (fun a => ∫ᶻ c, f (a,c) ∂μ) where
  lift := LiftsOn.integralZ_finite h.lift
  price ha := price_integralZ_finite m (h.fixLeft ha).lift
    (fun _ hc => h.price ⟨ha,hc⟩)
  arc hg := arc_integralZ_finite
    (fun _ hc => (h.fixRight hc).arc hg)
    (fun _ ht => (h.fixLeft (hg.maps ht)).lift)

theorem Hem.integral [μ.Finite] {f : A × C → B} {T : Set A}
    (h : Hem (P.prod (.loose μ.set)) (Prod.fst ⁻¹' T) p f)
    (m : Price q μ.mass) :
    Hem P T (q+p) (fun a => ∫ᶻ c, f (a,c) ∂μ) :=
  ⟨h.toFringe.integral m, fun ha hn =>
    (integralZ_congr (fun _ hc => h.vanish ⟨ha,hc⟩ hn)).trans (integralZ_zero _)⟩

theorem Fringe.integral_of_sections [μ.Finite] {f : A → C → B}
    (m : Price q μ.mass)
    (l : LiftsOn (Function.uncurry f) (P.s ×ˢ μ.set))
    (h : ∀ c ∈ μ.set, Fringe P p (fun a => f a c)) :
    Fringe P (q+p) (fun a => integralZ μ (f a)) :=
  Fringe.integral (f := Function.uncurry f)
    ⟨l, fun ha => (h _ ha.2).price ha.1, fun hg =>
      ((h _ hg.snd.zero).arc hg.fst).congr (fun _ ht => congrArg (f _) (hg.snd.plot _ ht).symm)⟩ m

variable [AddCommGroup X₀] [Module ℝ X₀] [RepsCart X X₀]

theorem Fringe.integral_unit {f : A × X → B}
    (h : Fringe (P.prod (.loose unitZ.set)) p f) :
    Fringe P p (fun a => ∫ᶻ x, f (a,x) ∂unitZ) :=
  (h.integral (by rw [unitZ_mass]; exact .one)).mono (zero_add _).ge

end Integration

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G
