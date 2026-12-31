module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Pod.Palette
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Pod.Ground
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Pod.Shared
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.FieldAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Algebra
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.XPay

/-!
# Jet calculus for the raw solver

**Part 1. Changing a raw metric**

Two tools for comparing spectral recipes on two inputs, in
the raw junction solve (ADS jbelt).

1. Diagonal derivative, dressed to an ordinary derivative.
   In a change at one grade, the fringe survives unchanged.
   Thus we can apply formal-series EE top difference and
   recover the dressed linearized density in that grade
   (`Drive.delta_den`). As preliminaries we also calculate
   degree zero and check EE conditions in
   `Drive.make_manifest`.
2. Screen: spectrum-local and region-local comparison, not requiring
   subtraction. Allows restricting ink, and degrees in
   a down-set, on a given region. A masking factor also lets
   us propagate vanishing of the waves outside the core.
   Consequences for the inductive step with the support
   described by `Engine.Cut`.

**Part 2. Raw jet estimates**

The two basic assertions about the station data, independent
of the nonlinear recurrence:

* `CargoTheory`: in particular, width through the derivative's
  off-diagonal inputs (fringe), and the price (`Wears`) of their
  effect relative to actual dressed derivatives.
* `panel`: the pricing toolkit of `Palette.Panel` for one cell's
  inputs (including the station jet). It gives Lip comparison and
  the cheaper price when measuring in the core.

We use the same calculation for both. Control shifts and grading of
the fringe, the two-fold iterate being the deepest inspection.
To isolate the effect of off-diagonal inputs (including in that
iterate), one may simply blank out the current grade: the
change rule of `Diagonal` says the result is exactly the
discrepancy between station and literal derivatives.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Pod

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

/-! ## Part 1. Changing a raw metric -/

section

open ZoomCalc
open scoped ZoomCalc.Tablet FastAdd ComplexConjugate

variable [Zoom] [Request] [Design] [Forecast]

variable {σ : Type} [Finite σ] {s : Stage} {b : Book}

omit [Request] [Design] [Forecast] in
theorem half_double {F : Type} [AddCommMonoid F] [Module KC F] (x : F) :
    (EE.half : KC) • (x + x) = x := by
  rw [← two_smul KC, smul_smul, EE.half_mul_two, one_smul]

theorem t_single (s : Stage) (j : Fin 4) :
    s.frame.t (Pi.single j 1) = dt s j := by
  change s.α * s.ct * Pi.single (M := fun _ => K) j 1 0 +
    s.τ * Pi.single (M := fun _ => K) j 1 3 = _
  unfold dt
  rw [Pi.single_apply, Pi.single_apply]
  split
  · subst j
    simp
  split
  · subst j
    simp
  · rename_i h h'
    rw [ite_eq_right (Ne.symm h), ite_eq_right (Ne.symm h'), mul_zero, mul_zero, add_zero]

def flutter (s : Stage) (δ : K) (X : K4) := KC.phase (δ * s.frame.t X)

theorem flutter_cancel (s : Stage) (δ X) :
    flutter s (-δ) X * flutter s δ X = 1 := by
  unfold flutter
  rw [← KC.phase_add, neg_mul, neg_add_cancel, KC.phase_zero]

theorem D_flutter [ArcTheory] [ElemTheory] (s : Stage) (δ X j) :
    Cal.D j (flutter s δ) X = flutter s δ X * KC.I * (δ * (dt s j : KC)) := by
  rw [Cal.D_zoom]
  have h := (HolAt.id (x := X)).linear (δ • s.frame.tLin)
  have e := (h.hasDifZ (Pi.single j 1)).phase.difZ
  rw [HolAt.id.difZ_linear, difZ_id] at e
  change difZ (flutter s δ) X (Pi.single j 1) =
    flutter s δ X * KC.I * ↑(δ * s.frame.t (Pi.single j 1)) at e
  rw [e, t_single]
  congr 1
  simp

theorem flutter_holAt [ElemTheory] (s : Stage) (δ X) : HolAt (flutter s δ) X :=
  (s.frame.reg_phase δ).holAt X

namespace Drive

variable (R : Drive s b) (d : Degree σ) (m : Ink b.Wave) (i : Beat)
section

variable {f g : K4 → KC} {X : K4}

theorem diagonal_zero (j) :
    R.diagonal j d m i 0 = 0 := by
  funext X
  change Cal.D j (fun _ : K4 => (0 : KC)) X + _ * (_ * (0 : KC)) = 0
  rw [Cal.D_zoom, difZ_const, mul_zero, mul_zero, add_zero]

variable [ArcTheory]

theorem diagonal_holAt (hf : HolAt f X) (j) : HolAt (R.diagonal j d m i f) X :=
  (hf.holAt_difZ_const _).add ((HolAt.const _).mul ((HolAt.const _).mul hf))

theorem diagonal_sub (hf : ∀ X, HolAt f X) (hg : ∀ X, HolAt g X) (j) :
    R.diagonal j d m i (f - g) =
      R.diagonal j d m i f - R.diagonal j d m i g := by
  funext X
  unfold diagonal
  rw [Pi.sub_apply, Pi.sub_apply, Cal.D_zoom, Cal.D_zoom, Cal.D_zoom,
      Pi.sub_def, (hf X).difZ_sub (hg X), mul_sub, mul_sub]
  exact sub_add_sub_comm ..

variable [ElemTheory]

theorem D_mul_flutter (hf : ∀ X, HolAt f X) (j) :
    Cal.D j (flutter s (R.damp (lens s d) m i) * f) =
    flutter s (R.damp (lens s d) m i) * R.diagonal j d m i f := by
  funext X
  rw [Cal.D_zoom, Pi.mul_apply, Pi.mul_def, (flutter_holAt ..).difZ_mul (hf X)]
  rw [← Cal.D_zoom, D_flutter, ← Cal.D_zoom]
  unfold diagonal
  rw [mul_add, add_comm]
  congr 1
  ac_rfl

theorem diagonal_eq (hf : ∀ X, HolAt f X) (j) :
    R.diagonal j d m i f =
    flutter s (-R.damp (lens s d) m i) *
      Cal.D j (flutter s (R.damp (lens s d) m i) * f) := by
  rw [R.D_mul_flutter d m i hf]
  funext X
  rw [Pi.mul_apply, Pi.mul_apply, ← mul_assoc, flutter_cancel, one_mul]

theorem diagonal_diagonal_eq (hf : ∀ X, HolAt f X) (j k) :
    R.diagonal j d m i (R.diagonal k d m i f) =
    flutter s (-R.damp (lens s d) m i) *
      Cal.D j (Cal.D k (flutter s (R.damp (lens s d) m i) * f)) := by
  rw [R.diagonal_eq d m i (fun X => R.diagonal_holAt d m i (hf X) k),
      R.D_mul_flutter d m i hf]

theorem diagonal_comm (hf : ∀ X, HolAt f X) (j k) :
    R.diagonal j d m i (R.diagonal k d m i f) =
    R.diagonal k d m i (R.diagonal j d m i f) := by
  rw [R.diagonal_diagonal_eq d m i hf, R.diagonal_diagonal_eq d m i hf]
  congr 1
  funext X
  exact ((flutter_holAt ..).mul (hf X)).difZ_comm _ _

end

variable {f g : Wick σ b}

theorem D_slot (j) (f : Wick σ b) :
    R.D j f d m i =
      R.diagonal j d m i (f d m i) + (dt s j * KC.I) • R.fringe f d m i := rfl

theorem DD_slot (j k) (f : Wick σ b) :
    R.DD j k f d m i = (EE.half : KC) •
      (R.D j (R.D k f) d m i + R.D k (R.D j f) d m i) := rfl

section

variable [ArcTheory]
variable (h : ∀ k < d, f k m = g k m)
variable (hf : ∀ X, HolAt (f d m i) X) (hg : ∀ X, HolAt (g d m i) X)
include h hf hg

theorem D_top (j) :
    R.D j f d m i - R.D j g d m i =
    R.diagonal j d m i (f d m i - g d m i) := by
  rw [R.D_slot, R.D_slot, R.diagonal_sub d m i hf hg,
    R.fringe_congr d m h, add_sub_add_right_eq_sub]

theorem DD_top [ElemTheory]
    (df : ∀ j X, HolAt (R.D j f d m i) X)
    (dg : ∀ j X, HolAt (R.D j g d m i) X) (j k) :
    R.DD j k f d m i - R.DD j k g d m i =
    R.diagonal j d m i (R.diagonal k d m i (f d m i - g d m i)) := by
  have aux (u v) :
      R.D u (R.D v f) d m i - R.D u (R.D v g) d m i =
      R.diagonal u d m i (R.diagonal v d m i (f d m i - g d m i)) := by
    rw [R.D_top d m i _ (df v) (dg v), R.D_top d m i h hf hg]
    exact fun n hn => R.D_congr n m v fun l hl => h l (hl.trans_lt hn)
  have sub (X) : HolAt (f d m i - g d m i) X := (hf X).sub (hg X)
  rw [R.DD_slot, R.DD_slot, ← smul_sub, add_sub_add_comm,
    aux j k, aux k j, R.diagonal_comm d m i sub k j, half_double]

end

end Drive

/-! ### Degree zero -/

theorem Prism.Valid.damp_empty [PrismTheory] {π : Prism s b}
    (h : π.Valid) (L) : π.damp L 0 0 = 0 := by
  apply neg_eq_self.mp
  simpa only [neg_zero, Ink.flip, Multiset.map_zero] using (h.laws.damp_flip L 0 0).symm

structure Rooted (f : Wick σ b) (φ : K4 → KC) : Prop where
  slot : f 0 0 0 = φ
  gap {m i} : ¬(m = 0 ∧ i = 0) → f 0 m i = 0

namespace Rooted

variable {f : Wick σ b} {φ : K4 → KC}

omit [Request] [Design] [Forecast] [Finite σ] in
theorem unit (φ : K4 → KC) : Rooted (Pod.unit (σ := σ) b φ) φ where
  slot := ite_eq_left ⟨rfl, rfl, rfl⟩
  gap ne := ite_eq_right fun h => ne h.2

theorem send [RecipeTheory] (hs : s.Valid) (h : Rooted f φ) {r w e}
    (p : Paint s r w e f) (X α) : send s f 0 α X = φ X := by
  have F : Lifts φ := h.slot ▸ (p 0 (by simp)).uniform 0 0 |>.lifts
  have E : f 0 = ground b φ := by
    funext m i
    rw [ground]
    split
    · subst m
      rw [dc]
      split
      · subst i; exact h.slot
      · rename_i ne; exact h.gap (fun a => ne a.2)
    · rename_i ne; exact h.gap (fun a => ne a.1)
  change spool s b (f 0) α X = _
  rw [E, (RecipeTheory.ground hs F b).2]

variable {R : Drive s b} [PrismTheory]

theorem D (h : Rooted f φ) (v : R.toPrism.Valid) (j) :
    Rooted (R.D j f) (Cal.D j φ) where
  slot := by
    rw [R.D_slot, h.slot, R.fringe_zero]
    rw [Pi.zero_apply, Pi.zero_apply, smul_zero, add_zero]
    funext X
    rw [Drive.diagonal, v.damp_empty]
    simp
  gap ne := by rw [R.D_slot, h.gap ne, R.diagonal_zero, R.fringe_zero]; simp

theorem DD [ArcTheory] (h : Rooted f φ) (v : R.toPrism.Valid) (hf : ∀ X, HolAt (f 0 0 0) X)
    (j k) : Rooted (R.DD j k f) (Cal.D j (Cal.D k φ)) where
  slot := by
    have e : Cal.D k (Cal.D j φ) = Cal.D j (Cal.D k φ) := by
      rw [← h.slot]; funext X; exact (hf X).difZ_comm _ _
    rw [R.DD_slot, ((h.D v k).D v j).slot, ((h.D v j).D v k).slot, e, half_double]
  gap ne := by
    rw [R.DD_slot, ((h.D v k).D v j).gap ne, ((h.D v j).D v k).gap ne, add_zero, smul_zero]

end Rooted

omit [Zoom] [Request] [Design] [Forecast] in
theorem MJ.same_entries {V : Type} {v w : MJ V} (h : v.Pairs Eq w) : v = w := by
  have A : v.g = w.g := Matrix.ext h.g
  have B : v.dg = w.dg := funext fun i => Matrix.ext (h.dg i)
  have C : v.ddg = w.ddg := funext fun i => funext fun j => Matrix.ext (h.ddg i j)
  exact congr (congrArg₂ MJ.mk A B) C

omit [Zoom] [Request] [Design] [Forecast] in
theorem Sheet.same_entries {V : Type} {x y : Sheet V} (h : x.Pairs Eq y) : x = y := by
  exact congr (congr (congrArg₂ Sheet.mk (MJ.same_entries h.toPairs) h.di) h.base) h.lam

namespace Drive

variable {R : Drive s b} {e : ℤˣ} {w : ℝ} {g : Shelf σ b MF}

omit [Finite σ] in
theorem rooted (H : g 0 = R.constant e (0 : Degree σ)) (a b') :
    Rooted (cord g a b') (fun X => R.pen.gc X a b') where
  slot := by
    funext X
    change g 0 0 0 X a b' = _
    rw [H, constant, unit, ite_eq_left ⟨rfl, rfl, rfl⟩]
  gap {m i} ne := by
    funext X
    change g 0 m i X a b' = 0
    rw [H, constant, unit, ite_eq_right fun h => ne h.2]
    rfl

theorem station_root [RecipeTheory] [PrismTheory] [ArcTheory]
    (v : R.toPrism.Valid) (H : g 0 = R.constant e (0 : Degree σ))
    (p : (R.slate g).Every (Paint s R.row w e)) (X α) :
    (R.station g).map (fun x => x 0 α X) = spotBase R.pen X :=
  Sheet.same_entries {
    di := (Rooted.unit _).send v.stage p.di X α
    base := (Rooted.unit _).send v.stage p.base X α
    lam := (Rooted.unit _).send v.stage p.lam X α
    g i j := (rooted H i j).send v.stage (p.g i j) X α
    dg k i j := ((rooted H i j).D v k).send v.stage (p.dg k i j) X α
    ddg k l i j := ((rooted H i j).DD v
      ((p.g i j 0 (by simp)).uniform 0 0).holAt k l).send v.stage (p.ddg k l i j) X α }

end Drive

/-! ### Quality of the station head -/

namespace Sheet

omit [Zoom] [Request] [Design] [Forecast] in
theorem Good.det_unit {R : Type} [CommRing R] {a : Sheet (Series σ R)}
    (h : a.Good) : IsUnit a.g.det :=
  Matrix.isUnit_det_of_left_inverse (Series.invM_mul h)

omit [Request] [Design] [Forecast] in
theorem good_of_samples {a : Sheet (Roll σ)}
    (h : ∀ X α, let z := a.map (fun f => f 0 α X); z.di * z.g.det = 1) : a.Good := by
  apply good_of_head rfl
  funext α X
  change (a.di 0 α X) * sample X α ((a.map (fun f => f 0)).g.det) = 1
  rw [RingHom.map_det]
  exact h X α

end Sheet

structure Sheet.Start (z : Sheet KC) : Prop where
  metric : EE.IsMetric z.g
  inverse : z.di * z.g.det = 1
  volume : IsUnit z.base

omit [Request] [Design] [Forecast] in
theorem spot_start [ProfileTheory] {G : Rest} (h : G.Valid) (X) : (spotBase G X).Start where
  metric := ⟨h.fieldLive.sym_gc X, (h.fieldLive.metricAt_c X).det_ne.isUnit⟩
  inverse := inv_mul_cancel₀ (h.fieldLive.metricAt_c X).det_ne
  volume := (h.fieldLive.mu_ne_zero X).isUnit

namespace Sheet

/-- Lower-order agreement and fixed parameters. -/
structure Common (d : Degree σ) (a a' : Sheet (Wick σ b)) : Prop where
  lam : a.lam = a'.lam
  di : a.di = a'.di
  base : a.base = a'.base
  agree (k) : k < d → a.toMJ.Pairs (fun f f' => f k = f' k) a'.toMJ

theorem Common.step {a a' : Sheet (Wick σ b)} {d} {z : Sheet KC} {X α}
    (h : Common d a a')
    (head : (a.encode s).map (fun f => f 0 α X) = z) (valid : z.Start) :
    Step d z ((a.encode s).atDials X α) ((a'.encode s).atDials X α) where
  metric := valid.metric
  inverse := valid.inverse
  volume := valid.volume
  head := head
  lam := congrArg (Series.mapRing (sample X α)) (congrArg (send s) h.lam)
  di := congrArg (Series.mapRing (sample X α)) (congrArg (send s) h.di)
  base := congrArg (Series.mapRing (sample X α)) (congrArg (send s) h.base)
  agree {k} lt := by
    have e {f g} (hf : f = g) := congrArg (fun r => spool s b r α X) hf
    have l := h.agree k lt
    exact same_entries {
      g i j := e (l.g i j)
      dg r i j := e (l.dg r i j)
      ddg r t i j := e (l.ddg r t i j)
      di := e (congrFun h.di k)
      base := e (congrFun h.base k)
      lam := e (congrFun h.lam k) }

variable [RecipeTheory]
variable {a a' : Sheet (Wick σ b)} {d : Degree σ}
variable (hs : s.Valid) (hd : d.size ≤ s.shelves)
variable (m : Ink b.Wave) (i : Beat) (X : K4)
include hs hd

theorem hear_send (x : Matrix (Fin 4) (Fin 4) (Wick σ b))
    (h : ∀ r k, ReadyToShip s (x r k)) :
    hear s b d m i X (x.map (send s)) = x.map (fun f => f d m i X) := by
  refine Matrix.ext fun r k => ?_
  exact congrArg (fun F => F m i X) ((h r k).read hs hd)

theorem Common.delta_density
    (h : Common d a a') (v : a.Stamped s) (v' : a'.Stamped s) (nz : d ≠ 0)
    {z : Sheet KC} (head : ∀ α, (a.encode s).map (fun f => f 0 α X) = z)
    (valid : z.Start) :
    let u := a.readJet d m i X
    let u' := a'.readJet d m i X
    hear s b d m i X (a.encode s).density - hear s b d m i X (a'.encode s).density =
    z.lin (u.g - u'.g)
      (fun j => u.dg j - u'.dg j)
      (fun j k => u.ddg j k - u'.ddg j k) := by
  dsimp only
  rw [density_eq, density_eq, monitor_change s b d m i X _ _ z nz
    (fun α => h.step (head α) valid)]
  congr 1
  · exact congrArg₂ (· - ·) (hear_send hs hd m i X _ v.g) (hear_send hs hd m i X _ v'.g)
  · funext j
    exact congrArg₂ (· - ·) (hear_send hs hd m i X _ (v.dg j))
      (hear_send hs hd m i X _ (v'.dg j))
  · funext j k
    exact congrArg₂ (· - ·) (hear_send hs hd m i X _ (v.ddg j k))
      (hear_send hs hd m i X _ (v'.ddg j k))

end Sheet

namespace Drive

variable {R : Drive s b} {g g' : Shelf σ b MF} {d : Degree σ}

omit [Request] [Design] [Forecast] [Finite σ] in
theorem cord_agree (low : ∀ k < d, g k = g' k) (a j) {k} (hk : k < d) :
    cord g a j k = cord g' a j k :=
  congrArg (fun z m i X => z m i X a j) (low k hk)

theorem common (low : ∀ k < d, g k = g' k) :
    Sheet.Common d (R.slate g) (R.slate g') where
  lam := rfl
  di := rfl
  base := rfl
  agree k hk := {
    g a j := cord_agree low a j hk
    dg l a j := funext fun m => R.D_congr k m l
      fun _ hw => congrFun (cord_agree low a j (hw.trans_lt hk)) m
    ddg l n a j := funext fun m => R.DD_congr k m l n
      fun _ hw => congrFun (cord_agree low a j (hw.trans_lt hk)) m }

section

variable {w : ℝ} {e : ℤˣ} (m : Ink b.Wave) (i : Beat)
variable (low : ∀ k < d, g k = g' k)
section

abbrev Swatch (R : Drive s b) (w : ℝ) (e : ℤˣ) (g : Shelf σ b MF) :=
  (R.slate g).Every (Paint s R.row w e)

variable (M : R.Swatch w e g) (M' : R.Swatch w e g') (hd : d.size ≤ s.shelves)

include M hd in
theorem Swatch.hol (a j X) :
    HolAt (cord g a j d m i) X :=
  ((M.g a j d hd).uniform m i).holAt X

include M hd in
theorem Swatch.hol_D (a j k X) :
    HolAt (R.D k (cord g a j) d m i) X :=
  ((M.dg k a j d hd).uniform m i).holAt X

variable [ArcTheory] [ElemTheory]

include M M' hd low

theorem jet_delta_dg (k X) :
    ((R.slate g).readJet d m i X).dg k -
      ((R.slate g').readJet d m i X).dg k =
    flutter s (-R.damp (lens s d) m i) X •
      EE.Spot.dm (R.dress (lens s d) m i (g d m i - g' d m i)) X k := by
  refine Matrix.ext fun a j => ?_
  have eq := R.D_top d m i
    (fun _ hk => congrFun (cord_agree low a j hk) m)
    (M.hol m i hd a j) (M'.hol m i hd a j) k
  rw [R.diagonal_eq] at eq
  · exact congrFun eq X
  · exact fun X => (M.hol m i hd a j X).sub (M'.hol m i hd a j X)

theorem jet_delta_ddg (k l X) :
    ((R.slate g).readJet d m i X).ddg k l -
      ((R.slate g').readJet d m i X).ddg k l =
    flutter s (-R.damp (lens s d) m i) X •
      EE.Spot.ddm (R.dress (lens s d) m i (g d m i - g' d m i)) X k l := by
  refine Matrix.ext fun a j => ?_
  have eq := R.DD_top d m i
    (fun _ hk => congrFun (cord_agree low a j hk) m)
    (M.hol m i hd a j) (M'.hol m i hd a j)
    (M.hol_D m i hd a j) (M'.hol_D m i hd a j) k l
  rw [R.diagonal_diagonal_eq] at eq
  · exact congrFun eq X
  · exact fun X => (M.hol m i hd a j X).sub (M'.hol m i hd a j X)

end

variable [ArcTheory] [ElemTheory]
variable (M : R.Manifest w e g) (M' : R.Manifest w e g') (hd : d.size ≤ s.shelves)
include M M' hd low

/-- A modification in one degree changes the raw density there by
the dressed linearized operator, cell by cell. -/
theorem delta_den [ProfileTheory] [PrismTheory] [RecipeTheory]
    (v : R.toPrism.Valid) (nez : d ≠ 0) :
    R.den g d m i - R.den g' d m i =
    R.Ld (lens s d) m i (g d m i - g' d m i) := by
  funext X
  refine ((common low).delta_density v.stage hd m i X M.toStamped M'.toStamped nez
    (M.head X) (spot_start v.laws.valid_pen X)).trans ?_
  let f := R.dress (lens s d) m i (g d m i - g' d m i)
  let c := flutter s (-R.damp (lens s d) m i) X
  calc
    _ = (spotBase R.pen X).lin (c • f X) (c • EE.Spot.dm f X) (c • EE.Spot.ddm f X) := by
      congr 1
      · change (g d m i - g' d m i) X =
          flutter s (-R.damp (lens s d) m i) X •
            flutter s (R.damp (lens s d) m i) X • (g d m i - g' d m i) X
        rw [smul_smul, flutter_cancel, one_smul]
      · exact funext fun j => jet_delta_dg m i low M.paint M'.paint hd j X
      · exact funext fun j => funext fun k => jet_delta_ddg m i low M.paint M'.paint hd j k X
    _ = _ := (EE.linDensity_linear ..).smul c (f X) _ _

end

/-! ### Symmetry -/

theorem station_metric (h : (R.station g).Good) (sym : ∀ d m i, SymF (g d m i)) :
    EE.IsMetricJet (R.station g).g (R.station g).dg (R.station g).ddg := by
  have r : (cord g).IsSymm := Matrix.ext fun a j =>
    funext fun d => funext fun m => funext fun i => funext fun X => (sym d m i X).apply a j
  exact {
    isSymm := r.map _
    d_symm k := (r.map _).map _
    dd_symm k l := (r.map _).map _
    comm k l := Matrix.ext fun a j => congrArg (send s) (show
      R.DD k l (cord g a j) = R.DD l k (cord g a j) by rw [DD, DD, add_comm])
    isUnit_det := h.det_unit }

variable {w : ℝ} {e : ℤˣ}

theorem Manifest.sym_den (M : R.Manifest w e g) (d m i) : SymF (R.den g d m i) := by
  have up : (R.station g).up.IsSymm := by
    have eq : (R.station g).g⁻¹ = (R.station g).up :=
      Matrix.inv_eq_left_inv (Series.invM_mul M.good)
    rw [← eq]
    exact M.metric.isSymm.inv
  have r : (R.station g).density.IsSymm := by
    rw [Sheet.density_eq]
    exact M.metric.density_isSymm up _ _
  exact fun X => r.map (fun f => unspool s b f d m i X)

end Drive

omit [Request] [Design] [Forecast] in
theorem det_inv_jet (G : Rest) (X) (h : (G.g X).det < 0) :
    (G.gc X).det⁻¹ = -((G.mu X)⁻¹ * (G.mu X)⁻¹) := by
  have eq : (G.mu X)^2 = -(G.gc X).det := by
    change (algebraMap K KC (K.sqrt |(G.g X).det|))^2 =
      -((algebraMap K KC).mapMatrix (G.g X)).det
    rw [← map_pow, K.sq_sqrt (abs_nonneg _), ← RingHom.map_det, abs_of_neg h, map_neg]
  rw [← sq, inv_pow, eq, inv_neg, neg_neg]

theorem Prism.Store.strand {f : K4 → KC} (h : Prism.Store s b f) :
    Strand s b 0 0 f :=
  ⟨by rw [Stage.sound_zero]; exact h.cane, h.uniform⟩

theorem Prism.Valid.strand_di [PrismTheory] {π : Prism s b}
    (v : π.Valid) (B : b.Bark s) :
    Strand s b 0 0 (fun X => (π.pen.gc X).det⁻¹) := by
  have h := v.laws.mu_inv.strand
  simp only [fun X => det_inv_jet _ X (v.laws.valid_pen.neg X)]
  have a := h.mul B v.stage h .zero .zero (by simp)
  rw [add_zero, add_zero] at a
  have y := a.smul B (-1)
  rw [neg_one_smul] at y
  exact y

theorem Paint.ship {r : Row b} {w e} (hw : w ≤ s.fullWidth)
    {f : Wick σ b} (p : Paint s r w e f) : ReadyToShip s f :=
  fun d hd => (p d hd).stocked hw

namespace Drive

variable [PrismTheory] [ProfileTheory] [ArcTheory] [RecipeTheory]

omit [ProfileTheory] [ArcTheory] [RecipeTheory] in
theorem make_swatch {R : Drive s b} {w e}
    (v : R.toPrism.Valid) (B : b.Bark s)
    (D : ∀ {f : Wick σ b}, Paint s R.row w e f → ∀ j, Paint s R.row w e (R.D j f))
    {g : Shelf σ b MF}
    (hg : ∀ d, Plate s R.row w e d (g d)) :
    R.Swatch w e g := by
  have g0 (i j) : Paint s R.row w e (cord g i j) :=
    fun d _ => (hg d).entry B i j
  exact {
    g := g0
    dg k i j := D (g0 i j) k
    ddg k l i j d hd :=
      ((D (D (g0 i j) l) k d hd).add B (D (D (g0 i j) k) l d hd)).smul B _
    di := paint_unit B (v.strand_di B)
    base := paint_unit B v.laws.mu.strand
    lam := paint_unit B (.const B _) }

theorem make_manifest {R : Drive s b} {w e}
    (v : R.toPrism.Valid) (B : b.Bark s) (hw : w ≤ s.fullWidth)
    (D : ∀ {f : Wick σ b}, Paint s R.row w e f → ∀ j, Paint s R.row w e (R.D j f))
    {g : Shelf σ b MF}
    (hg : ∀ d, Plate s R.row w e d (g d)) (H : g 0 = R.constant e (0 : Degree σ)) :
    R.Manifest w e g := by
  have P := make_swatch v B D hg
  have head := station_root v H P
  have good : (R.station g).Good := Sheet.good_of_samples (by
    intro X α
    rw [head]
    exact (spot_start v.laws.valid_pen X).inverse)
  exact {
    g i j := (P.g i j).ship hw
    dg k i j := (P.dg k i j).ship hw
    ddg k l i j := (P.ddg k l i j).ship hw
    di := P.di.ship hw
    base := P.base.ship hw
    lam := P.lam.ship hw
    good := good
    paint := P
    head := head
    metric := station_metric good fun d => (hg d).sym }

end Drive

end

/-! ### Screen -/

section

open ZoomCalc
open scoped ZoomCalc.Tablet FastAdd ComplexConjugate

variable [Zoom] [Request] [Design] [Forecast]

open Classical

variable {s : Stage} {b : Book} {σ : Type} [Finite σ]

/-- Mask for support comparisons. We compare through one target
cell and on a zone. There, we can also screen out nonempty inks,
though only outside the core will we use this feature. -/
structure Screen (s : Stage) (σ : Type) [Finite σ] (b : Book) where
  d : Degree σ
  ink : Ink b.Wave
  U : Set K4
  shade : Prop
  cap : d.size ≤ s.shelves

namespace Screen

variable (p : Screen s σ b) {d : Degree σ} {m : Ink b.Wave}

def k (m : Ink b.Wave) : KC :=
  if p.shade ∧ m ≠ 0 then 0 else 1

@[simp] theorem k_zero : p.k 0 = 1 := by simp [k]

theorem k_add (a b : Ink b.Wave) : p.k (a + b) = p.k a * p.k b := by
  by_cases h : p.shade
  · by_cases e : a = 0
    · simp [e]
    · simp [k, h, e]
  · simp [k, h]

def Match (m : Ink b.Wave) (f g : K4 → KC) :=
  ∀ X ∈ p.U, g X = p.k m * f X

def Through (f g : Wick σ b) :=
  ∀ d ≤ p.d, ∀ m ≤ p.ink, ∀ i, p.Match m (f d m i) (g d m i)

namespace Match

variable {p} {f g f' g' : K4 → KC}

theorem zero : p.Match m 0 0 := fun _ _ => (mul_zero _).symm

theorem add (h : p.Match m f g) (h' : p.Match m f' g') :
    p.Match m (f + f') (g + g') :=
  fun X hx => by simp [mul_add, h X hx, h' X hx]

theorem neg (h : p.Match m f g) : p.Match m (-f) (-g) :=
  fun X hx => by simp [h X hx]

theorem mul (h : p.Match m f g) {a} (h' : p.Match a f' g') :
    p.Match (m + a) (f * f') (g * g') := by
  intro X hx
  rw [Pi.mul_apply, Pi.mul_apply, k_add, h X hx, h' X hx, mul_mul_mul_comm]

theorem mul_left (h : p.Match m f g) (z : K4 → KC) :
    p.Match m (z * f) (z * g) :=
  fun X hx => by rw [Pi.mul_apply, Pi.mul_apply, h X hx, mul_left_comm]

theorem smul (h : p.Match m f g) (z : KC) : p.Match m (z • f) (z • g) :=
  h.mul_left (fun _ => z)

theorem integral {I : Type} {f g : I → K4 → KC} (μ : MeasureZ I)
    (h : ∀ i, p.Match m (f i) (g i)) :
    p.Match m (fun X => ∫ᶻ i, f i X ∂μ) (fun X => ∫ᶻ i, g i X ∂μ) := by
  intro X hx
  rw [← integralZ_mul_l]
  exact integralZ_congr fun i _ => h i X hx

theorem diff (wide : WideZ p.U) (h : p.Match m f g) (j) :
    p.Match m (Cal.D j f) (Cal.D j g) := by
  intro X hx
  rw [Cal.D_zoom, Cal.D_zoom]
  have eq : Filter.EventuallyEq (nhdsZ X) g (fun x => p.k m * f x) :=
    let ⟨_, e⟩ := wide
    Filter.eventually_of_mem (disc_mem_nhdsZ _) (fun _ hy => h _ (e X hx hy))
  rw [difZ_congr eq, k]
  split
  · simp only [zero_mul, difZ_const]
  · simp only [one_mul]

end Match

variable (hs : s.Valid)

def route : Route s σ σ b b where
  face := Face.refl _
  φ := id
  U := {d | d ≤ p.d}
  q _ _ m F G := m ≤ p.ink → ∀ i, p.Match m (F i) (G i)
  stage := hs
  inj := Function.injective_id
  customs :=
    { down := MI.down_le _
      cap hd := (MI.size_mono hd).trans p.cap
      zero _ _ _ := .zero
      add _ f g hm i := (f hm i).add (g hm i)
      neg _ f hm i := (f hm i).neg
      mono _ f _ := f
      one _ _ _ _ := by rw [k_zero, one_mul]
      half _ _ _ _ := by rw [k_zero, one_mul]
      merge _ := fun f g _ _ _ _ _ _ hm i =>
        Match.integral s.beats fun j =>
          (f (le_self_add.trans hm) j).mul (g (le_add_self.trans hm) (i - j)) }

theorem trades (k) : (p.route hs).Trades k = p.Through := by
  funext f g
  simp only [Route.Trades, route, id_eq, Multiset.map_id']
  rfl

namespace Through

variable {p} {f g f' g' : Wick σ b}

theorem zero : p.Through 0 0 := fun _ _ _ _ _ => .zero

theorem add (h : p.Through f g) (h' : p.Through f' g') :
    p.Through (f + f') (g + g') :=
  fun d hd m hm i => (h d hd m hm i).add (h' d hd m hm i)

theorem sum {I : Type} {u : Finset I} {f g : I → Wick σ b}
    (h : ∀ i ∈ u, p.Through (f i) (g i)) :
    p.Through (∑ i ∈ u, f i) (∑ i ∈ u, g i) := by
  induction u using Finset.induction with
  | empty => simpa only [Finset.sum_empty] using (zero (p := p))
  | insert i u hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (by simp [hj]))

theorem smul (h : p.Through f g) (z : KC) : p.Through (z • f) (z • g) :=
  fun d hd m hm i => (h d hd m hm i).smul z

theorem tag (h : p.Through f g) (t : Token) :
    p.Through (tag t f) (tag t g) := by
  intro d hd m hm i
  unfold Pod.tag
  split
  · exact h _ (le_trans tsub_le_self hd) m hm i
  · exact .zero

theorem unit (x : K4 → KC) :
    p.Through (unit b x) (unit b x) := by
  intro d _ m _ i
  unfold Pod.unit
  split
  · next h => exact fun _ _ => by rw [h.2.1, k_zero, one_mul]
  · exact .zero

theorem D (h : p.Through f g) (wide : WideZ p.U) (R : Drive s b) (j) :
    p.Through (R.D j f) (R.D j g) := by
  unfold Drive.D Drive.fringe
  refine add ?_ (smul (add (tag ?_ _) (sum fun _ _ => tag ?_ _)) _)
  · intro d hd m hm i
    have point := h d hd m hm i
    exact (point.diff wide j).add ((point.smul _).smul _)
  · intro d hd m hm i
    exact (h d hd m hm i).smul _
  · intro d hd m hm i
    exact Match.integral s.beats fun k => (h d hd m hm (i - k)).mul_left _

theorem DD (h : p.Through f g) (wide : WideZ p.U) (R : Drive s b) (i j) :
    p.Through (R.DD i j f) (R.DD i j g) :=
  (((h.D wide R j).D wide R i).add ((h.D wide R i).D wide R j)).smul _

end Through

/-- Through the screen on a vector or matrix. -/
def Shows {A : Type} [SMul KC A] (f g : Shelf σ b (K4 → A)) :=
  ∀ d ≤ p.d, ∀ m ≤ p.ink, ∀ i, ∀ X ∈ p.U,
    g d m i X = p.k m • f d m i X

namespace Shows

variable {p} {f g : Shelf σ b MF}
variable (h : p.Shows f g) (R : Drive s b)
include h

theorem cord (i j) : p.Through (cord f i j) (cord g i j) := by
  intro d hd m hm k X hX
  simp only [Pod.cord, Matrix.of_apply]
  rw [h d hd m hm k X hX]
  rfl

variable (wide : WideZ p.U)
include wide

theorem page :
    Sheet.Pairs p.Through (R.slate f) (R.slate g) where
  g i j := h.cord i j
  dg k i j := (h.cord i j).D wide R k
  ddg k l i j := (h.cord i j).DD wide R k l
  di := .unit _
  base := .unit _
  lam := .unit _

variable [RecipeTheory]
variable (a : (R.slate f).Stamped s) (c : (R.slate g).Stamped s)
include hs a c

theorem den : p.Shows (R.den f) (R.den g) := by
  intro d hd m hm i X hx
  refine Matrix.ext fun j k => ?_
  have t := (p.route hs).den a c (p.route hs).zero
  simp only [trades] at t
  exact t (h.page R wide) j k d hd m hm i X hx

theorem theta {v v' : MJ (Wick σ b)}
    (hv : v.Every (ReadyToShip s)) (hv' : v'.Every (ReadyToShip s))
    (gauge : v.Pairs p.Through v') (j) :
    p.Through ((R.slate f).decodeTheta s v j) ((R.slate g).decodeTheta s v' j) := by
  have t := (p.route hs).theta a c (p.route hs).zero (v := v) (w := v')
  simp only [trades] at t
  exact t (h.page R wide) hv hv' gauge j

end Shows

theorem Through.roll {f g : Wick σ b} (h : p.Through f g)
    {l l' : b.Wave → K} (same : ∀ m ≤ p.ink, rollBy b l m = rollBy b l' m) :
    p.Through (roll l f) (roll l' g) := by
  intro d hd m hm i
  unfold Pod.roll
  rw [← same m hm]
  exact (h d hd m hm i).smul _

theorem bare [RecipeTheory] [CargoTheory] (wide : WideZ p.U)
    {R : Drive s b} {w} (hr : R.Valid w) {f g : Spool σ b} {e}
    (a : R.Manifest w e (f e)) (c : R.Manifest w e (g e)) (h : p.Shows (f e) (g e))
    {l l'} (hl : Rot s b l) (hl' : Rot s b l')
    (same : ∀ m ≤ p.ink, rollBy b l m = rollBy b l' m) :
    p.Shows (R.bare f l e) (R.bare g l' e) := by
  intro d hd m hm i X hx
  funext j
  have t := h.page R wide
  refine h.theta hr.stage R wide a.toStamped c.toStamped (hr.turn a hl) (hr.turn c hl') ?_
    j d hd m hm i X hx
  exact ⟨fun i j => (t.g i j).roll p same,
    fun k i j => (t.dg k i j).roll p same,
    fun k e i j => (t.ddg k e i j).roll p same⟩

end Screen

omit [Zoom] [Request] [Design] [Forecast] in
private theorem bound_zero {A : Type} [CommRing A] [Algebra ℚ A]
    (μ : A) (u : Matrix (Fin 4) (Fin 4) A) (g) :
    EE.boundary μ u g 0 0 = 0 := by
  have h (i j k) : EE.linChrist u g 0 0 i j k = 0 := by
    simp [EE.linChrist, EE.christ, EE.linInv, EE.raise]
  funext i
  simp [EE.boundary, h]

omit [Zoom] [Request] [Design] [Forecast] in
private theorem Sheet.current_zero {A : Type} [CommRing A] [Algebra ℚ A]
    (a : Sheet (Series σ A)) (v : MJ (Series σ A))
    (h : v.g = 0) (k : v.dg = 0) : a.current v = 0 := by
  rw [current_eq, theta, h, k, bound_zero]

omit [Finite σ] in
private theorem send_roll_zero (s : Stage) (f : Wick σ b) :
    send s (roll 0 f) = 0 := by
  have h : roll 0 f = 0 := by
    funext d m
    simp [roll, rollBy]
  rw [h]
  exact Series.ext (fun d => spool_zero ..)

theorem Drive.bare_zero (R : Drive s b) (f : Spool σ b) :
    R.bare f 0 = 0 := by
  funext e d m i X j
  unfold bare Sheet.decodeTheta
  rw [Sheet.current_zero]
  · exact congrFun (congrFun (congrFun (monitor_zero s b) m) i) X
  · exact Matrix.ext fun _ _ => send_roll_zero ..
  · exact funext fun _ => Matrix.ext fun _ _ => send_roll_zero ..

private theorem rot_zero : Rot s b 0 where
  ann _ _ := Word.dot_zero _
  lifts := LiftsOn.const _
  price := .zero

theorem Drive.Manifest.quiet [RecipeTheory] [CargoTheory]
    {R : Drive s b} {w} (hr : R.Valid w) {f : Spool σ b} {e}
    (h : R.Manifest w e (f e)) (d : Degree σ) (hd : d.size ≤ s.shelves)
    {l} (hl : Rot s b l) {m : Ink b.Wave} (ne : ∀ a ∈ m, l a.2 = 0) :
    R.bare f l e d m = 0 := by
  let p : Screen s σ b := ⟨d, m, Set.univ, False, hd⟩
  have one (n) : p.k n = 1 := by simp [Screen.k, p]
  have showself : p.Shows (f e) (f e) :=
    fun _ _ _ _ _ _ _ => by rw [one, one_smul]
  have same : ∀ n ≤ p.ink, rollBy b 0 n = rollBy b l n := by
    intro n hn
    unfold rollBy
    rw [Word.dot_word, Word.dot_word]
    congr 3
    exact Multiset.map_congr rfl fun a ha => by rw [ne a (Multiset.mem_of_le hn ha)]; rfl
  funext i X
  have := p.bare ⟨0, fun _ _ => Set.subset_univ _⟩ hr h h showself rot_zero hl same
    d le_rfl m le_rfl i X trivial
  rw [one, one_smul, Drive.bare_zero] at this
  exact this

namespace Drive.Manifest

variable [RecipeTheory] {R : Drive s b} {w} {e}
variable {U : Set K4} (wide : WideZ U)
variable {d : Degree σ} (hd : d.size ≤ s.shelves) {m : Ink b.Wave}
include wide hd

theorem den_eqOn (hs : s.Valid) {f g : Shelf σ b MF}
    (hf : R.Manifest w e f) (hg : R.Manifest w e g)
    (eq : ∀ k ≤ d, ∀ a ≤ m, ∀ j, Set.EqOn (f k a j) (g k a j) U)
    (i) : Set.EqOn (R.den f d m i) (R.den g d m i) U := by
  let p : Screen s σ b := ⟨d, m, U, False, hd⟩
  have one (n) : p.k n = 1 := by simp [Screen.k, p]
  have sw : p.Shows g f :=
    fun k hk a ha j _ hx => by rw [one, one_smul]; exact eq k hk a ha j hx
  intro X hx
  rw [sw.den hs R wide hg.toStamped hf.toStamped d le_rfl m le_rfl i X hx, one, one_smul]

variable [CargoTheory] (hr : R.Valid w)
variable {f : Spool σ b} (h : R.Manifest w e (f e))
include hr h

theorem screen (zero : ∀ k ≤ d, ∀ a, a ≠ 0 → ∀ j, Set.EqOn (f e k a j) 0 U)
    (m : Ink b.Wave) (i) :
    (m ≠ 0 → Set.EqOn (R.den (f e) d m i) 0 U) ∧
    ∀ l, Rot s b l → Set.EqOn (R.bare f l e d m i) 0 U := by
  let p : Screen s σ b := ⟨d, m, U, True, hd⟩
  have dim (n) (hn : n ≠ 0) : p.k n = 0 := by simp [Screen.k, p, hn]
  have sw : p.Shows (f e) (f e) := by
    intro k hk a _ j X hx
    by_cases ha : a = 0
    · rw [ha, Screen.k_zero, one_smul]
    · rw [dim _ ha, zero_smul]
      exact zero k hk a ha j hx
  constructor
  · intro hm X hx
    have t := sw.den hr.stage R wide h.toStamped h.toStamped d le_rfl m le_rfl i X hx
    rwa [dim _ hm, zero_smul] at t
  · intro l hl
    by_cases hm : m = 0
    · rw [hm, h.quiet hr d hd hl (by simp)]
      exact fun _ _ => rfl
    · intro X hx
      have t := p.bare wide hr h h sw hl hl (fun _ _ => rfl) d le_rfl m le_rfl i X hx
      rwa [dim _ hm, zero_smul] at t

end Drive.Manifest

/-! ### Support consequences -/

omit [Finite σ] in
theorem Drive.through_nonempty (R : Drive s b) (e) (d : Degree σ)
    {m : Ink b.Wave} (hm : m ≠ 0) :
    R.through e d m = 0 := by
  funext i
  simp [through, constant_def, active_def, exterior, hm]

namespace Engine.Cut

variable {R : Engine σ s b} {w}
variable {g : Spool σ b} (c : R.Cut w g)
include c

theorem tight {d : Degree σ} (dry : d.Dry) (e) {m : Ink b.Wave} (hm : m ≠ 0) (i) :
    Function.support (g e d m i) ⊆ Soft.core s := by
  have t := (c.short e d m i).core ⟨dry, hm⟩
  rwa [R.through_nonempty e d hm, Pi.zero_apply, sub_zero] at t

variable [RecipeTheory] [CargoTheory] (hr : R.toDrive.Valid w) (fit : R.Fitted)
variable {d : Degree σ} (hd : d.size ≤ s.shelves)
include hr fit hd

/-- Slim means the step doesn't see exterior or needle tags. -/
theorem same_density (dry : d.Dry) (slim : Slim d) (e) :
    R.density (g e) d 0 = R.density (R.through e) d 0 := by
  rw [fit.density]
  funext i X
  refine (c.manifest hr e).den_eqOn (U := Set.univ) ⟨0, fun _ _ => Set.subset_univ _⟩ hd
    hr.stage (hr.through_manifest e) ?_ i trivial
  intro k hk a ha j
  rw [nonpos_iff_eq_zero.mp ha, c.slim e k (dry.smaller hk) (slim.smaller hk)]
  exact fun _ _ => rfl

variable [PrismTheory]

/-- Dry terms with waves see only the core operation. -/
theorem short_core (dry : d.Dry) (e) {m : Ink b.Wave} (hm : m ≠ 0) (i) :
    Function.support
      (R.density (g e) d m i - R.density (R.through e) d m i) ⊆ Soft.core s ∧
    ∀ l, Rot s b l → Function.support (R.bare g l e d m i) ⊆ Soft.core s := by
  have wide : WideZ (Soft.core s) := ⟨_, fun _ => hr.laws.core_disc⟩
  have top := (c.manifest hr e).screen wide.compl hd hr
    (fun k hk a ha j _ hx => not_ne_iff.mp fun n => hx (c.tight (dry.smaller hk) e ha j n))
    m i
  rw [fit.density, fit.current]
  constructor
  · have bot := (hr.through_manifest e).screen (f := R.through) wide.compl hd hr
      (fun k _ a ha j => by rw [R.through_nonempty _ _ ha]; exact fun _ _ => rfl)
      m i
    intro X hx
    by_contra h
    exact hx (sub_eq_zero.mpr ((top.1 hm h).trans (bot.1 hm h).symm))
  · intro l hl X hx
    by_contra h
    exact hx (top.2 l hl h)

end Engine.Cut

namespace Engine

variable [RecipeTheory] [CargoTheory]
variable {R : Engine σ s b} {w} (hr : R.toDrive.Valid w) (fit : R.Fitted)
include hr fit

/-- No response needed at a lone needle tag. -/
theorem needle_density (d : Degree σ) (hn : d = .ofToken .needle)
    (hd : d.size ≤ s.shelves) (c : R.Cut w (R.prior d)) (e) :
    R.density (R.prior d e) d = R.density (R.through e) d := by
  rw [fit.density]
  funext m i X
  refine (c.manifest hr e).den_eqOn (U := Set.univ) ⟨0, fun _ _ => Set.subset_univ _⟩ hd
    hr.stage (hr.through_manifest e) ?_ i trivial
  intro k hk a _ j
  suffices h : R.prior d e k = R.through e k by
    rw [h]; exact fun _ _ => rfl
  rcases hk.eq_or_lt with rfl|hk
  · have ne : k ≠ Degree.ofToken .thru := by
      rw [hn]
      simp [Degree.ofToken]
    funext m i X
    simp [R.prior_top, Drive.stub, Drive.exterior, ne]
  · have hc := MI.size_lt_size hk
    rw [hn] at hc
    simp [Degree.ofToken] at hc
    rw [hc, c.base, Drive.through_zero]
end Engine

end

/-! ## Part 2. Raw jet estimates -/

section

open ZoomCalc
open scoped ZoomCalc.Tablet FastAdd ComplexConjugate

section
open scoped XPay
variable [Zoom] [Request] [Design] [Forecast]

open Classical

variable {s : Stage} {b : Book} {σ : Type}

/-- Zone with sufficient margin to deduct a basic charge from t. -/
structure Margin (s : Stage) (U : Set K4) (t : ℝ) : Prop where
  roll : s.ny (s.v 230.466) ≤ t
  field : (U = Set.univ ∧ era s ≤ t) ∨ U = Soft.core s

namespace Margin

variable {U : Set K4} {t : ℝ} (T : Margin s U t)
include T

theorem nonneg : 0 ≤ t := le_trans (by xpay s.weight_pos []) T.roll
theorem stock : Prism.stock s ≤ t := le_trans (by xpay s.weight_pos []) T.roll
theorem mass : s.fy (70 * s.b') ≤ t := le_trans (by xpay s.weight_pos []) T.roll

end Margin

theorem Palette.Zone.margin {U : Set K4} {l} (h : Palette.Zone s U l) :
    Margin s U (l / 10) := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨by xpay s.weight_pos [], .inl ⟨rfl, by xpay s.weight_pos []⟩⟩
  · exact ⟨by xpay s.weight_pos [], .inr rfl⟩

theorem Margin.wear (s : Stage) : Margin s Set.univ (Prism.depot s / 10) :=
  ⟨by xpay s.weight_pos [], .inl ⟨rfl, by xpay s.weight_pos []⟩⟩

theorem Prism.Supply.zone {A : Type} [Prices A] {f : K4 → A}
    (h : Prism.Supply s f) {U l} (zone : Palette.Zone s U l) {X} (hx : X ∈ U) :
    Price (-(l / 10)) (f X) := by
  have c := zone.margin.stock
  rcases zone with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact (h.price.apply X).mono (by xpay s.weight_pos [])
  · exact (h.core_price X hx).mono (neg_le_neg c)

namespace Palette

theorem Zone.nonneg {U : Set K4} {l} (h : Zone s U l) : 0 ≤ l :=
  by linarith only [h.margin.nonneg]

namespace FaceCost

variable [PrismTheory]
variable {R R' : Drive s b} {U : Set K4} {z l p : ℝ}
variable (v : R.toPrism.Valid) (v' : R'.toPrism.Valid)
variable (scope : Zone s U l)

section

variable (h : R.Close R'.toPrism (z + overhead s))
include v v' scope h

theorem gc {X} (hx : X ∈ U) :
    Twin z (-(l / 10)) (R.pen.gc X) (R'.pen.gc X) :=
  ⟨v.laws.gc.zone scope hx, v'.laws.gc.zone scope hx,
    ((v.laws.stocks v' h.1).gc.apply X).mono
      (add_le_of_nonpos_left (neg_nonpos.mpr scope.margin.nonneg))⟩

theorem toneMass {X} (hx : X ∈ U) : Twin z (-(l / 10)) (R.pen.mu X) (R'.pen.mu X) :=
  ⟨v.laws.mu.zone scope hx, v'.laws.mu.zone scope hx,
    ((v.laws.stocks v' h.1).mu.apply X).mono
      (add_le_of_nonpos_left (neg_nonpos.mpr scope.margin.nonneg))⟩

theorem det {X} (hx : X ∈ U) :
    Twin z (-l) (R.pen.gc X).det⁻¹ (R'.pen.gc X).det⁻¹ := by
  have a : Twin z (-(l / 10)) (R.pen.mu X)⁻¹ (R'.pen.mu X)⁻¹ :=
    ⟨v.laws.mu_inv.zone scope hx, v'.laws.mu_inv.zone scope hx,
      ((v.laws.stocks v' h.1).mu_inv.apply X).mono
        (add_le_of_nonpos_left (neg_nonpos.mpr scope.margin.nonneg))⟩
  rw [det_inv_jet _ _ (v.laws.valid_pen.neg X), det_inv_jet _ _ (v'.laws.valid_pen.neg X)]
  exact (a.mul a).neg.mono (by linarith only [scope.nonneg])

omit scope in
theorem lam : Twin z 0 (R.pen.lam : KC) (R'.pen.lam : KC) :=
  Twin.ofK ⟨v.laws.lam, v'.laws.lam, by rw [zero_add]; exact (v.laws.stocks v' h.1).lam⟩

end

variable {W : Wage b} {d : Degree σ} {m : Ink b.Wave}

include v v' scope

theorem reference (C : Couple R R' W d z U) (q : Quotation W d m p) (e) :
    At U d m z (p - l) (R.through e) (R'.through e) ∧
    At U d m z (p - l) (R.stub e) (R'.stub e) := by
  have cx : At U d m z (p - l) (R.constant e) (R'.constant e) := by
    intro i X hx
    rw [Drive.constant, Drive.constant, unit, unit]
    split
    · rename_i a
      exact (gc v v' scope C.close hx).mono
        (by linarith only [scope.nonneg, (q a.2.1).1 a.1])
    · exact Twin.zero
  have ax : At U d m z (p - l) (R.active e) (R'.active e) := by
    intro i X hx
    rw [Drive.active_def, Drive.active_def]
    split
    · rename_i a
      refine Twin.mono ?_ ((sub_le_self p scope.nonneg).trans ((q a.2.2.1).2.2 a.2.1))
      exact ⟨by simpa only [add_zero] using C.first.reset X hx,
        by simpa only [add_zero] using C.second.reset X hx, C.diff.reset X hx⟩
    · exact Twin.zero
  have xx : At U d m z (p - l) (R.exterior e) (R'.exterior e) := by
    intro i X hx
    rw [Drive.exterior, Drive.exterior]
    split
    · rename_i a
      have t : Twin z W.thru R.row.thru R'.row.thru :=
        ⟨by simpa only [add_zero] using C.first.thru,
          by simpa only [add_zero] using C.second.thru, C.diff.thru⟩
      exact (((t.apply e).apply i).apply X).mono
        ((sub_le_self p scope.nonneg).trans ((q a.2).2.1 a.1))
    · exact Twin.zero
  have tx : At U d m z (p - l) (R.through e) (R'.through e) :=
    fun i X hx => ((cx i X hx).add (ax i X hx)).add (xx i X hx)
  refine ⟨tx, fun i X hx => ?_⟩
  have price := (PrismTheory.mapLaw v.stage v.book).collar_price.apply X
  exact (tx i X hx).sub (((Twin.refl price).smul (xx i X hx)).mono (zero_add _).ge)

end FaceCost
end Palette

variable {U : Set K4} {t z p : ℝ}

/-- Paired price on a zone. -/
def Tint (U : Set K4) (z p : ℝ) (f g : K4 → KC) : Prop :=
  ∀ X ∈ U, Twin z p (f X) (g X)

namespace Tint

variable {f f' g g' : K4 → KC}

omit [Request] [Design] [Forecast] in
theorem zero : Tint U z p 0 0 := fun _ _ => .zero

omit [Request] [Design] [Forecast] in
theorem add (hf : Tint U z p f f') (hg : Tint U z p g g') :
    Tint U z p (f + g) (f' + g') := fun X h => (hf X h).add (hg X h)

omit [Request] [Design] [Forecast] in
theorem mono (hf : Tint U z p f f') {q} (h : q ≤ p) :
    Tint U z q f f' := fun X hx => (hf X hx).mono h

omit [Request] [Design] [Forecast] in
theorem smul (hf : Tint U z p f f') {q} {a a' : KC} (ha : Twin z q a a') :
    Tint U z (q + p) (a • f) (a' • f') := fun X hx => ha.mul (hf X hx)

omit [Request] [Design] [Forecast] in
theorem sum {ι : Type} {S : Finset ι} {f g : ι → K4 → KC}
    (h : ∀ i ∈ S, Tint U z p (f i) (g i)) :
    Tint U z p (∑ i ∈ S, f i) (∑ i ∈ S, g i) := by
  intro X hx
  rw [Finset.sum_apply, Finset.sum_apply]
  exact Twin.sum fun i hi => h i hi X hx

variable [ArcTheory]
variable (T : Margin s U t) (G : Prism.MapLaw s b)
variable {m : Ink b.Wave} {i : Beat} (hl : Live s b m i)
include T G hl

theorem price_D (hf : Strand s b m i f) (hp : ∀ X ∈ U, Price p (f X))
    (j) {X} (hx : X ∈ U) :
    Price (p - t) (Cal.D j f X) := by
  rcases T.field with ⟨rfl, e⟩ | rfl
  · have single : Price 0 (Pi.single j 1 : K4) := by
      refine price_pi_iff.mpr fun i => ?_
      rw [Pi.single_apply]
      split
      · exact Price.one
      · exact Price.zero
    have h := hf.uniform.price_difZ (price_pi_iff.mpr fun X => hp X trivial) single
    rw [add_zero] at h
    exact (h.apply X).mono (sub_le_sub_left e _)
  · exact (G.core_D hl hf.cane hp j X hx).mono (sub_le_sub_left T.stock _)

theorem D (B : b.Bark s) (hf : Strand s b m i f) (hf' : Strand s b m i f')
    (h : Tint U z p f f') (j) :
    Tint U z (p - t) (Cal.D j f) (Cal.D j f') := by
  intro X hx
  have pair : Strand s b m i (f - f') := by
    simpa only [neg_one_smul, ← sub_eq_add_neg] using hf.add B (hf'.smul B (-1))
  refine ⟨price_D T G hl hf (fun X hx => (h X hx).left) _ hx,
    price_D T G hl hf' (fun X hx => (h X hx).right) _ hx, ?_⟩
  rw [Cal.D_zoom, Cal.D_zoom,
    ← (hf.uniform.holAt X).difZ_sub (hf'.uniform.holAt X), sub_add_eq_add_sub]
  exact price_D T G hl pair (fun X hx => (h X hx).gap) _ hx

end Tint

omit [Zoom] [Request] [Design] [Forecast] in
private theorem twin_dot {A M : Type} [AddCommGroup M] [Prices M] [PriceGroup M]
    (w : Word A) {f g : A → M} (h : ∀ i, Twin z p (f i) (g i)) :
    Twin z p (w.dot f) (w.dot g) := by
  unfold Word.dot Finsupp.sum
  refine Twin.sum (fun i _ => ?_)
  dsimp only
  generalize w i = n
  induction n with
  | zero => simpa only [zero_zsmul] using (Twin.zero (z := z) (p := p) (A := M))
  | succ _ hi =>
    rw [add_smul, add_smul, one_smul, one_smul]
    exact hi.add (h i)
  | pred _ hi =>
    rw [sub_smul, sub_smul, one_smul, one_smul]
    exact hi.sub (h i)

theorem roll_price {l} (hl : Rot s b l) (m) :
    Price (-s.ny (s.v 230.466)) (rollBy b l m) :=
  (Price.I.mul (twin_dot (z := 0) m.word
    (fun i => .refl (hl.price.apply i))).left.ofK).mono (zero_add _).ge

namespace Drive

variable {R R' : Drive s b} {W : Wage b} {d : Degree σ}

theorem velocity_price (C : Palette.Couple R R' W d z U) (e m i) :
    Twin z (W.pace e) (R.velocity e m i) (R'.velocity e m i) := by
  refine twin_dot _ fun k => ?_
  split
  · subst e
    exact ⟨by simpa only [add_zero] using (C.first.pace k).apply i,
      by simpa only [add_zero] using (C.second.pace k).apply i,
      (C.diff.pace k).apply i⟩
  · exact Twin.zero

variable [PrismTheory]
variable (v : R.toPrism.Valid) (v' : R'.toPrism.Valid)
variable (C : Palette.Couple R R' W d z U)
variable {m : Ink b.Wave} {i : Beat} (hl : Live s b m i)
include v v' C hl

theorem damp_price (L) : Twin z 0 (R.damp L m i) (R'.damp L m i) := by
  have cost : 0 ≤ s.fy 0.5 := by xpay s.weight_pos []
  have gap : 0 + z ≤ z + overhead s := by
    rw [zero_add]; exact le_add_of_nonneg_right (by xpay s.weight_pos [])
  exact ⟨(v.laws.price_damp L hl).mono cost, (v'.laws.price_damp L hl).mono cost,
    (v.laws.lip_damp L m i C.close).mono gap⟩

theorem tail_price (h : d.grade .shift ≠ 0) (L) :
    Twin z (shiftWage s) (R.tail L m i) (R'.tail L m i) := by
  have cost : shiftWage s ≤ s.fy (s.v 234.699) := by xpay s.weight_pos []
  refine ⟨(v.laws.price_tail L hl).mono cost, (v'.laws.price_tail L hl).mono cost,
    (v.laws.lip_tail L hl v' (C.shift h)).mono ?_⟩
  rw [add_comm (shiftWage s)]
  exact add_le_add (le_add_of_nonneg_right (by xpay s.weight_pos [])) le_rfl

end Drive

theorem Margin.clock (T : Margin s U t) (v : s.Valid) (j) :
    Price (-t) (dt s j * KC.I) := by
  refine ((price_dt v j).ofK.mul Price.I).mono ?_
  rw [add_zero]
  exact neg_le_neg (le_trans (by xpay s.weight_pos []) T.roll)

namespace Drive

variable {R R' : Drive s b} {w w' : ℝ}
variable (v : R.Valid w) (v' : R'.Valid w')

def impulse (R : Drive s b) (e : ℤˣ) (m : Ink b.Wave) (f : Bin) (i j : Beat) (X : K4) : KC :=
  (R.velocity e m j * pulse s j X) * f (i - j) X

include v in
theorem impulse_lifts (e) {f : Cellar b}
    (hf : Lifts (fun z : Ink b.Wave × Beat × K4 => f z.1 z.2.1 z.2.2)) :
    Lifts (fun z : Ink b.Wave × Beat × Beat × K4 =>
      R.impulse e z.1 (f z.1) z.2.1 z.2.2.1 z.2.2.2) :=
  ((LiftsOn.post (LiftsOn.id.fst.pair LiftsOn.id.snd.snd.fst) (v.lifts_velocity e)).mul
      (LiftsOn.post LiftsOn.id.snd.snd (lifts_pulse s))).mul
    (LiftsOn.post (LiftsOn.id.fst.pair
      ((LiftsOn.id.snd.fst.sub LiftsOn.id.snd.snd.fst).pair LiftsOn.id.snd.snd.snd)) hf)

variable {m : Ink b.Wave} {W : Wage b} {d : Degree σ}
variable (C : Palette.Couple R R' W d z U) (T : Margin s U t)
include v v' C T

theorem propel_tint [GenericTheory] (e) {a : Degree σ} {r} {f g : Cellar b}
    (cf : Canvas s R.row w r a f) (cg : Canvas s R'.row w' r a g)
    (h : ∀ i, Tint U z (p - W.pace e) (f m i) (g m i)) (i) :
    Tint U z (p - t) (R.propel e m (f m) i) (R'.propel e m (g m) i) := by
  intro X hx
  let probe (j : Beat) := (m, i, j, X)
  have u : LiftsOn probe s.beats.set :=
    (LiftsOn.const _).pair ((LiftsOn.const _).pair (LiftsOn.id.pair (LiftsOn.const _)))
  refine (Twin.beats (u.post (impulse_lifts v e cf.lifts))
    (u.post (impulse_lifts v' e cg.lifts)) ?_).mono (sub_le_sub_left T.mass p)
  intro j _
  exact (((velocity_price C e m j).mul (Twin.refl (price_pulse s j X))).mul
    (h (i - j) X hx)).mono (by rw [add_zero, add_sub_cancel])

variable [Finite σ] [PrismTheory]
variable {r : ℤˣ} {a : Degree σ} (ha : a.size ≤ s.shelves)
include ha

theorem diagonal_tint [ArcTheory] [BarkTheory] {f g : Cellar b}
    (cf : Canvas s R.row w r a f) (cg : Canvas s R'.row w' r a g)
    {i} (h : Tint U z p (f m i) (g m i)) (j) :
    Tint U z (p - t)
      (R.diagonal j a m i (f m i)) (R'.diagonal j a m i (g m i)) := by
  by_cases live : Live s b m i
  · refine (Tint.D T (PrismTheory.mapLaw v.stage v.book) live v.bark
      (cf.thread m i).toStrand (cg.thread m i).toStrand h j).add ?_
    refine ((h.smul (damp_price v.toValid v'.toValid C live (lens s a)).ofK).smul
      (Twin.refl (T.clock v.stage j))).mono ?_
    rw [zero_add, sub_eq_add_neg, add_comm]
  · have e : f m i = 0 := by_contra fun ne => live (cf.live v.row.width ha ne)
    have e' : g m i = 0 := by_contra fun ne => live (cg.live v'.row.width ha ne)
    rw [e, e', diagonal_zero, diagonal_zero]
    exact .zero

omit T in
theorem trim_tint {f g : Cellar b}
    (cf : Canvas s R.row w r a f) (cg : Canvas s R'.row w' r a g)
    {i} (h : Tint U z (p - shiftWage s) (f m i) (g m i))
    (hshift : Degree.ofToken .shift ≤ d) :
    Tint U z p ((R.tail (lens s a) m i : KC) • f m i)
      ((R'.tail (lens s a) m i : KC) • g m i) := by
  by_cases live : Live s b m i
  · have pos : 0 < d.grade .shift := by
      have l := hshift (Sum.inl .shift)
      unfold Degree.ofToken at l
      simp at l
      exact l
    simpa only [add_sub_cancel] using h.smul
      (tail_price v.toValid v'.toValid C live pos.ne' (lens s a)).ofK
  · have e : f m i = 0 := by_contra fun ne => live (cf.live v.row.width ha ne)
    have e' : g m i = 0 := by_contra fun ne => live (cg.live v'.row.width ha ne)
    rw [e, e', smul_zero, smul_zero]
    exact .zero

variable [GenericTheory]
variable {f g : Wick σ b} (le : a ≤ d)
variable (cf : Paint s R.row w r f) (cg : Paint s R'.row w' r g)
variable (hp : ∀ k, k.Moving → ∀ a', a' + Degree.ofToken k = a → ∀ i,
  Tint U z (p - W.token s k) (f a' m i) (g a' m i))
include le cf cg hp

theorem fringe_tint (i) :
    Tint U z (p - t) (R.fringe f a m i) (R'.fringe g a m i) := by
  have cap (k : Token) : (a - Degree.ofToken k).size ≤ s.shelves :=
    (MI.size_mono (tsub_le_self)).trans ha
  simp only [fringe, Pi.add_apply, Finset.sum_apply]
  refine Tint.add ?_ (Tint.sum fun e _ => ?_)
  · unfold tag
    split
    · rename_i hk
      exact (trim_tint v v' C (cap _) (cf _ (cap _)) (cg _ (cap _))
        (hp .shift trivial _ (tsub_add_cancel_of_le hk) i) (hk.trans le)).mono
          (sub_le_self p T.nonneg)
    · exact Tint.zero
  · unfold tag
    split
    · rename_i hk
      exact propel_tint v v' C T e (cf _ (cap _)) (cg _ (cap _))
        (hp (.pace e) trivial _ (tsub_add_cancel_of_le hk)) i
    · exact Tint.zero

theorem D_tint [ArcTheory] [BarkTheory]
    {i} (h : Tint U z p (f a m i) (g a m i)) (j) :
    Tint U z (p - t - t) (R.D j f a m i) (R'.D j g a m i) := by
  rw [D_slot, D_slot]
  exact ((diagonal_tint v v' C T ha (cf _ ha) (cg _ ha) h j).mono
    (sub_le_self _ T.nonneg)).add
    (((fringe_tint v v' C T ha le cf cg hp i).smul
      (Twin.refl (T.clock v.stage j))).mono (le_of_eq (add_comm (p - t) (-t))))

end Drive

/-! ### Width of the fringe -/

namespace Drive.Valid

variable [Finite σ] {R : Drive s b} {w} (v : R.Valid w)
variable {a : Degree σ} {m : Ink b.Wave} {e r : ℤˣ} {i j : Beat}
include v

omit [Finite σ] in
theorem pace_inventory (nonzero : R.velocity e m j ≠ 0)
    (h : Inventory s R.row w r a m i) :
    Inventory s R.row w r (a + Degree.ofToken (.pace e)) m (i + j) where
  toStock := by
    have y := h.toStock.add (v.velocity_stock nonzero)
    rwa [add_zero] at y
  side dry := by
    have y := h.side (dry.smaller le_self_add)
    obtain ⟨atom, mem, ha⟩ := (v.velocity_support nonzero).2.2.2
    refine ⟨y.atom, fun z p => ?_, fun rr => y.reset ?_⟩
    · by_cases hz : z = e
      · exact ⟨hz.trans (ha.symm.trans (y.atom atom mem)), by intro hm; simp [hm] at mem⟩
      · exact y.pace z (by simpa [Degree.ofToken, MI.basis, hz] using p)
    · simpa [Degree.ofToken, MI.basis] using rr

variable [BarkTheory] {f : Cellar b}

theorem impulse [ElemTheory] (cf : Canvas s R.row w r a f)
    (ha : a.size ≤ s.shelves) (e m i j) :
    StrandBit s b m i (Inventory s R.row w r (a + Degree.ofToken (.pace e)) m i)
      (R.impulse e m (f m) i j) := by
  change StrandBit _ _ _ _ _ ((R.velocity e m j • pulse s j) * f m (i - j))
  by_cases h : R.velocity e m j = 0
  · rw [h, zero_smul, zero_mul]; exact .zero v.bark
  by_cases n : f m (i - j) = 0
  · rw [n, mul_zero]; exact .zero v.bark
  have stock := cf.stock _ _ n
  have ok := (v.velocity_support h).1
  have j' := ok.mono v.row.width.full
  have stripe : Strand s b 0 j (pulse s j) :=
    ⟨v.bark.wave (Strand.seed v.stage j'), uniform_pulse v.stage (v.row.width.mem_beats ok)⟩
  have g := (stripe.smul v.bark (R.velocity e m j)).mul v.bark v.stage
    (cf.thread m (i - j)).toStrand j' (stock.allows.mono v.row.width.full)
    (by simpa using stock.count.card_le.trans ha)
  rw [zero_add, add_sub_cancel] at g
  exact ⟨g, fun _ => by simpa using v.pace_inventory h stock⟩

theorem propel [GenericTheory] [IntegrationTheory] [ElemTheory]
    (cf : Canvas s R.row w r a f)
    (ha : a.size ≤ s.shelves) (e) :
    Canvas s R.row w r (a + Degree.ofToken (.pace e)) (fun m => R.propel e m (f m)) := by
  have lf := impulse_lifts v e cf.lifts
  refine .of_thread ?_ (fun m i => .integral v.bark ?_ (fun j _ => v.impulse cf ha e m i j))
  · exact LiftsOn.integralZ_finite ((LiftsOn.post
      (LiftsOn.id.fst.fst.pair (LiftsOn.id.fst.snd.fst.pair
        (LiftsOn.id.snd.pair LiftsOn.id.fst.snd.snd))) lf : _))
  · exact (LiftsOn.post ((LiftsOn.const m).pair ((LiftsOn.const i).pair LiftsOn.id)) lf : _)

omit v [Finite σ] [BarkTheory] in
theorem shift_stock {r : ℤˣ} : Inventory s R.row w r (Degree.ofToken .shift : Degree σ) 0 0 where
  count := .token _ (by simp)
  allows := .zero
  slow _ _ := rfl
  dc _ _ := rfl
  venue _ := MI.basis_ne (by simp)
  side _ := {
    atom := by simp
    pace := by simp [Degree.ofToken, MI.basis]
    reset := by simp [Degree.ofToken, MI.basis] }

variable [PrismTheory]

omit [Finite σ] in
theorem tail (cf : Canvas s R.row w r a f) (L) :
    Canvas s R.row w r (a + Degree.ofToken .shift)
      (fun m i => (R.tail L m i : KC) • f m i) := by
  refine .of_thread ?_ fun m i => ((cf.thread m i).smul v.bark _).mono ?_
  · exact ((LiftsOn.post (LiftsOn.id.fst.pair LiftsOn.id.snd.fst)
      (v.laws.lifts_tail L)).ofK.mul cf.lifts : _)
  · intro h
    simpa using h.add (shift_stock (R := R))

variable [GenericTheory] [IntegrationTheory] [ElemTheory]

theorem fringe {g : Wick σ b} (cg : Paint s R.row w r g) :
    Paint s R.row w r (R.fringe g) := by
  intro d hd
  have minor (k : Token) : (d - Degree.ofToken k).size ≤ s.shelves :=
    (MI.size_mono tsub_le_self).trans hd
  rw [Drive.fringe, Pi.add_apply, Finset.sum_apply]
  refine Canvas.add v.bark ?_ (.sum v.bark fun e _ => ?_)
  · unfold tag
    split
    · rename_i h
      have ok := v.tail (cg _ (minor .shift)) (lens s (d - Degree.ofToken .shift))
      rwa [tsub_add_cancel_of_le h] at ok
    · exact .zero v.bark
  · unfold tag
    split
    · rename_i h
      have ok := v.propel (cg _ (minor (.pace e))) (minor _) e
      rwa [tsub_add_cancel_of_le h] at ok
    · exact .zero v.bark

variable [ArcTheory] [TransferTheory] [FilterTheory]

theorem D {g : Wick σ b} (cg : Paint s R.row w r g) (j) :
    Paint s R.row w r (R.D j g) := by
  intro d hd
  refine Canvas.add v.bark (.of_thread ?_ ?_) ((v.fringe cg d hd).smul v.bark _)
  · let F := fun z : Ink b.Wave × Beat × K4 => g d z.1 z.2.1
    have hz : Lifts (fun z => Cal.D j (F z) z.2.2) :=
      LiftsOn.difZ_family (f := F)
        ((LiftsOn.post (LiftsOn.id.fst.fst.pair
          (LiftsOn.id.fst.snd.fst.pair LiftsOn.id.snd)) (cg d hd).lifts : _))
        (fun _ _ => ((cg d hd).uniform _ _).hol _) LiftsOn.id.snd.snd (LiftsOn.const _)
    exact (hz.add ((LiftsOn.const (dt s j * KC.I)).mul (((LiftsOn.post
      (LiftsOn.id.fst.pair LiftsOn.id.snd.fst)
      (v.laws.lifts_damp (lens s d))).ofK).mul (cg d hd).lifts)) : _)
  · intro m i
    have bit := (cg d hd).thread m i
    exact (bit.diff v.bark j).add v.bark ((bit.smul v.bark _).smul v.bark _)

end Drive.Valid

section

variable [Finite σ] [GenericTheory] [IntegrationTheory] [ElemTheory]
variable [ArcTheory] [TransferTheory] [FilterTheory] [PrismTheory] [BarkTheory]
variable {m : Ink b.Wave} {d : Degree σ} {W : Wage b}
variable {R R' : Drive s b} {w w' : ℝ} {r : ℤˣ}
variable (v : R.Valid w) (v' : R'.Valid w')
variable (C : Palette.Couple R R' W d z U) (T : Margin s U t)

open Palette

include v v' C T

/-! ### Iterating for the jet and the two contracts -/

theorem tint_two (hd : d.size ≤ s.shelves) {f g : Wick σ b}
    (cf : Paint s R.row w r f) (cg : Paint s R'.row w' r g)
    (hp : ∀ a k, a + k = d → k = 0 ∨ TickCost k →
      At U a m z (p - W.sum s k 0) f g) :
    At U d m z p f g ∧
      (∀ j, At U d m z (p - t - t) (R.D j f) (R'.D j g)) ∧
      (∀ j k, At U d m z (p - t - t - t - t) (R.DD j k f) (R'.DD j k g)) := by
  have lo := hp d 0 (add_zero d) (.inl rfl)
  rw [W.sum_zero, sub_zero] at lo

  have below (j) (hj : Token.Moving j) a (ha : a + Degree.ofToken j = d) (i) :
      Tint U z (p - W.token s j) (f a m i) (g a m i) := by
    have y := hp a _ ha (.inr ⟨j, hj, .inl rfl⟩)
    rw [W.sum_token] at y
    exact y i
  have one (j) (i) : Tint U z (p - t - t) (R.D j f d m i) (R'.D j g d m i) :=
    Drive.D_tint v v' C T hd le_rfl cf cg below (lo i) j
  refine ⟨lo, one, fun j k i => ?_⟩
  have chain (l n) : Tint U z (p - t - t - t - t)
      (R.D l (R.D n f) d m i) (R'.D l (R'.D n g) d m i) := by
    refine Drive.D_tint v v' C T hd le_rfl (v.D cf n) (v'.D cg n) ?_ (one n i) l
    intro u hu a ha i'
    have le : a ≤ d := ha ▸ le_self_add
    have eq : p - t - t - W.token s u = p - W.token s u - t - t := by abel
    rw [eq]
    refine Drive.D_tint v v' C T ((MI.size_mono le).trans hd) le cf cg ?_
      (below u hu a ha i') n
    intro w hw b' hb i''
    have y := hp b' (Degree.ofToken w + Degree.ofToken u)
      (by rw [← add_assoc, hb, ha]) (.inr ⟨w, hw, .inr ⟨u, hu, rfl⟩⟩)
    rw [W.sum_add_token, W.sum_token, add_comm, ← sub_sub] at y
    exact y i''
  rw [R.DD_slot, R'.DD_slot]
  have hhalf : Price 0 (EE.half : KC) := by
    simpa [EE.half, ← one_add_one_eq_two] using Price.complex (2⁻¹)
  exact (((chain j k).add (chain k j)).smul (Twin.refl hhalf)).mono (zero_add _).ge

theorem tint_jet (hd : d.size ≤ s.shelves)
    {f g : Shelf σ b MF} (cf : ∀ a, Plate s R.row w r a (f a))
    (cg : ∀ a, Plate s R'.row w' r a (g a))
    (hp : ∀ a k, a + k = d → k = 0 ∨ TickCost k →
      At U a m z (p - W.sum s k 0) f g) :
    MJ.Pairs (At U d m z (p - 4 * t)) (R.jet f) (R'.jet g) := by
  have aux (i j) := tint_two v v' C T hd (f := cord f i j) (g := cord g i j)
    (fun d _ => (cf d).entry v.bark i j) (fun d _ => (cg d).entry v'.bark i j)
    (fun a k ha hk b X hx => (hp a k ha hk b X hx).entry i j)
  have fee : p - 4 * t ≤ p ∧ p - 4 * t ≤ p - t - t ∧ p - 4 * t ≤ p - t - t - t - t := by
    constructor
    · linarith only [T.nonneg]
    constructor <;> linarith only [T.nonneg]
  exact {
    g i j b X hx := ((aux i j).1 b X hx).mono fee.1
    dg k i j b X hx := ((aux i j).2.1 k b X hx).mono fee.2.1
    ddg k l i j b X hx := ((aux i j).2.2 k l b X hx).mono fee.2.2 }

omit v v' C T

theorem panel (s : Stage) (b : Book) (σ : Type) [Finite σ] : Panel s b σ where
  reference v v' _ _ scope := FaceCost.reference v.toValid v'.toValid scope
  jet {R R' _ _} v v' {U l} scope {_ z d} hd {m p} C small {_ f g} cf cg hp := by
    have pair := tint_jet v v' C scope.margin hd cf cg hp
    have fee : p - l ≤ p - 4 * (l / 10) := by linarith only [scope.nonneg]
    have at_unit {x y : K4 → KC} (h : ∀ X ∈ U, Twin z (-l) (x X) (y X)) :
        At U d m z (p - l) (unit b x) (unit b y) := by
      intro i X hx
      rw [unit, unit]
      split
      · rename_i e
        exact (h X hx).mono (by linarith only [small e.1 e.2.1])
      · exact Twin.zero
    constructor
    · exact {
        g i j b X hx := (pair.g i j b X hx).mono fee
        dg k i j b X hx := (pair.dg k i j b X hx).mono fee
        ddg k n i j b X hx := (pair.ddg k n i j b X hx).mono fee
        di := at_unit fun _ => FaceCost.det v.toValid v'.toValid scope C.close
        base := at_unit fun _ hx =>
          (FaceCost.toneMass v.toValid v'.toValid scope C.close hx).mono
            (by linarith only [scope.nonneg])
        lam := at_unit fun _ _ => (FaceCost.lam v.toValid v'.toValid C.close).mono
          (neg_nonpos.mpr scope.nonneg) }
    · intro L hl
      have fee' : p - l ≤ -s.ny (s.v 230.466) + (p - 4 * (l / 10)) :=
        by linarith only [scope.nonneg, scope.margin.roll]
      have ro {x y : Wick σ b} (h : At U d m z (p - 4 * (l / 10)) x y) :
          At U d m z (p - l) (roll L x) (roll L y) :=
        fun i X hx => ((Twin.refl (roll_price hl m)).mul (h i X hx)).mono fee'
      exact ⟨fun i j => ro (pair.g i j), fun k i j => ro (pair.dg k i j),
        fun k n i j => ro (pair.ddg k n i j)⟩

end

omit [Request] [Design] [Forecast] in
theorem Wage.self_diff {W : Wage b} {r : Row b} : W.Pays (r - r) U z := by
  have eq : r - r = 0 := by
    change Row.mk (_ - _) (_ - _) (_ - _) (_ - _) (_ - _) = _
    simp only [sub_self]
    rfl
  rw [eq]
  exact ⟨fun _ => Price.zero, fun _ => Price.zero, fun _ _ => Price.zero, Price.zero, Price.zero⟩

theorem Wage.Pays.selfCouple {W : Wage b} {R : Drive s b}
    (h : W.Pays R.row U) (d : Degree σ) (z : ℝ) : Palette.Couple R R W d z U := by
  refine ⟨?_, fun _ => ?_, h, h, Wage.self_diff⟩
  · simp [Prism.Close, Soft.ClosePilot]
  · simp

namespace Drive.Valid

variable [Finite σ] [GenericTheory] [IntegrationTheory] [ElemTheory]
variable [ArcTheory] [TransferTheory] [FilterTheory] [PrismTheory] [BarkTheory]
variable {R : Drive s b} {w : ℝ} {r : ℤˣ}
variable (v : R.Valid w)
include v

theorem wear {W : Wage b} {d : Degree σ} {m : Ink b.Wave} (hd : d.size ≤ s.shelves)
    (wh : W.Pays R.row)
    {f : Shelf σ b MF} (cf : ∀ a, Plate s R.row w r a (f a))
    (hp : ∀ a k, a + k = d → TickCost k →
      Price (p + Prism.depot s - W.sum s k 0) (f a m)) (i) :
    R.Wears f d m i p := by
  let g (a) := if a = d then 0 else f a
  have zero : g d = 0 := ite_eq_left rfl
  have low (a) (ha : a < d) : f a = g a := (ite_eq_right ha.ne).symm
  have cg (a) : Plate s R.row w r a (g a) := by
    unfold g
    split
    · exact .zero v.bark
    · exact cf a
  have hg (a k : Degree σ) (eq : a + k = d) (tick : k = 0 ∨ TickCost k) :
      Price (p + Prism.depot s - W.sum s k 0) (g a m) := by
    unfold g
    split
    · exact Price.zero
    refine hp a k eq (tick.resolve_left fun h => ?_)
    rw [h, add_zero] at eq; contradiction
  have paid := tint_jet v v (wh.selfCouple d 0) (Margin.wear s) hd cg cg
    (fun a k eq tick j X _ => .refl (((hg a k eq tick).apply j).apply X))
  have pf := make_swatch v.toValid v.bark (fun h => v.D h) cf
  have pg := make_swatch v.toValid v.bark (fun h => v.D h) cg
  have fee : p ≤ p + Prism.depot s - 4 * (Prism.depot s / 10) := by
    linarith only [(Margin.wear s).nonneg]
  have use {a b c : KM} (eq : a - b = c) (h : Price p b) : Price p (a - c) := by
    rw [← eq, sub_sub_cancel]
    exact h
  have top : f d m i - g d m i = f d m i := by rw [zero]; exact sub_zero _
  constructor
  · intro j
    refine price_pi_iff.mpr fun X => ?_
    have eq := jet_delta_dg m i low pf pg hd j X
    rw [top] at eq
    exact use eq (price_matrix_iff.mpr fun k l => (paid.dg j k l i X trivial).left.mono fee)
  · intro j k
    refine price_pi_iff.mpr fun X => ?_
    have eq := jet_delta_ddg m i low pf pg hd j k X
    rw [top] at eq
    exact use eq (price_matrix_iff.mpr fun l t => (paid.ddg j k l t i X trivial).left.mono fee)

theorem cargo_ok [RecipeTheory] [ProfileTheory] : R.Cargo w σ where
  through := v.through_plate
  ship := Paint.ship v.row.width.full
  D := fun h => v.D h
  roll h _ hl := h.rolling hl.lifts
  manifest := make_manifest v.toValid v.bark v.row.width.full (fun h => v.D h)
  wears cf _ _ _ _ hd _ wh hp := v.wear hd wh cf hp _

end Drive.Valid

end

theorem makeCargoTheory [Request] [Design] [Forecast]
    [GenericTheory] [IntegrationTheory] [ElemTheory]
    [ArcTheory] [TransferTheory] [FilterTheory] [PrismTheory] [BarkTheory]
    [ProfileTheory] [∀ [Zoom], RecipeTheory] :
    CargoTheory where
  cargo v _ _ := v.cargo_ok

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.J.Pod.makeCargoTheory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Pod
