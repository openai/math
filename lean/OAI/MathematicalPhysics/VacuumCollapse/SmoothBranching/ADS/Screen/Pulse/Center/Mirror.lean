module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse.Center.Circuit
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Tip.Germ
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.TipScale
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse.Coupon

/-!
# Center solver

Proves `CenterTheory` (`centerTheory`, at the end of the file). Flat
short-units scattering through a source with an end at the center.
Three main steps:

* slicing and stitching of buds
* solve the positive germ, then clear a ball
* retarded and plane waves

See also ADS qpre (center construction).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse.Center

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

-- Internal use in a single solver; keep a uniform environment through
-- calculations using the same set of APIs.

set_option linter.unusedSectionVars false

@[expose] public section
noncomputable section

section

open ZoomCalc AxK Ext Filter Tip Wire
open scoped Matrix FastCenter

variable [ArcTheory] [GenericTheory] [IntegrationTheory] [TimeTheory] [KmanTheory]
  [TransferTheory] [FilterTheory] [KBridgeTheory] [ElemTheory]
  [Neck.TateTheory] [Neck.ExpansionTheory] [Neck.NeckTheory] [Tip.GermTheory]

local notation "Ix" => Fin 4
local notation "V" => (Fin 4 → K)
local notation "M" => Matrix (Fin 4) (Fin 4) K

/-!
## Spatial slices at the puncture

Set up for the germ iteration. The centered ball is scaled to `budSet`;
a spatial slice includes this scaling. `Deep` is membership in the bud
(germ) class at all times. We characterize the leading part of a spacetime
operator by looking instead at the stationary one. The difference gains
one order in radius; the stationary part is exactly the Tip operator after
scaling.
-/

section

open scoped FastAdd

variable [Zoom] {S : Bank}
variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  {RA : Type} [Reps A RA] [AddCommGroup RA] [Module ℝ RA] [RepsCart A RA]

def wind (j : ℝ) (t : K) (x : V) := ktx t (mon j • ksp x)
def slice (j : ℝ) (k : ℤ) (a : Wire S A) (t : K) (x : V) :=
  mon j ^ (-k) • a (wind j t x)

def scaled (j : ℝ) (k : ℤ) (f : V → A) (x : V) :=
  mon j ^ (-k) • f (mon j • x)

def Deep (j : ℝ) (k : ℤ) (a : Wire S A) :=
  ∀ t, Bud S.p k (slice j k a t)

def PaysIn (j : ℝ) (k : ℤ) (v : ℝ) (a : Wire S A) :=
  ∀ q, j < q → Pays q (v + k*q) a

structure Leading (j : ℝ) (k : ℤ) (a : Wire S A) (F : K → V → A) : Prop where
  deep : Deep j k a
  root (t : K) : Set.EqOn (Bud.root k (slice j k a t)) (scaled j k (F t)) punctured

variable {j q q' v : ℝ} {t : K} {k : ℤ} {x y : V}

lemma exact_zpow {z : K} (h : ExactPrice q z) (k : ℤ) : ExactPrice (k*q) (z^k) := by
  cases k with
  | ofNat n => simpa using h.pow n
  | negSucc n =>
    rw [show Int.negSucc n = -((n+1 : ℕ) : ℤ) by omega]
    rw [zpow_neg, zpow_natCast, Int.cast_neg, Int.cast_natCast, neg_mul]
    exact (h.pow _).inv

lemma srad_wind : srad (wind j t x) = mon j * srad x := by
  rw [wind, ← ksp_smul, srad_kt, ← srad_eq, srad_scale (mon_pos j).le]

lemma wind_punct (p : x ∈ punctured) : wind j t x ∈ punctured := by
  change 0 < srad _
  rw [srad_wind]; exact mul_pos (mon_pos j) p

lemma wind_shell (h : Shell q x) : Shell (j+q) (wind j t x) := by
  rw [Shell, srad_wind]
  exact (ExactPrice.mon j).mul h

def unroll (j : ℝ) (y : V) := mon (-j) • y

lemma wind_unroll (j) (y) : wind j (y 0) (unroll j y) = y := by
  rw [wind, unroll, ksp_smul, smul_smul, ← mon_add, add_neg_cancel, mon_zero,
    one_smul, ktx_ksp]

lemma unroll_shell (h : Shell q y) : Shell (q-j) (unroll j y) := by
  rw [Shell, unroll, srad_scale (mon_pos _).le, sub_eq_neg_add]
  exact (ExactPrice.mon _).mul h

lemma bud_shell (hx : x ∈ budSet) : ∃ q, 0 < q ∧ Shell q x :=
  let ⟨q, e⟩ := exists_shell hx.1
  ⟨q, e.rad.high_iff.mp hx.2, e⟩

lemma Shell.bud (h : Shell q x) (g : 0 < q) : x ∈ budSet :=
  ⟨h.pos, h.rad.price.high g⟩

lemma unroll_bud (h : Shell q y) (g : j < q) : unroll j y ∈ budSet :=
  (unroll_shell h).bud (sub_pos.mpr g)

lemma discAF_eq (hx : Shell q x) : discAF S.p x = disc (S.p+q) x := by
  ext y
  change High _ (_ • _) ↔ _
  zprice [hx]

variable {a b : Wire S A}

lemma price_iff (hy : Shell q y) (c : A) :
    Price v (srad y ^ (-k) • c) ↔ Price (v+k*q) c := by
  have e := exact_zpow hy (-k)
  rw [Int.cast_neg, neg_mul] at e
  -- peel off the scalar
  constructor
  · intro h
    have p := e.inv.price.smul h
    rwa [inv_smul_smul₀ e.ne_zero, neg_neg, add_comm] at p
  · intro h
    exact (e.price.smul h).mono (by linarith)

lemma slice_weight (a : Wire S A) :
    srad x ^ (-k) • slice j k a t x =
      srad (wind j t x) ^ (-k) • a (wind j t x) := by
  rw [slice, smul_smul, srad_wind, mul_zpow, mul_comm]

lemma PaysIn.slice (h : PaysIn j k v a) (t) : BudPrice k v (slice j k a t) := by
  intro x hx
  obtain ⟨q, g, e⟩ := bud_shell hx
  rw [slice_weight, price_iff (wind_shell e)]
  exact h _ (by linarith) (wind_shell e)

lemma of_slice (h : ∀ t, BudPrice k v (slice j k a t)) : PaysIn j k v a := by
  intro q g y hy
  have e := h (y 0) _ (unroll_bud hy g)
  rwa [slice_weight, wind_unroll, price_iff hy] at e

lemma slice_sub (a b : Wire S A) : slice j k (a-b) t = slice j k a t - slice j k b t :=
  funext fun _ => by rw [Pi.sub_apply, slice, run_sub, smul_sub]; rfl

lemma slice_add (a b : Wire S A) : slice j k (a+b) t = slice j k a t + slice j k b t :=
  funext fun _ => smul_add ..

lemma slice_sta (a : Wire S A) (x) : StationaryAt (slice j k a t) x := by
  intro u
  simp [slice, wind, shiftT]

lemma slice_lifts (a : Wire S A) :
    LiftsOn (Function.uncurry (slice j k a)) (Set.univ ×ˢ punctured) :=
  .smul (.const _) (a.ok.lifts.comp
    (.ktxC LiftsOn.id.fst (.smul (.const _) (lift_sp.callC LiftsOn.id.snd)))
    fun _ hz => wind_punct hz.2)

lemma slice_band (a : Wire S A) (x) : S.T.string (fun t => slice j k a t x) :=
  string_smul (a.band _) _

lemma wind_diff (hy : y ∈ disc q x) : wind j t y ∈ disc (j+q) (wind j t x) := by
  have sp := High.ksp hy
  change High _ (_ - _)
  unfold wind
  rw [← ktx_sub, ← smul_sub, sub_self, ← ksp_sub]
  exact High.ktx High.zero ((ExactPrice.mon j).price.smul_high sp)

lemma slice_disc (a : Wire S A) (hx : Shell q x) {r}
    (hr : S.w (j+q) ≤ j+r) : Hol (slice j k a t) (disc r x) := by
  intro g p d
  exact Arc.smul (.const _) (a.ok.holDisc (wind_shell hx)
    (.ktx (.const t) (.smul (.const _) p.ksp)) fun _ h => High.mono (wind_diff (d h)) hr)

lemma slice_hol (a : Wire S A) (hx : x ∈ punctured) : HolAt (slice j k a t) x :=
  let ⟨q, e⟩ := exists_shell hx
  (slice_disc a e (r := S.w (j+q)-j) (by linarith)).at_disc mem_disc_self

lemma slice_budHol (a : Wire S A) (hj : 0 ≤ j) (hx : x ∈ budSet) :
    Hol (slice j k a t) (discAF S.p x) := by
  obtain ⟨q, g, e⟩ := bud_shell hx
  rw [discAF_eq e]
  exact slice_disc a e (by zprice [S.pos, hj, g])

lemma pd_wind (a : Wire S A) (hx : x ∈ punctured) (i : Ix) :
    pd i (slice j k a t) x = slice j (k-1) (spatial i a) t x := by
  let z := wind j t x
  let v : V := if i = 0 then 0 else mon j • unit i
  have step (u : K) : wind j t (x + u • unit i) = z + u • v := by
    funext l
    cases i using Fin.cases <;> cases l using Fin.cases <;>
      simp [z, v, wind, ksp, unit, Pi.single_apply]
    split <;> ring
  have zp : z ∈ punctured := wind_punct hx
  have e := a.ok.atPoint zp
  have d : HasDifZ (fun y => a (wind j t y)) x (unit i) (difZ a z v) := by
    unfold HasDifZ
    simp_rw [step]
    exact e.hasDifZ v
  refine (d.const_smul (mon j ^ (-k))).difZ.trans ?_
  rw [slice, spatial]
  dsimp [v]
  split
  · rw [run_zero, ← e.difZLinear_apply, map_zero, smul_zero, smul_zero]
  · rw [e.difZ_dir_smul, smul_smul, show -(k-1) = -k + 1 by ring,
      zpow_add₀ (mon_pos _).ne', zpow_one, run_D zp]
    rfl

lemma pp_wind (a : Wire S A) (hx : x ∈ punctured) (i l : Ix) :
    pd i (pd l (slice j k a t)) x = slice j (k-1-1) (spatial i (spatial l a)) t x :=
  (difZ_congr ((near_punct hx).mono fun _ hy => pd_wind a hy l) (unit i)).trans
    (pd_wind _ hx i)

lemma shape_slice {a : Wire S M} (h : Shape a) :
    (slice j k a t x).IsSymm ∧ EvenAt (slice j k a t) x := by
  have e : wind j t (parity x) = parity (wind j t x) := by
    simp [wind, parity, ksp_ktx]
  refine ⟨(h.symm _).smul (mon j ^ (-k)), ?_⟩
  rw [EvenAt, slice, slice, e, h.even, mul_smul_comm, smul_mul_assoc]

lemma bud_ten {a : Wire S M} (h : Shape a) (g : Deep j k a) (t) :
    BudTen S.p k (slice j k a t) :=
  ⟨g t, fun _ _ => (shape_slice h).1, fun _ _ => (shape_slice h).2⟩

lemma div_slice (a : Wire S M) (hx : x ∈ punctured) :
    EE.Spot.divDen level (slice j k a t) x = slice j (k-1) (dryDiv a) t x := by
  rw [div_local (slice_hol a hx) EventuallyEq.rfl]
  simp_rw [pd_wind a hx, slice, dryDiv, run_sum, run_map, Finset.smul_sum, map_smul]

lemma chop_slice {a : Wire S M} (h : Shape a) (hx : x ∈ punctured)
    {f} (e : f =ᶠ[nhdsZ x] slice j 0 a t) :
    chop level f x = slice j (-2) (dryChop a) t x := by
  rw [chop_local (slice_hol a hx) (Eventually.of_forall fun _ => (shape_slice h).1) e]
  simp_rw [pp_wind a hx, slice, dryChop, run_sum, run_map, Finset.smul_sum, map_smul]
  rfl

lemma Deep.zero : Deep j k (0 : Wire S A) := by
  intro t
  simp only [show slice j k (0 : Wire S A) t = 0 from funext fun _ => smul_zero _]
  exact Bud.zero

lemma Deep.add (h : Deep j k a) (g : Deep j k b) : Deep j k (a+b) :=
  fun t => by rw [slice_add]; exact (h t).add (g t)

lemma Deep.sub (h : Deep j k a) (g : Deep j k b) : Deep j k (a-b) :=
  fun t => by rw [slice_sub]; exact (h t).sub (g t)

lemma Deep.sum {ι : Type*} {s : Finset ι} {a : ι → Wire S A} (h : ∀ i, Deep j k (a i)) :
    Deep j k (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact .zero
  | insert e _ ha ih => rw [Finset.sum_insert ha]; exact (h e).add ih

variable {B : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
  {RB : Type} [Reps B RB] [AddCommGroup RB] [Module ℝ RB] [RepsCart B RB]

lemma Deep.map (h : Deep j k a) (L : A →ₗ[K] B) : Deep j k (map L a) :=
  fun t => ((h t).linear L).congr S.pos (fun _ _ => map_smul L _ _)

lemma Deep.dt (h : Deep j k a) (g : PaysIn j k v a) : Deep j k (D 0 a) := by
  intro t
  have arc (x : V) (_ : x ∈ budSet) : Arc (fun u => slice j k a (t+u • (1:K)) x) :=
    ((slice_band a x).band.hol.mono S.hi t) (.add (.const _) (Arc.id.smul (.const _)))
      fun u hu => by simpa [kBall_eq_disc, disc, delta] using hu
  refine (Bud.dif S.pos (fun _ _ => h _) (fun _ _ => g.slice _) arc).congr S.pos ?_
  intro x hx
  have p := wind_punct (j := j) (t := t) hx.1
  have r : 0 < krad (mon j • ksp x) := (srad_kt t (mon j • ksp x)) ▸ p
  exact ((a.D_time r t).const_smul (mon j ^ (-k))).difZ

lemma Deep.down {l : ℤ} (h : Deep j k a) (hl : l ≤ k) : Deep j l a := by
  intro t
  refine (((h t).lower hl).const_smul (mon j ^ (k-l))).congr S.pos ?_
  intro x _
  simp only [slice, smul_smul, ← zpow_add₀ (mon_pos _).ne',
    show k-l + -k = -l by omega]

lemma Deep.D (h : Deep j k a) (g : PaysIn j k v a) (i) : Deep j (k-1) (D i a) := by
  by_cases hi : i = 0
  · exact hi ▸ (h.dt g).down (by omega)
  intro t
  refine ((h t).D S.pos i).congr S.pos fun x hx => ?_
  change pd _ _ _ = _
  rw [pd_wind a hx.1, spatial, ite_eq_right hi]

lemma PaysIn.D (g : PaysIn j k v a) (hj : 0 ≤ j) (i) :
    PaysIn j (k-1) (v-S.p) (D i a) := by
  intro q hq
  refine ((g q hq).D i).mono ?_
  rw [Bank.w, max_eq_right (by linarith [S.pos] : 0 ≤ S.p + q)]
  push_cast
  linarith

lemma Deep.div {a : Wire S M} (h : Deep j k a) (g : PaysIn j k v a) :
    Deep j (k-1) (Div a) := by
  rw [op_eq]
  exact Deep.sum fun i => (h.D g i).map _

lemma Deep.chop {a : Wire S M} (h : Deep j 0 a) (g : PaysIn j 0 v a) (hj : 0 ≤ j) :
    Deep j (-2) (Chop a) := by
  rw [Chop_eq]
  exact Deep.sum fun i => Deep.sum fun l => ((h.D g l).D (g.D hj l) i).map _

lemma same_root {f g : V → A} (hf : Bud S.p k f) (hg : Bud S.p k g)
    (d : BudPrice (k+1) v (f-g)) :
    Set.EqOn (Bud.root k f) (Bud.root k g) punctured := by
  obtain ⟨q, e⟩ := hg.bounded
  apply hf.root_unique S.pos (hg.note_root S.pos) (q := min v q)
  rw [← sub_add_sub_cancel f g]
  exact (d.mono (min_le_left ..)).add ((hg.price_remainder S.pos e).mono (min_le_right ..))

lemma root_Chop {a : Wire S M} (hs : Shape a) (h : Deep j 0 a) (g : PaysIn j 0 v a)
    (hj : 0 ≤ j) (hx : x ∈ punctured) :
    Bud.root (-2) (slice j (-2) (Chop a) t) x =
      chop level (Bud.root 0 (slice j 0 a t)) x := by
  have hz := bud_ten hs h t
  refine Eq.trans ?_ (hz.root_chop S.pos hx)
  refine same_root (h.chop g hj t) (hz.chopped S.pos).toBud
    (v := v-S.p) ?_ hx
  intro y hy
  rw [Pi.sub_apply, chop_slice hs hy.1 EventuallyEq.rfl, ← Pi.sub_apply, ← slice_sub]
  obtain ⟨q, r, e⟩ := bud_shell hy
  have small := (g (j+q) (by linarith)).minus_dryChop (wind_shell (t := t) e)
  rw [price_iff e, slice]
  norm_num
  zprice [small, hj, r, S.pos]

variable {F G : K → V → A}

lemma root_add {f g : V → A} (hf : Bud S.p k f) (hg : Bud S.p k g) :
    Bud.root k (f+g) = Bud.root k f + Bud.root k g :=
  hf.root_add hg

lemma root_sub {f g : V → A} (hf : Bud S.p k f) (hg : Bud S.p k g) :
    Bud.root k (f-g) = Bud.root k f - Bud.root k g := by
  have h : Bud S.p k (f-g) := hf.sub hg
  rw [eq_sub_iff_add_eq, ← root_add h hg, sub_add_cancel]

lemma Leading.sub (h : Leading j k a F) (g : Leading j k b G) :
    Leading j k (a-b) (F-G) := by
  refine ⟨h.deep.sub g.deep, fun t x hx => ?_⟩
  rw [slice_sub, root_sub (h.deep t) (g.deep t), Pi.sub_apply, h.root t hx, g.root t hx]
  exact (smul_sub ..).symm

lemma Leading.add_zero (h : Leading j k a F) (g : Leading j k b 0) :
    Leading j k (a+b) F := by
  refine ⟨h.deep.add g.deep, fun t x hx => ?_⟩
  rw [slice_add, root_add (h.deep t) (g.deep t), Pi.add_apply, h.root t hx, g.root t hx]
  simp [scaled]

lemma slice_shift (a : Wire S A) :
    scaled q k (slice j k a t) x = slice (j+q) k a t x := by
  simp only [scaled, slice, wind, ksp_smul, smul_smul, mon_add, mul_zpow]
  rw [mul_comm (_ ^ _) (_ ^ _)]

lemma scaled_add (f : V → A) :
    scaled q k (scaled j k f) x = scaled (j+q) k f x := by
  simp only [scaled, smul_smul, mon_add, mul_zpow]
  rw [mul_comm (_ ^ _) (_ ^ _)]

lemma transfer {j' : ℝ} (hj : j ≤ j') {f : K → V → A}
    (hf : ∀ t, Bud S.p k (f t))
    (root : ∀ t, Set.EqOn (Bud.root k (f t)) (scaled j k (F t)) punctured)
    (e : ∀ t x, x ∈ budSet → High (j'-j) (srad x) → f t x = slice j k a t x) :
    Leading j' k a F := by
  have price : Price 0 (mon (j'-j)) := by zprice [hj]
  have b (t) : Bud S.p k (fun x => f t (mon (j'-j) • x)) :=
    (hf t).scale S.pos (mon_pos _) price
  have d (t) : Bud S.p k (scaled (j'-j) k (f t)) := (b t).const_smul _
  have add : j+(j'-j) = j' := by ring
  have eq (t) : Set.EqOn (scaled (j'-j) k (f t)) (slice j' k a t) budSet := by
    intro x hx
    have hi : High (j'-j) (srad (mon (j'-j) • x)) := by
      rw [srad_scale (mon_pos _).le]
      zprice [hx.2]
    rw [scaled, e t _ ⟨scale_mem (mon_pos _) hx.1, hi.mono (sub_nonneg.mpr hj)⟩ hi]
    simpa only [add, scaled] using slice_shift (q := j'-j) (j := j) (k := k) (t := t) (x := x) a
  refine ⟨fun t => (d t).congr S.pos (eq t), fun t x hx => ?_⟩
  rw [← (d t).root_congr (eq t)]
  refine (congrFun ((b t).root_linear ((mon (j'-j) ^ (-k)) • LinearMap.id)) x).trans ?_
  dsimp
  rw [(hf t).root_scale (mon_pos _) price hx]
  dsimp
  rw [root t (scale_mem (mon_pos _) hx)]
  change scaled (j'-j) k (scaled j k (F t)) x = _
  rw [scaled_add, add]

lemma Leading.shrink {j'} (h : Leading j k a F) (hj : j ≤ j') : Leading j' k a F :=
  transfer hj h.deep h.root (fun _ _ _ _ => rfl)

lemma chord_at {f : V → M} (h : Chord S.p 0 f) (hx : x ∈ punctured) : HolAt f x := by
  obtain ⟨q, e⟩ := exists_shell hx
  have l := h.hol x hx
  rw [discAF_eq e] at l
  exact l.at_disc mem_disc_self

lemma scaled0 (f : V → A) : scaled j 0 f = fun x => f (mon j • x) :=
  funext fun x => by simp [scaled]

lemma Leading.chop {a : Wire S M} {F : K → V → M}
    (h : Leading j 0 a F) (hs : Shape a) (g : PaysIn j 0 v a)
    (hj : 0 ≤ j) (f : ∀ t, Chord S.p 0 (F t)) :
    Leading j (-2) (Chop a) (fun t => chop level (F t)) := by
  refine ⟨h.deep.chop g hj, fun t x hx => ?_⟩
  rw [root_Chop hs h.deep g hj hx]
  have c := (f t).scale (mon_pos j)
  have es := h.root t
  rw [scaled0] at es
  have loc {g} := chop_local (f := g) (chord_at c hx)
    ((near_punct hx).mono fun _ hy => c.symm _ hy)
  rw [loc ((near_punct hx).mono fun _ hy => es hy), ← loc EventuallyEq.rfl,
    chop_scale (chord_at (f t) (scale_mem (mon_pos _) hx)), scaled]
  rw [neg_neg, show (2 : ℤ) = ((2:ℕ) : ℤ) by rfl, zpow_natCast]

lemma dir_scale (j) (hx : x ∈ punctured) : dir (mon j • x) = dir x := by
  have n : srad (mon j • x) ≠ 0 := ne_of_gt (scale_mem (mon_pos j) hx)
  apply Subtype.ext
  apply smul_right_injective _ n
  dsimp
  rw [radial_y, ksp_smul, srad_scale (mon_pos _).le, mul_smul, radial_y]

lemma slice_ray {T : BandSpec} {a : Wire S M} (n) :
    Bud.ray k (slice T.j k a t) n = ray T k a t n := by
  funext r
  rw [Bud.ray, slice, ray, wind, ksp_ktx, smul_smul, smul_smul, BandSpec.b,
    mul_zpow, mul_comm (_ ^ _)]

lemma root_stem (T : BandSpec) (a : Wire S M) (hx : x ∈ punctured) :
    Bud.root k (slice T.j k a t) x = scaled T.j k (stem T k a t) x := by
  rw [Bud.root, Note.make, scaled, stem, srad_scale (mon_pos _).le]
  simp only [slice_ray, ← dir.eq_def, dir_scale _ hx, BandSpec.b]
  rw [mul_div_cancel_left₀ _ (mon_pos _).ne', smul_smul, mul_zpow,
    ← mul_assoc, ← zpow_add₀ (mon_pos _).ne', neg_add_cancel, zpow_zero, one_mul]

lemma ray_congr {f g : V → M} (h : Set.EqOn f g punctured) (T : BandSpec) (k t n) :
    Set.EqOn (ray T k f t n) (ray T k g t n) (Neck.belt 0) :=
  fun _ hx => congrArg (_ • ·) (h (punct_pt (mul_pos (mon_pos _) hx.1)))

lemma start_leading {a : Wire S M} {f : V → M}
    (h : Coil S.p S.T k v f) (e : Set.EqOn f a.run punctured) (hj : 0 ≤ S.T.j) :
    Leading S.T.j k a (stem S.T k f) := by
  have g : PaysIn S.T.j k v a := by
    intro q _ y hy
    rw [← e hy.p, ← price_iff hy]
    exact h.price y hy.p
  have l (t) : LiftsOn (slice S.T.j k a t) budSet :=
    (slice_lifts a).comp (.pair (.const _) .id) fun _ hx => ⟨trivial, hx.1⟩
  refine ⟨fun t => ⟨l t, fun _ => slice_budHol a hj, fun _ _ => slice_sta a _,
    ⟨_, g.slice t⟩, fun n => ?_⟩, fun t x hx => ?_⟩
  · rw [slice_ray]
    exact (h.neck _ _).congr (ray_congr e _ _ _ _)
  · rw [root_stem _ _ hx, scaled, scaled, stem, stem,
      (h.neck _ _).coeff_congr (ray_congr e _ _ _ _)]

lemma Deep.ray {T : BandSpec} {a : Wire S M} (h : Deep T.j k a) (t n) :
    Neck.End (ray T k a t n) :=
  slice_ray n ▸ (h t).neck n

lemma Leading.stem_eq {T : BandSpec} {a : Wire S M} {F}
    (h : Leading T.j 0 a F) (t) (hx : x ∈ punctured) : stem T 0 a t x = F t x := by
  have hy := scale_mem (mon_pos (-T.j)) hx
  have e := h.root t hy
  simpa only [root_stem T a hy, scaled0, smul_smul, ← mon_add,
    add_neg_cancel, mon_zero, one_smul] using e

lemma Deep.sentinel {m} (h : Deep j k a) (hj : j < m)
    (g : ∀ q, j < q → q < m → Pays q (v+k*q) a) : PaysIn j k v a := by
  apply of_slice
  intro t x hx
  have e := h t
  have ex : srad x ∈ Neck.belt 0 :=
    ⟨hx.1, hx.2, by rw [zero_div]; exact .zero⟩
  have p (n) : Neck.OuterCheck 0 v (Bud.ray k (slice j k a t) n) := by
    intro u hu
    refine ⟨m-j, sub_pos.mpr hj, fun z hz low => ?_⟩
    obtain ⟨q, s⟩ := exists_exact hz.1.ne'
    have pt : Shell q (point 0 z n) := by rwa [Shell, srad_pt hz.1]
    change Price _ (_ • slice _ _ _ _ (point 0 z n))
    nth_rw 1 [← srad_pt (n := n) (t := 0) hz.1]
    rw [slice_weight, price_iff (wind_shell pt)]
    exact (g _ (by zprice [s, hz.2.1]) (by zprice [s, low])).mono
      (by linarith) (wind_shell pt)
  have r := (e.neck (dir x)).sentinel_end (p _) _ ex
  simpa only [Bud.ray, radial_y, slice, wind, ksp_ktx] using r

/-! ## Grafting a time-dependent bud -/

structure Shoot (S : Bank) (k : ℤ) (v : ℝ) (f : K → V → M) : Prop where
  ten (t : K) : BudTen S.p k (f t)
  price (t : K) : BudPrice k v (f t)
  lifts : LiftsOn (Function.uncurry f) (Set.univ ×ˢ budSet)
  band (x : V) : x ∈ budSet → S.T.string (fun t => f t x)

lemma shoot_slice {a : Wire S M} (hs : Shape a) (h : Deep j k a)
    (g : PaysIn j k v a) : Shoot S k v (slice j k a) :=
  ⟨bud_ten hs h, g.slice, (slice_lifts _).mono (fun _ hx => ⟨hx.1, hx.2.1⟩),
    fun _ _ => slice_band _ _⟩

lemma shoot_knot {κ : K → V → M} (h : Knot S.p S.T v κ) :
    Shoot S 0 v (fun t => scaled j 0 (κ t)) := by
  simp_rw [scaled0]
  exact
    { ten := fun t => BudTen.of_chord ((h.chord t).scale (mon_pos _))
      price := fun t x hx => by
        rw [neg_zero, zpow_zero, one_smul]
        exact h.price _ _ (scale_mem (mon_pos _) hx.1)
      lifts := h.lifts.comp (LiftsOn.id.fst.pair (.smul (.const _) LiftsOn.id.snd))
        fun _ hx => ⟨trivial, scale_mem (mon_pos _) hx.2.1⟩
      band := fun x hx => h.band _ (scale_mem (mon_pos _) hx.1) }

def sprout (j : ℝ) (f : K → V → M) (y : V) := f (y 0) (wind (-j) 0 y)

lemma bud_loc (e : Shell q y) (h : j < q) : wind (-j) 0 y ∈ budSet :=
  (wind_shell e).bud (by linarith)

lemma wind_light (e : Shell q y) {z} (l : Lamp S q y z) :
    wind (-j) 0 z ∈ discAF S.p (wind (-j) 0 y) := by
  rw [discAF_eq (wind_shell e)]
  change High _ (_ - _)
  rw [wind, wind, ← ktx_sub, ← smul_sub, sub_self]
  exact .ktx High.zero (by zprice [l.space])

variable {j' : ℝ} {f : K → V → M}

lemma sprout_hol (h : Shoot S 0 v f) (g : j < q) (e : Shell q y) :
    Hol (sprout j f) (light S q y) := by
  have b := bud_loc e g
  have c : Hol (Function.uncurry f) (disc 0 (y 0) ×ˢ discAF S.p (wind (-j) 0 y)) :=
    hol_prod (fun t _ => (h.ten t).hol _ b) fun x hx =>
      (h.band _ (GermTheory.disc_subset S.pos _ b hx)).band.hol.mono S.hi _
  intro z a d
  exact c ((a.apply 0).pair (.ktx (.const _) (.smul (.const _) a.ksp)))
    fun _ hu => ⟨Lamp.time (d hu), wind_light e (d hu)⟩

lemma sprout_roll (h : Shoot S 0 v f) (g : j < j') : Roll S (shaded j' (sprout j f)) := by
  apply shade_roll g
  · refine h.lifts.comp ((LiftsOn.id.apply 0).pair (.ktxC (.const _)
      (.smul (.const _) (lift_sp.mono (Set.subset_univ _))))) ?_
    intro y hy
    obtain ⟨q, e⟩ := exists_shell hy.1
    exact ⟨trivial, bud_loc e (e.rad.high_iff.mp hy.2)⟩
  · exact fun q hq y e => sprout_hol h (g.trans_le hq) e
  · intro x xp p
    simp only [sprout, wind, ksp_ktx, ktx_zero]
    obtain ⟨q, e⟩ := exists_exact xp.ne'
    have y : Shell q (ktx 0 x) := by rwa [Shell, srad_kt]
    have b := bud_loc y (g.trans_le (e.price_iff.mp p))
    rw [wind, ksp_ktx] at b
    exact h.band _ b

structure Seed (j v : ℝ) (F : K → V → M) (a : Wire S M) : Prop where
  shape : Shape a
  lead : Leading j 0 a F
  price (q : ℝ) : Pays q v a
  quiet (q : ℝ) : q < 0 → Quiet q a

lemma graft {F} (h : Shoot S 0 v f) (g : j < j') (jp : 0 ≤ j')
    (root : ∀ t, Set.EqOn (Bud.root 0 (f t)) (scaled j 0 (F t)) punctured) :
    ∃ a : Wire S M, Seed j' v F a ∧
      ∀ t q, j'-j < q → ∀ x, Shell q x → slice j 0 a t x = f t x := by
  let a := (sprout_roll h g).wire
  have eq y (hy : y ∈ punctured) : a y = _ := Roll.run_wire _ hy
  have same (t q) (hq : j'-j < q) (x) (hx : Shell q x) :
      slice j 0 a t x = f t x := by
    rw [slice, neg_zero, zpow_zero, one_smul, eq _ (wind_punct hx.p), shaded,
      shade_on (wind_shell hx) (by linarith), one_smul, sprout]
    have sta := (h.ten t).sta _ (hx.bud (by linarith)) (-(x 0))
    simpa only [wind, ksp_ktx, smul_smul, ← mon_add, neg_add_cancel, mon_zero,
      one_smul, ktx_zero, shiftT, add_neg_cancel] using sta
  have off {q y} (e : Shell q y) (l : q < j') : a y = 0 := by
    rw [eq y e.p, shaded, shade_off e l, zero_smul]
  have ten y (hy : y ∈ punctured) : (a y).IsSymm ∧ EvenAt a y := by
    obtain ⟨q, e⟩ := exists_shell hy
    rcases lt_or_ge q j' with l|l
    · have p : Shell q (parity y) := by rwa [Shell, parity_rad]
      rw [EvenAt, off e l, off p l, mul_zero, zero_mul]
      exact ⟨Matrix.isSymm_zero, rfl⟩
    have b := bud_loc e (g.trans_le l)
    have p : wind (-j) 0 (parity y) = parity (wind (-j) 0 y) := by
      simp [wind, parity, ksp_ktx]
    rw [EvenAt, eq y hy, eq _ (parity_punct.mpr hy), shaded, shaded, sprout, sprout, p,
      parity_apply]
    simp only [sgn, ↓reduceIte, one_mul, shade, parity_rad]
    rw [(h.ten _).even _ b, mul_smul_comm, smul_mul_assoc]
    exact ⟨((h.ten _).symm _ b).smul _, rfl⟩
  refine ⟨a, ⟨Shape.make (fun y hy => (ten y hy).1) (fun y hy => (ten y hy).2),
    transfer g.le (fun t => (h.ten t).toBud) root ?_, ?_,
    fun q l => Quiet.mk (fun _ e => off e (l.trans_le jp))⟩, same⟩
  · intro t x hx high
    obtain ⟨q, _, e⟩ := bud_shell hx
    exact (same t q (e.rad.high_iff.mp high) x e).symm
  · intro q y e
    rcases lt_or_ge q j' with l|l
    · rw [off e l]; exact .zero
    have pr := h.price (y 0) _ (bud_loc e (g.trans_le l))
    rw [neg_zero, zpow_zero, one_smul] at pr
    rw [eq y e.p, shaded, sprout]
    simpa only [zero_add] using (shade_price (w := j') (y := y)).smul pr

lemma plant {κ} (h : Knot S.p S.T v κ) (hj : 0 ≤ j) :
    ∃ a : Wire S M, Seed j v κ a := by
  have r (t) : Set.EqOn (Bud.root 0 (scaled (j-1) 0 (κ t))) (scaled (j-1) 0 (κ t)) punctured := by
    rw [scaled0]
    exact Bud.root_note ((h.chord t).scale (mon_pos _)).toNote S.pos
  obtain ⟨a, g, _⟩ := graft (shoot_knot h) (sub_one_lt j) hj r
  exact ⟨a, g⟩

end

/-!
## The positive-germ correction and passage to a hollow source

On the germ, improve a solution by applying Tip's positive-germ
solver on spatial slices. The distinction between spacetime and purely
spatial operators is lower order, paying one radius. In particular
one can budget the dry-divergence defect at each step using the
known spacetime divergence (Ward for the residual) and the *current*
residual bound. Iteration to a target budget takes finitely many steps.
For compatibility of this procedure with the temporal band we use the
same linear coupon trick as Turbo.

Now cut away the small ball, correct the divergence away from it, and
convert the resulting source so that applying a scalar wave inverse
will give the metric perturbation.
-/

section

variable [Zoom] {S : Bank}

open Coupon

variable {v W H q j j' : ℝ}
variable {f : K → V → M}

def Bank.terms (S : Bank) : Coupon.Terms where
  lower := S.T.lower
  l := S.T.l-S.T.r
  h := S.T.h-S.T.r
  support := {t | Price (-S.T.β) t}

lemma Shoot.time_lifts (h : Shoot S (-2) v f) {x} (hx : x ∈ budSet) :
    Lifts (fun t => f t x) :=
  h.lifts.comp (LiftsOn.id.pair (.const _)) fun _ _ => ⟨trivial, hx⟩

lemma Shoot.meets (h : Shoot S (-2) v f) : MeetsOn S.terms budSet f where
  lifts := h.lifts
  meets x hx := {
    gap := (h.band x hx).band.gap
    fixed := fun _ e => funext fun _ => LP_of_hol (h.time_lifts hx)
      ((h.band x hx).band.hol _) e
    off := fun _ ht => mute (h.band _ hx) ht }

lemma Shoot.coupon_price (h : Shoot S (-2) v f) (i) :
    BudPrice (-2) v (coupons f i) :=
  fun _ hx => price_smul_coupon isGasket (h.time_lifts hx) (fun t => h.price t _ hx) i

lemma Shoot.coupon_ten (h : Shoot S (-2) v f) (i) :
    BudTen S.p (-2) (coupons f i) where
  toBud := by
    refine Bud.integral (μ := unitZ)
      (f := fun u x => i.pay u • f (i.atTime u) x) (q := v) S.pos
      (fun u _ => (h.ten _).toBud.const_smul _) (lifts_integrand isGasket h.lifts i _) ?_
    intro u _ x hx
    dsimp
    rw [smul_comm]
    exact ((price_pay isGasket i u).smul (h.price _ x hx)).mono (by rw [zero_add])
  symm x hx := by
    change turnM (coupon (fun t => f t x) i) = coupon (fun t => f t x) i
    rw [← coupon_map]
    exact congrArg (fun g => coupon g i) (funext fun t => (h.ten t).symm _ hx)
  even x hx := by
    rw [EvenAt, ← reflectM_eq, coupons, coupons, ← coupon_map]
    exact congrArg (fun g => coupon g i) (funext fun t =>
      ((h.ten t).even _ hx).trans (reflectM_eq _).symm)

lemma Shoot.remedied (h : Shoot S (-2) v f) :
    Shoot S 0 v (fun t => remedy (f t)) := by
  have r := remedies S.pos
  have g := h.meets.honors isGasket
  have c : HonorsOn S.terms budSet (fun i => remedy (coupons f i)) := by
    refine ⟨r.lifts (fun _ _ => h.coupon_ten _) (fun _ _ => h.coupon_price _) g.lifts, ?_⟩
    intro x _ a i b j d l w
    have e : remedy (a • coupons f i + b • coupons f j) = remedy (d • coupons f l) :=
      r.congr (((h.coupon_ten _).smul _).add ((h.coupon_ten _).smul _))
        fun _ hy => g.honors _ hy w
    rw [r.add ((h.coupon_ten _).smul _) ((h.coupon_ten _).smul _),
      r.smul (h.coupon_ten _), r.smul (h.coupon_ten _), r.smul (h.coupon_ten _)] at e
    exact congrFun e x
  have m := c.meets
  simp_rw [coupons_now isGasket] at m
  refine ⟨fun t => r.good (h.ten _), fun _ => r.price (h.ten _) (h.price _), m.lifts,
    fun x hx => tune ?_ (m.meets x hx).off⟩
  refine { gap := (m.meets x hx).gap, hol := ?_ }
  intro t z a b
  exact r.arc (fun _ _ => h.ten (z _)) (fun _ _ => h.price _)
    (fun y hy => (h.band _ hy).band.hol t a b) x hx

/-! ## A correction step -/

variable {a : Wire S M} {F : K → V → M}

lemma slice_correct (hj : 12 ≤ j)
    (hs : Shape a) (l : Leading j (-2) a F)
    (g : PaysIn j (-2) W a)
    (d : PaysIn j (-3) H (Div a))
    (c : ∀ t, InTune (-2) H (F t)) (t) :
    BudPrice (-2) (min H (W+1))
      (chop level (remedy (slice j (-2) a t)) - slice j (-2) a t) := by
  have g' : PaysIn j (-3) (min H (W+1)) (dryDiv a) := by
    intro q hq
    rw [← sub_sub_cancel (Div a) (dryDiv a)]
    exact ((d q hq).mono (by gcongr; exact min_le_left ..)).sub
      ((g q hq).minus_dryDiv.mono (by push_cast; linarith [min_le_right H (W+1)]))
  apply (remedies S.pos).error (bud_ten hs l.deep t)
  · intro x hx
    rw [div_slice a hx.1]
    exact g'.slice t x hx
  · intro x hx
    rw [l.root t hx, scaled, smul_smul, ← mul_zpow, mul_comm (srad x),
      ← srad_scale (mon_pos j).le]
    exact (c t _ (scale_mem (mon_pos _) hx)).mono (min_le_left ..)

lemma correct (hj : 12 ≤ j) (e : j < j')
    (hs : Shape a) (l : Leading j (-2) a F)
    (g : PaysIn j (-2) W a)
    (d : PaysIn j (-3) H (Div a))
    (c : ∀ t, InTune (-2) H (F t)) :
    ∃ z : Wire S M, Seed j' W 0 z ∧ PaysIn j' (-2) (min H (W+1)) (a-Chop z) := by
  have h := shoot_slice hs l.deep g
  obtain ⟨z, b, m⟩ := graft (F := 0) h.remedied e (by linarith)
    (fun t x hx => by
      rw [(remedies S.pos).corner (h.ten t) hx]
      simp [scaled])
  refine ⟨z, b, fun q hq => ?_⟩
  rw [← sub_add_sub_cancel a (dryChop z)]
  have small := (b.price q).minus_dryChop
  have p : min H (W+1) + ((-2 : ℤ) : ℝ) * q ≤ W-S.w q := by
    push_cast
    zprice [S.small, hj, e, hq]
  have neg {m n : Wire S M} {v} (u : Pays q v (m-n)) : Pays q v (n-m) := by
    rw [← neg_sub, ← zero_sub]
    exact Pays.zero.sub u
  refine Pays.add (neg ?_) (neg (small.mono p))
  intro y hy
  let t := y 0
  have hqq : j'-j < q-j := by linarith
  have s := unroll_shell (j := j) hy
  have loc : remedy (slice j (-2) a t) =ᶠ[nhdsZ (unroll j y)] slice j 0 z t :=
    ⟨q-j, fun _ hx => (m t _ hqq _ (s.near hx)).symm⟩
  have corr := slice_correct hj hs l g d c t _ (s.bud (by linarith))
  rw [Pi.sub_apply, chop_slice b.shape s.p loc, ← Pi.sub_apply, ← slice_sub,
    slice_weight] at corr
  rwa [show t = y 0 from rfl, wind_unroll, price_iff hy] at corr

structure Fed (v H : ℝ) (a : Wire S M) (F κ : K → V → M) : Prop where
  neck : 12 ≤ S.T.j
  order : v ≤ H
  shape : Shape a
  source (r : ℝ) : Pays r (v-2*r) a
  off (r : ℝ) : r < -S.T.β → Quiet r a
  div (r : ℝ) : Pays r (H-2*r-max 0 r) (Div a)
  lead : Leading S.T.j (-2) a F
  knot : Knot S.p S.T v κ
  corner (t : K) : InTune (-2) H (F t - chop level (κ t))

variable {κ : K → V → M}

lemma Fed.step (h : Fed v H a F κ) (sj : S.T.j ≤ j) (e : j < j')
    {m : Wire S M} (b : Seed j (v-4) κ m) (g : PaysIn j (-2) W (a-Chop m)) (hw : v-4 ≤ W) :
    ∃ n, Seed j' (v-4) κ n ∧ PaysIn j' (-2) (min H (W+1)) (a-Chop n) := by
  have hj := h.neck.trans sj
  have jp : 0 ≤ j := by linarith
  have p : PaysIn j 0 (v-4) m := fun q _ => by simpa using b.price q
  have l := (h.lead.shrink sj).sub (b.lead.chop b.shape p jp h.knot.chord)
  have d : PaysIn j (-3) H (Div (a-Chop m)) := by
    rw [map_sub, ward, sub_zero]
    intro q hq
    exact (h.div q).mono (by push_cast; zprice [jp, hq])
  obtain ⟨z, u, g'⟩ := correct hj e (h.shape.sub b.shape.chop) l g d h.corner
  exact ⟨m+z, ⟨b.shape.add u.shape, (b.lead.shrink e.le).add_zero u.lead,
    fun q => (b.price q).add ((u.price q).mono hw),
    fun q x _ => (b.quiet q x _).add (u.quiet q x _)⟩, by rwa [map_add, ← sub_sub]⟩

lemma Seed.price_Chop {m : Wire S M} (b : Seed j v κ m) (q) :
    Pays q (v-4-2*q) (Chop m) := by
  rcases lt_or_ge q 0 with qn|qn
  · exact (b.quiet q qn).chop _
  · exact (b.price q).chop.mono (by zprice [S.small, qn])

lemma Fed.iterate (h : Fed v H a F κ) (sj : S.T.j < j) :
    ∃ m, Seed j (v-4) κ m ∧ PaysIn j (-2) H (a-Chop m) := by
  have le : v-4 ≤ H := by linarith [h.order]
  suffices ∀ n : ℕ, ∃ m, Seed j (v-4) κ m ∧ PaysIn j (-2) (min H (v-4+n)) (a-Chop m) by
    obtain ⟨n, hn⟩ := exists_nat_gt (H-(v-4))
    simpa only [min_eq_left (by linarith : H ≤ v-4+n)] using this n
  intro n
  induction n generalizing j with
  | zero =>
      rw [Nat.cast_zero, add_zero, min_eq_right le]
      obtain ⟨m, u⟩ := plant h.knot (j := j) (by linarith [h.neck])
      exact ⟨m, { u with price := fun q => (u.price q).mono (by linarith) }, fun q _ =>
        ((h.source q).mono (by push_cast; linarith)).sub
          ((u.price_Chop q).mono (by push_cast; linarith))⟩
  | succ n ih =>
      obtain ⟨i, e, d⟩ := exists_between sj
      obtain ⟨m, u, g⟩ := ih e
      rw [show min H (v-4+(n+1:ℕ)) = min H (min H (v-4+n) + 1) by
        push_cast; zprice []]
      exact h.step e.le d u g (le_min le (by simp))

/-! ## Closing up the puncture -/

/-- Packet vanishing on a ball at the input end scale. -/
structure Shells (j v : ℝ) (a : Wire S M) : Prop where
  shape : Shape a
  hollow : Hollow j a
  off (q : ℝ) : q < -S.T.β → Quiet q a
  price (q : ℝ) : Pays q (v-2*q) a

lemma Shells.aim (h : Shells j v a) (hj : j ≤ 15) :
    Shells j (v-76) (aim a) where
  shape := h.shape.aim
  hollow _ l := (h.hollow _ l).aim
  off _ l := (h.off _ l).aim
  price q := by
    rcases lt_or_ge j q with l|l
    · exact (h.hollow _ l).aim _
    · exact (h.price q).aim.mono (by zprice [S.small, hj, l])

lemma encode_shade (w) (h : Shape a) :
    ∃ z : Wire S M, Shape z ∧ ∀ y, z y = shade w y • a y := by
  let z := (a.ok.shade_roll w).wire
  have e y : z y = shade w y • a y := by
    by_cases p : y ∈ punctured
    · exact Roll.run_wire (a.ok.shade_roll w) p
    · rw [z.off _ p, a.off _ p, smul_zero]
  refine ⟨z, ⟨fun y => by rw [e]; exact (h.symm y).smul _, ?_⟩, e⟩
  intro y
  simp only [e, shade, parity_rad, h.pair y, map_smul]

lemma Fed.split (h : Fed v H a F κ) (sj : S.T.j < j) (hj : j ≤ 15) :
    ∃ m c, Seed j (v-4) κ m ∧ Shells j (v-84) c ∧ Div c = 0 ∧
      ∀ q, Pays q (H-76-2*q) (a-Chop m-c) := by
  obtain ⟨i, l, d⟩ := exists_between sj
  obtain ⟨m, u, g⟩ := h.iterate l
  let r := a-Chop m
  have p (q) : Pays q (v-8-2*q) r :=
    ((h.source q).mono (by linarith)).sub ((u.price_Chop q).mono (by linarith))
  have shape : Shape r := h.shape.sub u.shape.chop
  obtain ⟨z, b, e⟩ := encode_shade j shape
  let f := r-z
  have tiny (q) : Pays q (H-2*q) z := by
    intro y hy
    rw [e]
    rcases lt_or_ge q j with l|l
    · rw [shade_off hy l, zero_smul]; exact .zero
    · exact (shade_price.smul (g q (d.trans_le l) hy)).mono (by push_cast; linarith)
  have hole : Hollow j f := by
    intro q l
    exact Quiet.mk fun y hy => by rw [run_sub, e, shade_on hy l, one_smul, sub_self]
  have mutes q (qn : q < -S.T.β) : Quiet q f := by
    have n : Quiet q r := fun _ => (h.off q qn _).sub
      ((u.quiet q (by linarith [S.room])).chop _)
    exact Quiet.mk fun y hy => by rw [run_sub, e, n.off hy, smul_zero, sub_self]
  have pf (q) : Pays q (v-8-2*q) f :=
    (p q).sub ((tiny q).mono (by linarith [h.order]))
  refine ⟨m, clear f, { u with lead := u.lead.shrink d.le },
    ⟨(shape.sub b).clear, fun _ l => (hole _ l).clear, fun _ l => (mutes _ l).clear, ?_⟩,
    div_clear _, ?_⟩
  · intro q
    rcases lt_or_ge j q with l|l
    · exact (hole _ l).clear _
    · exact (pf q).clear.mono (by zprice [S.small, hj, l])
  intro q
  change Pays _ _ (r - _)
  rw [← sub_add_sub_cancel r f, show r-f = z from sub_sub_cancel ..]
  apply Pays.add ((tiny q).mono (by linarith))
  rcases lt_or_ge j q with l|l
  · exact (hole _ l _).sub ((hole _ l).clear _)
  · have p' : Pays q (H-2*q-S.w q) (Div f) := by
      dsimp [f, r]
      rw [map_sub, map_sub, ward, sub_zero]
      exact ((h.div q).mono (by zprice [S.pos])).sub ((tiny q).send cheap_row)
    exact p'.sub_clear.mono (by zprice [S.small, hj, l])

/-! ## Reduction to the regular radiation problem -/

structure Window (S : Bank) where
  endPt : ℝ
  β : ℝ
  reach : ℝ
  pos : 0 < endPt
  low : S.T.β < reach
  high : reach < β

def Window.D (R : Window S) := mon (-R.reach)

lemma Window.wide (R : Window S) : S.T.β < R.β := R.low.trans R.high
lemma Window.big (R : Window S) : 0 < R.β := by linarith [R.wide, S.room]

def Window.out (R : Window S) : Bank where
  p := S.p
  T := { S.T with j := R.endPt, β := R.β }
  pos := S.pos
  small := S.small
  lo := S.lo
  hi := S.hi
  room := S.room.trans R.wide.le
  lower := S.lower

lemma Window.widen (R : Window S) {a : K → M} (h : S.T.string a) :
    R.out.T.string a :=
  ⟨h.band, fun t e => (h.support t e).mono (neg_le_neg R.wide.le)⟩

lemma Window.outer (R : Window S) {r} (h : r ∈ Set.Icc R.D (2*R.D)) :
    0 < r ∧ ExactPrice (-R.reach) r := by
  have hp := lt_of_lt_of_le (mon_pos _) h.1
  unfold Window.D at h
  exact ⟨hp, by zprice +sign [hp, h.1, h.2]⟩

/-- Packet regular through the axis; widths and price required only
out to the (enlarged) cutoff radius. -/
structure Sun (R : Window S) (v : ℝ) (f : V → M) : Prop where
  lifts : Lifts f
  hol (q : ℝ) (y : V) : -R.β ≤ q → Shell q y → Hol f (light S q y)
  band (x : KV 3) : Price (-R.β) x → R.out.T.string (fun t => f (ktx t x))
  symm (y : V) : (f y).IsSymm
  pair (y : V) : f (parity y) = reflectM (f y)
  price (y : V) : Price (-R.β) (srad y) → Price v (f y)
  ray (t : K) (n : KS2) : Arc (fun u => f (point t (mon R.endPt * u) n))

/-- Pure analytic subproblem after removing the singularity. -/
structure Splash (R : Window S) : Prop where
  retarded {j v : ℝ} {c : Wire S M}
    (jn : 0 ≤ j) (hj : j ≤ 15) (e : j < R.endPt)
    (hc : Shells j v c) (d : Div c = 0) :
    ∃ J f, Ringing S.p S.T (v-150) J ∧ Sun R (v-150-2*R.β) f ∧
      (∀ y, Price (-R.β) (srad y) → chop level f y = c y) ∧
      ∀ r ∈ Set.Icc R.D (2*R.D), ∀ t n,
        Price (v-150+R.reach) (r • f (point t r n) - shore (J (t-r) n))
  incoming {v : ℝ} {B : Tail} (h : Ringing S.p S.T v B) :
    ∃ g, Sun R v g ∧ chop level g = 0 ∧
      ∀ r ∈ Set.Icc R.D (2*R.D), ∀ t n,
        Price (v-50+R.reach) (r • g (point t r n) - shore (B (t+r) n - B (t-r) n))

structure Blocklet (S : Bank) (v : ℝ) (f : Wire S M) : Prop where
  shape : Shape f
  price (y : V) : Price v (f y)
  off (y : V) : ¬Price (-S.T.β) (srad y) → f y = 0
  neck (t n) : Neck.End (ray S.T 0 f t n)

lemma Blocklet.mono (h : Blocklet S v a) (e : W ≤ v) : Blocklet S W a :=
  { h with price := fun y => (h.price y).mono e }

lemma Blocklet.coil (h : Blocklet S v a) : Coil S.p S.T 0 v a where
  lifts := a.ok.lifts
  band _ rp := a.ok.band rp
  radius t _ rp := a.ok.rad t rp
  angle t _ rp := a.ok.angle t rp
  support y _ ne := by_contra fun e => ne (h.off y e)
  symm y _ := h.shape.symm y
  even y _ := h.shape.even y
  price y _ := by simpa using h.price y
  neck := h.neck

variable {b : Wire S M}

lemma ray_add (a b : Wire S M) (t n) :
    ray S.T 0 (a+b).run t n = (fun x => ray S.T 0 a t n x + ray S.T 0 b t n x) := by
  funext x
  simp [ray, run_add]

lemma Blocklet.add (h : Blocklet S v a) (g : Blocklet S v b) : Blocklet S v (a+b) where
  shape := h.shape.add g.shape
  price y := (h.price y).add (g.price y)
  off y e := by rw [run_add, h.off _ e, g.off _ e, add_zero]
  neck t n := by rw [ray_add]; exact (h.neck t n).add (g.neck t n)

lemma Blocklet.stem_add (h : Blocklet S v a) (g : Blocklet S v b) (t y) :
    stem S.T 0 (a+b).run t y = stem S.T 0 a t y + stem S.T 0 b t y := by
  rw [stem, ray_add, (h.neck t _).coeff_add (g.neck t _), smul_add]
  rfl

variable {R : Window S}

lemma out_lamp {y} : light R.out q y ⊆ light S q y :=
  fun _ (h : Lamp ..) => ⟨h.time, h.radius, h.space⟩

lemma Seed.enlarge (h : Seed j v κ a) (hj : j ≤ R.endPt) :
    ∃ b : Wire R.out M, Blocklet R.out v b ∧ b.run = a.run ∧
      ∀ t y, y ∈ punctured → stem R.out.T 0 b t y = κ t y := by
  let b : Wire R.out M :=
    ⟨a.run, ⟨a.ok.lifts, fun e => (a.ok.hol e).mono out_lamp, fun x xp => R.widen (a.ok.wave x xp)⟩, a.off⟩
  have l : Leading R.out.T.j 0 a κ := h.lead.shrink hj
  refine ⟨b, ⟨⟨h.shape.symm, h.shape.pair⟩, ?_, ?_, l.deep.ray⟩, rfl,
    fun t _ p => l.stem_eq t p⟩
  · intro y
    by_cases p : y ∈ punctured
    · obtain ⟨q, e⟩ := exists_shell p
      exact h.price q e
    · rw [b.off y p]; exact .zero
  · intro y p
    have n : y ∈ punctured := lt_of_le_of_ne (srad_nn _) (fun e => p (e ▸ Price.zero))
    obtain ⟨q, e⟩ := exists_shell n
    change ¬Price (-R.β) _ at p
    exact (h.quiet q (by zprice [e, p, R.big])).off e

variable {g : V → M}

lemma Sun.mono (h : Sun R v g) (e : W ≤ v) : Sun R W g :=
  { h with price := fun _ p => (h.price _ p).mono e }

def center (g : V → M) (t : K) := g (ktx t 0)

lemma Sun.offset (h : Sun R v g) : Offset R.out.T v (center g) where
  lifts := h.lifts.callC (.ktxC .id (.const _))
  band := h.band 0 .zero
  symm _ := h.symm _
  even t := by simpa [parity_kt, center, reflectM_eq] using h.pair (ktx t 0)
  price t := h.price _ (by rw [srad_kt, price_krad_iff]; exact .zero)

lemma Sun.pack (h : Sun R v g) :
    ∃ b : Wire R.out M, Blocklet R.out v b ∧
      (∀ y ∈ punctured, High (-R.β) (srad y) →
        b y = g y ∧ Chop b y = chop level g y) ∧
      ∀ t y, stem R.out.T 0 b t y = center g t := by
  have r : Roll R.out (shaded (-R.β) g) :=
    shade_roll (sub_one_lt _) (h.lifts.mono (Set.subset_univ _))
      (fun q e y hy => (h.hol q y e hy).mono out_lamp)
      (fun x _ p => h.band x (price_krad_iff.mp p))
  let b := r.wire
  have eq {y} (p : y ∈ punctured) : b y = shade (-R.β) y • g y := r.run_wire p
  have same y (p : y ∈ punctured) (e : High (-R.β) (srad y)) : b y = g y := by
    obtain ⟨q, s⟩ := exists_shell p
    rw [eq p, shade_on s (s.rad.high_iff.mp e), one_smul]
  have off y (p : ¬ Price (-R.β) (srad y)) : b y = 0 := by
    by_cases n : y ∈ punctured
    · rw [eq n, shade_zero p, zero_smul]
    · exact b.off _ n
  have shape : Shape b := by
    refine Shape.make (fun _ p => ?_) (fun _ p => ?_)
    · rw [eq p]
      exact (h.symm _).smul _
    · rw [EvenAt, ← reflectM_eq, eq p, eq (parity_punct.mpr p), h.pair, map_smul]
      simp only [shade, parity_rad]
  let line (t : K) (n : KS2) (x : K) := g (point t (mon R.endPt * x) n)
  have small (t : K) (n : KS2) (x) (e : High 0 x) :
      High (-R.β) (srad (point t (mon R.endPt * x) n)) := by
    rw [point, srad_kt, krad_smul, KSph.krad_val]
    zprice [e, R.pos, R.big]
  have lp t n : ∃ p, ∀ x ∈ delta, Price p (line t n x) :=
    ⟨v, fun x e => h.price _ (small t n x e).price⟩
  have neck t n : Neck.End (line t n) :=
    Neck.Both.of_arc (h.ray t n) (lp t n)
  have loc t n : Set.EqOn (line t n) (Center.ray R.out.T 0 b t n) (Neck.belt 0) := by
    intro x hx
    rw [Center.ray, neg_zero, zpow_zero, one_smul]
    exact (same _ (punct_pt (mul_pos (mon_pos _) hx.1)) (small _ _ _ hx.2.1)).symm
  refine ⟨b, ⟨shape, ?_, off, fun t n => (neck t n).congr (loc t n)⟩,
    fun y p e => ⟨same y p e, ?_⟩, ?_⟩
  · intro y
    by_cases p : y ∈ punctured
    · by_cases e : Price (-R.β) (srad y)
      · rw [eq p]
        exact (shade_price.smul (h.price _ e)).mono (by rw [zero_add])
      · rw [off _ e]; exact .zero
    · rw [b.off _ p]; exact .zero
  · obtain ⟨q, s⟩ := exists_shell p
    refine (shape.chop_local p ⟨q, fun z hz => (same z (s.near hz).p ?_).symm⟩).symm
    exact (s.near hz).rad.high_iff.mpr (s.rad.high_iff.mp e)
  · intro t y
    let n := dir y
    rw [stem, ← (neck t _).coeff_congr (loc t _), zpow_zero, one_smul]
    refine (Neck.Both.coeff_of_arc (h.ray t n) (lp t n) 0 (Price.log _)).trans ?_
    simp [coeffZ_zero, point, center]

lemma offset_add {a b} (h : Offset S.T v a) (g : Offset S.T v b) :
    Offset S.T v (a+b) where
  lifts := h.lifts.add g.lifts
  band := string_add h.band g.band
  symm t := (h.symm t).add (g.symm t)
  even t := by rw [Pi.add_apply, mul_add, add_mul, ← h.even, ← g.even]
  price t := (h.price t).add (g.price t)

lemma Ring_mono {B : Tail} (h : Ringing S.p S.T v B) (e : W ≤ v) :
    Ringing S.p S.T W B :=
  { h with price := fun t n => (h.price t n).mono e }

end

section

variable [Request] [Design] [Block]

variable {S : Bank} {v : ℝ} {F : SS.Ten} {κ : K → SS.Ten}

lemma max_exact {q : ℝ} {x : K} (e : ExactPrice q x) (xp : 0 < x) :
    ExactPrice (max 0 q) (min 1 x) := by
  rcases le_total 1 x with h|h
  · rw [min_eq_left h]
    zprice +sign [e, xp, h]
  · rw [min_eq_right h]
    zprice +sign [e, xp, h]

lemma encode (h : Primed S.p S.T v F κ) (t : S.T.OK) :
    ∃ a : Wire S M, Set.EqOn F a.run punctured ∧
      Fed (v-s 436) (v+10*(s 443 : ℝ)) a (stem S.T (-2) F) κ := by
  have r := Roll.polar (S := S) h.source.lifts h.source.band h.source.radius h.source.angle
  let a := r.wire
  have e : Set.EqOn F a.run punctured := fun _ hy => (r.run_wire hy).symm
  have shape : Shape a := by
    refine Shape.make (fun y hy => ?_) (fun y hy => ?_)
    · rw [← e hy]; exact h.source.symm _ hy
    · rw [EvenAt, ← e hy, ← e (parity_punct.mpr hy)]
      exact h.source.even _ hy
  have jp : 0 ≤ S.T.j := by linarith [t.neck.1]
  have pr (q) : Pays q (v+((-2 : ℤ) : ℝ)*q) a := by
    intro y hy
    rw [← e hy.p, ← price_iff hy]
    exact h.source.price _ hy.p
  have l := start_leading h.source e jp
  have deep : Deep S.T.j (-3) (Div a) :=
    l.deep.div (v := v) (fun q _ => pr q)
  have div (q : ℝ) (hq : q ≤ s 435) :
      Pays q (v + 10 * (s 443 : ℝ) - 2*q - max 0 q) (Div a) := by
    intro y hy
    have d := h.divergence y hy.p (hy.rad.low_iff.mpr hq)
    rw [a.div_local hy.p ((near_punct hy.p).mono fun _ hz => e hz)] at d
    zprice [d, hy, max_exact hy.rad hy.pos]
  have high : S.T.j < s 435 := by linarith [t.neck.2, Wall.slot 435]
  have sent : PaysIn S.T.j (-3) (v+10*(s 443 : ℝ)) (Div a) :=
    deep.sentinel high (fun q p n =>
      (div q n.le).mono (by push_cast; rw [max_eq_right (jp.trans p.le)]; linarith))
  refine ⟨a, e, ⟨t.neck.1, ?_, shape,
    fun q => (pr q).mono ?_, ?_, ?_, l, h.knot, ?_⟩⟩
  · linarith [Wall.slot 436, Wall.slot 443]
  · push_cast; linarith [Wall.slot 436]
  · intro q n
    refine Quiet.mk fun y hy => ?_
    rw [← e hy.p]
    exact by_contra fun ne =>
      n.not_ge (hy.rad.price_iff.mp (h.source.support _ hy.p ne))
  · intro q
    rcases le_or_gt q (s 435 : ℝ) with p|p
    · exact div q p
    · exact (sent q (high.trans p)).mono (by
        push_cast
        rw [max_eq_right (jp.trans (high.trans p).le)]
        linarith)
  · intro u y hy
    rw [neg_neg, show (2:ℤ) = ((2:ℕ):ℤ) by rfl, zpow_natCast,
      Pi.sub_apply, ← neg_sub, smul_neg]
    exact (h.indicial _ _ hy).neg

lemma reduce {R : Window S} (solve : Splash R) (h : Primed S.p S.T v F κ) (t : S.T.OK)
    (ok : R.out.T.OK) (tj : S.T.j < R.endPt) :
    ∃ J, Ringing S.p S.T (v - s 438) J ∧
      ∀ B, Ringing S.p S.T (v - s 441) B →
        ∃ f a, Solved S.p R.out.T v R.D F κ J B f a := by
  obtain ⟨a, e, h⟩ := encode h t
  obtain ⟨j, lo, hi⟩ := exists_between tj
  have jp : 0 ≤ j := by linarith [t.neck.1]
  have jh : j ≤ 15 := hi.le.trans ok.neck.2
  obtain ⟨m, c, b, u, d, p⟩ := h.split lo jh
  obtain ⟨m', b', same, top⟩ := b.enlarge (R := R) hi.le
  obtain ⟨J, f, ring, sf, ef, tf⟩ := solve.retarded jp jh hi u d
  refine ⟨J, Ring_mono ring (by zprice []), ?_⟩
  intro B hB
  have rlo : (s 445 : ℝ) ≤ R.reach := t.buffer.1.trans R.low.le
  have βhi : R.β ≤ s 446 := ok.buffer.2
  obtain ⟨g, sg, eg, tg⟩ := solve.incoming hB
  have s1 : Sun R (v-s 447) f := sf.mono (by zprice [βhi])
  have s2 : Sun R (v-s 447) g := sg.mono (by zprice [])
  obtain ⟨n, c1, p1, r1⟩ := s1.pack
  obtain ⟨l, c2, p2, r2⟩ := s2.pack
  have c0 : Blocklet R.out (v-s 447) m' := b'.mono (by zprice [])
  have all := (c0.add c1).add c2
  refine ⟨(m'+n+l).run, _, all.coil, offset_add s1.offset s2.offset, ?_, ?_, ?_⟩
  · intro t y hy
    rw [(c0.add c1).stem_add c2, c0.stem_add c1, top t y hy, r1, r2, Pi.add_apply, add_assoc]
  · intro y hy rad
    have high : High (-R.β) (srad y) := by
      unfold Window.D at rad
      zprice +sign [rad, srad_nn y, R.high]
    have em : Chop m' y = Chop m y :=
      (b'.shape.chop_local hy EventuallyEq.rfl).symm.trans
        (b.shape.chop_local hy (Eventually.of_forall (congrFun same)))
    rw [all.shape.chop_local hy EventuallyEq.rfl, e hy, map_add, map_add, run_add, run_add,
      em, (p1 y hy high).2, (p2 y hy high).2, ef y high.price, eg, Pi.zero_apply, add_zero]
    obtain ⟨q, qy⟩ := exists_shell hy
    have w := p _ qy
    rw [run_sub, run_sub, sub_sub (a y)] at w
    rw [← neg_sub]
    zprice [w, qy]
  · intro t r hr ω
    let y := point t r ω
    obtain ⟨rp, er⟩ := R.outer hr
    have yq : Shell (-R.reach) y := by rwa [Shell, srad_pt rp]
    have high := yq.rad.high_iff.mpr (neg_lt_neg R.high)
    change Price _ (r • (m'+n+l) y - _)
    rw [run_add, run_add, same, (b.quiet _ (by zprice [rlo])).off yq, zero_add,
      (p1 _ yq.p high).1, (p2 _ yq.p high).1, Pi.sub_apply, Pi.sub_apply,
      show B (t+r) ω + (J (t-r) ω - B (t-r) ω) =
        J (t-r) ω + (B (t+r) ω - B (t-r) ω) by abel,
      show ∀ x z, shore (x+z) = shore x + shore z from fun _ _ => map_add Wall.shoreL _ _,
      smul_add, add_sub_add_comm]
    exact ((tf _ hr _ _).mono (by zprice [rlo])).add
      ((tg _ hr _ _).mono (by zprice [rlo]))

theorem complete (solve : ∀ {S : Bank} (R : Window S), 0 < S.p → Splash R) : CenterTheory where
  center {p T T' v d _ _} hp t tl h ok he hj hd hd' := by
    let S : Bank :=
      ⟨p, T, by linarith [hp.1], by linarith [hp.2], by linarith [t.narrow], sub_nonpos.mpr t.freq,
        by zprice [t.buffer.1], tl⟩
    let R : Window S := ⟨T'.j, T'.β, d, by linarith [ok.neck.1], hd, hd'⟩
    rw [show T' = R.out.T from he]
    exact reduce (solve R (show 0 < p by linarith [hp.1])) h t ((show T' = R.out.T from he) ▸ ok) hj

end

/-!
## Retarded hollow source and incoming plane waves

We finish the center solver requested of `CenterTheory`.

* Particular solution: the scalar retarded convolution of a specially
  prepared hollow source. Its outgoing radiation is the Radon transform
  of that source; this is TT by a symbol calculation using both the
  temporal gauge of the source and the equation it satisfies. Work on
  the *second time primitive* here, so that the two powers of frequency
  in the symbol cancel.
* Adjust incoming radiation by a superposition of TT plane waves. The
  resulting adjustment of the outgoing radiation is simple: just the
  negative of the incoming packet.

In both cases we have the required accuracy at large radius by the
latitude `Flight` estimates. These also use compactly supported temporal
primitives.
-/

section

open Wall

variable [Zoom]
variable {S : Bank} {R : Window S} {a : Wire S M} {j v : ℝ}

lemma Quiet.integrate {q} (h : Quiet q a) : Quiet q (I a) :=
  fun u => (h (u+21)).I.mono (by linarith)

namespace Shells

lemma primitive (h : Shells j v a) : Shells j (v-21) (I a) where
  shape := ⟨.of (by rw [← I_map, h.shape.symm.eq]), h.shape.pair.integrate⟩
  hollow q e := (h.hollow q e).integrate
  off q e := (h.off q e).integrate
  price q := (h.price q).I.mono (by linarith)

lemma stores (h : Shells j v a) : Stores (-S.T.β) a := by
  intro y hy
  by_cases p : y ∈ punctured
  · obtain ⟨q, e⟩ := exists_shell p
    exact (h.off q (lt_of_not_ge fun g => hy (e.ksp.price.mono g))).off e
  exact a.off y p

lemma bound (h : Shells j v a) (y) : Price (v-2*j) (a y) := by
  by_cases p : y ∈ punctured
  · obtain ⟨q, e⟩ := exists_shell p
    rcases le_or_gt q j with le | gt
    · exact (h.price q e).mono (by linarith)
    exact h.hollow q gt _ e
  rw [a.off y p]
  exact .zero

end Shells

lemma dir_price (n : KS2) : ExactPrice 0 n.val :=
  exactPrice_krad_iff.mp (by rw [KSph.krad_val]; exact .one)

lemma a_neg (n : KS2) : (-n).val = -n.val := rfl
lemma antipode {f : KS2 → M} (l : Lifts f) :
    (∫ᶻ n, f (-n) ∂kArea2) = integralZ kArea2 f :=
  kArea_comp_matrix (-1) _ l (fun _ => by rw [Matrix.neg_mulVec, Matrix.one_mulVec, a_neg])

lemma Wire.angle (a : Wire S M) (t r : K) (n : KS2) :
    Hol (fun m : KS2 => a (point t r m)) (kBall S.p n) := by
  rcases lt_trichotomy 0 r with rp | rfl | rn
  · exact a.ok.angle t rp n
  · simp only [point, zero_smul]
    exact .const _
  have h : Hol (fun x : KS2 => -x) (kBall S.p n) :=
    fun _ g _ => KSph.arc_iff.mpr g.ksph_val.neg
  simpa only [point, a_neg, smul_neg, neg_smul, neg_neg] using
    (a.ok.angle t (neg_pos.mpr rn) (-n)).comp h (by
      intro m e
      rw [kBall_dir, a_neg, a_neg, neg_sub_neg, ← neg_sub]
      exact High.neg e)

lemma Wire.time_hol (a : Wire S M) (t x) : Hol (fun u => a (ktx u x)) (disc 0 t) :=
  (a.band x).band.hol.mono S.hi _

lemma Shells.lift_shell (h : Shells j v a) (r : K) :
    Lifts (Function.uncurry (shell a r)) :=
  (LiftsOn.const _).smul (h.hollow.lifts.callC (LiftsOn.id.fst.ktxC
    ((LiftsOn.const _).smul LiftsOn.id.snd.ksph_val)))

lemma Shells.roll (h : Shells j v a) {r} (hr : 0 ≤ r) :
    RollsTo (shell (I a) r) (shell a r) := by
  refine ⟨h.primitive.lift_shell _, h.lift_shell _, fun t n => ?_⟩
  rcases hr.eq_or_lt with rfl | rp
  · simp [shell]
    exact .const _
  simpa only [D_I, shell] using (D_time (I a) (pt_pos (n := n) rp) t).const_smul (r^2)

lemma Shells.flag (h : Shells j v a) {r} (hr : 0 ≤ r) (n) :
    Flag v (scan n (shell a r)) := by
  apply flag_scan _ (h.lift_shell r)
  · exact fun t _ => Hol.smul (.const _)
      ((a.time_hol t _).mono (kBall_anti (by norm_num : (0:ℝ) ≤ 4)))
  · exact fun t m => Hol.smul (.const _) ((a.angle t r m).mono (kBall_anti S.small))
  · intro t m
    rcases hr.eq_or_lt with rfl | rp
    · simp [shell, Price.zero]
    obtain ⟨q, e⟩ := exists_shell (punct_pt (t := t) (n := m) rp)
    have er := e.rad
    rw [srad_pt rp] at er
    change Price _ (r^2 • a (point _ _ _))
    zprice [er, h.price _ e]

lemma Shells.flies (h : Shells j v a) : Flies (v-21-21) a :=
  fun _ hr => ⟨_, h.roll hr, _, h.primitive.roll hr, h.primitive.primitive.flag hr⟩

abbrev pulse (S : Bank) :=
  TimeBand (A := M) S.T.lower (S.T.l-S.T.r) (S.T.h-S.T.r)

lemma pulse_int {X Y : Type} [Reps X Y] {μ : MeasureZ X} [μ.Finite] {F : K → X → M}
    (l : Lifts (Function.uncurry F)) (h : ∀ x, pulse S (fun t => F t x)) :
    pulse S (fun t => integralZ μ (F t)) :=
  TimeBand.integral (l.callC (LiftsOn.id.snd.pair LiftsOn.id.fst)) (fun x _ => h x)

lemma Shells.radar (h : Shells j v a) (U) (n) :
    S.T.string (fun t => radon U a t n) := by
  have l := h.hollow.lifts
  unfold radon disk
  apply tune
  · refine TimeBand.const_smul (pulse_int ?_ fun r =>
      TimeBand.const_smul (pulse_int ?_ (fun m => (a.band _).band.shift _)) _) _
    · exact (LiftsOn.id.snd.pow 2).smul (.intC (l.callC
        (LiftsOn.id.fst.fst.planeC (.const _) (LiftsOn.id.fst.snd.smul LiftsOn.id.snd.ksph_val))))
    · exact l.callC (LiftsOn.id.fst.planeC (.const _) (.smul (.const _) LiftsOn.id.snd.ksph_val))
  · intro t ht
    have e (y) : a (plane t n y) = 0 := by
      by_cases p : Price (-S.T.β) y
      · apply mute (a.band y)
        zprice [ht, p, dir_price n]
      exact h.stores _ (by rwa [plane, ksp_ktx])
    simp [e]

lemma Shells.even (h : Shells j v a) (U t n) :
    radon U a t (-n) = reflectM (radon U a t n) := by
  rewrite [map_radon]
  unfold radon disk
  refine congrArg (normRet • ·) ?_
  refine integralZ_congr' fun r _ => ?_
  refine congrArg (r^2 • ·) ?_
  rewrite [← antipode (h.hollow.lifts.callC (.planeC (.const _) (.const _)
    (.smul (.const _) LiftsOn.id.ksph_val)))]
  exact integralZ_congr' fun x _ => by
    beta_reduce
    rw [← h.shape.pair]
    simp [plane, parity_kt, a_neg]

lemma radon_sum {ι : Type} [Fintype ι] (U) (f : ι → Wire S M) (t n) :
    radon U (∑ i, f i).run t n = ∑ i, radon U (f i) t n := by
  simp only [radon, disk, run_sum, integralZ_sum, Finset.smul_sum]

lemma radon_smul (U) (c : K) (f : Wire S M) (t n) :
    radon U (c • f).run t n = c • radon U f t n := by
  simp only [radon, disk, run_smul, integralZ_smul, smul_comm _ c]

lemma radar_D {U} (hu : Beyond (-S.T.β) U) (h : Hollow j a) (s : Stores (-S.T.β) a)
    (t n i) :
    radon U (D i a) t n = nullDir n i • radon U (D 0 a) t n := by
  rw [h.diff, h.diff]
  exact radon_pd hu h.smooth s t n i

lemma Shells.radar_DD (h : Shells j v a) {U} (hu : Beyond (-S.T.β) U) (t n i k) :
    radon U (D i (D k (I (I a)))) t n = nullJet n (radon U a t n) i k := by
  have h₁ := h.primitive
  have h₂ := h₁.primitive
  rw [radar_D hu (h₂.hollow.der k) (by rw [h₂.hollow.diff]; exact h₂.stores.pd k), D_comm,
    D_I, radar_D hu h₁.hollow h₁.stores, D_I]
  rfl

lemma radar_map (U) (L : M →ₗ[K] M) (f : Wire S M) (t n) :
    radon U (map L f) t n = L (radon U f t n) := by
  rw [map_radon, show (map L f).run = _ from funext fun _ => run_map f L]

lemma Shells.radar_tt (h : Shells j v a) {c : Wire S M} {w} (hc : Shells j w c)
    (e : Chop a = Dal c) (r : ∀ y, row 0 (a y) = 0)
    {U} (hu : Beyond (-S.T.β) U) (t n) :
    TT n (radon U a t n) := by
  apply TT_null
  · change turnM (radon U a t n) = _
    rw [← radar_map, h.shape.symm.eq]
  · rw [map_radon]
    simp [radon, disk, r]
  · calc
      _ = radon U (Chop (I (I a))) t n := by
        simp only [Chop_eq, radon_sum, radar_map, h.radar_DD hu]
      _ = radon U (Dal (I (I c))) t n := by rw [← I_Chop, ← I_Chop, e, I_Dal, I_Dal]
      _ = 0 := by simp only [Dal_eq, radon_sum, radon_smul, hc.radar_DD hu, dal_null]

lemma land_reflect (H) : land (reflectM H) = land H := by
  ext i k
  change reflectM H i.succ k.succ = H i.succ k.succ
  simp [reflectM_apply, sign]

lemma Shells.ringing (h : Shells j v a) {U} (hu : 0 ≤ U)
    (tt : ∀ t n, TT n (radon U a t n)) :
    Ringing S.p S.T (v-50) (fun t n => land (radon U a t n)) where
  even t n := by rw [h.even, land_reflect]
  symm t n := (tt t n).land_symm
  normal t n := (tt t n).land_norm
  trace t n := (tt t n).land_trace
  lifts := (lifts_radon h.hollow.lifts U).linear _
  angle t n := (hol_ang_radon h.hollow.lifts S.pos a.angle U t n).linear _
  band n := string_map (h.radar U n) land
  price t n := price_land ((price_radon h.hollow.lifts h.flies hu t n).mono (by linarith))

lemma Shells.pulse_ret (h : Shells j v a) (U x) :
    pulse S (fun t => ret U a (ktx t x)) := by
  have l := h.hollow.lifts
  unfold ret
  refine TimeBand.const_smul (pulse_int ?_ fun r => pulse_int ?_ (fun m => ?_)) _
  · exact .intC (LiftsOn.id.fst.snd.smul (l.callC
      ((LiftsOn.id.fst.fst.ktxC (.const _)).apexC LiftsOn.id.fst.snd LiftsOn.id.snd)))
  · exact .smul (.const _) (l.callC
      ((LiftsOn.id.fst.ktxC (.const _)).apexC (.const _) LiftsOn.id.snd))
  · simp only [apex_ktx, sub_eq_add_neg]
    exact ((a.band _).band.shift _).const_smul _

lemma Shells.string_ret (h : Shells j v a) (U) {x} (hx : Price (-R.β) x) :
    R.out.T.string (fun t => ret U a (ktx t x)) := by
  apply tune (T := R.out.T) (h.pulse_ret U x)
  intro t ht
  have e (r n) : a (apex (ktx t x) r n) = 0 := by
    rw [apex_ktx]
    by_cases p : Price (-R.β) r
    · exact mute (R.widen (a.band _)) (fun hp => ht (by simpa using hp.add p))
    apply h.stores
    rw [ksp_ktx]
    contrapose p
    zprice [p, R.wide, hx, dir_price n]
  simp [ret, e]

lemma Shells.pair_ret (h : Shells j v a) (U y) :
    ret U a (parity y) = reflectM (ret U a y) := by
  rewrite [map_ret]
  unfold ret
  refine congrArg (normRet • ·) ?_
  refine integralZ_congr' fun r _ => ?_
  rewrite [← antipode (.smul (.const _) (h.hollow.lifts.callC
    (.apexC (.const _) (.const _) LiftsOn.id)))]
  refine integralZ_congr' fun n _ => ?_
  beta_reduce
  rw [← h.shape.pair]
  rw [← ktx_ksp y, parity_kt, apex_ktx, apex_ktx, parity_kt, a_neg, smul_neg, neg_add]

lemma Shells.symm_ret (h : Shells j v a) (U y) : (ret U a y).IsSymm := by
  change turnM (ret U a y) = _
  rw [map_ret, show (fun y => turnM (a y)) = a.run from funext h.shape.symm]

lemma Shells.store_at (h : Shells j v a) (R : Window S) :
    Stores (-R.β) a :=
  h.stores.weaken (neg_le_neg R.wide.le)

lemma Shells.hol_ret (h : Shells j v a) (pos : 0 < S.p) {U} (hu : Beyond (-R.β) U)
    (q y) (lo : -R.β ≤ q) (hy : Shell q y) :
    Hol (ret U a) (light S q y) := by
  refine lamp_hol hy (fun _ _ _ => (h.pulse_ret _ _).hol.mono S.hi _)
    ?_ (fun _ _ _ => hol_ang_ret h.hollow.lifts S.pos a.angle ..)
  intro t n
  let x := srad y • n.val
  have hx : ExactPrice q x := by simpa using hy.rad.smul (dir_price n)
  apply (hol_space_ret h.hollow.lifts (h.store_at R) (neg_nonpos.mpr R.big.le)
    a.time_hol S.wn t (hx.price.mono lo) hu ?_).comp (.smul .id (.const n.val))
  · intro r e
    change High (S.w q) (r • n.val - srad y • n.val)
    rw [← sub_smul]
    zprice [e, dir_price n]
  · intro s z hz
    have p : Shell q (ktx s z) := by
      rw [Shell, srad_kt, exactPrice_krad_iff]
      zprice [hx, hz, pos]
    exact fun _ arc m => (a.ok.holDisc p) ((Arc.const s).ktx arc) fun _ e => by
      rw [disc, Set.mem_ofPred_eq, ← ktx_sub]
      simp only [sub_self]
      exact High.ktx High.zero (m e)

lemma Shells.axis (h : Shells j v a) (e : j < R.endPt) {U} (hu : Beyond (-R.β) U) (t) :
    Hol (fun z => ret U a (ktx t z)) (disc R.endPt 0) := by
  apply hol_space_ret h.hollow.lifts (h.store_at R) (neg_nonpos.mpr R.big.le)
    a.time_hol R.pos.le _ .zero hu
  intro s y hy
  refine (Hol.const 0).congr fun z hz => (h.hollow.off ?_).symm
  rw [srad_kt]
  exact High.krad (by zprice [hy, hz, e])

lemma Shells.at_ret (h : Shells j v a) (pos : 0 < S.p) (e : j < R.endPt)
    {U} (hu : Beyond (-R.β) U) {y} (hy : Price (-R.β) (srad y)) :
    HolAt (ret U a) y := by
  by_cases p : y ∈ punctured
  · obtain ⟨q, qy⟩ := exists_shell p
    exact ⟨_, (h.hol_ret pos hu q y (qy.rad.price_iff.mp hy) qy).mono (fun _ => lamp_disc)⟩
  have z : ksp y = 0 := krad_eq_zero.mp (by
    rw [← srad_eq]
    exact le_antisymm (le_of_not_gt p) (srad_nn y))
  have joint : Hol (fun x : K × KV 3 => ret U a (ktx x.1 x.2))
      (disc 0 (y 0) ×ˢ disc R.endPt (ksp y)) :=
    hol_prod (fun _ _ => by rw [z]; exact h.axis e hu _) (fun _ _ => (h.pulse_ret _ _).hol.mono S.hi _)
  refine ⟨R.endPt, fun _ arc m => ?_⟩
  simpa [ktx_ksp] using joint ((arc.apply 0).pair arc.ksp) (fun _ u =>
    ⟨((m u).apply 0).mono R.pos.le, High.ksp (m u)⟩)

lemma sum_ret {ι : Type} [Fintype ι] (U) (f : ι → Wire S M) (y) :
    ret U (∑ i, f i).run y = ∑ i, ret U (f i) y := by
  simp only [ret, run_sum, integralZ_sum, Finset.smul_sum]

lemma Shells.chop_ret (h : Shells j v a) {c : Wire S M} {w} (hc : Shells j w c)
    (g : Chop a = Dal c)
    (pos : 0 < S.p) (e : j < R.endPt) {U} (hu : Beyond (-R.β) U)
    (y) (hy : Price (-R.β) (srad y)) :
    chop level (ret U a) y = c y := by
  rw [chop_local (h.at_ret pos e hu hy) (Eventually.of_forall (h.symm_ret U)) EventuallyEq.rfl]
  calc
    _ = ret U (Chop a) y := by
      rw [Chop_eq, sum_ret]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [sum_ret]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [pd_ret h.hollow.smooth, ← h.hollow.diff, pd_ret (h.hollow.der k).smooth,
        ← (h.hollow.der k).diff, map_ret]
      rfl
    _ = c y := by
      rw [g, hc.hollow.dal]
      exact ret_dal_of_stores hc.hollow.smooth (hc.store_at R)
        (price_krad_iff.mp (by rwa [← srad_eq])) hu

lemma disc_ray {w t} {f : V → M} (h : Hol (fun z => f (ktx t z)) (disc w 0)) (n : KS2) :
    Arc (fun u => f (point t (mon w * u) n)) :=
  h (((Arc.const _).mul .id).smul (.const _)) fun _ hu => by zprice [dir_price n, hu]

lemma beyond_mon {w v : ℝ} (e : v < w) : Beyond w (mon v) :=
  ⟨(mon_pos _).le, by zprice [e]⟩

lemma retarded (R : Window S) (pos : 0 < S.p)
    {c : Wire S M} (hj : j ≤ 15) (e : j < R.endPt)
    (hc : Shells j v c) (d : Div c = 0) :
    ∃ J f, Ringing S.p S.T (v-150) J ∧ Sun R (v-150-2*R.β) f ∧
      (∀ y, Price (-R.β) (srad y) → chop level f y = c y) ∧
      ∀ r ∈ Set.Icc R.D (2*R.D), ∀ t n,
        Price (v-150+R.reach) (r • f (point t r n) - shore (J (t-r) n)) := by
  obtain ⟨z, l, u⟩ := exists_between R.low
  let U := mon (-R.β-1)
  have hu : Beyond (-R.β) U := beyond_mon (by linarith)
  have ht := beyond_mon (neg_lt_neg l)
  have h := hc.aim hj
  have tt := h.radar_tt hc (Chop_aim d) (aim_row _) ht
  refine ⟨_, _, Ring_mono (h.ringing ht.1 tt) (by linarith), ?_,
    h.chop_ret hc (Chop_aim d) pos e hu, ?_⟩
  · exact ⟨lifts_ret h.hollow.lifts U, h.hol_ret pos hu, fun _ => h.string_ret U,
      h.symm_ret U, h.pair_ret U,
      fun y _ => (price_ret h.hollow.lifts h.bound hu.1 (.mon _) y).mono (by linarith),
      fun t => disc_ray (h.axis e hu t)⟩
  · intro r hr t n
    rw [(tt _ _).shore_land, point]
    obtain ⟨rp, pr⟩ := R.outer hr
    have g := ret_tail h.hollow.lifts h.stores h.flies ht t
      ((mon_strictAnti (neg_lt_neg u)).trans_le hr.1)
      (pr.price.mono (neg_le_neg R.high.le)) hu n
    zprice [pr, g]

/-! ## Plane-wave superposition -/

def freq (n : KS2) := nullDir (-n)

def symbol (n : KS2) : M →ₗ[K] M :=
  ∑ i, ∑ k, freq n i • freq n k • Z i k

lemma symbol_eq (n) (H) :
    symbol n H = ∑ i, ∑ k, Z i k (nullJet (-n) H i k) := by
  simp [symbol, LinearMap.sum_apply, nullJet, freq]

structure Projected (S : Bank) (v : ℝ) (b : K → KS2 → M) : Prop where
  even (t n) : b t (-n) = b t n
  symm (t n) : turnM (b t n) = b t n
  reflect (t n) : reflectM (b t n) = b t n
  wave (t n) : symbol n (b t n) = 0
  lifts : Lifts (Function.uncurry b)
  angle (t n) : Hol (b t) (kBall S.p n)
  string (n) : S.T.string (fun t => b t n)
  price (t n) : Price v (b t n)

def change (b : K → KS2 → M) (t n) := difZ (fun u => b u n) t 1

namespace Projected

variable {b : K → KS2 → M}

lemma time (h : Projected S v b) (n) : TimeHol 0 (fun t => b t n) :=
  (h.string n).band.hol.mono S.hi

lemma line (h : Projected S v b) (n) : Lifts (fun t => b t n) :=
  h.lifts.callC (LiftsOn.id.pair (.const _))

lemma derive (h : Projected S v b) : Projected S v (change b) where
  even t n := by simp [change, h.even]
  symm t n := by simpa only [change, h.symm] using (((h.time n).holAt t).difZ_linear turnM 1).symm
  reflect t n := by simpa only [change, h.reflect] using (((h.time n).holAt t).difZ_linear reflectM 1).symm
  wave t n := by
    simpa only [change, h.wave, difZ_const] using (((h.time n).holAt t).difZ_linear (symbol n) 1).symm
  lifts := LiftsOn.difZ_family (r := 0)
    (h.lifts.callC (.pair LiftsOn.id.snd LiftsOn.id.fst.snd))
    (fun _ _ => h.time _ _) LiftsOn.id.fst (.const _)
  angle t n := by
    intro m a e
    exact arc_of_hasDifZ (fun u _ => (h.time (m u)).hasDifZ t 1)
      (Eventually.of_forall fun _ => h.angle _ n a e)
  string n := tune ((h.string n).band.derivative (h.line n) 1) fun t ht => by
    have z : (fun u => b u n) =ᶠ[nhdsZ t] fun _ => 0 :=
      ⟨0, fun _ e => mute (h.string n) (by zprice [ht, e, S.room])⟩
    exact (difZ_congr z 1).trans (difZ_const ..)
  price t n := by
    simpa [change] using (h.time n t).price_difZ_disc (fun _ _ => h.price _ _)
      (mem_disc_self ..) Price.one

lemma flight (h : Projected S v b) : Flight (v-21) b (change b) := by
  let p t n := lop (-21) (fun u => b u n) t
  have l : Lifts (Function.uncurry p) :=
    lop_liftsOn (-21) (u := Prod.fst) (F := fun x : K × KS2 => fun u => b u x.2)
      (h.lifts.callC (LiftsOn.id.snd.pair LiftsOn.id.fst.snd)) LiftsOn.id.fst
  refine ⟨⟨h.lifts, h.derive.lifts, fun t n => (h.time n).hasDifZ t 1⟩, p,
    ⟨l, h.lifts, fun t n => ((h.string n).band.gap S.lower).primitive (h.line n) S.lo t⟩,
    fun _ => flag_scan _ l ?_ ?_ ?_⟩
  · exact fun t n => ((h.time n).via_lop (h.line n) (-21)).mono (by norm_num : (0:ℝ) ≤ 4) t
  · exact fun t n m a e => lop_arc (D := fun x u => b u (m x)) (-21) (fun _ _ => h.line _)
      (fun u => h.angle u n a (fun _ g => kBall_anti S.small (e g))) t
  · exact fun t n => (lop_price (q := -21) (t := t) (h.line n) (fun _ _ => h.price _ _)).mono (by linarith)

end Projected

def phase (y : V) (n : KS2) : K := y 0 + ksp y ⬝ᵥ n.val

lemma phase_pt (t r) (n m : KS2) :
    phase (point t r n) m = t + r * (n.val ⬝ᵥ m.val) := by
  simp [phase, point, smul_dotProduct]

lemma phase_step (y : V) (i) (u : K) (n : KS2) :
    phase (y + u • unit i) n = phase y n + u * freq n i := by
  have h z : phase z n = z ⬝ᵥ freq n := by
    simp [phase, dotProduct, Fin.sum_univ_succ, freq, nullDir, a_neg, ksp]
  rw [h, h, add_dotProduct, smul_dotProduct]
  simp [unit]

def lineWave (b : K → KS2 → M) (y n) := b (phase y n) n

def beams (b : K → KS2 → M) (y) := integralZ kArea2 (lineWave b y)

lemma beams_pt (b) (t r) (n) : beams b (point t r n) = striped n b t r := by
  exact integralZ_congr' fun m _ => by rw [lineWave, phase_pt]

lemma freq_lifts (i) : Lifts (fun n => freq n i) := by
  simp only [freq, nullDir, a_neg, neg_neg]
  exact ((LiftsOn.const _).ktxC LiftsOn.id.ksph_val).apply i

namespace Projected

variable {b : K → KS2 → M} {X Y : Type} [Reps X Y]

lemma lift_line (h : Projected S v b) {y : X → V} {n : X → KS2}
    (l : Lifts y) (m : Lifts n) :
    Lifts (fun x => lineWave b (y x) (n x)) :=
  h.lifts.callC (((l.apply 0).add ((lift_sp.callC l).dotC m.ksph_val)).pair m)

lemma phase_deriv (h : Projected S v b) (y : V) (i : Ix) (u : K) (n) :
    HasDifZ (fun z => lineWave b (y+z • unit i) n) u 1
      (freq n i • lineWave (change b) (y+u • unit i) n) := by
  have d : HasDifZ (fun z => phase (y+z • unit i) n) u 1 (freq n i) := by
    simp only [phase_step]
    exact has_ray (freq n i) _ u
  exact chain_k (f := fun u => b u n) d ((h.time n).hasDifZ _ 1)

lemma pd_int {f g : V → KS2 → M} (l : Lifts (Function.uncurry f))
    (m : Lifts (Function.uncurry g)) (i : Ix)
    (d : ∀ y (u : K) n, HasDifZ (fun z => f (y+z • unit i) n) u 1 (g (y+u • unit i) n)) :
    pd i (fun y => integralZ kArea2 (f y)) = fun y => integralZ kArea2 (g y) := by
  funext y
  apply HasDifZ.difZ
  apply hasDifZ_line_iff.mp
  have e : Lifts (fun z : K × KS2 => (y+z.1 • unit i, z.2)) :=
    (.pair (.add (.const _) (LiftsOn.id.fst.smul (.const _))) LiftsOn.id.snd)
  simpa only [zero_smul, add_zero] using has_int (μ := kArea2)
    (f := fun z => f (y+z • unit i)) (g := fun z => g (y+z • unit i)) (l.callC e) (m.callC e) (d y) 0

lemma dd (h : Projected S v b) (i k : Ix) :
    pd i (pd k (beams b)) = fun y =>
      ∫ᶻ n, nullJet (-n) (lineWave (change (change b)) y n) i k ∂kArea2 := by
  have l (i : Ix) : Lifts (fun z : V × KS2 => freq z.2 i) :=
    (freq_lifts i).callC LiftsOn.id.snd
  have m : Lifts (fun z : V × KS2 => freq z.2 k • lineWave (change b) z.1 z.2) :=
    (l k).smul (h.derive.lift_line LiftsOn.id.fst LiftsOn.id.snd)
  unfold beams
  rw [pd_int (f := lineWave b) (g := fun y n => freq n k • lineWave (change b) y n)
    (h.lift_line LiftsOn.id.fst LiftsOn.id.snd) m k (fun y => h.phase_deriv y k)]
  refine pd_int ?_ ?_ i (fun y u n => ?_)
  · exact m
  · exact ((l i).smul ((l k).smul (h.derive.derive.lift_line LiftsOn.id.fst LiftsOn.id.snd)))
  rw [nullJet, smul_comm]
  exact (h.derive.phase_deriv y i u n).const_smul (freq n k)

lemma line_kt (x n) :
    (fun u => lineWave b (ktx u x) n) = fun u => b (u + x ⬝ᵥ n.val) n := by
  simp [lineWave, phase]

lemma time_beams (h : Projected S v b) (x) : pulse S (fun t => beams b (ktx t x)) :=
  pulse_int (h.lift_line (LiftsOn.id.fst.ktxC (.const x)) LiftsOn.id.snd)
    (fun n => by rw [line_kt]; exact (h.string n).band.shift _)

lemma lift_y (h : Projected S v b) (y) : Lifts (lineWave b y) :=
  h.lift_line (.const _) .id

lemma hol_beams (h : Projected S v b) (y) : Hol (beams b) (disc 0 y) := by
  intro z a m
  unfold beams
  refine arc_integralZ_finite (fun n _ => ?_) (fun _ _ => (h.lift_y _).restrict _)
  unfold lineWave
  apply h.time n (phase y n)
  · exact (a.apply 0).add (Arc.sum (fun i _ => (a.ksp.apply i).mul (.const _)))
  · intro u hu
    change High _ (phase (z u) n - phase y n)
    rw [phase, phase, add_sub_add_comm, ← sub_dotProduct, ← ksp_sub]
    have g : High 0 (z u - y) := m hu
    exact (g.apply 0).add (by zprice [g.ksp, dir_price n])

lemma ang_beams (h : Projected S v b) (t r) (n) :
    Hol (fun m => beams b (point t r m)) (kBall S.p n) := by
  unfold beams
  apply hol_avg (fun _ => h.lift_y _)
  intro m
  simp only [lineWave, phase_pt, Swing.dot_act]
  exact Swing.pull S.pos (h.angle _) n m

lemma space_beams (h : Projected S v b) (t x) :
    Hol (fun z => beams b (ktx t z)) (disc 0 x) := by
  intro z a m
  refine h.hol_beams (ktx t x) ((Arc.const _).ktx a) (fun u e => ?_)
  rw [disc, Set.mem_ofPred_eq, ← ktx_sub, sub_self]
  exact High.zero.ktx (m e)

lemma symm_beams (h : Projected S v b) (y) : (beams b y).IsSymm := by
  change turnM (beams b y) = _
  unfold beams
  rw [map_integralZ]
  exact integralZ_congr' fun _ _ => h.symm _ _

lemma pair_beams (h : Projected S v b) (y) :
    beams b (parity y) = reflectM (beams b y) := by
  rw [← ktx_ksp y, parity_kt]
  unfold beams
  rw [map_integralZ, ← antipode (h.lift_y _)]
  exact integralZ_congr' fun n _ => by simp [lineWave, phase, a_neg, h.even, h.reflect]

lemma sun_beams (h : Projected S v b) (R : Window S) : Sun R v (beams b) where
  lifts := .intC (h.lift_line LiftsOn.id.fst LiftsOn.id.snd)
  hol q y _ hy := by
    refine lamp_hol hy (fun _ _ _ => (h.time_beams _).hol.mono S.hi _) ?_
      (fun _ _ _ => h.ang_beams ..)
    intro t n
    refine (h.space_beams t (srad y • n.val)).comp (.smul .id (.const _)) (fun r e => ?_)
    rw [disc, Set.mem_ofPred_eq, ← sub_smul]
    zprice [e, dir_price n]
  band x hx := by
    refine tune (h.time_beams x) (fun t ht => int_zero (fun n _ => ?_))
    apply mute (R.widen (h.string n))
    rw [phase, ksp_ktx]
    change ¬Price (-R.out.T.β) (t + x ⬝ᵥ n.val)
    change Price (-R.out.T.β) x at hx
    zprice [hx, ht, dir_price n]
  symm := h.symm_beams
  pair := h.pair_beams
  price y _ := price_avg (h.lift_y y) (fun _ => h.price _ _)
  ray t := disc_ray ((h.space_beams t _).mono (kBall_anti R.pos.le))

lemma chop_beams (h : Projected S v b) : chop level (beams b) = 0 := by
  funext y
  rw [chop_local ⟨_, h.hol_beams y⟩ (Eventually.of_forall h.symm_beams) EventuallyEq.rfl]
  simp only [h.dd, map_integralZ, ← integralZ_sum]
  exact int_zero fun n _ => (symbol_eq ..).symm.trans (h.derive.derive.wave _ n)

end Projected

def normalize (B : Tail) (t n) := (2*K.pi)⁻¹ • shore (B t n)

lemma reflect_shore (H) : reflectM (shore H) = shore H := by
  ext i k
  cases i using Fin.cases <;> cases k using Fin.cases <;>
    simp [reflectM_apply, sign, shore_top, shore_left]

lemma project {B : Tail} (h : Ringing S.p S.T v B) : Projected S v (normalize B) := by
  have tt (t n) : TT (-n) (shore (B t n)) := by
    rw [← h.even]
    exact shore_tt (h.symm ..) (h.normal ..) (h.trace ..)
  unfold normalize
  exact
    { even := fun t n => by rw [h.even]
      symm := fun t n => by rw [map_smul]; exact congrArg _ (show turnM (shore _) = _ from (tt t n).symm)
      reflect := fun t n => by rw [map_smul, reflect_shore]
      wave := fun t n => by rw [map_smul, symbol_eq, null_TT (tt t n), smul_zero]
      lifts := .smul (.const _) (h.lifts.linear shoreL)
      angle := fun t n => .smul (.const _) ((h.angle t n).linear shoreL)
      string := fun n => string_smul (string_map (h.band n) shoreL) _
      price := fun t n => by zprice [two_pi, price_shore (h.price t n)] }

theorem solve (R : Window S) (pos : 0 < S.p) : Splash R where
  retarded _ := retarded R pos
  incoming {v B} h := by
    have g := project h
    refine ⟨_, g.derive.sun_beams R, g.derive.chop_beams, ?_⟩
    intro r hr t n
    have p := g.flight.wave n t r
    rw [g.even, normalize, normalize, ← smul_sub, smul_inv_smul₀ (by zprice [two_pi])] at p
    rw [beams_pt, show ∀ x y, shore (x-y) = shore x - shore y from fun _ _ => map_sub shoreL _ _]
    zprice [p, (R.outer hr).2]

end

variable [Request] [Design] [Block]

theorem centerTheory : CenterTheory := complete (fun R => solve R)

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Screen.Pulse.Center.centerTheory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse.Center
