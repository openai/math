module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.ProfileProof.Foundation
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.ProfileProof.Site
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.FieldSiteDeriv
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.XPay

/-!
# Width, site, tape and frame rules
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.ProfileProof

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Filter
open scoped ComplexConjugate Matrix

-- Internal lemmas here share assumptions for convenience.

set_option linter.unusedSectionVars false

/-!
## Tapes

Towards ProfileTheory. Here we implement `Field.Tape`, in particular
the price comparison from the stationary Penrose hypotheses.

* Coats and pointwise cost: the operator coefficients are polynomials
  in the metric jets, inverse determinant, volume (and lambda).
* Metric bridge by Taylor in the radial variable. Match leading
  terms; first error has odd parity, the remainder is second order.
* Volume bridge: using determinant on the central section and then
  Taylor *before dilation*, avoid radial growth losses.
* Site frames and metric jets: transform tapes and apply Schwarz to
  obtain the full comparison.
-/

section Tape
open scoped RealArith

variable [Zoom] [ArcTheory] [ElemTheory] [TransferTheory] [FilterTheory]
  [Cal.ZoomTheory] [EE.Theory] [PlaneTheory] [IntegrationTheory]

variable {G : Rest}

variable {p : Plane} {w r a b : ℝ}

/-! ### Coats -/

theorem sleeve_mu (h : G.Coat r w) : Sleeve r w G.mu := by
  apply Sleeve.ofK
  rw [funext (vol_eq h.toValid.live)]
  exact h.sleeve.det.neg.sqrt fun X => (h.det X).neg

theorem coatLaw (h : G.Coat r w) : G.CoatLaw r w :=
  have gc := sleeve_cM h.sleeve
  have mu := sleeve_mu h
  { gc := gc
    mu := mu
    mu_inv := mu.inv (mu_exact h.toValid.live)
    inv := gc.inv_matrix (det_exact h.toValid.live)
    base := by
      apply Sleeve.pi
      intro i
      cases i with
      | metric t => exact gc.jet4.apply t
      | di => exact gc.det.inv (det_exact h.toValid.live)
      | vol => exact mu
      | lam | aux => exact .const _
    site := fun hp => coat_site hp h }

theorem section_dil (d x s) :
    dil d (section4 x s) = section4 (d*x) s := by
  apply funext
  apply Plane.byFour <;>
    simp only [dil, section4, dilWeight, Plane.getFour, one_mul, mul_zero]

theorem coat_pen (h : Pilot p w a G) {d} (hd : ExactPrice b d) :
    (G.pen d).Coat (w-b) w := by
  have v := valid_pen h.valid hd.ne_zero
  refine ⟨v,.matrix (fun i j => ⟨v.still.entry i j,(v.reg.entry i j).lifts,fun x s => ?_⟩)⟩
  have g := (h.valid.coat h.uniform).sleeve
  have m : Set.MapsTo (fun z : K × K => (d*z.1,z.2)) (disc (w-b) x ×ˢ disc w s)
      (disc w (d*x) ×ˢ disc w s) := by
    intro z hz
    refine ⟨mem_disc.mpr ?_,hz.2⟩
    rw [show d*z.1 - d*x = d * (z.1-x) by rw [mul_sub]]
    exact (hd.price.mul_high (mem_disc.mp hz.1)).mono (by rarith)
  have k := ((g.entry i j).hol _ _).comp (.pair (.mul (.const _) (.fst .id)) (.snd .id)) m
  unfold onSlice
  simp only [Rest.pen_g, penF_apply, section_dil]
  exact .smul (.const _) k

/-! ### Bridge calculus -/

section
variable {r t : ℝ}

theorem bridge_build {A : Type} [Prices A] [AddCommGroup A] [PriceGroup A]
    {c x y : A} (ht : 0 ≤ t) (hc : Price r c)
    (h : Price (r+t) (x-c)) (k : Price (r+t) (y-c))
    (g : Price (r+2*t) (x-c + (y-c))) :
    Bridge r t c x y :=
  ⟨hc,price_shift hc (h.mono (by rarith [ht])),price_shift hc (k.mono (by rarith [ht])),h,k,g⟩

-- Determinant and adjugate as in the single-price calculation in Base.Fair.

variable {A : Type} [Prices A] [Field A] [PriceGroup A] [PriceOne A] [PriceMul A]

theorem bridge_prod {ι : Type} {s : Finset ι} {c x y : ι → A} {u : ι → ℝ}
    (h : ∀ i ∈ s, Bridge (u i) t (c i) (x i) (y i)) :
    Bridge (∑ i ∈ s, u i) t (∏ i ∈ s, c i) (∏ i ∈ s, x i) (∏ i ∈ s, y i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, Finset.prod_empty]
    exact .one
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi, Finset.prod_insert hi]
    exact (h _ (Finset.mem_insert_self ..)).mul (ih (fun i hi => h _ (Finset.mem_insert_of_mem hi)))

variable {c x y : M4 A}

theorem bridge_det_rows {u : Fin 4 → ℝ} (h : ∀ i j, Bridge (u i) t (c i j) (x i j) (y i j)) :
    Bridge (∑ i, u i) t c.det x.det y.det := by
  rw [← Matrix.det_transpose c, ← Matrix.det_transpose x, ← Matrix.det_transpose y]
  simp only [Matrix.det_apply', Matrix.transpose_apply]
  apply Bridge.sum
  intro σ _
  exact ((Bridge.constant (.intCast _)).mul
    (bridge_prod (fun i _ => h i (σ i)))).mono (zero_add _).symm.le

theorem bridge_det (h : Bridge r t c x y) :
    Bridge (4*r) t c.det x.det y.det := by
  simpa using bridge_det_rows (u := fun _ => r) h.entry

theorem bridge_adj (h : Bridge r t c x y) :
    Bridge (3*r) t c.adjugate x.adjugate y.adjugate := by
  refine Bridge.matrix fun i j => ?_
  simp only [Matrix.adjugate_apply]
  let u (k : Fin 4) := r - if k = j then r else 0
  have : ∑ k, u k = 3*r := by simp [u, Finset.sum_sub_distrib]; ring
  rw [← this]
  apply bridge_det_rows
  intro k l
  by_cases he : k = j
  · simp only [he, u, ite_true, sub_self, Matrix.updateRow_self, Pi.single_apply]
    split
    · exact .one
    · exact .zero
  · simp only [u, ite_eq_right he, sub_zero, Matrix.updateRow_ne he]
    exact h.entry k l

theorem bridge_matmul {C X Y : M4 A} {s}
    (h : Bridge r t c x y) (k : Bridge s t C X Y) :
    Bridge (r+s) t (c*C) (x*X) (y*Y) :=
  .matrix fun i j => .sum (t := Finset.univ) fun l _ => (h.entry i l).mul (k.entry l j)

variable [PriceInv A] {a u v : A}

theorem price_inv_gap (a0 : Low 0 a) (u0 : Low 0 u) (d : Price r (u-a)) :
    Price r (u⁻¹-a⁻¹) := by
  rw [inv_sub_inv' u0.ne_zero a0.ne_zero, ← neg_sub u a]
  exact ((u0.inv.mul d.neg).mul a0.inv).mono (by rarith)

theorem bridge_inv (a0 : Low 0 a) (u0 : Low 0 u) (v0 : Low 0 v)
    (h : Bridge 0 t a u v) :
    Bridge 0 t a⁻¹ u⁻¹ v⁻¹ := by
  have d := price_inv_gap a0 u0 h.gap
  have e := price_inv_gap a0 v0 h.gap'
  refine ⟨a0.inv.mono (by simp), u0.inv.mono (by simp), v0.inv.mono (by simp), d, e, ?_⟩
  have eq : u⁻¹-a⁻¹ + (v⁻¹-a⁻¹) =
      -a⁻¹ * (a⁻¹ * (u-a + (v-a)) + ((u⁻¹-a⁻¹)*(u-a) + (v⁻¹-a⁻¹)*(v-a))) :=
    calc
      _ = u⁻¹ * (a-u) * a⁻¹ + v⁻¹ * (a-v) * a⁻¹ := by
        rw [inv_sub_inv' u0.ne_zero a0.ne_zero, inv_sub_inv' v0.ne_zero a0.ne_zero]
      _ = _ := by ring
  rw [eq]
  exact (a0.inv.neg.mul ((a0.inv.mul h.even).add
    (((d.mul h.gap).add (e.mul h.gap')).mono (by rarith)))).mono (by rarith)

end

section
variable {F H : Rest} {r t : ℝ} {X : K4}

theorem bridge_cast {c x y : K} (h : Bridge r t c x y) :
    Bridge r t (c : KC) (x : KC) (y : KC) := by
  refine ⟨h.center.ofK,h.plus.ofK,h.minus.ofK,?_,?_,?_⟩
  · rw [← KC.ofK_sub]; exact h.gap.ofK
  · rw [← KC.ofK_sub]; exact h.gap'.ofK
  · rw [← KC.ofK_sub, ← KC.ofK_sub, ← KC.ofK_add]; exact h.even.ofK

theorem sq_vol (hg : G.Live) (X) :
    EE.Spot.vol G.g X ^ 2 = -(G.g X).det := by
  rw [vol_eq hg, K.sq_sqrt (neg_nonneg.mpr (hg.neg X).le)]

theorem sq_mu (hg : G.Live) (X) :
    (G.gc X).det = -(G.mu X * G.mu X) := by
  rw [det_gc, Rest.mu, ← KC.ofK_mul, ← sq, sq_vol hg, KC.ofK_neg, neg_neg]

theorem price_mu_sub (hg : G.Live) (hh : H.Live)
    (d : Price r ((G.g X).det - (H.g X).det)) : Price r (G.mu X - H.mu X) := by
  rw [Rest.mu, Rest.mu, ← KC.ofK_sub]
  have h : Low 0 (EE.Spot.vol G.g X + EE.Spot.vol H.g X) := by
    rintro ⟨_,hq,hp⟩
    refine (vol_exact hg X).low ((hp.of_le (K.sqrt_nonneg _)
      (le_add_of_nonneg_right (K.sqrt_nonneg _))).high hq)
  apply Price.ofK
  rw [← mul_div_cancel_right₀ (_ - _) h.ne_zero,
    mul_comm, ← sq_sub_sq, sq_vol hg, sq_vol hh, sub_eq_add_neg (-_), ← neg_add, ← sub_eq_add_neg]
  exact (d.neg.div h).mono (by rarith)

theorem makeTape {R} (hR : 0 ≤ R)
    (hf : F.Live) (hg : G.Live) (hh : H.Live)
    (g : Bridge (-6*R) t (F.g X) (G.g X) (H.g X))
    (jet : Bridge (-6*R) t (jet4 F.gc X) (jet4 G.gc X) (jet4 H.gc X))
    (lam : Bridge 0 t F.lam G.lam H.lam)
    (mu : Bridge 0 t (F.mu X) (G.mu X) (H.mu X)) :
    Rest.Tape R t F G H X := by
  have gc : Bridge (-6*R) t (F.gc X) (G.gc X) (H.gc X) :=
    .matrix fun i j => bridge_cast (g.entry i j)
  have de : Bridge 0 t (F.gc X).det (G.gc X).det (H.gc X).det := by
    rw [sq_mu hf, sq_mu hg, sq_mu hh]
    exact (mu.mul mu).neg.mono (by rarith)
  have di := bridge_inv (det_exact hf X).low (det_exact hg X).low (det_exact hh X).low de
  refine ⟨g,gc,lam,mu,bridge_inv (mu_exact hf X).low (mu_exact hg X).low
    (mu_exact hh X).low mu, ?_, ?_⟩
  · simp only [Matrix.inv_def, Ring.inverse_eq_inv]
    exact (di.smul (bridge_adj gc)).mono (by rarith)
  · have hn : -6*R ≤ 0 := by rarith [hR]
    apply Bridge.pi
    intro i
    cases i with
    | metric a => exact jet.apply a
    | di => exact di.mono hn
    | vol => exact mu.mono hn
    | lam => exact (bridge_cast lam).mono hn
    | aux => exact .zero

/-! ### Local comparison -/

theorem hol_gc (h : Hol G.g (disc w X)) : Hol G.gc (disc w X) := by
  change Hol (fun Y i j => G.gc Y i j) _
  change Hol (fun Y i j => G.g Y i j) _ at h
  exact hol_pi_iff.mpr fun i => hol_pi_iff.mpr fun j =>
    ((h.apply i).apply j).linear (Algebra.linearMap K KC)

theorem jet_gap (hw : 0 ≤ w) (hg : Hol G.g (disc w X)) (hh : Hol H.g (disc w X))
    (d : ∀ Y ∈ disc w X, Price r (G.g Y - H.g Y)) :
    Price (r-2*w) (jet4 G.gc X - jet4 H.gc X) := by
  rw [← jet4_sub ((hol_gc hg).at_disc mem_disc_self) ((hol_gc hh).at_disc mem_disc_self)]
  apply price_jet4 hw ((hol_gc hg).sub (hol_gc hh))
  intro Y hy i j
  change Price r ((G.g Y i j : KC) - (H.g Y i j : KC))
  rw [← KC.ofK_sub]
  exact ((d Y hy).entry i j).ofK

theorem costLaw (hG : G.Live) : G.CostLaw where
  det := det_exact hG
  mu := mu_exact hG
  price_base {w e X} hw he h := by
    intro i
    cases i with
    | metric a =>
      exact (price_jet4 hw (hol_gc h.hol) (p := -e)
        (fun Y hy i j => (h.value Y hy i j).ofK)).apply a
    | vol => exact (mu_exact hG X).price.mono (by rarith [he,hw])
    | di => exact (det_exact hG X).low.inv.mono (by rarith [he,hw])
    | lam => exact h.lam.ofK.mono (by rarith [hw])
    | aux => exact Price.zero
  price_base_sub {H} hv {w e X} hw he h k {q} d l := by
    have dt : Price (q-3*e) ((G.g X).det - (H.g X).det) := by
      have g := bridge_det (Bridge.reflect (s := q+e)
        (k.value _ mem_disc_self) (h.value _ mem_disc_self)
        ((d _ mem_disc_self).mono (by rarith)))
      exact g.gap.mono (by rarith)
    intro i
    cases i with
    | metric a =>
      exact ((jet_gap hw h.hol k.hol d).apply a).mono (by rarith [he])
    | di =>
      apply price_inv_gap (det_exact hv.live X).low (det_exact hG X).low
      rw [det_gc, det_gc, ← KC.ofK_sub]
      exact dt.ofK.mono (by rarith [hw])
    | vol => exact (price_mu_sub hG hv.live dt).mono (by rarith [hw])
    | lam =>
      change Price _ ((G.lam : KC) - (H.lam : KC))
      rw [← KC.ofK_sub]
      exact l.ofK.mono (by rarith [he,hw])
    | aux =>
      change Price _ ((0:KC) - 0)
      simp

theorem bridge_jet (hw : 0 ≤ w) (ht : 0 ≤ t)
    (f : Hol F.g (disc w X)) (g : Hol G.g (disc w X)) (h : Hol H.g (disc w X))
    (hc : Price r (jet4 F.gc X))
    (b : ∀ Y ∈ disc w X, Bridge r (t+2*w) (F.g Y) (G.g Y) (H.g Y)) :
    Bridge r t (jet4 F.gc X) (jet4 G.gc X) (jet4 H.gc X) := by
  refine bridge_build ht hc
    ((jet_gap hw g f (fun Y hy => (b Y hy).gap)).mono (by rarith))
    ((jet_gap hw h f (fun Y hy => (b Y hy).gap')).mono (by rarith)) ?_
  have fa := (hol_gc f).at_disc mem_disc_self
  have g' : Hol (G.gc-F.gc) (disc w X) := (hol_gc g).sub (hol_gc f)
  have h' : Hol (H.gc-F.gc) (disc w X) := (hol_gc h).sub (hol_gc f)
  rw [← jet4_sub ((hol_gc g).at_disc mem_disc_self) fa,
      ← jet4_sub ((hol_gc h).at_disc mem_disc_self) fa,
      ← jet4_add (g'.at_disc mem_disc_self) (h'.at_disc mem_disc_self)]
  have z (Y) (hy : Y ∈ disc w X) :
      Bridge r (t+2*w) (F.gc Y) (G.gc Y) (H.gc Y) :=
    .matrix fun i j => bridge_cast ((b Y hy).entry i j)
  exact (price_jet4 hw (g'.add h') (fun Y hy => (z Y hy).even)).mono (by rarith [hw])

end

/-! ### Plane tape -/

section
open Cal
open Plane (getFour byFour)

structure Crisp (w : ℝ) (X : K4) (r : ℝ) (u : K4 → K) : Prop where
  sleeve (a : ℝ) : Sleeve a w u
  value : Price r (u X)
  d (i) : Price r (D i u X)
  dd (i j) : Price r (D i (D j u) X)

variable {X : K4} {u v : K4 → K}

theorem Crisp.mono (h : Crisp w X b u) (hab : a ≤ b) : Crisp w X a u :=
  ⟨h.sleeve,h.value.mono hab,fun i => (h.d i).mono hab, fun i j => (h.dd i j).mono hab⟩

theorem Crisp.const {c} (hc : Price r c) : Crisp w X r (fun _ => c) := by
  refine ⟨fun _ => .const _,hc,fun i => ?_,fun i j => ?_⟩
  · rw [D_const]; exact .zero
  · rw [funext fun Y : K4 => D_const (x := Y) j c, D_const]; exact .zero

theorem Crisp.mul (h : Crisp w X a u) (k : Crisp w X b v) :
    Crisp w X (a+b) (fun Y => u Y * v Y) := by
  have m := (h.sleeve w).reg
  have n := (k.sleeve w).reg
  refine ⟨fun _ => (h.sleeve _).mul (k.sleeve _),h.value.mul k.value, fun i => ?_, fun i j => ?_⟩
  · rw [D_mul (m.nice X) (n.nice X)]
    exact ((h.d i).mul k.value).add (h.value.mul (k.d i))
  · have f := m.nice X
    have g := n.nice X
    have l := (m.D j).nice X
    have r := (n.D j).nice X
    rw [funext fun Y => D_mul (m.nice Y) (n.nice Y) j, D_add (l.mul g) (f.mul r),
      D_mul l g, D_mul f r]
    exact (((h.dd i j).mul k.value).add ((h.d j).mul (k.d i))).add
      (((h.d i).mul (k.d j)).add (h.value.mul (k.dd i j)))

theorem d_angle {f : K → K} (hf : UniformZ w f) (i) :
    D i (fun Y : K4 => f (Y 3)) =
      if 3 = i then fun Y => difZ f (Y 3) 1 else fun _ => 0 := by
  funext Y
  have h := (hf.holAt (Y 3)).difZ_comp (f := fun y : K4 => y 3) (x := Y)
    (HolAt.id.apply 3) (Pi.single i 1)
  rw [HolAt.id.difZ_apply, difZ_id, Pi.single_apply] at h
  refine h.trans ?_
  split
  · rfl
  · rw [(hf.holAt _).difZ_eq_smul (0:K), zero_smul]

theorem Crisp.angle {f} (hf : Plane.Reg f w) (b : Plane.LimitedSix f) :
    Crisp w X 0 (fun Y => f (Y 3)) := by
  refine ⟨fun _ => sleeve_angle hf,(b.value _).price,fun i => ?_, fun i j => ?_⟩
  · rw [d_angle hf.uniform]
    split
    · exact (b.dif _).price
    · exact .zero
  · rw [d_angle hf.uniform]
    split
    · rw [d_angle (hf.uniform.difZ_dir 1)]
      split
      · simpa only [iterZ_succ, iterZ_zero] using (b.iter 2 (by decide) (X 3)).price
      · exact .zero
    · rw [D_const]
      exact .zero

theorem Crisp.x (hr : r ≤ 0) (hx : Price r (X 2)) :
    Crisp w X r (fun Y => Y 2) := by
  have e (i) : D i (fun Y : K4 => Y 2) = fun _ => if 2 = i then 1 else 0 := by
    funext Y
    exact (((HolAt.id (x := Y)).difZ_apply 2 (Pi.single i 1)).trans (by
      rw [difZ_id, Pi.single_apply]))
  refine ⟨fun _ => .x,hx,fun i => ?_, fun i j => ?_⟩
  · rw [e]
    split
    · exact Price.one.mono hr
    · exact .zero
  · rw [e, D_const]
    exact .zero

variable (hp : p.Valid w) {R : ℝ}
include hp

theorem plane_crisp (hR : 0 ≤ R) (hx : Price (-R) (X 2)) :
    ∀ i j, Crisp w X (-2*R) (fun Y => p.rest.g Y i j) := by
  have A := Crisp.angle (X := X) hp.A_reg hp.bounds.A
  have B := Crisp.angle (X := X) hp.B_reg hp.bounds.B
  have C := Crisp.angle (X := X) hp.C_reg hp.bounds.C
  have x := Crisp.x (w := w) (neg_nonpos.mpr hR) hx
  have bx := (B.mul x).mono (show -2*R ≤ _ by rarith [hR])
  have one := (Price.one (A := K)).mono (show -2*R ≤ _ by rarith [hR])
  simp only [Plane.rest, Plane.metric, Matrix.of_apply, sq]
  apply byFour <;> apply byFour <;> simp only [getFour]
  all_goals try exact Crisp.const one
  all_goals try exact Crisp.const Price.zero
  all_goals try exact bx
  · exact (A.mul A).mono (by rarith [hR])
  · exact (C.mul (x.mul x)).mono (by rarith)

theorem plane_coat (r) : p.rest.Coat r w :=
  ⟨hp.geometry.valid, .matrix fun i j =>
    (plane_crisp hp (X := 0) le_rfl Price.zero i j).sleeve r⟩

theorem plane_price (hR : 0 ≤ R) (hx : Price (-R) (X 2)) :
    Price (-2*R) (p.rest.g X) :=
  fun i j => (plane_crisp hp hR hx i j).value

theorem plane_jet (hR : 0 ≤ R) (hx : Price (-R) (X 2)) :
    Price (-6*R) (jet4 p.rest.gc X) := by
  have c := plane_crisp hp hR hx
  have g := hp.geometry.valid.reg
  refine Price.mono ?_ (show -6*R ≤ -2*R by rarith [hR])
  intro i
  let f (i j) (Y) := p.rest.g Y i j
  have h (i j) : Reg (f i j) := g.entry i j
  cases i with
  | v i j => exact (c i j).value.ofK
  | d k i j =>
    change Price _ (D k (fun Y => algebraMap K KC (f i j Y)) X)
    rw [D_map ((h i j).nice X)]
    exact ((c i j).d k).ofK
  | dd k l i j =>
    change Price _ (D k (D l (fun Y => algebraMap K KC (f i j Y))) X)
    rw [funext fun Y => D_map (E := KC) ((h i j).nice Y) l, D_map (((h i j).D l).nice X)]
    exact ((c i j).dd k l).ofK

theorem plane_tape (hR : 0 ≤ R) (hx : Price (-R) (X 2)) (step) :
    Rest.Tape R step p.rest p.rest p.rest X :=
  have h := hp.geometry.valid.live
  makeTape hR h h h
    (.constant ((plane_price hp hR hx).mono (by rarith [hR])))
    (.constant (plane_jet hp hR hx))
    (.constant .zero)
    (.constant (mu_exact h X).price)

end

/-! ### Taylor bridge -/

-- The two positive steps used at this part of the proof.

local notation "fine(" b "," R "," w ")" => b-R-4*w
local notation "coarse(" b "," R "," w ")" => b-R-6*w

section

variable {R : ℝ}

structure TapeRange (b R w : ℝ) : Prop where
  w0 : 0 ≤ w
  r0 : 0 ≤ R
  room : R + 6*w < b

variable (hr : TapeRange b R w)
include hr

theorem TapeRange.b0 : 0 ≤ b := by rarith [hr.room,hr.w0,hr.r0]

theorem TapeRange.coarse : 0 ≤ coarse(b,R,w) := by rarith [hr.room]

theorem TapeRange.fine : 0 ≤ fine(b,R,w) := by rarith [hr.room,hr.w0]

/-- A component with k units of adverse dilation weight. -/
theorem bridge_taylor {u : K → K} (hu : Hol u (disc w 0)) (h : ∀ z, Price 0 (u z))
    {k : ℕ} (hk : k ≤ 2) {c} (hc : Price 0 c) {p}
    (low : ∀ i < k, Price p (coeffZ u i))
    (top : Price p (coeffZ u k - c))
    (hp : k*b-k*R+2*fine(b,R,w) ≤ p)
    {d x} (hd : ExactPrice b d) (hx : Price (-R) x) :
    Bridge (-(k*R)) fine(b,R,w) (c*x^k)
      ((d^k)⁻¹ * u (d*x)) (((-d)^k)⁻¹ * u (-d*x)) := by
  let f := coeffZ u
  let e := x^(k+1) * f (k+1)
  have hk' : (k : ℝ) ≤ 2 := by exact_mod_cast hk
  have hdx : 0 ≤ b + -R := by rarith [hr.w0,hr.room]
  have he : Price (-(k*R)+fine(b,R,w)) (d*e) :=
    (hd.price.mul ((hx.pow _).mul (Stripe.price_coeff hu (fun z _ => h z) _))).mono
      (by push_cast; rarith [hk' * hr.w0,hr.w0])
  have wing {a} (ha : ExactPrice b a) :
      Price (-(k*R)+2*fine(b,R,w)) ((a^k)⁻¹ * u (a*x) - c*x^k - a*e) := by
    let t := a*x
    have ht := ha.price.mul hx
    have mul {i : ℕ} {z : K} (hz : Price p z) : Price p (t^i*z) :=
      (((ht.mono hdx).pow _).mul hz).mono (by rarith)
    have approx : Price (k*b-k*R+2*fine(b,R,w))
        (u t - c*t^k - t^(k+1) * f (k+1)) := by
      have q := Stripe.taylor hu (fun z _ => h z)
        (by rarith [hr.w0,hr.room]) ht (k+1+1)
      let s := ∑ i ∈ Finset.range k, t^i * f i
      simp only [smul_eq_mul, Finset.sum_range_succ] at q
      rw [show u t - c*t^k - t^(k+1) * f (k+1) =
        (u t - (s + t^k * f k + t^(k+1) * f (k+1))) + (s+t^k*(f k-c)) by ring]
      have hs : Price p s := .sum fun i hi => mul (low i (Finset.mem_range.mp hi))
      exact (q.mono (by push_cast; rarith [hk' * hr.w0,hr.w0])).add
        ((hs.add (mul top)).mono hp)
    rw [show (a^k)⁻¹ * u (a*x) - c*x^k - a*e =
        (a^k)⁻¹ * (u t - c*t^k - t^(k+1)*f (k+1)) by
      dsimp only [t,e]; have := ha.ne_zero; field_simp; ring]
    exact ((ha.pow k).low.inv.mul approx).mono (by rarith)
  have plus := wing hd
  have minus := wing hd.neg
  rw [neg_mul d e] at minus
  refine bridge_build hr.fine ((hc.mul (hx.pow _)).mono (by rarith))
    (price_shift he (plus.mono (by rarith [hr.fine])))
    (price_shift he.neg (minus.mono (by rarith [hr.fine]))) ?_
  convert plus.add minus using 1
  abel

theorem bridge_taylor_zero {u : K → K} (hu : Hol u (disc w 0))
    (h : ∀ z, Price 0 (u z)) {c} (hc : Price 0 c)
    (top : Price (2*fine(b,R,w)) (u 0-c))
    {d x} (hd : ExactPrice b d) (hx : Price (-R) x) :
    Bridge 0 fine(b,R,w) c (u (d*x)) (u (-d*x)) := by
  rw [← coeffZ_zero u] at top
  simpa using bridge_taylor hr hu h (by decide : 0 ≤ 2) hc (by simp)
    top (by simp) hd hx

theorem bridge_d {d : K} (hd : Price b d) : Bridge 0 fine(b,R,w) 0 d (-d) := by
  have h : Price (0 + fine(b,R,w)) d := hd.mono (by rarith [hr.r0,hr.w0])
  refine bridge_build hr.fine .zero ?_ ?_ ?_
  · rwa [sub_zero]
  · rw [sub_zero]; exact h.neg
  · simp

end

section
open Plane (getFour byFour)

def radG (G : Rest) (s : K) (i j : Fin 4) (x : K) : K :=
  G.g (section4 x s) i j

theorem c1 (s i j) : coeffZ (radG G s i j) 1 = EE.Spot.dm G.g (section4 0 s) 2 i j := by
  refine (stripe_eq (fun X => G.g X i j) 1 s).trans ?_
  simp only [iterZ_succ, iterZ_zero, Nat.factorial_one, Nat.cast_one, inv_one, one_smul]
  rfl

theorem c2 (s i j) :
    coeffZ (radG G s i j) 2 = 2⁻¹ * EE.Spot.ddm G.g (section4 0 s) 2 2 i j := by
  refine (stripe_eq (fun X => G.g X i j) 2 s).trans ?_
  simp only [iterZ_succ, iterZ_zero, Nat.factorial_two, Nat.cast_ofNat]
  rfl

theorem hol_rad {u : K4 → K} (h : Sleeve w w u) (s) :
    Hol (fun z => u (section4 z s)) (disc w 0) := by
  have f := (h.hol 0 s).comp (.pair .id (.const s))
    (fun z (hz : z ∈ disc w 0) => ⟨hz,mem_disc_self⟩)
  exact f

omit [Zoom] [ArcTheory] [ElemTheory] [TransferTheory] [FilterTheory]
  [Cal.ZoomTheory] [EE.Theory] [PlaneTheory] [IntegrationTheory] in
theorem bySymSix {P : Fin 4 → Fin 4 → Prop}
    (sym : ∀ i j, P i j → P j i) (x : ∀ j, P 2 j)
    (yy : P 0 0) (us : P 1 3) (yu : P 0 1) (uu : P 1 1)
    (ys : P 0 3) (ss : P 3 3) :
    ∀ i j, P i j := by
  apply byFour <;> apply byFour <;>
    first | assumption | exact x _ | (apply sym; first | assumption | exact x _)

variable (hp : p.Valid w) (h : Pilot p w a G)
         {R : ℝ} (hr : TapeRange b R w) (hb : b ≤ a)
         {d : K} (hd : ExactPrice b d)

include hp h hr hb hd

theorem bridge_g_sec {x} (hx : Price (-R) x) (s) :
    Bridge (-2*R) fine(b,R,w) (p.rest.g (section4 x s))
      ((G.pen d).g (section4 x s)) ((G.pen (-d)).g (section4 x s)) := by
  have hol (i j) : Hol (radG G s i j) (disc w 0) :=
    hol_rad ((h.valid.coat h.uniform).sleeve.entry i j) s
  have val (i j z) : Price 0 (radG G s i j z) := h.g_price _ _ _
  have contact : 2*fine(b,R,w) ≤ 4*a := by rarith [hr.b0,hr.w0,hr.r0,hb]
  have ordinary (i j) := bridge_taylor_zero hr (hol i j) (val i j)
    (val i j 0) (by simp) hd hx
  have negR : -2*R ≤ 0 := by rarith [hr.r0]
  have pos := valid_pen h.valid hd.ne_zero
  have neg := valid_pen h.valid hd.neg.ne_zero
  apply Bridge.matrix
  apply bySymSix
  · intro i j k
    rw [hp.geometry.valid.sym.apply _ i j, pos.sym.apply _ i j, neg.sym.apply _ i j]
    exact k
  · intro j
    rw [hp.geometry.gaussian, pen_gaussian h.gaussian hd.ne_zero,
      pen_gaussian h.gaussian hd.neg.ne_zero]
    split
    · exact .constant (Price.one.mono negR)
    · exact .zero
  all_goals
    simp only [Rest.pen_g, penF_down, penM, down_diag, penW_eq hd.ne_zero,
      penW_eq hd.neg.ne_zero, Plane.rest, Plane.metric, Matrix.of_apply,
      section_dil, smul_eq_mul, getFour,
      show section4 x s 2 = x from rfl, show section4 x s 3 = s from rfl,
      one_mul, mul_inv_cancel₀ hd.ne_zero, mul_inv_cancel₀ hd.neg.ne_zero]
  · exact (bridge_taylor_zero hr (hol 0 0) (val 0 0)
      ((hp.bounds.A_unit s).pow 2).price ((h.contact.yy s).mono contact) hd hx).mono negR
  · exact (bridge_taylor_zero hr (hol 1 3) (val 1 3)
      .one ((h.contact.us s).mono contact) hd hx).mono negR
  · have g := (bridge_d hr hd.price).mul (ordinary 0 1)
    rw [zero_mul, zero_add] at g
    exact g.mono negR
  · have d1 := bridge_d hr hd.price
    have g := (d1.mul d1).mul (ordinary 1 1)
    rw [zero_mul, zero_mul, zero_add, zero_add] at g
    exact g.mono negR
  · have low (i : ℕ) (hi : i < 1) : Price (4*a) (coeffZ (radG G s 0 3) i) := by
      interval_cases i
      rw [coeffZ_zero]; exact h.contact.ys s
    have g := bridge_taylor hr (hol 0 3) (val 0 3) (k := 1) (by decide)
      (hp.bounds.B.value s).price low (by rw [c1]; exact h.contact.d_ys s)
      (by push_cast; rarith [hb,hr.w0,hr.r0,hr.b0]) hd hx
    simp only [pow_one] at g
    exact g.mono (by push_cast; rarith [hr.r0])
  · have low (i : ℕ) (hi : i < 2) : Price (4*a) (coeffZ (radG G s 3 3) i) := by
      interval_cases i
      · rw [coeffZ_zero]; exact h.contact.ss s
      · rw [c1]; exact h.contact.d_ss s
    have t : Price (4*a) (coeffZ (radG G s 3 3) 2 - p.C s) := by
      rw [c2, ← inv_mul_cancel_left₀ (show (2:K) ≠ 0 by norm_num) (p.C s), ← mul_sub]
      exact (low_two.inv.mul (h.contact.dd_ss s)).mono (by rarith)
    have g := bridge_taylor hr (hol 3 3) (val 3 3) le_rfl
      (hp.bounds.C.value s).price low t
      (by push_cast; rarith [hb,hr.w0,hr.r0]) hd hx
    rw [← inv_pow, ← inv_pow] at g
    simp only [sq] at g ⊢
    exact g.mono (by push_cast; rarith)

theorem bridge_g {X : K4} (hx : Price (-R) (X 2)) :
    Bridge (-2*R) fine(b,R,w) (p.rest.g X) ((G.pen d).g X) ((G.pen (-d)).g X) := by
  have c := bridge_g_sec hp h hr hb hd hx (X 3)
  rwa [hp.geometry.valid.still.section_eq X,
    (valid_pen h.valid hd.ne_zero).still.section_eq X,
    (valid_pen h.valid hd.neg.ne_zero).still.section_eq X] at c

theorem bridge_mu {X : K4} (hx : Price (-R) (X 2)) :
    Bridge 0 fine(b,R,w) (p.rest.mu X) ((G.pen d).mu X) ((G.pen (-d)).mu X) := by
  -- Even comparison is automatically unbiased on x=0 as the wing
  -- determinants coincide there. Use radius cost zero here.
  let s := X 3
  have hr0 : TapeRange b 0 w :=
    ⟨hr.w0,le_rfl,by rarith [hr.r0,hr.room]⟩
  have det := (bridge_det (bridge_g_sec hp h hr0 hb hd Price.zero s)).even
  simp only [pen_det G hd.ne_zero, pen_det G hd.neg.ne_zero,
    section_dil, mul_zero] at det
  rw [← two_mul] at det
  have dv := low_two.inv.mul det
  rw [inv_mul_cancel_left₀ low_two.ne_zero] at dv
  have v := price_mu_sub h.valid.live hp.geometry.valid.live dv
  unfold Rest.mu at v
  rw [← KC.ofK_sub, price_ofK_iff] at v
  have eq (Y) : EE.Spot.vol p.rest.g Y = p.A (Y 3) := hp.geometry.vol Y
  rw [eq] at v
  -- Do volume Taylor directly, not losing growth to metric entries.
  have sv : Sleeve w w (EE.Spot.vol G.g) := by
    rw [funext (vol_eq h.valid.live)]
    exact (h.valid.coat h.uniform).sleeve.det.neg.sqrt (fun X => (h.valid.det X).neg)
  have t := bridge_taylor_zero hr (hol_rad sv s)
    (fun z => (vol_exact h.valid.live _).price)
    (hp.bounds.A_unit s).price (v.mono (by rarith [hr.r0])) hd hx
  rw [pen_mu G hd.ne_zero, pen_mu G hd.neg.ne_zero]
  unfold Rest.mu
  rw [eq, ← sv.still.section_eq (dil d X), ← sv.still.section_eq (dil (-d) X)]
  simp only [dil, dilWeight, getFour, one_mul]
  exact bridge_cast t

theorem tape_site {y} (hy : Price (-R) y) {X : K4} (hx : Price (-R) (X 2)) :
    Rest.Tape R coarse(b,R,w) p.rest ((G.pen d).site p y) ((G.pen (-d)).site p y) X := by
  have wing {z} (hz : ExactPrice b z) : ((G.pen z).site p y).Coat w w := by
    have hy' := hy.mono (show w-b-w ≤ -R by rarith [hr.room,hr.w0])
    exact (coat_site hp (coat_pen h hz) hy').mono (by rarith [hr.b0]) le_rfl
  let F := (G.pen d).site p y
  let H := (G.pen (-d)).site p y
  have g (Z) (hz : Z ∈ disc w X) :
      Bridge (-6*R) fine(b,R,w) (p.rest.g Z) (F.g Z) (H.g Z) := by
    have pz := price_x_shift hx hz (by rarith [hr.w0,hr.r0])
    have c := bridge_g hp h hr hb hd (price_site_x hp hy pz)
    have j := price_jac hp hr.r0 hy pz
    have jt : Price (-2*R) (Cal.Jac (p.site y) Z)ᵀ := fun i k => j k i
    rw [← plane_site hp y]
    exact (bridge_matmul (bridge_matmul (.constant jt) c) (.constant j)).mono (by rarith)
  have hol {U : Rest} (c : U.Coat w w) : Hol U.g (disc w X) :=
    (c.sleeve.uniform.mono' (max_le le_rfl le_rfl)).hol X
  have cheap : coarse(b,R,w) ≤ fine(b,R,w) := by rarith [hr.w0]
  refine makeTape hr.r0 hp.geometry.valid.live (wing hd).toValid.live
    (wing hd.neg).toValid.live ((g X mem_disc_self).mono_step cheap) ?_ ?_ ?_
  · exact bridge_jet hr.w0 hr.coarse (hol (plane_coat hp w))
      (hol (wing hd)) (hol (wing hd.neg)) (plane_jet hp hr.r0 hx)
      (fun Z hz => (g Z hz).mono_step (by rarith))
  · have d1 := bridge_d hr hd.price
    have g := (d1.mul d1).mul (.constant h.lam_price)
    rw [zero_mul, zero_mul, zero_add, zero_add, ← sq, ← sq] at g
    exact g.mono_step cheap
  · rw [← plane_site hp y, site_mu hp, site_mu hp, site_mu hp]
    exact (bridge_mu hp h hr hb hd (price_site_x hp hy hx)).mono_step cheap

end

theorem tapeLaw (hp : p.Valid w) : TapeLaw p w where
  coat := plane_coat hp
  site := plane_site hp
  tape {_} hR {_} hx := plane_tape hp hR hx
  sleeve_jac := sleeve_jac hp
  sleeve_inv_jac := sleeve_inv_jac hp
  price_jac := price_jac hp
  price_inv_jac := price_inv_jac hp
  coat_pen {_ _} h {_ _} hd := coat_pen h hd
  global_pen {_ _} h {b d} hb hd := by
    have W : ∀ i, Price (-b) (penW d i) := by
      rw [penW_eq hd.ne_zero]
      apply Plane.byFour
      · exact Price.one.mono (neg_nonpos.mpr hb)
      · exact hd.price.mono (by rarith [hb])
      · exact Price.one.mono (neg_nonpos.mpr hb)
      · exact hd.low.inv
    intro X i j
    rw [Rest.pen_g, penF_down, penM, down_diag]
    exact (((W i).mul (W j)).smul (h.g_price _ _ _)).mono (by rarith)
  tape_pen {_ _} h {_ _} hd hb {_} hR hr {_} hx := by
    have e (F : Rest) : F.site p 0 = F := Rest.ext rfl (zero_siteF hp F.g)
    have t := tape_site hp h ⟨hp.nonneg,hR,hr⟩ hb hd Price.zero hx
    rwa [e,e] at t
  tape_site {_ _} h {_ _} hd hb {_} hR hr {_} hy {_} hx :=
    tape_site hp h ⟨hp.nonneg,hR,hr⟩ hb hd hy hx

end Tape

/-!
## Centering and recentering widths

We prove the hard-site and oscillator-window calculus. See ADS
jbelt, janchor.

* Patch bounds: recovering the full holomorphic widths (including
  toric directions) and support from ratio estimates. These bounds
  need some padding paying for the full pitch.
* Much more importantly: lossless recentering of ratio widths.
  Changing site changes normal coordinate and modulates (on the
  normal-angle slice). We control each, on precisely the discs in
  question, for both ratio and energy widths. Crucially, modulation
  phase varies with high positive price **even on ratio discs**, at
  allowed charges; the bound would fail on wider discs.
* Consequences for comparisons, frame changes, fields and tensors.
  Import also differentiation (SiteDeriv).
-/

section Disc

variable [Zoom] [ArcTheory] [ElemTheory] [TransferTheory] [FilterTheory]
  [Cal.ZoomTheory] [PlaneTheory] [IntegrationTheory]

variable {G : Rest}

open Set
variable {p : Plane} {N : ℝ} (hp : p.Valid N)
include hp
variable {P B : ℝ} {l : Label} {x s y z d : K}
variable {A S : Type} [Arcs A] [Reps A S]
  [AddCommGroup A] [Module K A] [Prices A] [Cart A]
  [Module KC A] [IsScalarTower K KC A]
  [AddCommGroup S] [Module ℝ S] [RepsCart A S]
  {f : K4 → A}

/-! ### Patch bounds -/

theorem patch_x (hn : N ≤ B) (hy : Price (-B) y) {X}
    (hx : X ∈ patchAt p N y) : Price (-B) (X 2) := by
  have he : p.site y (p.site (-y) X) = X := by
    rw [Plane.site_site, add_neg_cancel, Plane.site_zero]
  exact he ▸ price_site_x hp hy ((Roc.work_iff.mp hx).mono
    (by linarith only [hn,hp.nonneg]))

theorem patch_disc (hn : N ≤ B) (hy : Price (-B) y) {X}
    (hx : X ∈ patchAt p N y) :
    disc (8*B) X ⊆ patchAt p N y := by
  have nn := hp.nonneg
  intro Y hY
  have h := site_mapsTo hp (nn.trans hn) (by linarith) (r := N) (by linarith)
    hy.neg (patch_x hp hn hy hx) hY
  exact Roc.work_iff.mpr (price_x_shift (Roc.work_iff.mp hx) h (by linarith))

theorem patch_hol (hf : Flo l f) (hw : Ratio p N y f)
    (hn : N ≤ B) (hy : Price (-B) y) (hb : Price (-2*B) l.b) (hq : Price (-2*B) l.q)
    {X} (hx : X ∈ patchAt p N y) :
    Hol f (disc (8*B) X) := by
  have nn := hp.nonneg
  let Y := p.site (-y) X
  have h : Hol (p.centered y f) (disc (3*B) Y) :=
    (flo_centered hp hf y).hol_disc
      ((hw _ _ hx).mono (prod_mono
        ((disc_anti (by linarith)).trans Roc.disc_in_ratioDisc)
        (disc_anti (by linarith))))
      ((hb.mono (by linarith)).sub ((hy.mul hq).mono (by linarith)))
      (hq.mono (by linarith))
  rw [show f = p.centered (-y) (p.centered y f) by
        rw [Plane.centered_centered, add_neg_cancel, Plane.centered_zero]]
  exact h.comp (((hp.geometry.site_uniform _).mono' (by linarith)).hol _)
    (site_mapsTo hp (nn.trans hn) (by linarith) (by linarith)
      hy.neg (patch_x hp hn hy hx))

omit hp in
theorem patch_of_within (hw : Within N l.q (p.centered y f)) (hl : Low 0 l.q)
    {X} (hx : f X ≠ 0) : X ∈ patchAt p N y :=
  Roc.work_of_zone hl (hw (p.site (-y) X) (by
    rwa [Plane.centered, Plane.site_site, add_neg_cancel, Plane.site_zero]))

omit hp in
theorem pitch_mul (hq : l.q ≠ 0) : l.pitch * l.q = l.b :=
  div_mul_cancel₀ _ hq

theorem uniform_aux (hf : Flo l f) (h : Lifts f) (hq : Price (-N) l.q)
    (hl : Low 0 l.q) (hw : Within N l.q (p.centered l.pitch f))
    (hr : Ratio p N l.pitch f) (hn : N ≤ B) (hy : Price (-B) l.pitch) :
    UniformZ (8*B) f := by
  refine ⟨h, fun X => ?_⟩
  by_cases hx : X ∈ patchAt p N l.pitch
  · refine patch_hol hp hf hr hn hy ?_ (hq.mono (by linarith only [hn,hp.nonneg])) hx
    rw [← pitch_mul hl.ne_zero]
    exact (hy.mul hq).mono (by linarith only [hn])
  · refine (Hol.const 0).congr fun Y hy' => Eq.symm (by
      by_contra e
      exact hx (patch_disc hp hn hy (patch_of_within hw hl e)
        (mem_disc.mpr (mem_disc.mp hy').sub_symm)))

theorem uniform_hard (hf : Hard p N l f) (hq : Price (-N) l.q)
    (hl : Low 0 l.q) (hn : N ≤ B) (hy : Price (-B) l.pitch) :
    UniformZ (8*B) f :=
  uniform_aux hp hf.flo hf.reg.lifts hq hl hf.within hf.ratio hn hy

theorem support_hard (hf : Hard p N l f)
    (hl : Low 0 l.q) (hn : N ≤ B) (hy : Price (-B) l.pitch)
    (X) (hx : f X ≠ 0) : Price (-B) (X 2) :=
  patch_x hp hn hy (patch_of_within hf.within hl hx)

theorem short_of_within (hw : Within N l.q (p.centered y f)) (hl : l.q ≠ 0) :
    Short f := by
  simpa only [Plane.centered_centered, add_neg_cancel, Plane.centered_zero] using
    short_centered hp (hw.short hl) (-y)

theorem build_pitch (hq : Price (-N) l.q) (hl : Low 0 l.q)
    (h : Lifts f) (hf : Flo l f)
    (hw : Within N l.q (p.centered l.pitch f)) (hr : Ratio p N l.pitch f) :
    Hard p N l f := by
  obtain ⟨b,hb⟩ := exists_price l.pitch
  exact .of_ratio hp.nonneg hq hl
    ⟨⟨_,uniform_aux hp hf h hq hl hw hr (le_max_left N (-b))
      (hb.mono (neg_le.mpr (le_max_right _ _)))⟩, short_of_within hp hw hl.ne_zero, hf⟩ hw hr

/-! ### Phase control on discs -/

def tooth (p : Plane) (l : Label) (d : K) (x s : K) : K :=
  let v := difZ p.ξ s 1
  l.b*d*p.W s - l.q*d*x*v - l.q*d^2/2*(v*p.ξ s+p.W s)

omit hp in
theorem tooth_exp (hf : Flo l f) (d x s) :
    p.centered d f (section4 x s) =
      KC.phase (tooth p l d x s) • f (section4 (x+d*p.ξ s) s) := by
  unfold Plane.centered
  rw [hf.from_section]
  simp only [ph, mul_zero, add_zero, Plane.site, section4, Plane.getFour]
  unfold tooth
  congr 2
  ring

theorem tooth_hol (l : Label) (d s) (u : Set K) :
    Hol (fun z : K × K => tooth p l d z.1 z.2) (u ×ˢ disc N s) := by
  have hv := ((hp.ξ_reg.uniform.difZ_dir 1).hol s).comp
    (Hol.id (U := u ×ˢ disc N s)).snd (fun _ h => h.2)
  have hw := (hp.calculus.W_uniform.hol s).comp
    (Hol.id (U := u ×ˢ disc N s)).snd (fun _ h => h.2)
  have hξ := (hp.ξ_reg.hol s).comp
    (Hol.id (U := u ×ˢ disc N s)).snd (fun _ h => h.2)
  exact .sub (.sub (.mul (.const _) hw) (.mul (.mul (.const _) (.fst .id)) hv))
    (.mul (.const _) ((hv.mul hξ).add hw))

variable {r : ℝ}

omit hp in
theorem mul_beat {a b : K} (ha : Price (-r) a) (hb : High r b) :
    High 0 (a*b) :=
  (ha.mul_high hb).mono (neg_add_cancel _).ge

theorem tooth_sub (hb : Price (-N) (l.b*d))
    (hdd : Price (-N) (l.q*d^2)) (hx : Price (-N) (l.q*d*x))
    (hd : Price (-r) (l.q*d))
    {z t} (hz : High r (z-x)) (ht : High N (t-s)) :
    High 0 (tooth p l d z t - tooth p l d x s) := by
  let v (u : K) := difZ p.ξ u 1
  have hξ := ξ_sub hp le_rfl ht
  have hw := W_sub hp le_rfl ht
  have hv : High N (v t - v s) := v_sub hp le_rfl ht
  have hvt : Price 0 (v t) := (hp.bounds.ξ.dif t).price
  have h : High N (v t * (p.ξ t-p.ξ s) + (v t-v s)*p.ξ s + (p.W t-p.W s)) :=
    ((hvt.mul_high hξ).mono (zero_add _).ge |>.add
      ((hv.mul_price (hp.bounds.ξ_unit _).price).mono (add_zero _).ge)).add hw
  have e : tooth p l d z t - tooth p l d x s = l.b*d*(p.W t-p.W s) -
      (l.q*d*(z-x)*v t + l.q*d*x*(v t-v s)) -
      l.q*d^2/2*(v t*(p.ξ t-p.ξ s)+(v t-v s)*p.ξ s+(p.W t-p.W s)) := by
    dsimp only [tooth, v]; ring
  rw [e]
  exact .sub (.sub (mul_beat hb hw)
    (.add (((mul_beat hd hz).mul_price hvt).mono (add_zero _).ge)
      (mul_beat hx hv))) (mul_beat ((hdd.div low_two).mono (sub_zero _).ge) h)

theorem hol_slice_centered (hf : Flo l f)
    (hd : Price (r-N) d) (hb : Price (-N) (l.b*d))
    (hdd : Price (-N) (l.q*d^2)) (hx : Price (-N) (l.q*d*x))
    (hqd : Price (-r) (l.q*d))
    (h : Hol (onSlice f) (disc r (x+d*p.ξ s) ×ˢ disc N s)) :
    Hol (onSlice (p.centered d f)) (disc r x ×ˢ disc N s) := by
  unfold onSlice
  simp only [tooth_exp hf]
  exact .smul'
    ((hol_phase (tooth p l d x s)).comp (tooth_hol hp l d s _)
      (fun _ h => mem_disc.mpr
        (tooth_sub hp hb hdd hx hqd (mem_disc.mp h.1) (mem_disc.mp h.2))))
    (h.comp (hol_site_slice hp le_rfl d x s) (site_slice_mapsTo hp le_rfl hd x s))

theorem ratio_carrier (hz : l.q = 0) (hb : Price (-N) (l.b*y)) (he : Price (-N) l.ell) :
    Ratio p N y l.carrier := by
  intro x s _
  unfold onSlice Plane.centered Label.carrier
  simp only [hz, zero_mul, add_zero, Plane.site, section4, Plane.getFour, zero_add, ← mul_assoc]
  refine (hol_phase (l.b * y * p.W s + l.ell * s)).comp
    (.add (.mul (.const _) ((hp.calculus.W_uniform.hol s).comp
      (.snd .id) (fun _ h => h.2))) (.mul (.const _) (.snd .id))) (fun z h => ?_)
  rw [mem_disc, add_sub_add_comm, ← mul_sub, ← mul_sub]
  exact (mul_beat hb (W_sub hp le_rfl (mem_disc.mp h.2))).add (mul_beat he (mem_disc.mp h.2))

/-! ### Energy windows -/

theorem zone_ξ {q} (hd : d ∈ Roc.zone P q) (s) :
    d*p.ξ s ∈ Roc.zone P q := by
  change Price (-P) (q*(d*p.ξ s)^2)
  rw [mul_pow, ← mul_assoc]
  exact pmul0 hd ((hp.bounds.ξ_unit _).pow 2).price

theorem within_centered {q} (hw : Within P q f) (hd : d ∈ Roc.zone P q) :
    Within P q (p.centered d f) := by
  intro X hx
  have h : X 2 + d*p.ξ (X 3) ∈ Roc.zone P q := hw (p.site d X) hx
  exact add_sub_cancel_right (X 2) (d*p.ξ (X 3)) ▸ Roc.zone_sub h (zone_ξ hp hd _)

theorem window_centered (hf : Window P N l f)
    (hn : 0 ≤ P) (hP : P ≤ N) (hq : l.q ≠ 0)
    (hd : Price (-P) (l.q*d^2)) (hb : Price (-N) (l.b*d)) :
    Window P N (p.retune d l) (p.centered d f) := by
  have hw := within_centered hp hf.within hd
  refine ⟨profile_centered hp hf.toProfile d, hw, fun x s => ?_⟩
  change Hol _ (Roc.width P l.q x ×ˢ _)
  by_cases hx : x ∈ Roc.zone P l.q
  · obtain ⟨a,ha⟩ := exists_exact hq
    rw [Roc.width_eq ha]
    have hx := (Roc.zone_mem ha).mp hx
    have hd' := (Roc.zone_mem ha).mp hd
    have hqd := ha.price.mul hd'
    apply hol_slice_centered hp hf.flo (hd'.mono (by linarith only [hP])) hb
      (hd.mono (neg_le_neg hP)) ((hqd.mul hx).mono (by linarith only [hP]))
      (hqd.mono (by linarith only))
    rw [← Roc.width_eq ha]
    exact hf.hol' ..
  · exact (Hol.const 0).congr fun _ h =>
      (hw.eq_zero (mt (Roc.zone_iff_adjacent hn h.1).mp hx)).symm

/-! ### Hard widths -/

theorem ratio_recenter_slice (hf : Flo l f) (hr : Ratio p N y f)
    (hb : Price (-N) (p.retune y l).b)
    (hq : Price (-N) l.q) (hd : Price 0 d)
    (hx : Price (-N) (x^2)) (hz : x ∈ Roc.zone N l.q) (s) :
    Hol (onSlice (p.centered (y+d) f)) (ratioDisc N x ×ˢ disc N s) := by
  obtain ⟨a,ha⟩ := exists_exact (Roc.weight_low x).ne_zero
  have han := ha.price.le (Roc.weight_low x)
  have hx' := Roc.price_of_weight ha.price
  have hqd := pmul0 (Roc.weight_zone hq hz ha) hd
  have hdd : Price (-N) (l.q*d^2) :=
    pmul0 hq ((hd.pow 2).mono (mul_zero _).ge)
  rw [Roc.ratioDisc_eq ha, ← Plane.centered_centered]
  apply hol_slice_centered hp (flo_centered hp hf y)
    (hd.mono (by linarith only [han])) (pmul0 hb hd) hdd
    ((hqd.mul hx').mono (by linarith only [han])) (hqd.mono (by linarith only [han]))
  have hξ := pmul0 hd (hp.bounds.ξ_unit s).price
  rw [← Roc.ratioDisc_eq (Roc.same_weight ha (.inl (by simpa using hξ)))]
  exact hr _ _ (Roc.work_iff.mpr ((Roc.work_iff.mp hx).add
    (hξ.mono (by linarith only [hp.nonneg]))))

theorem ratio_move (hf : Flo l f) (hr : Ratio p N y f)
    (hq : l.q = 0) (hb : Price (-N) l.b)
    (hz : Price 0 (y-z)) : Ratio p N z f := by
  have hb' : Price (-N) (p.retune y l).b := show Price _ (l.b-y*l.q) by simpa [hq]
  rw [show z = y+(z-y) by abel]
  intro x s hx
  exact ratio_recenter_slice hp hf hr hb' (hq ▸ Price.zero) hz.sub_symm hx
    (by simp [Roc.zone,hq]) s

theorem ratio_recenter (hf : Flo l f)
    (hw : Within N l.q (p.centered y f)) (hr : Ratio p N y f)
    (hq : Price (-N) l.q) (hl : Low 0 l.q)
    (hy : Price 0 (l.pitch-y)) (hz : Price 0 (z-y)) :
    Within N l.q (p.centered z f) ∧ Ratio p N z f := by
  have hb : Price (-N) (p.retune y l).b := by
    change Price _ (l.b-y*l.q)
    rw [← pitch_mul hl.ne_zero, ← sub_mul]
    exact (hy.mul hq).mono (zero_add _).ge
  rw [show z = y+(z-y) by abel]
  have hw' : Within N l.q (p.centered (y+(z-y)) f) := by
    rw [← Plane.centered_centered]
    exact within_centered hp hw (pmul0 hq ((hz.pow 2).mono (mul_zero _).ge))
  exact ⟨hw', fun x s _ => hw'.hol_ratioDisc hp.nonneg hq
    (fun _ s hx => ratio_recenter_slice hp hf hr hb hq hz (Roc.work_of_zone hl hx) hx s)
    x s⟩

theorem build_hard (hq : Price (-N) l.q) (hl : Low 0 l.q)
    (hy : Price 0 (l.pitch-y)) (h : Lifts f) (hf : Flo l f)
    (hw : Within N l.q (p.centered y f)) (hr : Ratio p N y f) :
    Hard p N l f :=
  let ⟨hw',hr'⟩ := ratio_recenter hp hf hw hr hq hl hy hy
  build_pitch hp hq hl h hf hw' hr'

theorem plait_hard (hf : Hard p N l f)
    (hq : Price (-N) l.q) (hl : Low 0 l.q) (hy : Price 0 (l.pitch-y)) :
    Plait p N y l f :=
  let ⟨hw,hr⟩ := ratio_recenter hp hf.flo hf.within hf.ratio hq hl (by simp) hy.sub_symm
  ⟨hf.reg,hf.flo,hw,hr⟩

/-! ### Frame changes -/

theorem reg_centered_zero (hu : Reg f) (hf : Flo l f) (hq : l.q = 0) (d) :
    Reg (p.centered d f) := by
  apply reg_centered_free hp hu
  intro X z
  rw [hf _ _ _ _ .zero]
  simp [ph,hq]

theorem centered_pair (f : K4 → A) (y d) :
    p.centered (y-d) (p.centered d f) = p.centered y f := by
  rw [Plane.centered_centered, show d+(y-d) = y by abel]

theorem plait_centered (hf : Plait p N y l f) (d) :
    Plait p N (y-d) (p.retune d l) (p.centered d f) := by
  refine ⟨?_,flo_centered hp hf.flo d,?_,fun x s hx => ?_⟩
  · by_cases hq : l.q = 0
    · exact reg_centered_zero hp hf.reg hf.flo hq d
    · exact reg_centered_short hp hf.reg (short_of_within hp hf.within hq) d
  · rw [centered_pair hp]; exact hf.within
  · rw [centered_pair hp]; exact hf.ratio x s hx

theorem centered_hard (hf : Hard p N l f) (hq : l.q ≠ 0) (d) :
    Hard p N (p.retune d l) (p.centered d f) := by
  refine ⟨profile_centered hp hf.toProfile d,?_,fun x s => ?_⟩ <;>
    rw [Plane.pitch_retune _ _ hq, centered_pair hp]
  · exact hf.within
  · exact hf.hol x s

theorem pre_rev_hard (hf : Hard p N l f) :
    Hard p N (-l) (fun X => f (rev X)) := by
  have e : p.centered (-l).pitch (fun X => f (rev X)) =
      fun X => p.centered l.pitch f (rev X) := by
    rw [show (-l).pitch = l.pitch from neg_div_neg_eq _ _]
    funext X
    simp only [Plane.centered, hp.geometry.site_rev]
  refine ⟨hf.toProfile.pre_rev,?_,fun x s => ?_⟩ <;> rw [e]
  · exact fun X => hf.within.neg_q (rev X)
  · exact hol_slice_rev (hf.hol ..)

/-! ### Tensors -/

theorem plait_zero_of_sleeve (h : ∀ r, Sleeve r N f) (y) : Plait p N y 0 f := by
  obtain ⟨b,hb⟩ := exists_price y
  let r := min (b+N) (N/2)
  have hr : r-N ≤ b := sub_le_iff_le_add.mpr (min_le_left ..)
  exact .of_still (h r).still (h r).reg (.of_sleeve hp.nonneg
    ((sleeve_centered hp (h r) (hb.mono hr)).mono (min_le_right ..) le_rfl))

variable {J : K4 → M4 K} {u : MF}

theorem plait_down (h : ∀ r, Sleeve r N J) (hu : Plait p N y l u) :
    Plait p N y l (fun X => down (J X) (u X)) := by
  have h1 := plait_zero_of_sleeve hp (fun r => sleeve_transpose (sleeve_cM (h r))) y
  have h2 := plait_zero_of_sleeve hp (fun r => sleeve_cM (h r)) y
  simpa only [zero_add, add_zero, down] using (h1.matMul hu).matMul h2

omit hp in
theorem window_down (h : ∀ r, Sleeve r N J) (hu : Window P N l u) (hq : l.q ≠ 0) :
    Window P N l (fun X => down (J X) (u X)) :=
  let ⟨a,ha⟩ := exists_exact hq
  let r := (P-a)/2
  have hl : Low (P-2*r) l.q := (show P-2*r = a by dsimp [r]; ring) ▸ ha.low
  have h2 := sleeve_cM (h r)
  (hu.sleeve_mul (sleeve_transpose h2) hl).mul_sleeve h2 hl

end Disc

/-!
## The width laws

Towards ProfileTheory. Here we combine disc geometry with operators,
and specialize also to the stage regimes.
-/

section Width
open scoped XPay

variable [Zoom] [ArcTheory] [ElemTheory] [TransferTheory] [FilterTheory]
  [Cal.ZoomTheory] [EE.Theory] [PlaneTheory] [IntegrationTheory]

variable {G : Rest}

open Invoice
local notation "VF" => K4 → Fin 4 → KC
variable {P N r : ℝ} {p : Plane} {l m : Label} {y : K} {u v : MF}

/-! ### Window operators -/

theorem window_op (hG : G.Coat r N)
    {x : K4 → Jet KC} (hx : Window P N l x) (hl : Low (P-2*r) l.q) :
    Window P N l (fun X => opLin G X (x X)) := by
  apply Window.matrix
  intro i j
  simp only [opLin_apply]
  exact .fun_sum fun a _ =>
    (hx.apply a).sleeve_mul ((kernel_L a i j).recipe.sleeve (coatLaw hG).base) hl

theorem clothLaw (hG : G.Coat r N) : G.ClothLaw r N where
  window_L hu hl := by
    rw [funext (L_op hG.toValid.live _)]
    exact window_op hG (hu.jet4 hl.ne_zero) hl
  window_strike hu hl t := by
    rw [funext (strike_op t hG.toValid.live hu.reg)]
    exact window_op hG ((hu.jet4 hl.ne_zero).linear (kick t)) hl
  window_lie hu hl := by
    have h := (coatLaw hG).gc
    apply Window.matrix
    intro i j
    simp only [EE.Spot.lieCov, EE.lieCov, Matrix.of_apply]
    apply Window.fun_sum
    intro k _
    have u := hu.apply k
    exact ((u.mul_sleeve ((h.entry i j).D k) hl).add
      ((u.D hl.ne_zero i).mul_sleeve (h.entry k j) hl)).add
      ((u.D hl.ne_zero j).mul_sleeve (h.entry i k) hl)

/-! ### Plaited operators -/

theorem ratio_det (h : Ratio p N y G.g) :
    Ratio p N y (fun X => (G.g X).det) := by
  simp only [Matrix.det_apply', Fin.prod_univ_four]
  exact .sum fun _ _ => .mul (.const _)
    (.mul (.mul (.mul (h.entry _ _) (h.entry _ _)) (h.entry _ _)) (h.entry _ _))

theorem ratio_mu (hG : G.Valid) (h : Ratio p N y G.g) :
    Ratio p N y G.mu := by
  apply Ratio.ofK
  rw [funext (vol_eq hG.live)]
  have hp (X) := (hG.det X).neg
  intro x s hx _ ha hz
  exact ((ratio_det h).neg x s hx ha hz).sqrt (hp _).low
    (fun _ _ => (hp _).price.sub (hp _).price)

theorem ratio_di (hG : G.Valid) (h : Ratio p N y G.g) :
    Ratio p N y (fun X => (G.gc X).det⁻¹) := by
  have hd : Ratio p N y (fun X => (G.gc X).det) := by
    simp only [det_gc]
    exact (ratio_det h).ofK
  exact fun x s hx => (hd x s hx).inv (fun _ _ => det_exact hG.live _)

theorem plait_gc (hG : G.Valid) (h : Ratio p N y G.g) : Plait p N y 0 G.gc :=
  .of_still (still_gc hG.still) (reg_gc hG.live)
    (.matrix fun i j => (h.entry i j).ofK)

theorem plait_jet (hp : p.Valid N) (hu : Plait p N y l u) :
    Plait p N y l (jet4 u) :=
  .pi (jet4_induction (Plait p N y l) hu.entry (fun h => h.D_site hp))

theorem plait_base (hp : p.Valid N) (hG : G.Valid) (h : Ratio p N y G.g) :
    Plait p N y 0 G.base := by
  apply Plait.of_still (still_base hG.still) (reg_base hG.live)
  apply Ratio.pi
  intro i
  cases i with
  | metric a => exact ((plait_jet hp (plait_gc hG h)).apply a).ratio
  | lam | aux => exact .const _
  | vol => exact ratio_mu hG h
  | di => exact ratio_di hG h

theorem plait_op (hp : p.Valid N) (hG : G.Valid) (h : Ratio p N y G.g)
    {x : K4 → Jet KC} (hx : Plait p N y l x) :
    Plait p N y l (fun X => opLin G X (x X)) := by
  apply Plait.matrix
  intro i j
  simp only [opLin_apply]
  exact .sum fun a _ => ((kernel_L a i j).recipe.plait (plait_base hp hG h)).mul_left
    (hx.apply a)

theorem hardLaw (hp : p.Valid N) : HardLaw p N where
  valid := hp
  patch_disc := patch_disc hp
  patch_hol h r _ n := patch_hol hp h r n
  ratio_D hu hf h := h.D_site hp hu hf
  ratio_move := ratio_move hp
  ratio_carrier := ratio_carrier hp
  sleeve_centered := sleeve_centered hp
  build a b _ c := build_hard hp a b c
  plait a b c _ d := plait_hard hp a b c d
  plait_D h := h.D_site hp
  centered := centered_hard hp
  pre_rev := pre_rev_hard hp
  reg_centered_zero := reg_centered_zero hp
  reg_siteF_zero a b c d := reg_down (sleeve_jac hp 0 d) (reg_centered_zero hp a b c d)
  reg_siteDen_zero a b c d := reg_down (sleeve_dual hp 0 d) (reg_centered_zero hp a b c d)
  plait_centered := plait_centered hp
  plait_siteF h d := plait_down hp (sleeve_jac hp · d) (plait_centered hp h d)
  plait_siteDen h d := plait_down hp (sleeve_dual hp · d) (plait_centered hp h d)
  window_centered a b c d _ e := window_centered hp a b c d e
  window_siteF h hn hP hq d hd hb :=
    window_down (sleeve_jac hp · d) (window_centered hp h hn hP hq hd hb) hq
  window_siteDen h hn hP hq d hd hb :=
    window_down (sleeve_dual hp · d) (window_centered hp h hn hP hq hd hb) hq
  uniform a b c _ d := uniform_hard hp a b c d
  support a b _ c := support_hard hp a b c
  plait_L hG h _ _ hu := by
    rw [funext (L_op hG.live _)]
    exact plait_op hp hG h (plait_jet hp hu)
  plait_D2 hG h _ _ _ _ hu hv := by
    apply Plait.matrix
    intro i j
    simp only [Rest.expand_D2]
    exact .sum fun a _ => .sum fun b _ =>
      (((kernel_B a b i j).recipe.plait (plait_base hp hG h)).mul_left
        ((plait_jet hp hu).apply a)).mul ((plait_jet hp hv).apply b)
  plait_lie hG h _ _ hu := by
    have g := plait_gc hG h
    apply Plait.matrix
    intro i j
    simp only [EE.Spot.lieCov, EE.lieCov, Matrix.of_apply]
    apply Plait.sum
    intro k _
    have u := hu.apply k
    exact .add (.add (u.mul_right ((g.entry i j).D_site hp k))
      ((u.D_site hp i).mul_right (g.entry k j)))
      ((u.D_site hp j).mul_right (g.entry i k))
  plait_strike hG h _ _ hu t := by
    rw [funext (strike_op t hG.live hu.reg)]
    exact plait_op hp hG h ((plait_jet hp hu).linear (kick t))
  plait_base := plait_base hp

/-! ### Stages -/

variable [Request] [Design] [Forecast] {s : Stage} (hs : s.Valid)

theorem alpha (s : Stage) :
    ExactPrice (s.fy ((1-s.β)/2)) s.α := .mon _

include hs

theorem stageMove (hl : s.Audible l) {δ}
    (hδ : Price (-(s.bandN/2)) δ) :
    Price (-s.bandN) (s.α*s.ct*δ*l.pitch) ∧
    Price (-s.bandN) (s.τ*δ) ∧
    Price 0 (s.α*s.ct*δ/l.q) :=
  have h := hs.frame.drift
  have hb := ((alpha s).price.mul h.ct_price).mul hδ
  ⟨(hb.mul hl.pitch).mono (by xpay s.weight_pos []),
    (h.τ_price.mul hδ).mono (by xpay s.weight_pos []),
    (hb.div hl.low).mono (by xpay s.weight_pos [])⟩

theorem stageRetime (hl : s.Audible l) {δ}
    (hδ : Price (-(s.bandN/2)) δ) : s.Audible (s.frame.lab (δ,0)+l) := by
  have e : (s.frame.lab (δ,0)+l).q = l.q := by
    rw [Frame.lab_delta]; exact zero_add _
  refine ⟨e ▸ hl.top, e ▸ hl.low, ?_⟩
  rw [Label.pitch, e, Frame.lab_delta, ← mul_assoc]
  change Price _ ((s.α*s.ct*δ+l.b)/l.q)
  rw [add_div]
  exact ((stageMove hs hl hδ).2.2.mono (by xpay s.weight_pos [])).add hl.pitch

theorem stageLaw : StageLaw s :=
  have p : s.toPlane.Valid (s.fy s.b') :=
    hs.frame.plane.weakenField (by xpay s.weight_pos [])
  have hn : s.fy s.b' ≤ s.bandN := by xpay s.weight_pos []
  have p' := p.weakenField hn
  have k := hardLaw p'
  { hardLaw := k
    plane := p
    pitch := by xpay s.weight_pos []
    broad := by xpay s.weight_pos []
    mild := by xpay s.weight_pos []
    coat := fun hG =>
      have h := (tapeLaw p).coat_pen hG (alpha s)
      ⟨h.toValid,h.sleeve.mono (by xpay s.weight_pos []) hn⟩
    coat_plane := (tapeLaw p').coat _
    retime := stageRetime hs
    modulate := fun hl _ hδ _ hu =>
      let ⟨a,b,c⟩ := stageMove hs hl hδ
      k.modulate hu hl.top hl.low a b c }

end Width

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.ProfileProof
