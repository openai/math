module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Close.Macro
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Close.Logic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Close.Field
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Fill
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.AnchorAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.BankAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Local
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Transport
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Scales
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.TaylorField
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzCone
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Based
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Mat.FirstMatEntry
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Frost

/-!
# Lower-order macro terms in the linearization

The reduced linearization `D` minus the local metric part `L` is
`lower`; see `Seat.split`. In particular this includes

* **minus** the linearized cap (using the simplification `dcap_eq`);
* **minus** linearized gas, where we have the slight smoothing gain
  in `gas_bound` (0.01 derivative).

In this file:

* Exact identities, including linearities for `D` and `lower`.
* Sobolev estimates. Unlike `Reduction.Local`, we're doing this at
  a `Run` scale, allowing subpower costs, and at arbitrary fixed order.
  See `Here.lower_level`, `lower_F`.
* Divergence estimates for the cap analysis. `Red.D` (not to be
  confused with `Close.D`) is divergence, `dD` its metric variation,
  `mass` a zeroth-order operation. We can multiply through (`subD_eq`)
  and work mostly with these operators at macro.
  See especially `Here.safe` for cap invertibility input and `B_sup`
  for obtaining sup norm gains.

See `Close.Stress` for estimating actual cap errors.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Close

set_option autoImplicit false

open scoped Accelerate FastAdditive FastGear
attribute [local instance 950] FiniteDimensional.rclike_to_real -- faster synthesis

public section
noncomputable section

open scoped Dominance StableAttractors.Price

attribute [local instance] Run.curr

open Red

/-! ## Ordinary identities -/

section
variable [Trial]

theorem C_regular {f : Met} (hf : Gear.Has per 30 f) : Gear.Has per (30-1) (C f) :=
  Ev.const_iff.mp
    (C_bound (.all per_pos) (.all (hf.lower priced)) (Gear.big_norm (.all hf))).has

theorem C_add {f g : Met} (hf : Gear.Has per 30 f) (hg : Gear.Has per 30 g) :
    C (f+g) = C f + C g := by
  funext x
  rw [Pi.add_apply]
  simpa only [one_smul] using C_lin (x := x) 1 1
    (hf.2.cOn (n := 1) priced x)
    (hg.2.cOn (n := 1) priced x)

theorem Z_sub (g : Met) {v w : Vec}
    (hv : Gear.Has per (30-1) v) (hw : Gear.Has per 30 w) :
    Z g (v-w) = Z g v - Z g w := by
  funext x
  rw [Pi.sub_apply]
  simpa only [one_smul, neg_one_smul, ← sub_eq_add_neg] using
    Z_lin (x := x) (g := g) 1 (-1)
      (hv.2.cOn (n := 1) priced x)
      (hw.2.cOn (n := 1) priced x)

namespace Seat

variable [Cut] {u : X 4} {c d : Cell}

theorem metricAt (h : Seat u) {n : ℕ} (hn : n ≤ 20)
    {x : X 4} (hx : x ≠ 0) : MetricAt n (bg u) x :=
  ⟨h.ticket.metric.2.2.cOn (n := n) (by price only [hn]) x hx,
    Filter.Eventually.of_forall h.allowed.1,
    (h.entry.base.choose_spec.temp x hx).lorentz.det⟩

theorem L_eq (h : Seat u) {v : Met} (hv : Solve.Has per 30 v) :
    L u v = dE (bg u) v + Z (bg u) (C v) := by
  symm
  funext x
  exact dE_ZC (h.metricAt (n := 1) (by decide)) (h.metricAt (n := 2) (by decide))
    (hv.2.2.cOn (n := 2) priced x)
    (fun _ => Filter.Eventually.of_forall hv.1)

theorem split (h : Seat u) (hc : Ticket c) :
    lower u c =
      - dG (wheel u) c - dcap (refAt u) (wheel u) c - Z (bg u) c.a := by
  change (dE (bg u) c.g - dG (wheel u) c - dcap (refAt u) (wheel u) c +
    Z (bg u) (C c.g - c.a)) - L u c.g = _
  rw [Z_sub _ (C_regular hc.metric.2) hc.has.snd.snd.fst, h.L_eq hc.metric]
  abel

theorem B_zero (h : Seat u) : (anchor u).B 0 = 0 := by
  simpa using Dock.B_lin h.entry.dock.choose_spec Gear.has_zero Gear.has_zero 0 0

/-- Cap correction shift trivial at macro, since reference is macro. -/
theorem shift_eq (h : Seat u) (f : Met) : shift (refAt u) (bg u) f = f := by
  funext x
  change ∑' n, (fun v => -(anchor u).B (subD (bg u) (bg u) v))^[n] f x = _
  rw [tsum_eq_single 0]
  · rfl
  rintro (_ | n) hn
  · exact (hn rfl).elim
  rw [Function.iterate_succ_apply']
  have e (v : Met) : subD (bg u) (bg u) v = 0 := by
    ext; simp [subD]
  rewrite [e, h.B_zero, neg_zero]
  rfl

theorem macro_project (h : Seat u) :
    project (refAt u) (wheel u).S = (wheel u).S := by
  change (wheel u).S - (anchor u).B (Red.D (bg u) (wheel u).S) = _
  rw [h.stress, h.B_zero, sub_zero]

theorem cap_eq (h : Seat u) :
    cap (refAt u) (wheel u) = (wheel u).S :=
  (h.shift_eq _).trans h.macro_project

theorem dcap_eq (h : Seat u) (c : Cell) :
    dcap (refAt u) (wheel u) c = project (refAt u) c.S -
      (anchor u).B (dD (bg u) c.g (wheel u).S) := by
  unfold dcap
  rw [h.cap_eq]
  exact h.shift_eq _

private theorem entry21 (h : Seat u) :
    Entry (20+1) per false (anchor u) (wheel u) :=
  h.entry.lower (by decide) (by decide)

theorem sym (h : Seat u) (hc : Ticket c) : (D u c).Symm :=
  h.entry21.dT_symm le_rfl (h.input hc)

theorem D_lin (h : Seat u) (hc : Ticket c) (hd : Ticket d) (s t : ℝ) :
    D u (s • c + t • d) = s • D u c + t • D u d :=
  (h.entry21.lin le_rfl (h.input hc) (h.input hd) s t).1

theorem D_add (h : Seat u) (hc : Ticket c) (hd : Ticket d) :
    D u (c+d) = D u c + D u d := by
  simpa using h.D_lin hc hd 1 1

theorem D_smul (h : Seat u) (hc : Ticket c) (s : ℝ) :
    D u (s • c) = s • D u c := by
  simpa using h.D_lin hc hc s 0

theorem lower_add (h : Seat u) (hc : Ticket c) (hd : Ticket d) :
    lower u (c+d) = lower u c + lower u d := by
  have gc : Reg c.g := hc.metric.2.lower priced
  have gd : Reg d.g := hd.metric.2.lower priced
  have e : L u (c+d).g = L u c.g + L u d.g := gc.L_add gd _ _
  unfold lower
  rw [h.D_add hc hd, e, add_sub_add_comm]

theorem lower_smul (h : Seat u) (hc : Ticket c) (s : ℝ) :
    lower u (s • c) = s • lower u c := by
  have gc : Reg c.g := hc.metric.2.lower priced
  have e : L u (s • c).g = s • L u c.g := gc.L_smul _ _ _
  unfold lower
  rw [h.D_smul hc, e, smul_sub]

theorem lower_run (h : Seat u) {f : Bool → Cell} (hf : ∀ k, Ticket (f k))
    (d : ℝ) (i : Probe) :
    run d i (fun k => lower u (f k)) = lower u (run d i f) := by
  refine run_lin _ _ (lower u) fun _ _ => ?_
  rw [h.lower_add ((hf true).smul _) ((hf false).smul _), h.lower_smul (hf _), h.lower_smul (hf _)]

theorem lower_parts (h : Seat u) (hc : Ticket c) :
    lower u c = lower u (c.g, 0) + lower u (0, c.cmd) := by
  rw [←h.lower_add (.pure hc.metric) hc.cmd]
  congr 1
  change c = (c.g+0, 0+c.cmd)
  rw [add_zero, zero_add]

end Seat

end

/-! ## Slow contractions -/

section
variable [Run] {t : ℝ} {r : ℋ ℝ}

/-- Scalar bound closed under smooth coefficient multiplication. -/
private structure Closed (P : ℋ (X 4 → ℝ) → Prop) : Prop where
  congr {f g : ℋ (X 4 → ℝ)} : P f → Ev (f = g) → P g
  add {f g : ℋ (X 4 → ℝ)} : P f → P g → P (fun x => f x + g x)
  sub {f g : ℋ (X 4 → ℝ)} : P f → P g → P (fun x => f x - g x)
  sum {f : ℋ (Fin 4 → X 4 → ℝ)} : (∀ i, P (f i)) → P (fun x => ∑ i, f i x)
  const {f : ℋ (X 4 → ℝ)} (c : ℝ) : P f → P (fun x => c * f x)
  mul {f g : ℋ (X 4 → ℝ)} : Full 1 f 1 → P g → P (fun x => f x * g x)

private theorem closedH : Closed (fun f => H t f r) where
  congr := H.congr
  add := H.add
  sub := H.sub
  sum {f} h := by
    apply (H.sum_fixed Finset.univ fun i _ => h i).congr
    exact .all (funext fun x => Finset.sum_apply ..)
  const c h := h.clm (ContinuousLinearMap.mul ℝ ℝ c)
  mul hf hg := by simpa [mul_comm] using hg.slow hf (ContinuousLinearMap.mul ℝ ℝ)

private theorem closedSup : Closed (fun f => Sup f r) where
  congr := Sup.congr
  add := Sup.add
  sub := Sup.sub
  sum h x hx := Gauge.Dom.sum _ fun i _ => h i x hx
  const c h := h.clm (ContinuousLinearMap.mul ℝ ℝ c)
  mul hf hg := by simpa using hf.sup.bilin hg (ContinuousLinearMap.mul ℝ ℝ)

variable [Cut] {u : ℋ (X 4)}

namespace Here

theorem temporal_bank (hu : Here u) :
    Ev (∀ x, x ≠ 0 → Temporal (bg u x) ∧ temporalSize (bg u x) ≤ bank) :=
  (hu.banked.room 0).mono fun h x hx => ⟨h.temp x hx, h.bound x hx⟩

/-- Transfer bounds with a fixed Base constant to subpower costs on the run. -/
private theorem transfer {X E : Type} [AddCommGroup E] [Module ℝ E] [Gear E] [Gear.Lawful E]
    (hu : Here u) (P : ℕ → X → Prop) (rate : ℕ → X → ℝ) (A : Met → X → E)
    {f : ℋ X} (hp : Ev (P per f)) (q : ℝ)
    (h : ∀ {k : ℋ ℕ} {g : ℋ Met} {x : ℋ X}, Based k q g → Ev (P k x) →
      Gear.UO k t (A g x) (rate k x)) :
    H t (A (bg u) f) (rate per f) := by
  obtain ⟨C, hC, hb⟩ := Vault.draw (x := (per, bg u, f))
    (fun (k, g, x) K => Base k q g K ∧ P k x)
    (((hu.banked.room ⌈q⌉₊).mono fun h => h.toBase.lower (by price only [Nat.le_ceil q])).and hp)
    (fun (k, g, x) C => Gear.Level false k t (A g x) (C * rate k x))
    (fun _ K hy _ he => (h ⟨K, hy.mono And.left⟩ (hy.mono And.right)).huge he)
  exact H.of_ub (hb.mono fun h => h.1.periodic) (hb.mono fun h => h.2) (cost_mul hC _)

theorem inverse (hu : Here u) : Full 1 (fun x => (bg u x).inv) 1 :=
  full_one fun s => hu.transfer (fun _ (_ : Unit) => True) (fun _ _ => 1)
    (fun g _ x => (g x).inv) (f := ()) (.all trivial) (max 1 s)
    (fun hg _ => (hg.invBound (by price only)).lower (le_max_right ..))

private theorem inv_el (hu : Here u) (i j : Fin 4) :
    Full 1 (fun x => (bg u x).inv i j) 1 :=
  hu.inverse.clm (Mat.getCLM (i, j))

theorem gamma_el (hu : Here u) (i j k : Fin 4) :
    Full 1 (fun x => Γ (bg u) x i j k) 1 := by
  have h : Full 1 (Γ (bg u)) 1 := full_one fun s =>
    hu.transfer (fun _ (_ : Unit) => True) (fun _ _ => 1)
      (fun g _ => Γ g) (f := ()) (.all trivial) (max 10 (s+1))
      (fun hg _ => (hg.gamma (le_max_left ..)).lower (by price only))
  exact (h.clm (.proj i)).clm (Mat.getCLM (j, k))

end Here

/-- Zeroth-order term from multiplying through by the perturbed metric. -/
@[expose] def mass [Trial] (u : X 4) (v : Met) (f : Vec) : Vec :=
  fun x => ((bg u x).inv.mm (v x)).mv (f x)

namespace Here

open ContinuousLinearMap
open DSS (rpd)

variable {v : ℋ Met} {P : ℋ (X 4 → ℝ) → Prop}

private theorem close_mass (hu : Here u) {f : ℋ Vec} (c : Closed P)
    (h : ∀ B : Mat 4 →L[ℝ] X 4 →L[ℝ] ℝ, P (fun x => B (v x) (f x))) (i : Fin 4) :
    P (fun x => mass u v f x i) := by
  have e (j l : Fin 4) : P (fun x => v x l j * f x j) :=
    h ((mul ℝ ℝ).bilinearComp (Mat.getCLM (l, j)) (proj j : X 4 →L[ℝ] ℝ))
  apply c.congr (c.sum fun j => c.sum fun l => c.mul (hu.inv_el i l) (e j l))
  evt []
  ext
  simp [mass, Mat.mv, Mat.mm, Finset.sum_mul, mul_assoc]

private theorem close_dD (hu : Here u) {f : ℋ Met} (c : Closed P)
    (hv : Ev (COn 1 v {0}ᶜ))
    (h : ∀ B : Mat 4 →L[ℝ] Mat 4 →L[ℝ] ℝ, P (fun x => B (v x) (f x)))
    (hd : ∀ (i : Fin 4) (B : Mat 4 →L[ℝ] Mat 4 →L[ℝ] ℝ), P (fun x => B (rpd i v x) (f x)))
    (i : Fin 4) :
    P (fun x => dD (bg u) v f x i) := by
  simp only [dD_eq]
  refine c.sum fun j => c.sum fun k => ?_
  have e (l a : Fin 4) : P (fun x => v x l a * f x j k) :=
    h ((mul ℝ ℝ).bilinearComp (Mat.getCLM (l, a)) (Mat.getCLM (j, k)))
  have d (s l a : Fin 4) : P (fun x => rpd s v x l a * f x j k) :=
    hd _ ((mul ℝ ℝ).bilinearComp (Mat.getCLM (l, a)) (Mat.getCLM (j, k)))
  apply c.congr (c.sum fun l => c.mul (hu.inv_el i l) (c.sub
    (c.const 2⁻¹ (c.sub (c.add (d j k l) (d k j l)) (d l j k)))
    (c.sum fun a => c.mul (hu.gamma_el a j k) (e l a))))
  evt [hu.seat, hv] with hs hv
  ext x
  rw [dΓ_eq (hs.metricAt (n := 1) (by decide)) (hv x), Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [mul_assoc, sub_mul, Finset.sum_mul]
  congr 2
  · simp only [rpd, Pi.smul_apply, smul_eq_mul]
    ring
  · simp [mul_comm, mul_left_comm, mul_assoc]

/-- `mass` is just products with slow coefficients. `dD` is similar,
also with a derivative on the metric input. -/
theorem mass_bound (hu : Here u) {f : ℋ Vec}
    (h : ∀ B : Mat 4 →L[ℝ] X 4 →L[ℝ] ℝ, H t (fun x => B (v x) (f x)) r) :
    H t (mass u v f) r :=
  H.pi (hu.close_mass closedH h)

theorem mass_sup (hu : Here u) {f : ℋ Vec} {s : ℋ ℝ}
    (hv : Sup v s) (hf : Sup f r) :
    Sup (mass u v f) (s*r) :=
  fun x hx => .pi fun i => hu.close_mass closedSup (hv.bilin hf) i x hx

theorem dD_bound (hu : Here u) {f : ℋ Met}
    (hv : Ev (COn 1 v {0}ᶜ))
    (h : ∀ B : Mat 4 →L[ℝ] Mat 4 →L[ℝ] ℝ, H t (fun x => B (v x) (f x)) r)
    (hd : ∀ i (B : Mat 4 →L[ℝ] Mat 4 →L[ℝ] ℝ), H t (fun x => B (rpd i v x) (f x)) r) :
    H t (dD (bg u) v f) r :=
  H.pi (hu.close_dD closedH hv h hd)

theorem dD_sup (hu : Here u) {f : ℋ Met} {s : ℋ ℝ}
    (hc : Ev (COn 1 v {0}ᶜ)) (hv : Sup v s) (hd : ∀ i, Sup (rpd i v) s) (hf : Sup f r) :
    Sup (dD (bg u) v f) (s*r) :=
  fun x hx => .pi fun i => hu.close_dD closedSup hc (hv.bilin hf)
    (fun j => (hd j).bilin hf) i x hx

end Here

end

open DSS (rpd)

/-! ## Component bounds -/

variable [Cut] [Run] {u : ℋ (X 4)}

namespace Here
open scoped EvRW
variable {r : ℋ ℝ} {t : ℝ}

private theorem first_order {X Y : Type}
    [Gear X] [AddCommGroup X] [Module ℝ X] [Gear.Lawful X]
    [Gear Y] [AddCommGroup Y] [Module ℝ Y] [Gear.Lawful Y]
    {f : ℋ X} (hu : Here u) (A : Met → X → Y)
    (hr : Ev (Gear.Has per 6 f)) (hf : H (t+1) f r)
    (h : ∀ {k : ℋ ℕ} {q : ℝ} {g : ℋ Met} {x : ℋ X} {d : ℋ ℝ},
      Based k q g → 10 ≤ q → t+1 ≤ q → Ev (Gear.Has k 6 x) →
        Gear.O k (t+1) x d → Gear.O k (t+1-1) (A g x) d) :
    H t (A (bg u) f) r := by
  refine H.mono (hu.transfer (fun k x => Gear.Has k 6 x ∧ Gear.Has k (t+1) x)
    (fun k => Gear.norm k (t+1)) A (hr.and hf.has) (max 10 (t+1)) ?_) hf.norm
  intro _ _ _ hg hx
  have hd := h hg (le_max_left ..) (le_max_right ..)
    (hx.mono And.left) (Gear.big_norm (hx.mono And.right))
  exact (hd.lower priced).uloc hg.pos

/-- Divergence. -/
theorem divergence {f : ℋ Met} (hu : Here u) (ht : 0 ≤ t+1)
    (hreg : Ev (Gear.Has per 6 f)) (hf : H (t+1) f r) :
    H t (Red.D (bg u) f) r :=
  hu.first_order _ hreg hf (fun hg hq hi => hg.D_bound hq ht hi)

theorem adjoint {v : ℋ Vec} (hu : Here u) (ht : 0 ≤ t+1)
    (hreg : Ev (Gear.Has per 6 v)) (hv : H (t+1) v r) :
    H t (Z (bg u) v) r :=
  hu.first_order _ hreg hv (fun hg hq hi => hg.Z_bound hq ht hi)

theorem stress_full (hu : Here u) : Full 1 (wheel u).S 1 :=
  full_one fun s => (hu.norm s).snd.snd.snd

/-- Divergence variation on the macro stress. -/
theorem divergence_var {v : ℋ Met} (hu : Here u)
    (hreg : Ev (Gear.Has per 6 v)) (hv : H (t+1) v r) :
    H t (dD (bg u) v (wheel u).S) r := by
  have hc : Ev (COn 1 v {0}ᶜ) := hreg.mono fun h => h.2.cOn (n := 1) priced
  apply hu.dD_bound hc
  · intro B
    simpa using (hv.lower (priced : t ≤ t+1)).slow hu.stress_full B
  · intro i B
    simpa using (hv.rpd hc i).slow hu.stress_full B

theorem B_bound {v : ℋ Vec} (hu : Here u)
    (hreg : Ev (Gear.Has per 6 v)) (hv : H t v r) :
    H (t+1) ((anchor u).B v) r := by
  obtain ⟨K, hK, h⟩ := hu.banked.B_bound t
  refine .of_bd ?_ ((cost_mul hK _).trans hv.norm)
  evt [h, hreg, hv.has] with h hr hv
  exact h.2 _ hr hv

theorem divergence_reg {f : ℋ Met} (hu : Here u) (ht : 6 ≤ t+1)
    (h : Ev (Gear.Has per (t+1) f)) :
    Ev (Gear.Has per t (Red.D (bg u) f)) :=
  (hu.divergence (by price only [ht]) (h.mono fun h => h.lower ht) ⟨h, .refl⟩).has

theorem divergence_var_reg {f : ℋ Met} (hu : Here u) (ht : 6 ≤ t+1)
    (h : Ev (Gear.Has per (t+1) f)) :
    Ev (Gear.Has per t (dD (bg u) f (wheel u).S)) :=
  (hu.divergence_var (h.mono fun h => h.lower ht) ⟨h, .refl⟩).has

theorem project_bound {f : ℋ Met} (hu : Here u) (ht : 0 ≤ t+1)
    (hreg : Ev (Gear.Has per 10 f)) (hf : H (t+1) f r) :
    H (t+1) (project (refAt u) f) r :=
  hf.sub (hu.B_bound
    (hu.divergence_reg priced (hreg.mono fun h => h.lower priced))
    (hu.divergence ht (hreg.mono fun h => h.lower priced) hf))

theorem dcap_bound {c : ℋ Cell} (hu : Here u) (ht : 0 ≤ t+1)
    (hreg : Ev (Gear.Has per 10 c)) (hc : H (t+1) c r) :
    H (t+1) (dcap (refAt u) (wheel u) c) r := by
  evrw [hu.seat.mono (fun h => h.dcap_eq c)]
  exact (hu.project_bound ht (hreg.mono fun h => h.snd.snd.snd) hc.snd.snd.snd).sub
    (hu.B_bound
      (hu.divergence_var_reg priced (hreg.mono fun h => h.fst.lower priced))
      (hu.divergence_var (hreg.mono fun h => h.fst.lower priced) hc.fst))

/-- Linear gas estimate (no symmetry needed). -/
theorem gas_bound {c : ℋ Cell} (hu : Here u)
    (ht : 0 ≤ t) (hlevel : Ev (c.β = 0 ∨ ∃ j : ℕ, t = j))
    (hreg : Ev (Gear.Has per 30 c))
    (ha : Ev (Gear.Has per (⌈t⌉₊ + 1 : ℝ) c))
    (hg : H (t+1) c.g r) (hb : H t c.β r) :
    H (t+0.01) (dG (wheel u) c) r := by
  obtain ⟨K, hK, h⟩ := hu.banked.dG_bound t ht
  refine .of_bd ?_ ((cost_mul hK _).trans (hg.norm.add hb.norm))
  evt [h, hlevel, hreg, ha]
  have hr : Gear.Has per (max 20 (⌈t⌉₊ : ℝ) + 1) c := by
    rcases max_choice (20:ℝ) ⌈t⌉₊ with e|e <;> rw [e]
    · exact hreg.lower priced
    · exact ha
  exact h.2 _ hlevel hr.fst (hr.snd.fst.lower priced)

theorem lower_bound {c : ℋ Cell} (hu : Here u)
    (ht : 0 ≤ t) (hlevel : Ev (c.β = 0 ∨ ∃ j : ℕ, t = j))
    (hc : Ev (Ticket c))
    (ha : Ev (Gear.Has per (⌈t⌉₊ + 1 : ℝ) c))
    (hv : H (t+1) c r) :
    H t (lower u c) r := by
  have hr := hc.mono fun h => h.has
  have e := (hu.seat.and hc).mono fun h => h.1.split h.2
  evrw [e]
  have hg := hu.gas_bound ht hlevel hr ha hv.fst (hv.snd.fst.lower priced)
  have hd := hu.dcap_bound (by price only [ht]) (hr.mono fun h => h.lower priced) hv
  exact ((hg.neg.lower priced).sub (hd.lower priced)).sub
    (hu.adjoint (by price only [ht]) (hr.mono fun h => h.snd.snd.fst.lower priced) hv.snd.snd.fst)

theorem lower_metric (hu : Here u)
    {v : ℋ Met} (hreg : Ev (Solve.Has per 30 v))
    (ht : 0 ≤ t) (ha : Ev (Gear.Has per (⌈t⌉₊ + 1 : ℝ) v))
    (hv : H (t+1) v r) :
    H t (lower u (v, 0)) r :=
  hu.lower_bound ht (.all (.inl rfl))
    (hreg.mono fun h => Ticket.pure h)
    (ha.mono fun h => h.prod Gear.has_zero) (hv.prod .zero)

private theorem lower_smooth {c : ℋ Cell} (hu : Here u) (hc : Ev (Ticket c))
    (hv : ∀ q, H q c r) :
    H t (lower u c) r :=
  (hu.lower_bound (t := ⌈t⌉₊) (by positivity) (.all (.inr ⟨_, rfl⟩))
    hc (hv _).has (hv _)).lower (Nat.le_ceil t)

/-- Separate the metric column from the command column to deal with
integrality issue in `gas_bound`. -/
theorem lower_split {c : ℋ Cell} (hu : Here u) (hc : Ev (Ticket c))
    (ht : 0 ≤ t) (ha : Ev (Gear.Has per (⌈t⌉₊ + 1 : ℝ) c.g))
    (hv : H (t+1) c.g r) (hm : ∀ q, H q c.cmd r) :
    H t (lower u c) r := by
  have e := (hu.seat.and hc).mono fun h => h.1.lower_parts h.2
  exact ((hu.lower_metric (hc.mono fun h => h.metric) ht ha hv).add
    (hu.lower_smooth (hc.mono fun h => h.cmd) (fun q => H.zero.prod (hm q)))).congr
    (e.mono fun h => h.symm)

omit [Run] in
private theorem ceil_height (ht : t ∈ Solve.levels) :
    (⌈t⌉₊ : ℝ) + 1 ≤ 30 ∨ (⌈t⌉₊ : ℝ) ≤ t := by
  change t = 0.505 ∨ t = 30 ∨ t = m-1 ∨ t = m at ht
  have h {y : ℝ} (hy : Level y) : (⌈y⌉₊ : ℝ) ≤ y := by
    rw [← hy.cast_floor, Nat.ceil_natCast]
  rcases ht with rfl|rfl|rfl|rfl
  · left
    have hx : ⌈(0.505:ℝ)⌉₊ ≤ 1 := Nat.ceil_le.mpr priced
    price only [hx]
  · right; norm_num
  · exact .inr (h .low)
  · exact .inr (h .top)

theorem lower_level {c : ℋ Cell} (hu : Here u) (hc : Ev (Ticket c))
    (ht : t ∈ Solve.levels)
    (hv : H (t+1) c.g r) (hm : ∀ q, H q c.cmd r) :
    H t (lower u c) r := by
  refine hu.lower_split hc (by price only [levels_pos ht]) ?_ hv hm
  rcases ceil_height ht with he|he
  · exact hc.mono fun h => h.metric.2.lower he
  · exact hv.has.mono fun h => h.lower (by price only [he])

theorem lower_F {j : ℝ} (hj : Level j) {c : ℋ Cell} (hu : Here u)
    (hc : Ev (Ticket c))
    (hv : F j 1 c.g r) (hm : ∀ q, H q c.cmd r) :
    F j 0 (lower u c) r := by
  have hr : N.g.Dom r (r * powN (j-0.505)) := by
    simpa only [powN, Real.rpow_zero, mul_one] using
      (Gauge.Dom.refl (G := N.g) (a := r)).mul
        (powN_dom (show 0 ≤ j-0.505 by price only [hj.huge]))
  constructor <;> rw [add_zero]
  · exact hu.lower_level hc levels_half hv.lo hm
  · exact hu.lower_level hc hj.mem hv.hi (fun q => (hm q).mono hr)

end Here

/-! ## Gas linearity without admissibility restrictions -/

section
omit [Run]

variable [Trial]

structure GasLaw (u : X 4) : Prop where
  linear {v w : Cell} (hv : Gear.Has per 30 v) (hw : Gear.Has per 30 w) (a b : ℝ) :
    dG (wheel u) (a • v + b • w) = a • dG (wheel u) v + b • dG (wheel u) w

namespace GasLaw

variable {y : X 4} {v w : Cell}

theorem add (h : GasLaw y) (hv : Gear.Has per 30 v) (hw : Gear.Has per 30 w) :
    dG (wheel y) (v+w) = dG (wheel y) v + dG (wheel y) w := by
  simpa using h.linear hv hw 1 1

theorem sub (h : GasLaw y) (hv : Gear.Has per 30 v) (hw : Gear.Has per 30 w) :
    dG (wheel y) (v-w) = dG (wheel y) v - dG (wheel y) w := by
  simpa [sub_eq_add_neg] using h.linear hv hw 1 (-1)

theorem smul (h : GasLaw y) (hv : Gear.Has per 30 v) (a : ℝ) :
    dG (wheel y) (a • v) = a • dG (wheel y) v := by
  simpa using h.linear hv hv a 0

end GasLaw

end

theorem Here.gasLaw (hu : Here u) : Ev (GasLaw u) := by
  evt [hu.banked.room 20, hu.banked.launch 20, hu.banked.gas 21] with hr hl hg
  constructor
  intro v w hv hw a b
  exact (Room.dbright_lin le_rfl hr hl.1 (hg.1.lower priced)
    (hv.fst.lower priced) (hv.snd.fst.lower priced)
    (hw.fst.lower priced) (hw.snd.fst.lower priced) a b).2

/-! ## Low divergence control and cap safety -/

namespace Here

variable {p r s : ℋ ℝ} {v : ℋ Met}

theorem mass_lip {f : ℋ Vec} (hu : Here u)
    (hp : Ev (1 ≤ p)) (hv : Jet 1 p v s) (he : Ev (Echo v))
    (hf : H (-0.495) f r) :
    H (-0.495) (mass u v f) (r * s * p^(0.495:ℝ)) := by
  refine hu.mass_bound fun B => ?_
  apply (hf.lip hv he B.flip hp priced).mono
  dominance only [hp]

/-- Low order cap estimate. Move the derivative off the metric:
pay for undifferentiated multiplication in `H 0.505` and `H (-0.495)`. -/
theorem dD_lip {f : ℋ Met} (hu : Here u)
    (hp : Ev (1 ≤ p)) (hv : Jet 1 p v s) (he : Ev (Echo v))
    (hf : H 0.505 f r) (hc : Ev (COn 1 f {0}ᶜ)) :
    H (-0.495) (dD (bg u) v f) (r * s * p^(0.505:ℝ)) := by
  have hv1 := hv.reg (i := 1) le_rfl
  have a (B : Mat 4 →L[ℝ] Mat 4 →L[ℝ] ℝ) :
      H 0.505 (fun x => B (v x) (f x)) (r * s * p^(0.505:ℝ)) := by
    apply (hf.lip hv he B.flip hp priced).mono
    dominance only [hp]
  refine hu.dD_bound hv1 (fun B => (a B).lower priced) ?_
  intro i B
  have hc' : Ev (COn 1 (fun x => B (v x) (f x)) {0}ᶜ) :=
    (hv1.and hc).mono fun h x hx =>
      (B.contDiff.contDiffAt.comp x (h.1 x hx)).clm_apply (h.2 x hx)
  have b : H (-0.495) (fun x => B (v x) (rpd i f x)) (r * s * p^(0.505:ℝ)) := by
    apply ((hf.rpd hc i).lip hv he B.flip hp priced).weaken priced
    dominance only [hp]
  apply ((((a B).rpd hc' i).lower priced).sub b).congr
  evt [hv1, hc]
  rw [rpd_bilin hv1 hc, add_sub_cancel_right]

end Here

section

omit [Cut] [Run] in
private theorem D_regular {k : ℕ} {g f : Met}
    (hg : ∃ K, Base k 20 g K) (hf : Gear.Has k 9 f) :
    Gear.Has k (9-1) (Red.D g f) := by
  obtain ⟨K, hg⟩ := hg
  have h : Based k 20 g := ⟨K, .all hg⟩
  exact Ev.const_iff.mp (h.D_bound priced priced priced
    (.all (hf.lower priced)) (Gear.big_norm (.all hf))).has

omit [Run] in
/-- Multiply through instead of inverse differences. -/
theorem Seat.subD_eq [Trial] {y : X 4} (h : Seat y) {δ : Met}
    (hg : ∃ K, Base per 20 (bg y + δ) K) (f : Met) :
    subD (bg y + δ) (bg y) f = dD (bg y) δ f -
      mass y δ (subD (bg y + δ) (bg y) f) := by
  obtain ⟨_, hg⟩ := hg
  funext x
  apply subD_shift (h.metricAt (n := 1) (by decide))
  exact fun hx => ⟨hg.has.2.cOn (n := 1) priced x hx,
    (eventually_ne_nhds hx).mono (fun _ h => (hg.temp _ h).lorentz.symm),
    (hg.temp x hx).lorentz.det⟩

/-- Perturbed divergence minus original: a small operator from
`H 0.505` to `H (-0.495)`. Use `subD_eq`, estimate both terms and absorb. -/
theorem Here.safe {δ : ℋ Met} (hu : Here u)
    (hv : Jet 1 freq δ (powN (-1)))
    (hg : Ev (∃ K, Base per 20 (bg u + δ) K)) :
    Ev (∃ K, Safe per (refAt u) (bg u + δ) K) := by
  obtain ⟨K, hK, h⟩ := hu.banked.safe
  suffices hm : Ev (∀ f : Met, Gear.Has per 9 f →
      K * Gear.norm per (-0.495) (subD (bg u + δ) (bg u) f) ≤ Gear.norm per 0.505 f) by
    evt [hm, hg, h]
    exact ⟨_, h.2 _ hg hm⟩
  refine Ev.forall_imp.mpr fun f hf => ?_
  let q : ℋ ℝ := Gear.norm per 0.505 f
  let w : ℋ Vec := subD (bg u + δ) (bg u) f
  let r : ℋ ℝ := Gear.norm per (-0.495) w
  have hfreq : Ev (1 ≤ freq) := .all one_lt_freq.le
  have he : Ev (Echo δ) := by
    evt [hg, hu.background.echo] with hg hb
    have hmet := hg.choose_spec.has
    have hg' : Echo (bg u + δ) := ⟨hmet.1, hmet.2.per⟩
    simpa using hg'.sub hb
  have hlow : H 0.505 f q := ⟨hf.mono fun h => h.lower priced, .refl⟩
  have hw : H (-0.495) w r := by
    refine ⟨?_, .refl⟩
    unfold w
    evt [hg, hf, hu.banked.room 20] with hg hf hb
    rw [←D_sub]
    exact ((D_regular hg hf).sub
      (D_regular ⟨_, hb.toBase.lower priced⟩ hf)).lower priced
  have a := hu.dD_lip hfreq hv he hlow
    (hf.mono fun h => h.2.cOn (n := 1) priced)
  have b := hu.mass_lip hfreq hv he hw
  have e : Ev (dD (bg u) δ f - mass u δ w = w) :=
    (hu.seat.and hg).mono fun h => (h.1.subD_eq h.2 f).symm
  have hh := ((a.sub_max b).congr e).norm
  have hq : Ev (0 ≤ q) := .all (Gear.norm_nonneg ..)
  unfold q r w at hh
  unfold q at hq
  dominance only [hh, hq, hK, N_facts]

/-- Smoothing in sup norm. -/
theorem Here.B_sup {f : ℋ Vec} {r : ℋ ℝ} (hu : Here u)
    (hreg : Ev (Gear.Has per 6 f)) (hf : Sup f r)
    (hlow : H (-1) f (r * powN (-0.1))) :
    Sup ((anchor u).B f) (r * powN (-0.001)) := by
  obtain ⟨K, hK, h⟩ := hu.banked.B_sup
  obtain ⟨M, hM, hm⟩ := hf.bound
  intro x _
  have h₁ : Ev (‖(anchor u).B f x‖ ≤ K *
      (powN (-0.001) * M + (powN (-0.001))⁻¹ ^ 20 * Gear.norm per (-1) f)) := by
    evt [h, hreg, hm]
    refine h.2 _ hreg _ ?_ _ (powN_pos _) ?_ x
    · intro y
      rcases eq_or_ne y 0 with rfl|hne
      · rw [hreg.1, norm_zero]; exact hm.1
      · exact hm.2 y hne
    · exact Real.rpow_le_one_of_one_le_of_nonpos one_lt_freq.le (by norm_num)
  dominance only [N_facts, h₁, hK, hM, hlow.norm]

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Close
