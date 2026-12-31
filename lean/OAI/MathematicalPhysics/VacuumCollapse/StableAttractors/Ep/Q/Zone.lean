module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Q.Row
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstPi
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthPowerSym
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcRenew
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.FifthLineSoftProp -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.FifthPlotIntegral -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Coeff -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.SobEndSym -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstCLM

-- internal

/-!
# Picard on a flight tube

Profiles on a time segment (or other external zone), depending on
an arc parameter. Solve with a leading stable time-only propagator
and remaining terms contractive. Shared by `Q.Motion` and `Q.EdgeAPI`.
The external setup (`Zone.On` profiles at one derivative-cost cap;
`Zone.Family` additionally parameterized as arc plots) avoids
compactification at the edges and makes the construction entirely local.
We pass the cap through the Duhamel step by ordinary symbol composition
under integration, and pass plots pointwise. The limit preserves both.
See `Problem.picard` for a concrete solution operator on such families;
`Problem.solve` for a simple existence version.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Q

set_option autoImplicit false

open Gauge
open scoped Accelerate FastAdditive

open Set

variable {K : Scale} {d : ℝ}

/-- An external test domain, open to scale `d`. -/
structure Zone (K : Scale) (d : ℝ) (E : Type) [NormedAddCommGroup E] where
  has : (ℋ E) → Prop
  move {x y : ℋ E} : has x → K.Bd (-d) (y - x) → has y

namespace Zone

variable {E ι F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]

@[expose] def prod (Y : Zone K d E) (Z : Zone K d F) : Zone K d (E × F) where
  has x := Y.has x.1 ∧ Z.has x.2
  move hx h := ⟨Y.move hx.1 h.fst, Z.move hx.2 h.snd⟩

variable [NormedSpace ℝ E] [Axes E ι] [NormedSpace ℝ F]

/-- An isotropic symbol on the whole zone, with derivative cost `d` and value price `m`. -/
@[expose] def On (Y : Zone K d E) (m : ℝ) (u : ℋ (E → F)) : Prop :=
  ∀ x : ℋ E, Y.has x → K.Sym d m u x

/-- Such symbols in a family, parameterized by the subpower disk on the real
line. Plot in the auxiliary parameter; symbol bounds in the domain variables. -/
structure Family (Y : Zone K d E) (m : ℝ) (u : ℋ (ℝ → E → F)) : Prop where
  on_ (r : ℋ ℝ) : K.Bd 0 r → Y.On m (u r)
  plot (x : ℋ E) : Y.has x → K.Plot .arc (fun r => u r x)

/-! ### Basic rules, including renewal and differentiation with parameters -/

section
variable {Y : Zone K d E} {m n : ℝ} {x : ℋ E}

omit [NormedSpace ℝ E] [Axes E ι] in
theorem add_has {v : ℋ E} (hx : Y.has x) (hv : K.Bd (-d) v) :
    Y.has (x + v) :=
  Y.move hx (hv.congr (Ev.all (add_sub_cancel_left ..).symm))

variable {u v : ℋ (E → F)}

theorem On.bd (h : Y.On m u) (hx : Y.has x) : K.Bd m (u x) := (h x hx).kval

theorem On.renew [Finite ι] (h : Y.On m u)
    (hb : ∀ x : ℋ E, Y.has x → K.Bd n (u x)) : Y.On n u :=
  fun _ hx => K.renew_ball fun y hy => ⟨h y (Y.move hx hy), hb y (Y.move hx hy)⟩

theorem On.mono (h : Y.On m u) (hm : m ≤ n) : Y.On n u :=
  fun x hx => (h x hx).kmono hm

theorem On.zero : Y.On m (0 : ℋ (E → F)) :=
  fun _ _ => .const .zero

theorem On.add (h : Y.On m u) (hv : Y.On m v) : Y.On m (u + v) :=
  fun x hx => (h x hx).add (hv x hx)

theorem On.sub (h : Y.On m u) (hv : Y.On m v) : Y.On m (u - v) :=
  fun x hx => (h x hx).sub (hv x hx)

theorem On.pd (h : Y.On m u) (i : ι) : Y.On (m + d) (pd i u) :=
  fun x hx => (h x hx).kpd i

variable {f g : ℋ (ℝ → E → F)}

theorem Family.renew [Finite ι] (h : Y.Family m f)
    (hb : ∀ r : ℋ ℝ, K.Bd 0 r → ∀ x : ℋ E, Y.has x → K.Bd n (f r x)) :
    Y.Family n f :=
  ⟨fun r hr => (h.on_ r hr).renew (hb r hr), h.plot⟩

theorem Family.mono (h : Y.Family m f) (hm : m ≤ n) : Y.Family n f :=
  ⟨fun r hr => (h.on_ r hr).mono hm, h.plot⟩

theorem Family.const (h : Y.On m u) : Y.Family m (fun _ => u) := /-impl-/
  ⟨fun _ _ => h, fun _ hx => .const (h.bd hx).modt⟩

theorem Family.zero : Y.Family m (0 : ℋ (ℝ → E → F)) :=
  Family.const .zero

theorem Family.add (h : Y.Family m f) (hg : Y.Family m g) : Y.Family m (f + g) := /-impl-/
  ⟨fun r hr => (h.on_ r hr).add (hg.on_ r hr), fun x hx => (h.plot x hx).add (hg.plot x hx)⟩

theorem Family.sub (h : Y.Family m f) (hg : Y.Family m g) : Y.Family m (f - g) := /-impl-/
  ⟨fun r hr => (h.on_ r hr).sub (hg.on_ r hr), fun x hx => (h.plot x hx).sub (hg.plot x hx)⟩

theorem Family.pd [Finite ι] (h : Y.Family m f) (i : ι) :
    Y.Family (m + d) (fun r => pd i (f r)) :=
  ⟨fun r hr => (h.on_ r hr).pd i, fun _ hx =>
    K.plot_local_pds
      (d := d) (m := .arc)
      (fun r hr y hy => h.on_ r hr y (Y.move hx hy.bd))
      (fun y hy => h.plot y (Y.move hx hy.bd)) [i]⟩

end

/-! ### Limit of contractive iterates -/

-- begin internal

private theorem choose_n (m : ℝ) {g : ℝ} (hg : 0 < g) (b : ℝ) :
    ∃ n : ℕ, m - g * n ≤ b := by
  simpa only [sub_le_comm (a := m) (c := b), nsmul_eq_mul'] using Archimedean.arch (m - b) hg

-- end internal

/-- A concrete limit family with agreement estimates: pointwise `iterLim`
followed by reconstruction in domain variables. `renew` packages the
convergence at symbol strength, convenient for passing to fixed points. -/
theorem family_limit [Finite ι] [CompleteSpace F] {Y : Zone K d E} {m g : ℝ}
    {u : ℋ (ℕ → ℝ → E → F)} (hd : d < 10000) (hg : 0 < g)
    (hu : ∀ n : ℕ, Y.Family m (u n))
    (hdiff : ∀ n : ℕ, Y.Family (m - g * n) (u (n + 1) - u n)) :
    let w : ℋ (ℝ → E → F) := fun r =>
      K.recon fun x => K.iterLim (fun n => m - g * n) (fun n => u n r x)
    Y.Family m w ∧ ∀ n : ℕ, Y.Family (m - g * n) (w - u n) := /-impl-/ by
  intro w
  let v : ℋ (ℝ → E → F) := fun r x => K.iterLim (fun n => m - g * n) (fun n => u n r x)
  have hv (r : ℋ ℝ) (hr : K.Bd 0 r) (x : ℋ E) (hx : Y.has x) (n : ℕ) :
      K.Bd (m - g * n) (v r x - u n r x) :=
    K.iterLim_linear (f := fun n => u n r x) m hg (fun i => ((hdiff i).on_ _ hr).bd hx) n
  have hw (r : ℋ ℝ) (hr : K.Bd 0 r) (x : ℋ E) (hx : Y.has x) :
      K.Sym d m (w r) x ∧ ∀ n : ℕ, K.Bd (m - g * n) (w r x - u n r x) := by
    have h := K.recon_of_approx (x := x) (f := v r) hd hd (fun a =>
      let ⟨n, hn⟩ := choose_n m hg a
      ⟨u n r, fun y hy =>
        let hz := Y.move hx hy.bd
        ⟨(hu n).on_ _ hr y hz, (hv _ hr y hz n).mono hn⟩⟩)
    exact ⟨h.1, fun n => ((h.2 _).add (hv _ hr x hx n)).congr (Ev.all (sub_add_sub_cancel ..))⟩
  have hf : Y.Family m w := by
    refine ⟨fun r hr x hx => (hw r hr x hx).1, fun x hx => .of_approx fun b => ?_⟩
    obtain ⟨n, hn⟩ := choose_n m hg b
    exact ⟨_, (hu n).plot x hx, fun r hr => ((hw r hr x hx).2 n).mono hn⟩
  exact ⟨hf, fun n => (hf.sub (hu n)).renew (fun r hr x hx => (hw r hr x hx).2 n)⟩

/-! ### Symbol composition -/

section
variable {m : ℝ} {f : ℋ (E → F)} {x : ℋ E}

/-- `Drift.kthen` with `Finite` and expected type. -/
theorem comp_sym {G κ : Type} [Axes F κ] [Finite κ]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {g : ℋ (F → G)} {e : ℝ}
    (hf : K.Wander d (-e) f x) (hg : K.Sym e m g (f x)) :
    K.Sym d m (fun y => g (f y)) x := by
  let := Fintype.ofFinite κ
  exact hf.kthen hg

end

-- begin internal

private theorem sym_apply {f : ℋ (E → F →L[ℝ] F)} {v : ℋ (E → F)} {x : ℋ E} {m : ℝ}
    (hf : K.Sym d 0 f x) (hv : K.Sym d m v x) :
    K.Sym d m (fun y => f y (v y)) x :=
  (hf.keval hv).kmono (zero_add _).le

-- end internal

/-! ### Leading propagator -/

section
variable (T : Zone K d ℝ) (Y : Zone K d E)
  (s : ℋ ℝ) (A : ℋ (ℝ → F →L[ℝ] F)) (m gain : ℝ)

/-- Leading propagator on `T` is gentle along prefixes from `s`. -/
structure Lead : Prop where
  lower : 0 ≤ d
  upper : d < 10000
  start : T.has s
  width {t : ℋ ℝ} : T.has t → K.Bd 0 (t - s)
  star {t r : ℋ ℝ} : T.has t → Ev (r ∈ uIcc s t) → T.has r
  sym : T.On d A
  bd {t r : ℋ ℝ} : T.has t → Ev (r ∈ uIcc s t) → K.Bd 0 (Ode.prop A r t)

local notation "Space" => (ℝ → ℝ × E → F)
variable (i : ℋ (ℝ → E → F)) (g : ℋ ((ℝ → ℝ × E → F) → (ℝ → ℝ × E → F)))

/-- Right side off the lead `A` is `g`. On arc families it may
even depend on the *whole* family. This allows semiclassical
deflation by coefficient extraction, as in the Edge argument. -/
structure Problem : Prop extends Lead T s A where
  initial : Y.Family m i
  positive : 0 < gain
  seed : (T.prod Y).Family m (g 0)
  step {u v : ℋ Space} {e : ℝ} :
    (T.prod Y).Family m u → (T.prod Y).Family m v →
    (T.prod Y).Family e (u - v) →
    (T.prod Y).Family (e - gain) (g u - g v)

/-- Solution on the product zone with data `i` at `s`. -/
structure Sol (u : ℋ Space) : Prop extends Family (T.prod Y) m u where
  initial {r : ℋ ℝ} : K.Bd 0 r → ∀ y : ℋ E, Y.has y → K.Negl (u r (s, y) - i r y)
  evolves {r : ℋ ℝ} : K.Bd 0 r → ∀ z : ℋ (ℝ × E), (T.prod Y).has z →
    K.Negl (pd (.inl ()) (u r) z - (A z.1 (u r z) + g u r z))

/-! ### Duhamel step -/

section
open StableAttractors.Extensions
variable {T Y s A m gain i g} (h : Lead T s A)
include h

-- begin internal

private theorem coeff {t : ℋ ℝ} (ht : T.has t) :
    Ev (Ode.Coeff A s t) :=
  Ev.forall_dep.mpr fun r => Ev.imp_iff.mpr fun hr => (h.sym r (h.star ht hr)).uc 0 le_top

-- end internal

variable [CompleteSpace F]

-- begin internal

private theorem smooth {t u : ℋ ℝ} (ht : T.has t) (hu : Ev (u ∈ uIcc s t)) :
    K.Sym d 0 (fun p : ℝ × ℝ => Ode.prop A p.1 p.2) (u, t) :=
  Ode.sym_prop_inside (fun r hr => h.sym r (h.star ht hr))
    (fun _ hr _ => h.bd (h.star ht hr)) hu

-- end internal

/-- Symbol control of the Duhamel step `advance` (defined in `Q.Row`). -/
theorem Lead.on_advance [Finite ι]
    {u : ℋ (E → F)} {v : ℋ (ℝ × E → F)}
    (hu : Y.On m u) (hv : (T.prod Y).On m v) :
    (T.prod Y).On m (advance A s u v) := /-impl-/ by
  intro z hz
  have dz := Drift.kid (K := K) (d := d) z
  refine (sym_apply
    (comp_sym ((Gauge.Drift.const s).prodMk dz.fst)
      (smooth h hz.1 (Ev.all left_mem_uIcc)))
    (comp_sym dz.snd (hu _ hz.2))).add ?_
  let f : ℋ ((ℝ × E) × ℝ → F) := fun q =>
    Ode.prop A q.2 q.1.1 (v (q.2, q.1.2))
  refine sym_integral_end (f := f) dz.fst ?_ ?_ (Scale.Bd.zero_iff.mp (h.width hz.1)) ?_
  · exact Scale.Bd.zero_iff.mp ((K.pow_mag _).bd.mono (neg_nonpos.mpr h.lower))
  · exact Scale.Bd.zero_iff.mp (((K.pow_mag _).bd.mul (K.pow_mag _).bd).mono (by simp))
  · intro r hr
    have dr := Drift.kid (K := K) (d := d) (z, r)
    exact sym_apply (comp_sym (dr.snd.prodMk dr.fst.fst) (smooth h hz.1 hr))
      (comp_sym (dr.snd.prodMk dr.fst.snd) (hv _ ⟨h.star hz.1 hr, hz.2⟩))

-- begin internal

open MeasureTheory

omit [CompleteSpace F] in
private theorem cont {v : ℋ (ℝ × E → F)} (hv : (T.prod Y).On m v)
    {t : ℋ ℝ} {y : ℋ E} (ht : T.has t) (hy : Y.has y) :
    Ev (∀ r ∈ uIcc s t, ContDiffAt ℝ 0 (fun p => v (p, y)) r) := by
  refine Ev.forall_dep.mpr fun r => Ev.imp_iff.mpr fun hr => ?_
  evt [(hv (r, y) ⟨h.star ht hr, hy⟩).uc 0 le_top] with hd
  exact hd.comp r (contDiffAt_id.prodMk contDiffAt_const)

private theorem integrable {v : ℋ (ℝ × E → F)} (hv : (T.prod Y).On m v)
    {z : ℋ (ℝ × E)} (hz : (T.prod Y).has z) :
    Ev (IntervalIntegrable
      (fun r => Ode.prop A r z.1 (v (r, z.2))) volume s z.1) := by
  evt [coeff h hz.1, cont h hv hz.1 hz.2] with hA hv
  exact (hA.continuousOn_prop_left.clm_apply (fun r hr =>
    (hv r hr).continuousAt.continuousWithinAt)).intervalIntegrable

-- end internal

theorem Lead.family_advance [Finite ι]
    {v : ℋ Space} (hi : Y.Family m i) (hv : (T.prod Y).Family m v) :
    (T.prod Y).Family m (fun r => advance A s (i r) (v r)) := /-impl-/ by
  refine ⟨fun r hr => h.on_advance (hi.on_ r hr) (hv.on_ r hr), fun z hz => ?_⟩
  unfold advance
  refine ((hi.plot _ hz.2).clm (h.bd hz.1 (Ev.all left_mem_uIcc)).modt).add
    (Scale.plot_intervalIntegral (h.width hz.1).modt
      (fun r hr => integrable h (hv.on_ r hr) hz)
      (fun t ht => ?_))
  have ht' : Ev (t ∈ uIcc s z.1) := ht.mono (fun e => uIoc_subset_uIcc e)
  exact (hv.plot (t, z.2) ⟨h.star hz.1 ht', hz.2⟩).clm (h.bd hz.1 ht').modt

-- begin internal

private theorem update_diff [Finite ι]
    {v w : ℋ Space} {b : ℝ}
    (hi : Y.Family m i)
    (hv : (T.prod Y).Family m v) (hw : (T.prod Y).Family m w)
    (hd : (T.prod Y).Family b (v - w)) :
    (T.prod Y).Family b
      (fun r => advance A s (i r) (v r) - advance A s (i r) (w r)) := by
  refine ((h.family_advance hi hv).sub (h.family_advance hi hw)).renew fun r hr z hz => ?_
  refine ((h.on_advance .zero (hd.on_ r hr)).bd hz).congr ?_
  evt [integrable h (hv.on_ r hr) hz, integrable h (hw.on_ r hr) hz] with h1 h2
  simp [advance, intervalIntegral.integral_sub h1 h2]

-- end internal

theorem Lead.pd_advance [Finite ι]
    {u : ℋ (E → F)} {v : ℋ (ℝ × E → F)}
    (hu : Y.On m u) (hv : (T.prod Y).On m v)
    {z : ℋ (ℝ × E)} (hz : (T.prod Y).has z) :
    Ev (pd (.inl ()) (advance A s u v) z = A z.1 (advance A s u v z) + v z) := /-impl-/ by
  evt [coeff h hz.1, cont h hv hz.1 hz.2,
    (h.on_advance hu hv z hz).uc.diff le_top] with hA hv hd
  exact hd.along_left.unique (hA.duhamel_hasDerivAt hv (u z.2))

end

/-! ### Solution -/

variable {T Y s A m gain i g}

theorem Problem.apply (h : Problem T Y s A m gain i g)
    {u : ℋ Space} (hu : (T.prod Y).Family m u) :
    (T.prod Y).Family m (g u) := by
  have hu' : (T.prod Y).Family m (u - 0) := by simpa
  have hd := (h.step hu .zero hu').mono (sub_le_self m h.positive.le)
  simpa using hd.add h.seed

variable [CompleteSpace F] [Finite ι]

/-- Picard solution operator: iterate with `advance` from zero;
then `finish` gives a solution. We allow any implementation of
the iteration so the caller controls definitional equalities of the
solution (important for showing it takes plotted inputs to plotted outputs). -/
theorem Problem.picard (h : Problem T Y s A m gain i g)
    (u : ℋ (ℕ → Space))
    (h0 : ∀ [Cur], u 0 = 0)
    (hs : ∀ [Cur] (n : ℕ) (r : ℝ), u (n + 1) r = advance A s (i r) (g (u n) r)) :
    Sol T Y s A m i g (fun r => finish K m gain (fun n => u n r)) := /-impl-/ by
  let G : ℋ (Space → Space) := fun v r => advance A s (i r) (g v r)
  have map {v : ℋ Space} (hv : (T.prod Y).Family m v) :
      (T.prod Y).Family m (G v) :=
    h.toLead.family_advance h.initial (h.apply hv)
  have step {v w : ℋ Space} {e : ℝ} (hv : (T.prod Y).Family m v)
      (hw : (T.prod Y).Family m w) (hd : (T.prod Y).Family e (v - w)) :
      (T.prod Y).Family (e - gain) (G v - G w) :=
    update_diff h.toLead h.initial (h.apply hv) (h.apply hw) (h.step hv hw hd)
  -- `u` iterates the contraction `G` in the family class.
  have e [Cur] (n : ℕ) : u (n + 1) = G (u n) := funext (hs n)
  have hu (n : ℕ) : (T.prod Y).Family m (u n) := by
    induction n with
    | zero => simp only [h0]; exact .zero
    | succ n ih => simp only [e]; exact map ih
  have hd (n : ℕ) : (T.prod Y).Family (m - gain * n) (u (n + 1) - u n) := by
    induction n with
    | zero => simpa [h0] using hu 1
    | succ n ih =>
      have := step (hu (n + 1)) (hu n) ih
      simpa [← e, Nat.cast_succ, mul_add, ← sub_sub] using this
  -- So we converge to a fixed point modulo negligible errors.
  let w : ℋ Space := fun r => finish K m gain (fun n => u n r)
  obtain ⟨hw, hwu⟩ : (T.prod Y).Family m w ∧
      ∀ n : ℕ, (T.prod Y).Family (m - gain * n) (w - u n) :=
    family_limit h.upper h.positive hu hd
  have error (b : ℝ) : (T.prod Y).Family b (w - G w) := by
    obtain ⟨n, hn⟩ := choose_n m h.positive b
    have hd := step hw (hu n) (hwu n)
    have h₁ := (hwu (n + 1)).mono (n := b) (by push_cast; linarith only [hn, h.positive])
    have h₂ := hd.mono ((sub_le_self _ h.positive.le).trans hn)
    simpa [← e] using h₁.sub h₂
  -- Hence `w` solves: `G w` evolves by Duhamel with forcing `g w`,
  -- so `w` does too (the error is small even after differentiating).
  refine ⟨hw, ?_, ?_⟩
  · intro r hr y hy b
    refine (((error b).on_ _ hr).bd (x := (s, y)) ⟨h.start, hy⟩).congr (Ev.all ?_)
    intro
    simp [G, advance, w]
  · intro r hr z hz b
    change K.Bd b (pd (.inl ()) (w r) z - (A z.1 (w r z) + g w r z))
    have h₁ : (T.prod Y).On (b - d) (fun z => w r z - G w r z) :=
      (error (b - d)).on_ _ hr
    have h₂ : K.Bd b (A z.1 (w r z - G w r z)) :=
      ((h.sym.bd hz.1).clm_apply (h₁.bd hz)).mono (by simp)
    have eq : Ev (pd (.inl ()) (G w r) z = A z.1 (G w r z) + g w r z) :=
      h.toLead.pd_advance (h.initial.on_ _ hr) ((h.apply hw).on_ _ hr) hz
    have hp := (h₁.pd (.inl ())).bd hz
    rw [sub_add_cancel] at hp
    refine (hp.sub h₂).congr ?_
    evt [(hw.on_ r hr z hz).uc.diff le_top,
      ((map hw).on_ r hr z hz).uc.diff le_top, eq] with d₁ d₂ e
    rw [pd_sub _ d₁ d₂, e, map_sub]
    abel

theorem Problem.solve (h : Problem T Y s A m gain i g) :
    ∃ u : ℋ Space, Sol T Y s A m i g u :=
  ⟨_, h.picard (fun n => Nat.rec 0 (fun _ un r => advance A s (i r) (g un r)) n)
    rfl (fun _ _ => rfl)⟩

end

end Zone

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Q
