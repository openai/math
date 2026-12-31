module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Energy.Window
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.FIRMonoDefs
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Energy.Estimate -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.FIRPeriodAux

-- internal

/-!
# Decay in subwindows

* Uniqueness on a subwindow containing all sensor supports. Only require
  data to match in that window. Includes uniqueness up to an intermediate
  time (even though sensors may extend later).
* Given stability of the full-cylinder return, get decay in the window
  even for chains solving the homogeneous equation only there, by
  comparing with the full-cylinder chain from the same data.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.LinearBlock

set_option autoImplicit false

noncomputable section

open Set Filter Energy
open scoped Topology

variable {ι : Type} [Fintype ι]

/-- A relatively open outflow window within the cylinder, containing all
sensor supports. -/
public structure Subwindow
    (b : LinearBlock ι) (D : Set (X 3)) (t₀ t₁ : ℝ) (s : Set (X 4)) : Prop where
  window : Window (Icc t₀ t₁) s
  escapes : Escapes (fun x => (b.eqn.prin x).metric) 1 s
  domain : closure s ⊆ cyl D t₀ t₁
  sensors : ∀ f ∈ b.channels, tsupport f.sensor ⊆ s

variable {b : LinearBlock ι} {D : Set (X 3)} {s : Set (X 4)} {k : ℕ} {t₀ t₁ t : ℝ}
  {u v : X 4 → ι → ℝ}

-- begin internal

open FIR

private abbrev J (u : X 4 → ι → ℝ) := jet u (pd 0 u)

private lemma witness (f : LF ι) (hne : hear f u ≠ 0) :
    ∃ x ∈ tsupport f.sensor, J u x ≠ 0 := by
  by_contra! h
  apply hne
  unfold hear
  rw [← MeasureTheory.integral_zero (X 4) ℝ]
  congr 1
  funext x
  change dot _ (J u x) = 0
  by_cases hx : f.sensor x = 0
  · rw [hx, dot_zero]
  · simp [h x (subset_tsupport _ hx), dot]

private abbrev early (s : Set (X 4)) (t₀ t : ℝ) := closure (s ∩ slab (Icc t₀ t))

private lemma early_sub : early s t₀ t ⊆ closure s :=
  closure_mono inter_subset_left

private lemma shut (t : ℝ) : IsClosed (slab (Icc t₀ t)) :=
  isClosed_Icc.preimage (continuous_apply _)

private lemma time : early s t₀ t ⊆ slab (Icc t₀ t) :=
  closure_minimal inter_subset_right (shut t)

private lemma earlier {r} (le : r ≤ t) : early s t₀ r ⊆ early s t₀ t :=
  closure_mono (inter_subset_inter_right _ fun _ h => Icc_subset_Icc_right le h)

section
variable (w : b.CylValid k .out D t₀ t₁) (hk : 1 ≤ k) (a : b.Subwindow D t₀ t₁ s)
include w hk a

private lemma propagate (ht : t ∈ Icc t₀ t₁) (hu : COn 2 u (early s t₀ t))
    (he : EqOn (b.resid u) 0 (early s t₀ t))
    (hz : ∀ x ∈ s, x 0 = t₀ → u x = 0 ∧ pd 0 u x = 0)
    (no_signal : EqOn (b.signal fun f => hear f u) 0 (early s t₀ t)) :
    EqOn (J u) 0 (early s t₀ t) := by
  have hw : Window (uIcc t₀ t) (s ∩ slab (Icc t₀ t)) := by
    rw [uIcc_of_le ht.1]
    exact a.window.restrict (Icc_subset_Icc_right ht.2)
  have sub := (early_sub (t₀ := t₀) (t := t)).trans a.domain
  have low : COn 1 b.eqn (early s t₀ t) :=
    fun x hx => w.eqnCD.lower (by exact_mod_cast hk) x (sub hx)
  have quiet : Quiet b.eqn.prin u (pd 0 u) (early s t₀ t) := by
    refine Quiet.of_linear ⟨fun x hx => (low x hx).fst, fun x hx => w.good x (sub hx)⟩
      low.continuousOn.snd hu ?_
    intro x hx
    have e := he hx
    rw [resid_eq, no_signal hx, Pi.zero_apply, sub_zero, freeResid, sub_eq_zero] at e
    exact e
  refine quiet.zero hw ?_ (fun x hx => hz x hx.1)
  rcases ht.1.eq_or_lt with h | h
  · rw [← h, sub_self, Real.sign_zero]
    exact escapes_zero
  rw [Real.sign_of_pos (sub_pos.mpr h)]
  exact a.escapes.restrict (shut t)

private lemma zero_here (ht : t ∈ Icc t₀ t₁) (hu : COn 2 u (early s t₀ t))
    (he : EqOn (b.resid u) 0 (early s t₀ t))
    (hz : ∀ x ∈ s, x 0 = t₀ → u x = 0 ∧ pd 0 u x = 0) :
    EqOn (J u) 0 (early s t₀ t) := by
  -- Stop at the earliest witness time or t. Through that time the
  -- signal vanishes by strict delay, hence also the jet. Thus that
  -- time can't itself be a witness time.
  let I := {i : b.Index // hear (b.chan i) u ≠ 0}
  choose x hx hn using fun i : I => witness _ i.2
  have xs (i : I) : x i ∈ s := a.sensors _ (b.chan_mem _) (hx i)
  obtain ⟨r, hr, least⟩ := Set.exists_min_image (insert t (range (fun i => x i 0)))
    id ((finite_range _).insert _) ⟨t, .inl rfl⟩
  have rt : r ≤ t := least _ (.inl rfl)
  have hr' : t₀ ≤ r := by
    rcases hr with h | ⟨i, rfl⟩
    · exact h.symm ▸ ht.1
    exact (a.window.sub (xs i)).1
  suffices z : EqOn (J u) 0 (early s t₀ r) by
    rcases hr with h | ⟨i, rfl⟩
    · exact (show r = t from h) ▸ z
    exact (hn i (z (subset_closure ⟨xs i, hr', le_rfl⟩))).elim
  refine propagate w hk a ⟨hr', rt.trans ht.2⟩ (fun _ hy => hu _ (earlier rt hy))
    (he.mono (earlier rt)) hz ?_
  intro y hy
  rw [signal_apply, Pi.zero_apply]
  refine Finset.sum_eq_zero fun i _ => smul_eq_zero.mpr (or_iff_not_imp_left.mpr fun h => ?_)
  by_contra g
  let j : I := ⟨i, h⟩
  exact ((w.channels _ (b.chan_mem i)).delay _ (hx j) _ (a.domain (early_sub hy)) g).not_ge
    ((time hy).2.trans (least _ (.inr ⟨j, rfl⟩)))

end

-- end internal

/-- Uniqueness up to any time. In particular, later sensor readings must
not affect this part of the solution. -/
public theorem Subwindow.unique (a : b.Subwindow D t₀ t₁ s)
    (w : b.CylValid k .out D t₀ t₁) (hk : 1 ≤ k)
    (hu : COn 2 u (cyl D t₀ t₁)) (hv : COn 2 v (cyl D t₀ t₁)) (ht : t ∈ Icc t₀ t₁)
    (he : EqOn (b.resid u) (b.resid v) (closure (s ∩ slab (Icc t₀ t))))
    (hz : ∀ x ∈ s, x 0 = t₀ → u x = v x ∧ pd 0 u x = pd 0 v x) :
    EqOn (jet u (pd 0 u)) (jet v (pd 0 v)) (closure (s ∩ slab (Icc t₀ t))) := /-impl-/ by
  have sub := (early_sub (t₀ := t₀) (t := t)).trans a.domain
  have j {x} (hx : x ∈ cyl D t₀ t₁) : J (u - v) x = J u x - J v x :=
    congrArg Prod.fst (jet2_sub (hu _ hx) (hv _ hx))
  have stop := zero_here w hk a (u := u - v) ht
    (fun _ h => (hu _ (sub h)).sub (hv _ (sub h)))
    (fun _ h => (w.toValid.resid_sub hu hv (sub h)).trans (sub_eq_zero.mpr (he h)))
    (fun x hx h => by
      have vel : pd 0 (u - v) x = pd 0 u x - pd 0 v x :=
        congrFun (j (a.domain (subset_closure hx))) (some 0)
      exact ⟨sub_eq_zero.mpr (hz x hx h).1, vel.trans (sub_eq_zero.mpr (hz x hx h).2)⟩)
  exact fun _ h => sub_eq_zero.mp ((j (sub h)).symm.trans (stop h))

/-- Build a decaying chain on the full cylinder. -/
public theorem CylValid.exists_decaying (hb : b.CylValid k .out D t₀ t₁) (hk : 200 ≤ k)
    (hs : b.Stable 10 .out D t₀ t₁)
    {g : X 4 → ι → ℝ} (hg : COn 10 g (cyl D t₀ t₁)) :
    ∃ h, ClassicalChain b.resid 2 .out D t₀ t₁ h ∧
      (∀ x ∈ D, h 0 (X.cons t₀ x) = g (X.cons t₀ x) ∧
        pd 0 (h 0) (X.cons t₀ x) = pd 0 g (X.cons t₀ x)) ∧
      ∀ x ∈ cyl D t₀ t₁, Tendsto (h · x) atTop (𝓝 0) ∧
        ∀ i, Tendsto (fun n => pd i (h n) x) atTop (𝓝 0) := /-impl-/ by
  have d : Stage b k .out D t₀ t₁ (10 : ℕ) := by simpa using hb.ten hk
  have hi : CylReg (10 : ℕ) .out D t₀ t₁ g := ⟨hg, by simp⟩
  have lo := hi.lower (show (2 : ℕ∞) ≤ (10 : ℕ) by decide)
  let x : (Y ι).Space (10 : ℕ) :=
    ⟨_, hi.high (by decide) d.domain d.lt d.left⟩
  obtain ⟨h, hh, e, C, bd⟩ := d.play_chain (x := x) (m' := 2)
    (HScale.Space.ext (lo.bar d.domain d.lt d.left)) (by decide) (by decide)
  have eq := ((hh.sol _).cylReg.eq_trace d.domain d.lt d.left lo d.lt d.left).mp
    (e.trans (lo.cut d.domain d.lt d.left))
  refine ⟨h, hh, fun _ hx => ⟨eq.1 hx, eq.2 hx⟩, fun z hz => ?_⟩
  have st : b.Stable (10 : ℕ) .out D t₀ t₁ := by simpa
  have lim := (st.limit x).norm.const_mul C
  rw [norm_zero, mul_zero] at lim
  have jet (w : List (Fin 4)) (hw : (w.length : ℕ∞) ≤ 2) :
      Tendsto (fun n => pds w (h n) z) atTop (𝓝 0) :=
    squeeze_zero_norm (fun n => (bd n).bound w hw z hz) lim
  exact ⟨jet [] (by decide), fun i => jet [i] (by simp)⟩

/-- A chain decays on the window even if only solving there. -/
public theorem Subwindow.decay (a : b.Subwindow D t₀ t₁ s)
    (w : b.CylValid k .out D t₀ t₁) (hk : 200 ≤ k) (hs : b.Stable 10 .out D t₀ t₁)
    (htop : ∀ y, X.cons t₀ y ∈ s → X.cons t₁ y ∈ closure s)
    (g : ℕ → X 4 → ι → ℝ) (hg : ∀ n, COn 10 (g n) (cyl D t₀ t₁))
    (he : ∀ n, EqOn (b.resid (g n)) 0 (closure s))
    (hm : ∀ n y, X.cons t₀ y ∈ s →
      g n (X.cons t₁ y) = g (n + 1) (X.cons t₀ y) ∧
      pd 0 (g n) (X.cons t₁ y) = pd 0 (g (n + 1)) (X.cons t₀ y))
    {x} (hx : x ∈ closure s) :
    Tendsto (g · x) atTop (𝓝 0) ∧
      ∀ i, Tendsto (fun n => pd i (g n) x) atTop (𝓝 0) := /-impl-/ by
  obtain ⟨f, hf, start, lim⟩ := w.exists_decaying hk hs (hg 0)
  have sub := subset_closure.trans a.domain
  have step n : (∀ y ∈ D, X.cons t₀ y ∈ s →
      f n (X.cons t₀ y) = g n (X.cons t₀ y) ∧
      pd 0 (f n) (X.cons t₀ y) = pd 0 (g n) (X.cons t₀ y)) →
      EqOn (J (f n)) (J (g n)) (closure s) := by
    intro h
    have r := a.unique w (by omega) (hf.sol n).reg ((hg n).lower (by decide))
      (right_mem_Icc.mpr w.lt.le)
    rw [inter_eq_left.mpr a.window.sub] at r
    refine r (fun _ hp => ((hf.sol n).solves _ (a.domain hp)).trans (he n hp).symm) ?_
    intro p hp hp₀
    have e : X.cons t₀ p.tail = p := by rw [← hp₀, X.cons_tail]
    simpa only [e] using h p.tail (sub hp).2 (by rwa [e])
  have agree n : EqOn (J (f n)) (J (g n)) (closure s) := by
    induction n with
    | zero => exact step _ fun y hy _ => start y hy
    | succ n ih =>
      refine step _ fun y hy hy₀ => ?_
      have e := ih (htop y hy₀)
      rw [← hf.seam n y hy, ← hf.seam_vel n y hy, ← (hm n y hy₀).1, ← (hm n y hy₀).2]
      exact ⟨congrFun e none, congrFun e (some 0)⟩
  obtain ⟨lim₀, limi⟩ := lim x (a.domain hx)
  refine ⟨lim₀.congr (fun n => congrFun (agree n hx) none),
    fun i => (limi i).congr (fun n => ?_)⟩
  rw [← jet2_some, ← jet2_some]
  exact congrFun (agree n hx) (some i)

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.LinearBlock
