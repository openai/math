module

public import OAI.NumberTheory.Langlands.BlochKato.Transverse.Survey.Window
public import OAI.NumberTheory.Langlands.BlochKato.Transverse.Machine.DetectAPI

/-!
# Jet split engine

First reserve the nilpotent part for one shift at the relevant prime.
Then run a detector machine asking arbitrary phase questions on each
side. At every cell we know the price of any rectangular window —
it multiplies the cell's measure in that window.

For a yes branch, a subwindow supported there in the queried coordinate
is wholly nilpotent. For a no branch take a subwindow supported in the
complement. The query shift then covers its quotient modulo zero:
the two disjoint axial cuts generate an auxiliary fresh-prime cut
by the split axiom, and that cut with the axial one has zero loss.
Thus the live branch wholly preserves this second subwindow.

So both branches get at least the count of their own subwindow; hence
both exact, as those counts sum to the count in the parent.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Transverse.Survey

open Probability.Langlands

open Section Fam _root_.MeasureTheory Filter
open scoped ENNReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D}
variable {p : Nat.Primes}

local notation "C" => B.corner p

def slides {D} (F : Fam D) : Motion D.pr F :=
  ⟨F.cut, F.cut_zero, F.cut_add⟩

def key (F : Fam B.D) (p : Nat.Primes) : Test (slides F) :=
  ⟨B.pole false p 1, F.cut_le (B.pole_nonneg _ _ zero_le_one)⟩

/-- One question. -/
structure Button (B : Surface G) (p : Nat.Primes) where
  i : Bool
  a : (B.corner p).Axis
  nonneg : 0 ≤ a

variable {W : Fam (B.corner p).D}

namespace Button

variable (q : Button B p)

def zone := {z | (C).depth p q.a z ≠ 0}

lemma meas : MeasurableSet q.zone :=
  (measurableSet_eq_fun ((C).depth_measurable p q.a) measurable_const).compl

def yes := eye q.i ⁻¹' q.zone

lemma meas_yes : MeasurableSet q.yes := measurable_eye _ q.meas

def test : Test (slides W) :=
  ⟨(C).ax q.i q.a, W.cut_le (((C).ax_nonneg _).mpr q.nonneg)⟩

/-- On its zone, a power has arbitrarily large depth uniformly. -/
lemma high (b : ℝ) : ∃ n : ℕ, ∀ z ∈ q.zone, b ≤ (C).depth p (n • q.a) z := by
  let f := (C).depth p q.a
  obtain ⟨m,hm⟩ := (f.finite.image (b / ·)).bddAbove
  obtain ⟨n,hn⟩ := exists_nat_ge m
  refine ⟨n, fun z hz => ?_⟩
  have hp : 0 < f z := lt_of_le_of_ne
    (Mask.nonneg_iff.mp (((C).depth p).nonneg q.nonneg) z) (Ne.symm hz)
  rw [map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, Mask.smul_apply]
  exact (div_le_iff₀ hp).mp ((hm ⟨_,⟨z,rfl⟩,rfl⟩).trans hn)

variable (g : Sensor (slides W)) {w : Window B p}

lemma dead (h : w.s q.i ⊆ q.zone) (x : W) :
    (g.dead q.test).gap x (w.kernel x) = g.gap x (w.kernel x) := by
  obtain ⟨n,hn⟩ := q.high (w.a q.i)
  refine g.dead_eq _ (n := n) ?_
  refine (W.cut_anti ?_ x).trans (w.le_kernel x q.i)
  change _ ≤ n • (C).ax q.i q.a
  rw [← map_nsmul]
  exact (C).ax_mono _ (B.patch_le _ (nsmul_nonneg q.nonneg n) fun z hz => hn z (h hz))

lemma live (split : SplitRules B p (fun d => W.cut d)) (h : w.s q.i ⊆ q.zoneᶜ)
    {J : Gap W} (le : ∀ x y, g.gap x y ≤ J x y) {x r} (hx : Pane J x r) :
    (g.live q.test).gap x (w.kernel x) = g.gap x (w.kernel x) := by
  apply g.live_eq
  intro n
  let b := B.patch (w.meas q.i) (w.a q.i)
  have hb := (B.patch (w.meas q.i)).nonneg (w.nonneg q.i)
  obtain ⟨v,vp,d,hd,big⟩ := (C).far_prime p ((C).mass (n • q.a) + (C).mass b)
  have ha := nsmul_nonneg q.nonneg n
  have e : n • q.a ⊓ b = 0 := B.inf_patch _ ha (fun z hz => by
    have hz' : (C).depth p q.a z = 0 := not_not.mp (h hz)
    rw [map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, Mask.smul_apply, hz', mul_zero])
    (w.nonneg _)
  change g.gap _ (W.cut (n • (C).ax q.i q.a) _ ⊔ _) = _
  rw [← map_nsmul]
  refine le_zero_iff.mp ((le _ _).trans ((J.anti_right ?_).trans_eq
    (hx.fresh q.i vp (w.nonneg q.i) hd)))
  refine sup_le ?_ ?_
  · exact ((W.cut_anti (w.door_le _) x).trans (w.le_kernel x q.i)).trans le_sup_right
  · exact (split.axis q.i (((C).prime v).nonneg (Mask.const.nonneg hd)) ha hb e big x).trans
      (sup_le_sup le_rfl (w.le_kernel x q.i))

end Button

local notation "μ" => legMeasure G p

variable (J : Sensor (slides W))

def Tickets (s : Set (PhasePair G p)) (g : Sensor (slides W)) : Prop :=
  ∀ {x r}, Pane J.gap x r → ∀ w : Window B p,
    g.gap x (w.kernel x) = w.density r * μ (s ∩ w.region)

lemma tickets_root : Tickets J Set.univ (J.dead (key W p)) := by
  intro x r hx w
  obtain ⟨n,hn⟩ := exists_nat_ge (w.a false)
  rw [Set.univ_inter, ← hx.patch w]
  refine J.dead_eq _ (n := n) ?_
  refine (W.cut_anti ?_ x).trans (w.le_kernel x false)
  refine (w.door_le _).trans ?_
  change _ ≤ n • (C).pole false p 1
  rw [← map_nsmul, nsmul_eq_mul, mul_one]
  exact (C).pole_mono _ _ hn

private lemma balance {a b c d : ℝ≥0∞}
    (ac : c ≤ a) (bd : d ≤ b) (hc : c ≠ ⊤) (hd : d ≠ ⊤) (eq : a+b = c+d) :
    a = c ∧ b = d :=
  ⟨le_antisymm ((ENNReal.add_le_add_iff_right hd).mp
    ((add_le_add le_rfl bd).trans_eq eq)) ac,
   le_antisymm ((ENNReal.add_le_add_iff_left hc).mp
    ((add_le_add ac le_rfl).trans_eq eq)) bd⟩

lemma tickets_step (split : SplitRules B p (fun d => W.cut d))
    (q : Button B p) {s g} (ht : Tickets J s g) (le : g ≤ J)
    {x r} (hx : Pane J.gap x r) (w : Window B p) :
    (g.live q.test).gap x (w.kernel x) = w.density r * μ (s ∩ q.yesᶜ ∩ w.region) ∧
    (g.dead q.test).gap x (w.kernel x) = w.density r * μ (s ∩ q.yes ∩ w.region) := by
  have fin (t) : w.density r * μ t ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  refine balance ?_ ?_ (fin _) (fin _) ?_
  · refine le_trans ?_ ((g.live _).gap.anti_right (w.kernel_slice q.i q.meas.compl x))
    rw [q.live _ split (w.s_slice _ _) le hx, ht hx, Window.region_slice, Set.inter_assoc]
    exact le_rfl
  · refine le_trans ?_ ((g.dead _).gap.anti_right (w.kernel_slice q.i q.meas x))
    rw [q.dead _ (w.s_slice _ _), ht hx, Window.region_slice, Set.inter_assoc]
    exact le_rfl
  · rw [g.live_add_dead, ht hx, ← mul_add, Set.inter_right_comm,
      Set.inter_right_comm s q.yes, add_comm, ← Set.sdiff_eq,
      measure_inter_add_sdiff _ q.meas_yes]

def machine (split : SplitRules B p (fun d => W.cut d)) :
    Machine (PhasePair G p) (J.dead (key W p)) where
  Q := Button B p
  yes := Button.yes
  meas := Button.meas_yes
  test := Button.test
  carries := Tickets J
  root := tickets_root _
  live q _ _ _ h l := fun hx w => (tickets_step J split q h (l.trans (J.dead_le _)) hx w).1
  dead q _ _ _ h l := fun hx w => (tickets_step J split q h (l.trans (J.dead_le _)) hx w).2

theorem corner_gaps [SecondCountableTopology G] [PointLift.API.{0}] [Machine.API]
    (split : SplitRules B p (fun d => W.cut d)) (hJ : Total J.gap) :
    ∃ j : PhasePair G p → Gap W,
      Scan J.gap j ∧
      (∀ x y, ∫⁻ z, j z x y ∂μ ≤ (J.dead (key W p)).gap x y) ∧
      (∀ z (σ : W.Aut) x y, j z (σ x) (σ y) = j z x y) ∧
      (∀ {x r}, Pane J.gap x r → ∀ z {a b}, 0 ≤ a → 0 ≤ b →
        j z x (W.rect p a b x) = ENNReal.ofReal (r * a * b)) := by
  have : NeZero μ := by
    refine ⟨Measure.measure_univ_ne_zero.mp ?_⟩
    rw [← Set.univ_prod_univ, Measure.prod_prod, phaseMeasure_univ]
    exact mul_ne_zero (ENNReal.ofReal_pos.mpr (logPrime_pos p)).ne'
      (ENNReal.ofReal_pos.mpr (logPrime_pos p)).ne'
  obtain ⟨L⟩ := PointLift.nonempty μ
  obtain ⟨S,h⟩ := (machine J split).reads L
  refine ⟨fun z => (S z).gap,
    ⟨hJ, fun z => (S z).cut, h.meas,
      fun x y => (h.cost x y).trans (J.dead_le ..), ?_⟩, h.cost, ?_, ?_⟩
  · intro i a ha
    let q : Button B p := ⟨i,a,ha⟩
    filter_upwards [L.respects q.meas_yes.compl] with z hz e x
    exact h.off z q (hz.mpr (fun hy => hy e)) x
  · intro z σ
    have sym : J.Sym σ := ⟨fun d x => (σ.cut d x).symm, hJ.aut σ⟩
    exact (h.sym (sym.dead _) z).inv
  · intro x r hx z a b ha hb
    rw [← Window.full_kernel ha hb x]
    refine h.const ?_ z
    intro s g _ ht _
    change Tickets J s g at ht
    rw [ht hx]
    simp [Window.full, Window.density, Window.region]

end OAI.NumberTheory.Langlands.BlochKato.Transverse.Survey
