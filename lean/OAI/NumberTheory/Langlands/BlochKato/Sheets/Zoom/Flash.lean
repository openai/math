module

public import OAI.NumberTheory.Langlands.BlochKato.Sheets.Zoom.Sepia
public import OAI.NumberTheory.Langlands.BlochKato.Transverse.Optics

/-!
# Returning from phase readings to actual widths

For B:rigid, kernel comparisons *upstairs*, not just at a phase.
The inherited-kernel equality in width uses also concentration of
the step-cell Euler defect. A deep rectangular kernel lies in
the inherited one up to this defect.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Sheets.Zoom

open Section Fam Model _root_.MeasureTheory _root_.Topology
open Filter hiding map_sup map_inf
open scoped ENNReal
open Transverse Survey

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D} {p : Nat.Primes}
  {R : Radar F} {c : Corners F} {n : ℕ}

/-- For every finite gap within a jet cell the phase length integrates
back to width. "Within" expressed without clipping both arguments. -/
def Reads (R : Radar F) : Prop :=
  ∀ {M : F.Model}, M.FiniteChi → ∀ {x y}, F.Cell x y → ∀ p ∈ B.good,
    ∀ {a b}, 0 ≤ a → 0 ≤ b →
    ∀ {u v}, u ≤ M.sect x y → F.rect p a b (M.sect x y) ≤ v → ∀ w,
      Tendsto (fun t => F.ell (path w t) u v) atTop
        (𝓝 (∫⁻ z, R.j p z u v ∂(legMeasure G p)))

def Vanishes (u v : F) : Prop :=
  ∀ w, Tendsto (fun t => F.ell (path w t) u v) atTop (𝓝 0)

def WidthRigidity (M : F.Model) : Prop :=
  ∀ {n} (C : FlagChain F.Generic n), RegularFlag C → surplus M C = 0 →
    ∀ p ∈ B.good, ∀ V, Etches F p V → Sharp M C V Vanishes

theorem Seal.reads (h : Seal R c) : Reads R := by
  intro M hm x y hxy p hp a b ha hb u v hu hv d
  let k : Corner F p := c.atPrime ⟨p, hp⟩
  let w : Window B p := Window.full ha hb
  obtain ⟨-, J, j, -, eqn, prints⟩ := h.opened ⟨p, hp⟩
  have hv' : k.world.rect p a b (up k M x y) ≤ k.inc.hom v := by
    simpa [Fam.rect, monoCut, k.inc.cut] using OrderHomClass.monotone k.inc.hom hv
  have hv'' : w.kernel (up k M x y) ≤ k.inc.hom v := by
    rwa [show w = Window.full ha hb from rfl, Window.full_kernel]
  have pr : Print J j (up k M x y) _ := prints hm hxy
  have l := pr.reading w (OrderHomClass.monotone k.inc.hom hu) hv' d
  have reg : w.region = Set.univ := by simp [Window.region, w, Window.full]
  have ee (z) : j z (k.inc.hom u) (k.inc.hom v) = R.j p z u v := eqn z u v
  have ll : Tendsto (fun t => k.world.ell (path d t) (k.inc.hom u) (k.inc.hom v)) atTop
      (𝓝 (∫⁻ z, R.j p z u v ∂legMeasure G p)) := by
    simpa only [sup_eq_left.mpr hv'', reg, Measure.restrict_univ, ee] using! l
  simpa only [k.inc.ell] using ll

lemma Vanishes.anti {u v v' : F} (h : Vanishes u v) (e : v ≤ v') : Vanishes u v' :=
  fun d => tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h d)
    (fun _ => bot_le) (fun _ => Gap.anti_right _ e)

lemma Vanishes.cut {u v : F} (h : Vanishes u v) (q : B.D.pr) :
    Vanishes (F.cut q u) (F.cut q v) := by
  intro d
  have e (t) : F.ell (path d t) (F.cut q u) (F.cut q v) =
      F.ell (path (d - B.D.deg q) t) u v := by
    rw [← path_sub]
    simpa only [sub_add_cancel] using F.ell_cut_add (path d t - B.D.deg q) q u v
  simp_rw [e]
  exact h _

lemma Vanishes.join {x y z : F} (h : Vanishes x z) (k : Vanishes y z) :
    Vanishes (x ⊔ y) z := by
  intro d
  have l := (h d).add (k d)
  rw [zero_add] at l
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds l
    (fun _ => bot_le) (fun _ => Gap.sup_left _ _ _ _)

lemma Vanishes.trim {x y z : F} (h : Vanishes x (z ⊔ y)) (k : Vanishes z y) :
    Vanishes x y := by
  intro d
  have l := (h d).add (k d)
  rw [zero_add] at l
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds l (fun _ => bot_le) ?_
  intro t
  simpa only [Gap.sup] using (F.ell (path d t)).triangle x (z ⊔ y) y

section Cell

variable [F.Sound] [RRAPI] {M : F.Model} (hm : M.FiniteChi)
include hm

private lemma chi_start : (M.chiOn ⊥ ⊥).toReal = 0 := by
  have hbot : F.Cell ⊥ ⊥ := F.rr.regular_bot.cell F.rr.regular_bot le_rfl
  have h := (stamp_link hm hbot hbot).plain_limit 0
  simp only [Gap.zero _ le_sup_left, ENNReal.toReal_zero] at h
  have e := tendsto_nhds_unique h tendsto_const_nhds
  simpa using e

lemma no_defect {C : FlagChain F.Generic n} (hc : RegularFlag C)
    (h : surplus M C = 0) (i : Fin n) :
    Vanishes (M.sect (C.lo i) (C.hi i)) (M.sect ⊥ (C.hi i) ⊔ F.rep (C.lo i)) := by
  let charge x := (M.chiOn ⊥ x).toReal
  let d j := (M.chiOn (C.lo j) (C.hi j)).toReal - (charge (C.hi j) - charge (C.lo j))
  have stamp (j) :
      Stamp (M.sect (C.lo j) (C.hi j)) (M.sect ⊥ (C.hi j) ⊔ F.rep (C.lo j)) 0 0 (d j) := by
    have x : F.Regular (C.lo j) := hc.1 _
    refine (stamp_link hm (F.rr.regular_bot.cell x bot_le)
      (x.cell (show F.Regular (C.hi j) from hc.1 _) (C.le j))).cast rfl rfl ?_
    dsimp [d, charge]
    ring
  have e : (∑ j, d j) = 0 := by
    unfold d
    rw [Finset.sum_sub_distrib, C.sum_sub charge, show charge ⊥ = 0 from chi_start hm,
      sub_zero]
    exact h
  have l : d i = 0 := (Finset.sum_eq_zero_iff_of_nonneg
    (fun j _ => (stamp j).nonneg)).mp e i (Finset.mem_univ _)
  intro v
  simpa only [l, ENNReal.ofReal_zero] using (stamp i).tendsto v

end Cell

variable {M : F.Model} {C : FlagChain F.Generic n}

lemma deep {V : F → F} (h : Etches F p V) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ ∀ u, F.rect p a b u ≤ V u := by
  cases h with
  | rect a b ha hb => exact ⟨a, b, ha, hb, fun _ => le_rfl⟩
  | triangle s t hs ht =>
    have hn := div_nonneg ht hs.le
    exact ⟨t, t/s, ht, hn, F.rect_le_triangle p s ht hn le_rfl
      (mul_div_cancel₀ _ hs.ne').symm.le⟩

private lemma leg_nonzero : legMeasure G p ≠ 0 := by
  have hp : 0 < phaseMeasure G p Set.univ :=
    by rw [phaseMeasure_univ]; exact ENNReal.ofReal_pos.mpr (logPrime_pos p)
  have h : 0 < legMeasure G p (Set.univ ×ˢ Set.univ) := by
    rw [legMeasure, Measure.prod_prod]
    exact ENNReal.mul_pos hp.ne' hp.ne'
  intro e
  simp [e] at h

private lemma tail {V : F → F} {x y} (h : Vanishes (M.sect x y) (M.tip y ⊔ F.rep x))
    {a b} (ha : 0 ≤ a) (hb : 0 ≤ b) (deep : ∀ u, F.rect p a b u ≤ V u) :
    Vanishes (F.rect p a b (M.sect x y)) (fragment M x y (V M.val)) := by
  have aux {A D} (hp : 0 ≤ A) (hq : 0 ≤ D)
      (le : F.monoCut p A D M.val ≤ V M.val) :
      Vanishes (F.monoCut p A D (M.sect x y)) (fragment M x y (V M.val)) := by
    have k : Vanishes (F.monoCut p A D (M.sect x y))
        (F.monoCut p A D (M.tip y ⊔ F.rep x)) :=
      h.cut (B.pole false p A + B.pole true p D)
    apply k.anti
    rw [map_sup]
    refine sup_le_sup (le_inf ?_ (F.monoCut_le p hp hq _)) (F.monoCut_le p hp hq _)
    exact le_trans ((F.monoCut p A D).monotone (M.tip_le _)) le
  exact (aux ha le_rfl (le_trans le_sup_left (deep M.val))).join
    (aux le_rfl hb (le_trans le_sup_right (deep M.val)))

theorem Reads.widthRigidity [F.Sound] [AxisAPI] [RRAPI]
    (r : Reads R) (hm : M.FiniteChi) (rig : Rigidity R M) : WidthRigidity M := by
  intro n C hc e p hp V hv
  have ae : ∀ᵐ z ∂legMeasure G p, Sharp M C V (fun u v => R.j p z u v = 0) :=
    (show Rigid R M C p from rig C hc e p hp).mono (fun _ h => h V hv)
  have : (MeasureTheory.ae (legMeasure G p)).NeBot := ae_neBot.mpr leg_nonzero
  obtain ⟨z₀, ex⟩ := ae.exists
  obtain ⟨a, b, ha, hb, d⟩ := deep hv
  have cell i : F.Cell (C.lo i) (C.hi i) := ⟨C.le i, hc.1 _, hc.1 _⟩
  have prefixCell i : F.Cell ⊥ (C.cut i) :=
    F.rr.regular_bot.cell (hc.1 _) bot_le
  have back {x y} (c : F.Cell x y) (X : F) (q : M.sect x y = X)
      {u v} (hu : u ≤ X) (hv : F.rect p a b X ≤ v)
      (e : ∀ᵐ z ∂legMeasure G p, R.j p z u v = 0) : Vanishes u v := by
    subst X
    intro w
    have ez : ∫⁻ z, R.j p z u v ∂legMeasure G p = 0 := by
      rw [lintegral_congr_ae (g := fun _ => 0) e]
      simp
    rw [← ez]
    exact r hm c p hp ha hb hu hv w
  constructor
  · intro i
    refine ⟨(ex.jet i).kernels, (ex.jet i).map, (ex.jet i).complex, ?_, ?_, ?_⟩
    · exact back (prefixCell i.castSucc) _ (M.sect_tip _) inf_le_left (d _)
        (ae.mono fun _ h => (h.jet i).inject)
    · exact back (prefixCell i.succ) _ (M.sect_tip _) inf_le_left
        ((d _).trans le_sup_right) (ae.mono fun _ h => (h.jet i).exact)
    · exact back (cell i) _ rfl le_rfl ((d _).trans le_sup_right)
        (ae.mono fun _ h => (h.jet i).surject)
  · intro i
    constructor
    · refine back (cell i) _ rfl ?_ (d _) (ae.mono fun _ h => (h.inherited i).1)
      refine sup_le (inf_le_right.trans ?_) (M.sect_lower (C.le i))
      rw [← M.sect_tip]
      exact sect_mono le_rfl bot_le le_rfl
    · have sh := no_defect hm hc e i
      rw [M.sect_tip] at sh
      refine Vanishes.trim ?_ (tail sh ha hb d)
      refine back (cell i) _ rfl (ex.jet i).kernels.2.2 le_sup_left ?_
      exact ae.mono fun z h => le_antisymm
        (((R.j p z).anti_right le_sup_right).trans (h.inherited i).2.le) bot_le

end OAI.NumberTheory.Langlands.BlochKato.Sheets.Zoom
