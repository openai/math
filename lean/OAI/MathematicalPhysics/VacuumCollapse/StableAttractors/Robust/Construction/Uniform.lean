module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust.Coeff
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.EnergyOutflow
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.EvolutionCoeff
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.EnergyQuad
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCv
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierPeriod
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.CauchySlice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntTorusBridge
import Mathlib.Data.Set.Finite.List

/-!
# Uniform low-order bounds

Tools for switching from pointwise coefficient control to global bounds usable
in the evolution theory. Our asymptotic predicates must hold at each test point
(each sequence of points as the scale goes to infinity). In `ticket_modt` and
siblings we turn such control for jets into a bound (`Ticket`) uniform in
measurement location and component word.

A moderate (polynomial) bound on the jets of a wave operator pays for low
admissibility costs with another moderate budget (`fare`), provided we have
pointwise coercivity in the sense of `Safe`. The budget works uniformly for
a family of operators: used in Bloom to allow negligible perturbations.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust.Construction

set_option autoImplicit false

@[expose] public section
noncomputable section

open Extensions
open scoped Dominance

open Wave Torus Set _root_.Filter
open scoped Accelerate

variable {K : Scale}

section jets

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ}

/-- A single label `r` paying for derivatives up to order `k` on a set. -/
def Ticket (k : ℕ) (f : X 4 → E) (D : Set (X 4)) (r : ℝ) : Prop :=
  0 ≤ r ∧ ∀ x ∈ D, ∀ w : List (Fin 4), w.length ≤ k → ‖pds w f x‖ ≤ r

variable {f : ℋ (X 4 → E)} {D : ℋ (Set (X 4))}

theorem ticket_ev {r : ℋ ℝ} (hr : Ev (0 ≤ r))
    (h : ∀ x : ℋ (X 4), Ev (x ∈ D) → ∀ w : List (Fin 4), w.length ≤ k → Ev (‖pds w f x‖ ≤ r)) :
    Ev (Ticket k f D r) :=
  Ev.and_iff.mpr ⟨hr, Ev.forall_iff.mpr fun x => Ev.imp_iff.mpr fun hx =>
    (eventually_all_finite (List.finite_length_le _ _)).mpr (h x hx)⟩

private theorem sharp {g : X 4 → E} {U} {r} (h : Ticket k g U r) :
    ∃ s : ℝ, IsLeast {b | Ticket k g U b} s := by
  let T := {b | Ticket k g U b}
  have hn : T.Nonempty := ⟨r, h⟩
  refine ⟨sInf T, ⟨le_csInf hn (fun _ hp => hp.1), fun x hx w hw =>
    le_csInf hn (fun _ hp => hp.2 x hx w hw)⟩, ?_⟩
  exact fun _ hp => csInf_le ⟨0, fun _ h => h.1⟩ hp

/-- Find a ticket witnessed, up to a factor of 2, by a single measurement.
First a huge crude bound gives existence of the sharp ticket; unless it's zero,
test the pointwise condition with half this ticket. -/
private theorem budget
    (h : ∀ x : ℋ (X 4), Ev (x ∈ D) → ∀ w : List (Fin 4), w.length ≤ k → K.Modt (pds w f x)) :
    Ev (Ticket k f D 0) ∨
      ∃ x : ℋ (X 4), Ev (x ∈ D) ∧ ∃ w : List (Fin 4), w.length ≤ k ∧
        Ev (Ticket k f D (2 * ‖pds w f x‖)) := by
  have hb : Ev (Ticket k f D (K.val ^ K.val)) := by
    refine ticket_ev (Ev.all (Real.rpow_nonneg K.pos.le _)) ?_
    intro x hx w hw
    obtain ⟨b, hb⟩ := h x hx w hw
    obtain ⟨c, hc⟩ := exists_gt b
    evt [hb _ hc, K.large c] with hb hc
    exact hb.trans (Real.rpow_le_rpow_of_exponent_le K.one_lt.le hc)
  obtain ⟨s, hs⟩ := Ev.exists_iff.mp (hb.mono (fun h => sharp h))
  by_cases hhalf : ∀ x : ℋ (X 4), Ev (x ∈ D) →
      ∀ w : List (Fin 4), w.length ≤ k → Ev (‖pds w f x‖ ≤ s / 2)
  · left
    evt [ticket_ev (hs.mono fun h => div_nonneg h.1.1 (by norm_num)) hhalf, hs] with ht hs
    have he : s = 0 := by linarith only [hs.1.1, hs.2 ht]
    exact he ▸ hs.1
  right
  push Not at hhalf
  obtain ⟨x, hx, w, hw, hh⟩ := hhalf
  refine ⟨x, hx, w, hw, ?_⟩
  evt [hs, Ev.not_iff.mpr hh] with hs hh
  refine ⟨by positivity, fun y hy v hv => (hs.1.2 y hy v hv).trans ?_⟩
  linarith only [hh]

theorem ticket_modt
    (h : ∀ x : ℋ (X 4), Ev (x ∈ D) → ∀ w : List (Fin 4), w.length ≤ k → K.Modt (pds w f x)) :
    ∃ r : ℋ ℝ, K.Modt r ∧ Ev (Ticket k f D r) := by
  rcases budget h with h0 | ⟨x, hx, w, hw, t⟩
  · exact ⟨0, by dominance, h0⟩
  · exact ⟨_, by dominance only [h x hx w hw], t⟩

theorem ticket_negl
    (h : ∀ x : ℋ (X 4), Ev (x ∈ D) → ∀ w : List (Fin 4), w.length ≤ k → K.Negl (pds w f x)) :
    ∃ r : ℋ ℝ, K.Negl r ∧ Ev (Ticket k f D r) := by
  rcases budget (fun x hx w hw => (h x hx w hw).modt) with h0 | ⟨x, hx, w, hw, t⟩
  · exact ⟨0, by dominance, h0⟩
  · exact ⟨_, by dominance only [h x hx w hw], t⟩

theorem ticket_pw
    (h : ∀ x : ℋ (X 4), Ev (x ∈ D) → ∀ w : List (Fin 4), w.length ≤ k → Pw K (pds w f x)) :
    ∃ r : ℋ ℝ, Pw K r ∧ Ev (Ticket k f D r) := by
  rcases budget (fun x hx w hw => (h x hx w hw).bd.modt) with h0 | ⟨x, hx, w, hw, t⟩
  · exact ⟨0, by dominance, h0⟩
  · exact ⟨_, by dominance only [h x hx w hw], t⟩

end jets

/-! ### Coercivity -/

def Sym (p : WP) : Prop := ∀ i j, p.c i j = p.c j i

variable {ι : Type} {k : ℕ}
variable {I : ℋ (Set ℝ)} {a : ℋ (LinearEq ι)}

/-- At each test point the principal coefficients have a good limit.
With symmetry, any positively unlimited budget suffices for the quadratic cost. -/
def Safe (I : ℋ (Set ℝ)) (a : ℋ (LinearEq ι)) :=
  ∀ x : ℋ (X 4), Ev (x 0 ∈ I) → ∃ p : WP, p.Good ∧ Cv (a.wp x) p

theorem Safe.guarantee (h : Safe I a) (K : Scale) {B : ℋ ℝ} (hb : Ev (K.val ≤ B)) :
    Ev (∀ x, x 0 ∈ I → Sym (a.wp x) → (a.wp x).Good ∧
      ∀ ξ, ‖ξ‖ ^ 2 ≤ B * (a.wp x).quad ξ) := by
  refine Ev.forall_iff.mpr fun x => Ev.imp_iff.mpr fun hx => ?_
  obtain ⟨p, hp, hc⟩ := h x hx
  obtain ⟨u, hu, hu', M, hM, hq⟩ := exists_quad_bound_open (isCompact_singleton (x := p))
    (by rintro _ rfl; exact hp.2)
  evt [hc.ev (hu.mem_nhds (hu' rfl)), K.large M, hb] with hc hK hb
  intro hs
  have hg : (a.wp x).Good := ⟨hs, WP.quad_pos_of_bound (zero_lt_one.trans_le hM) (hq _ hc)⟩
  exact ⟨hg, fun ξ => (hq _ hc ξ).trans
    (mul_le_mul_of_nonneg_right (hK.trans hb) (hg.quad_nonneg _))⟩

variable [Fintype ι]

theorem safe {L : LinearEq ι} (hi : Window I) (hL : Reference k L)
    (hp : Ev (∀ t ∈ I, Per (slice a t)))
    (h : Contrast K (slab I) a L) :
    Safe I a := by
  intro x hx
  obtain ⟨C, hC⟩ := hi.bd
  obtain ⟨t, -, ht⟩ := exists_cv_mem (isCompact_Icc (a := -C) (b := C)) (x := x 0) (by
    evt [hx, hC]
    exact abs_le.mp (hC _ hx))
  obtain ⟨n, hn⟩ := Ev.exists_iff.mp (Ev.all (existsUnique_cube x.tail).exists)
  obtain ⟨z, -, hz⟩ := exists_cv_mem (isBounded_cube 3).isCompact_closure
    (hn.mono fun h => subset_closure h)
  let y : ℋ (X 4) := X.cons (x 0) (x.tail + step n)
  have hc : Cv y (X.cons t z) := Filter.Tendsto.xcons ht hz
  have lim := hc.post (hL.smooth _ trivial).continuousAt.fst
  have hv := Pw.cv (h.wp _ y hx hc) lim
  refine ⟨_, hL.good _, hv.congr_ev ?_⟩
  evt [hx, hp]
  exact congrArg Prod.fst ((hp _ hx x.tail n).trans (congrArg a (X.cons_tail x)))

/-! ### Budgets -/

/-- Spatial Sobolev cost for a coefficient field on a slab. -/
def Cap (k : ℕ) (I : Set ℝ) (q : LinearEq ι) (M : ℝ) : Prop :=
  ∀ t ∈ I, Bd k (slice q t) M

private theorem cap_bound (ι : Type) [Fintype ι] (k : ℕ) :
    ∃ C : ℝ, ∀ (q : LinearEq ι) I b, COn k q (slab I) →
      (∀ t ∈ I, Per (slice q t)) → Ticket k q (slab I) b →
      Cap k I q (C * b) := by
  obtain ⟨C, -, h⟩ := torus_bd_contDiff (Coeff ι) 3 k
  refine ⟨C, fun q I b hr hp ht t hm => h (hp _ hm) ?_ ?_⟩
  · exact contDiff_iff_contDiffAt.mpr fun x => cAt_slice (hr _ hm)
  intro w hw x _
  rw [pds_slice w ((hr _ hm).lower (by exact_mod_cast hw))]
  exact ht.2 _ hm _ (by simpa using hw)

theorem cap_negl (hr : Ev (COn k a (slab I)))
    (hp : Ev (∀ t ∈ I, Per (slice a t)))
    (hn : ∀ x : ℋ (X 4), Ev (x ∈ slab I) →
      ∀ w : List (Fin 4), w.length ≤ k → K.Negl (pds w a x)) :
    ∃ δ : ℋ ℝ, K.Negl δ ∧ Ev (Cap k I a δ) := by
  obtain ⟨C, h⟩ := cap_bound ι k
  obtain ⟨r, hn, ht⟩ := ticket_negl hn
  refine ⟨C * r, by dominance, ?_⟩
  evt [hr, hp, ht]
  exact h _ _ _ hr hp ht

/-- A uniform budget: covers all slabs and all admissible safe equations
with given ticket `r`. -/
def Fare (ι : Type) [Fintype ι] (K : Scale) (k : ℕ) (r M : ℋ ℝ) : Prop :=
  ∀ {J : ℋ (Set ℝ)} {q : ℋ (LinearEq ι)}, Ev (Ticket k q (slab J) r) →
    Ev (COn k q (slab J)) → Ev (∀ t ∈ J, Per (slice q t)) →
    Ev (∀ x ∈ slab J, Sym (q.wp x)) → Safe J q →
    Cost K k J q ∧ Ev (q.Low J M) ∧ Ev (Cap k J q M)

/-- A moderate ticket at order at least 5 pays for a moderate budget. -/
theorem fare (ι : Type) [Fintype ι] (hk : 5 ≤ k) {r : ℋ ℝ} (hr : K.Modt r) :
    ∃ M : ℋ ℝ, K.Modt M ∧ Fare ι K k r M := by
  obtain ⟨C, -, hc⟩ := LinearEq.low_of_COn ι
  obtain ⟨C', hc'⟩ := cap_bound ι k
  let b : ℋ ℝ := max K.val r
  refine ⟨max (C * b) (C' * r), by unfold b; dominance, ?_⟩
  intro J q ht hq hp hy hsafe
  refine ⟨⟨hq, hp, hy, fun x hx w hw => ?_⟩, ?_⟩
  · obtain ⟨c, hr⟩ := hr
    refine ⟨c, fun d hd => ?_⟩
    evt [ht, hx, hr _ hd] with ht hx hr
    exact (ht.2 _ hx _ hw).trans ((le_abs_self _).trans hr)
  rw [← Ev.and_iff]
  have hb : Ev (K.val ≤ b) := Ev.all (le_max_left ..)
  evt [ht, hq, hp, hy, hsafe.guarantee K hb, hb] with ht hq hp hy hg hb
  refine ⟨(hc (K.one_lt.le.trans hb) (hq.lower (by exact_mod_cast hk)) hp
    (fun x hm => (hg x hm (hy x hm)).1) (fun x hm => (hg x hm (hy x hm)).2)
    (fun x hm w hw => (ht.2 x hm w (hw.trans hk)).trans (le_max_right ..))).mono
      (le_max_left ..), ?_⟩
  intro t hm
  obtain ⟨hw, he⟩ := hc' _ _ _ hq hp ht t hm
  exact ⟨hw, he.trans (le_max_right ..)⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust.Construction
