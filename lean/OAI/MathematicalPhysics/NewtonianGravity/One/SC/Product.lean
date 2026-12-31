module

public import OAI.MathematicalPhysics.NewtonianGravity.One.Sites.Strip
import OAI.MathematicalPhysics.NewtonianGravity.Cluster
import OAI.MathematicalPhysics.NewtonianGravity.One.Angle
import OAI.MathematicalPhysics.NewtonianGravity.FastNormed.Basic
import OAI.MathematicalPhysics.NewtonianGravity.One.UTrop

noncomputable section

open scoped OAI.MathematicalPhysics.NewtonianGravity.FastNormed
    OAI.MathematicalPhysics.NewtonianGravity.FastHom

open ContinuousLinearMap renaming
  map_add → clm_add,
  map_sub → clm_sub,
  map_smul → clm_smul,
  map_zero → clm_zero,
  map_neg → clm_neg

namespace OAI.MathematicalPhysics.NewtonianGravity.One.SC
open Sites Site Finset Module
open scoped Gauge FastEntropy

@[expose] public section
open Ul

structure Budget [World] (n : ℕ) (g : Gauge (Ul ℝ)) (L B : Ul ℝ) : Prop where
  pos : 0 < L
  large : 1 ≺⟦g⟧ L
  five : n = 5 → L ^ 2 * log L ≺⟦g⟧ B
  six : n = 6 → L ^ 4 * log L ^ 2 ≺⟦g⟧ B

/-- Estimates on transverse widths. `r` = radius, `w` = transverse speed,
for a non-sibling edge (one joining distinct roots). -/
structure Tests [World] {κ : Type}
    (g : Gauge (Ul ℝ)) (r w : Site κ → Site κ → Ul ℝ) : Prop where
  large : ∀ ⦃i j : Site κ⦄, i.root ≠ j.root → 1 ≺⟦g⟧ r i j * w i j
  pair : ∀ ⦃i j k : Site κ⦄, i.root ≠ j.root → i.root ≠ k.root → j ≠ k →
    1 ≺⟦g⟧ r i j * w i j * w i k
  sibling : ∀ ⦃i j k l : Site κ⦄, i.root ≠ j.root → k.root ≠ l.root → k.root = none →
    1 ≺⟦g⟧ r i j * w k l

open Sites

def Pass [World] {κ : Type} {d : ℕ} (g : Gauge (Ul ℝ))
    (x : Ul (Config κ d)) (v : Site κ → Site κ → Ul (V d)) : Prop :=
  Tests g
    (fun i j => un (uredge i j x))
    (fun i j => un (uwedge (uredge i j x) (v i j)) / un (uredge i j x))

end

/-!
## Coordinates to test two edges

For SC we need product estimates for two transverse-velocity widths.
Take one edge `ij` of sites, another `kl` (often `k=i`). Both are on
nontrivial root edges. Set up coordinates on the packet data.

Key idea: use velocities of *sites* directly, and use their lever
arms in the root angular momentum to coordinatize positions.
Indeed we can vary a single site's velocity (modulo translation);
it contributes with leverage that site's centered root position
times site mass.

Velocity coordinates:
* `P`, relative velocity on `ij`,
* `Q`, relative velocity on `kl`,
* `R`, velocity of a spare site `u` relative to `i`,
* remaining velocities relative to `i` (for six bodies).

Position coordinates:
* `X`, displacement on the first root edge,
* `Z`, leverage of `R` (site `u`),
* `Y`, leverage of `P` (site `j`), for six bodies.

See `Frame` for combinatorial requirements. They ensure in
particular that `P` and `R` can vary independently of `Q`.
-/

abbrev Vel (κ : Type) (d : ℕ) := Config κ d × V d

variable {ι κ : Type} {d : ℕ} {m : Mass ι} (s : Sites m κ)

/-! ## Angular momentum in site velocities -/

open ContinuousLinearMap

/-- Edge velocity from packet velocities. -/
def eVel (a b : Site κ) : Vel κ d →L[ℝ] V d :=
  (redge a b).comp (ContinuousLinearMap.fst ..) +
    (s.coeff b - s.coeff a) • (ContinuousLinearMap.snd ℝ (Config κ d) (V d))

/-- Site velocity, relative to sibling CM. -/
def step (a : Site κ) (v : Vel κ d) :=
  embed v.1 a.root + s.coeff a • v.2

theorem edge_step (a b) (v : Vel κ d) :
    eVel s a b v = step s b v - step s a v := by
  change redge a b v.1 + (s.coeff b - s.coeff a) • v.2 = _
  rw [redge_eq, sub_smul, ← add_sub_add_comm]
  rfl

theorem via (a k l) (v : Vel κ d) :
    eVel s a k v + eVel s k l v = eVel s a l v := by
  rw [add_comm, edge_step, edge_step, sub_add_sub_cancel, edge_step]

theorem center_step (v : Vel κ d) :
    s.wt A • step s A v + s.wt B • step s B v = 0 := by
  have e : s.wt A * s.coeff A + s.wt B * s.coeff B = 0 := by
    rw [A, B, coeff, coeff, mul_neg, ← mul_div_assoc, ← mul_div_assoc, mul_comm (s.wt _)]
    exact neg_add_cancel _
  simp only [step, root_A, root_B, embed_none, zero_add, smul_smul, ← add_smul, e, zero_smul]

theorem center_edge (i) (v : Vel κ d) :
    s.wt A • eVel s i A v + s.wt B • eVel s i B v =
      (s.wt A + s.wt B) • (0 - step s i v) := by
  rw [edge_step, edge_step, smul_sub, smul_sub, ← add_sub_add_comm,
    center_step, ← add_smul, smul_sub, smul_zero]

theorem step_out (k) (v : Vel κ d) : step s (out k) v = v.1 k := by
  rw [step, root_out, embed_some, show s.coeff (out k) = 0 from rfl, zero_smul, add_zero]

theorem vel_zero (i) (v : Vel κ d) (h : ∀ b, eVel s i b v = 0) : v = 0 := by
  have e := center_edge s i v
  have hn := add_pos (s.wt_pos A) (s.wt_pos B)
  rw [h, h, smul_zero, smul_zero, add_zero, eq_comm, smul_eq_zero_iff_right hn.ne',
    sub_eq_zero, eq_comm] at e
  have z (b) : step s b v = 0 := by simpa only [edge_step, e, sub_zero] using h b
  refine Prod.ext (funext fun k => (step_out s k v).symm.trans (z _)) ?_
  have zz := z B
  rw [step, root_B, embed_none, zero_add] at zz
  exact (smul_eq_zero_iff_right (div_pos (s.wt_pos A) hn).ne').mp zz

variable [Fintype κ]

def cent (r : Option κ) : Config κ d →L[ℝ] V d :=
  (proj r).comp ((s.rmass.rel univ).comp embed)

def lever (a : Site κ) : Config κ d →L[ℝ] V d :=
  s.wt a • cent s a.root

theorem lever_eq (a) (x : Config κ d) :
    lever s a x = s.wt a • cent s a.root x := rfl

theorem rootJ_eq (i) (x : Config κ d) (v : Vel κ d) :
    s.rootJ x v.1 = ∑ a, wedge (lever s a x) (eVel s i a v) := by
  change ((s.rmass.inMass univ).form wedge) (s.rmass.rel univ _) (s.rmass.rel univ _) = _
  rw [s.rootMass_pos.form_rel_right, ← s.rootMass_pos.form_rel_sub _ _ _ _ (step s i v),
    Mass.inMass_form]
  change ∑ r, s.rmass r • wedge (cent s r x) (embed v.1 r - step s i v) = _
  rw [Fintype.sum_option, Site.sum]
  refine congrArg₂ (· + ·) ?_ (sum_congr rfl fun k _ => ?_)
  · rw [lever_eq, lever_eq, root_A, root_B, clm_smul, clm_smul, smul_apply, smul_apply,
      ← clm_smul, ← clm_smul, ← clm_smul (wedge _), ← clm_add, center_edge, embed_none]
    rfl
  · rw [lever_eq, root_out, clm_smul, smul_apply, embed_some, edge_step, step_out]
    rfl

/-! ## Frame for a pair of edges -/

/-- An edge pair `ij`, `kl` with a spare site `u`. Only `i=k` is
allowed among site equalities; this is the incident-edge case. -/
public structure Frame (κ : Type) [Fintype κ] where
  i : Site κ
  j : Site κ
  k : Site κ
  l : Site κ
  u : Site κ
  ij : i.root ≠ j.root
  kl : k.root ≠ l.root
  il : i ≠ l
  jl : j ≠ l
  kj : k ≠ j
  iu : i ≠ u
  ju : j ≠ u
  ku : k ≠ u
  lu : l ≠ u
  spare : Fintype.card κ = 3 → i.root ≠ u.root ∧ j.root ≠ u.root

namespace Frame
variable (f : Frame κ)

theorem ij_ne : f.i ≠ f.j := mt (congrArg _) f.ij

theorem kl_ne : f.k ≠ f.l := mt (congrArg _) f.kl

/-! ## Position coordinate proofs -/

theorem cent_sum (x : Config κ d) :
    ∑ r, s.rmass r • cent s r x = 0 := s.rootMass_pos.sum_rel _ _

theorem zero_of_cent (x : Config κ d) (h : ∀ r, cent s r x = 0) :
    x = 0 := by
  change ∀ r, embed x r - s.rmass.center univ (embed x) = 0 at h
  have c := h none
  rw [embed_none, sub_eq_zero] at c
  rw [← c] at h
  exact funext fun k => by simpa only [sub_zero, embed_some, Pi.zero_apply] using h (some k)

theorem cent_zero {x : Config κ d} (a : Site κ) (h : lever s a x = 0) :
    cent s a.root x = 0 :=
  (smul_eq_zero_iff_right (s.wt_pos a).ne').mp h

theorem same_cent (x : Config κ d) (hx : redge f.i f.j x = 0) :
    cent s f.i.root x = cent s f.j.root x := by
  change embed x _ - _ = embed x _ - _
  rw [redge_eq, sub_eq_zero] at hx
  rw [hx]
  rfl

/-- Kernel check. All but one of the root centers are equal. So if
any one site's leverage is zero, the whole configuration vanishes
(by positive masses). -/
theorem one_more (x : Config κ d) (t : Finset (Option κ)) (hne : t.Nonempty)
    (ht : t.card = Fintype.card κ)
    (v : V d) (hv : ∀ i ∈ t, cent s i x = v) (hz : lever s f.u x = 0) :
    x = 0 := by
  classical
  obtain ⟨r, hr⟩ := card_eq_one.mp (show tᶜ.card = 1 by
    rw [card_compl, ht, Fintype.card_option]; omega)
  have dich (i) : cent s i x = v ∨ cent s i x = cent s r x := by
    by_cases h : i ∈ t
    · exact .inl (hv i h)
    · rw [← mem_compl, hr, mem_singleton] at h
      exact .inr (by rw [h])
  have sum := cent_sum s x
  rw [← union_compl t, sum_union disjoint_compl_right, hr, sum_singleton,
    sum_congr rfl (fun i hi => congrArg (s.rmass i • ·) (hv i hi)), ← sum_smul] at sum
  have hp : 0 < ∑ i ∈ t, s.rmass i := s.rootMass_pos.weight_pos hne
  have both : v = 0 ∧ cent s r x = 0 := by
    have h := dich f.u.root
    rw [cent_zero _ _ hz] at h
    rcases h with h | h
    · rw [← h, smul_zero, zero_add] at sum
      exact ⟨h.symm, (smul_eq_zero_iff_right (s.rootMass_pos r).ne').mp sum⟩
    · rw [← h, smul_zero, add_zero] at sum
      exact ⟨(smul_eq_zero_iff_right hp.ne').mp sum, h.symm⟩
  exact zero_of_cent s x fun i => (dich i).elim (·.trans both.1) (·.trans both.2)

theorem position₂ (hc : Fintype.card κ = 2) (x : Config κ d)
    (hz : lever s f.u x = 0) (hx : redge f.i f.j x = 0) :
    x = 0 := by
  classical
  refine one_more s f x {f.i.root, f.j.root} (insert_nonempty ..)
    ((card_pair f.ij).trans hc.symm) (cent s f.j.root x) ?_ hz
  simp only [mem_insert, mem_singleton]
  rintro _ (rfl | rfl)
  · exact same_cent s f x hx
  · rfl

theorem position₃ (hc : Fintype.card κ = 3) (x : Config κ d)
    (hz : lever s f.u x = 0) (hx : redge f.i f.j x = 0) (hy : lever s f.j x = 0) :
    x = 0 := by
  classical
  refine one_more s f x {f.i.root, f.j.root, f.u.root} (insert_nonempty ..)
    ?_ 0 ?_ hz
  · obtain ⟨h₁, h₂⟩ := f.spare hc
    rw [card_insert_of_notMem, card_pair h₂, hc]
    simp [f.ij, h₁]
  · simp only [mem_insert, mem_singleton]
    rintro _ (rfl | rfl | rfl)
    · exact (same_cent s f x hx).trans (cent_zero _ _ hy)
    · exact cent_zero _ _ hy
    · exact cent_zero _ _ hz

/-! ## Velocity coordinate proofs -/

open Classical in
def rest : Finset (Site κ) := {f.i, f.j, f.l, f.u}ᶜ

theorem rest_card : Fintype.card κ = Fintype.card ↥f.rest + 2 := by
  classical
  have nt : f.i ∉ ({f.j, f.l, f.u} : Finset (Site κ)) := by
    simp [f.ij_ne, f.il, f.iu]
  have nt' : f.j ∉ ({f.l, f.u} : Finset (Site κ)) := by
    simp [f.jl, f.ju]
  have c : ({f.i, f.j, f.l, f.u} : Finset (Site κ)).card = 4 := by
    rw [card_insert_of_notMem nt, card_insert_of_notMem nt', card_pair f.lu]
  have le : 4 ≤ 2 + Fintype.card κ := by rw [← Site.card, ← c]; exact card_le_univ _
  rw [Fintype.card_coe, rest, card_compl, c, Site.card]; omega

def extras : Vel κ d →L[ℝ] Config ↥f.rest d :=
  ContinuousLinearMap.pi fun a => eVel s f.i a

/-- Holding extras and Q fixed at zero, all velocities relative to
`i` are zero except possibly at `j` and `u`. -/
theorem off (v : Vel κ d) (hf : extras s f v = 0) (hq : eVel s f.k f.l v = 0)
    (a : Site κ) (hj : a ≠ f.j) (hu : a ≠ f.u) : eVel s f.i a v = 0 := by
  classical
  have h (a) (hj : a ≠ f.j) (hu : a ≠ f.u) (hl : a ≠ f.l) :
      eVel s f.i a v = 0 := by
    by_cases hi : a = f.i
    · rw [hi, edge_step, sub_self]
    exact congrFun hf ⟨a, by simp [rest, hi, hj, hl, hu]⟩
  by_cases hl : a = f.l
  · rw [hl, ← via s f.i f.k, h f.k f.kj f.ku f.kl_ne, hq, add_zero]
  exact h a hj hu hl

theorem vel (v : Vel κ d) (hf : extras s f v = 0) (hq : eVel s f.k f.l v = 0)
    (hp : eVel s f.i f.j v = 0) (hr : eVel s f.i f.u v = 0) : v = 0 := by
  refine vel_zero s f.i v fun a => ?_
  by_cases hj : a = f.j
  · exact hj ▸ hp
  by_cases hu : a = f.u
  · exact hu ▸ hr
  exact off s f v hf hq a hj hu

theorem difference (x : Config κ d) (v w : Vel κ d)
    (hf : extras s f v = extras s f w) (hq : eVel s f.k f.l v = eVel s f.k f.l w) :
    s.rootJ x v.1 - s.rootJ x w.1 =
      wedge (lever s f.j x) (eVel s f.i f.j v - eVel s f.i f.j w) +
      wedge (lever s f.u x) (eVel s f.i f.u v - eVel s f.i f.u w) := by
  classical
  rw [rootJ_eq s f.i, rootJ_eq s f.i, ← sum_sub_distrib]
  simp only [← clm_sub]
  rw [← sum_subset (subset_univ ({f.j, f.u} : Finset (Site κ))), sum_pair f.ju]
  intro a _ ha
  simp only [mem_insert, mem_singleton, not_or] at ha
  rw [off s f (v - w) (by rw [clm_sub, hf, sub_self]) (by rw [clm_sub, hq, sub_self])
    a ha.1 ha.2, clm_zero]

end Frame

/-! ## Ultrapower coordinate changes -/

open Ul
variable [World] {g : Gauge (Ul ℝ)}

section
variable {E D : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup D] [NormedSpace ℝ D]

@[ultra] def act (f : E →L[ℝ] D) : Ul E → Ul D := std (fun x => f x)

theorem act_rule (f : E →L[ℝ] D) (x : Ul E) :
    Trop.Rule (un (act f x)) (un (act f x) ≼₀ un x) := by
  have h : un (act f x) ≤ std ‖f‖ * un x := by transfer; exact f.le_opNorm _
  change _ ≼₀ _
  trop [h]

theorem change [FiniteDimensional ℝ E] [FiniteDimensional ℝ D]
    (f : E →L[ℝ] D) (hd : finrank ℝ E = finrank ℝ D)
    (hk : ∀ x, f x = 0 → x = 0) {u : Set (Ul E)} :
    Change g u (act f) :=
  Change.linearMap hd f.toLinearMap ((injective_iff_map_eq_zero _).mpr hk)

end

namespace Frame
variable (f : Frame κ)

@[ultra] def X (x : Ul (Config κ d)) := act (redge f.i f.j) x
@[ultra] def T (x : Ul (Config κ d)) := act (redge f.k f.l) x
@[ultra] def Z (x : Ul (Config κ d)) := act (lever s f.u) x
@[ultra] def Y (x : Ul (Config κ d)) := act (lever s f.j) x

@[ultra] def P (v : Ul (Vel κ d)) := act (eVel s f.i f.j) v
@[ultra] def Q (v : Ul (Vel κ d)) := act (eVel s f.k f.l) v
@[ultra] def R (v : Ul (Vel κ d)) := act (eVel s f.i f.u) v
@[ultra] def F (v : Ul (Vel κ d)) := act (extras s f) v

/-- At fixed extras and Q, angular momentum depends on the other
two velocity coordinates with leverages Y and Z. -/
theorem angular (x : Ul (Config κ d)) (v w : Ul (Vel κ d))
    (hf : f.F s v = f.F s w) (hq : f.Q s v = f.Q s w) :
    s.urootJ x v.fst - s.urootJ x w.fst =
      uwedge (f.Y s x) (f.P s v - f.P s w) +
      uwedge (f.Z s x) (f.R s v - f.R s w) := by
  transfer [hf, hq]
  exact difference s f _ _ _

omit [World] in
theorem dim :
    finrank ℝ (Config κ d) = Fintype.card κ * finrank ℝ (V d) := by
  simp only [Config, finrank_pi_fintype, sum_const, card_univ, smul_eq_mul]

theorem pos₂ {u : Set (Ul (Config κ d))} (hc : Fintype.card κ = 2) :
    Change g u (fun x => pair (f.Z s x) (f.X x)) := by
  refine (change ((lever s f.u).prod (redge f.i f.j)) ?_ ?_).congr (by transfer; intro; rfl)
  · rw [finrank_prod, dim, hc, two_mul]
  · exact fun x hx => position₂ s f hc x (congrArg Prod.fst hx) (congrArg Prod.snd hx)

theorem pos₃ {u : Set (Ul (Config κ d))} (hc : Fintype.card κ = 3) :
    Change g u (fun x => pair (f.Z s x) (pair (f.X x) (f.Y s x))) := by
  refine (change ((lever s f.u).prod ((redge f.i f.j).prod (lever s f.j))) ?_ ?_).congr
    (by transfer; intro; rfl)
  · rw [finrank_prod, finrank_prod, dim, hc]; omega
  · exact fun x hx => position₃ s f hc x (congrArg Prod.fst hx)
      (congrArg (·.2.1) hx) (congrArg (·.2.2) hx)

theorem velocity {u : Set (Ul (Vel κ d))} :
    Change g u (fun v => pair (f.F s v) (pair (f.Q s v) (pair (f.P s v) (f.R s v)))) := by
  refine (change ((extras s f).prod ((eVel s f.k f.l).prod
    ((eVel s f.i f.j).prod (eVel s f.i f.u)))) ?_ ?_).congr (by transfer; intro; rfl)
  · rw [finrank_prod, finrank_prod, finrank_prod, finrank_prod, dim, dim, f.rest_card, add_mul]
    omega
  · exact fun v h => vel s f v (congrArg Prod.fst h) (congrArg (·.2.1) h)
      (congrArg (·.2.2.1) h) (congrArg (·.2.2.2) h)

end Frame
end OAI.MathematicalPhysics.NewtonianGravity.One.SC

namespace OAI.MathematicalPhysics.NewtonianGravity.One.SC.Frame

attribute [local trop_rule] act_rule

open Ul
open scoped Gauge FastEntropy

variable [World] {ι κ : Type} {d : ℕ} {m : Mass ι} {g : Gauge (Ul ℝ)} {L : Ul ℝ}

/-! ## Leverage -/

theorem exists_proj (z : Ul (V d)) :
    ∃ Ω : Ul (Biv d), un Ω ≤ 1 ∧ (d = 3 → un Ω = 1) ∧ uspin Ω z = 0 := by
  by_cases hd : d = 3
  · obtain ⟨Ω, h, eq⟩ := exists_omega z hd
    exact ⟨Ω, h.le, fun _ => h, eq⟩
  refine ⟨0, by trop, fun h => (hd h).elim, ?_⟩
  transfer
  rw [clm_zero]; rfl

/-- Angular functional annihilating wedges with z. Unit for d=3. -/
def proj (z : Ul (V d)) := (exists_proj z).choose

def gain (z x y : Ul (V d)) := 1 + |inn (uspin (proj z) x) y| / un x

def rate (z x y : Ul (V d)) :=
  un z ^ (d - 1) * un x ^ (d - 1) * gain z x y

theorem gain_lower (z x y : Ul (V d)) : 1 ≤ gain z x y :=
  le_add_of_nonneg_right (by trop)

theorem proj_spec (z : Ul (V d)) :
    un (proj z) ≤ 1 ∧ (d = 3 → un (proj z) = 1) ∧ uspin (proj z) z = 0 :=
  (exists_proj z).choose_spec

/-- Variation of root angular momentum allowed at unit scale. If P
varies only longitudinally by `p` and R varies arbitrarily by `r`, this
bounds the longitudinal increment with a leverage gain. -/
theorem charge_gain {z x y p r : Ul (V d)} {a : Axis d}
    (ha : a.Along x) (hp : un p ≼⟦g⟧ 1) (ht : a.tang p = 0)
    (he : un (uwedge y p + uwedge z r) ≼⟦g⟧ 1) :
    a.long p ≼⟦g⟧ 1 / gain z x y := by
  let Ω := proj z
  have e : un x * inn Ω (uwedge y p + uwedge z r) =
      -(a.long p * inn (uspin Ω x) y) := by
    have add (u v) : inn Ω (u + v) = inn Ω u + inn Ω v := by
      generalize Ω = b
      transfer; rw [inner_add_right]
    rw [add, inn_uwedge, inn_uwedge, show uspin Ω z = 0 from (proj_spec z).2.2]
    conv_lhs => rw [a.of_tang_zero ht]
    conv_rhs => rw [← ha.eq, spin_skew_ul, inn_comm]
    generalize Ω = b
    transfer
    rw [inner_zero_left, add_zero, real_inner_smul_right, real_inner_smul_right, mul_neg,
      neg_neg, mul_left_comm]
  utrop <gain> [hp, he, e, (proj_spec z).1]

/-! ## Position cost -/

section
variable {α : Type*} {D : Set α}

/-- Code Y, at fixed Z and X. We may assume the projection direction
`uspin (proj z) x` is nonzero thanks to the rate for X. -/
theorem charge_y (hL : 1 ≺⟦g⟧ L) (z x : Ul (V d))
    (h : un (uspin (proj z) x) ≠ 0)
    {y : α → Ul (V d)} (hy : ∀ i ∈ D, un (y i) ≼⟦g⟧ L) :
    Code g D y (fun i =>
      (log L * (gain z x (y i) * un x / un (uspin (proj z) x))) * L ^ (d - 1)) := by
  obtain ⟨a, ha⟩ := Axis.exists_along_of_ne (mt un_eq_zero.mpr h)
  refine Code.axis a ((Code.log_real hL 1 0 ?_ ?_).prod_of (Code.vnorm ?_))
  · intro i hi
    utrop <gain> [h, ha.inn_eq (y i)]
  · intro i hi j hj
    utrop <gain> [hy i hi, hL, (proj_spec z).1]
  · intro i hi; trop [hy i hi]

/-- Positional accounting for six bodies. Peel Z (radial), then X
(radial + lever arm to Z-axis), then Y. -/
theorem charge_xyz (hL : 1 ≺⟦g⟧ L) {z x y : α → Ul (V d)} (hd : d = 3)
    (hz : ∀ i ∈ D, un (z i) ≼⟦g⟧ L)
    (hx : ∀ i ∈ D, un (x i) ≼⟦g⟧ L)
    (hy : ∀ i ∈ D, un (y i) ≼⟦g⟧ L) :
    Code g D (fun i => pair (z i) (pair (x i) (y i)))
      (fun i => L ^ 4 * log L * rate (z i) (x i) (y i)) := by
  refine (Code.vradial (by omega) hz).peel fun a _ az => ?_
  have code := Code.radial_lever (.inr hd) ((proj_spec (z a)).2.1 hd) 0 hx
  simp only [sub_zero] at code
  refine (code.subset (fun _ hi => hi.1)).peel fun b _ bx => ?_
  refine (charge_y hL (z a) (x b) (by trop [bx]) (fun i hi => hy i hi.1.1)).mono ?_
  intro i hi
  rw [hi.2, hi.1.2]
  unfold rate
  rw [show d - 1 = 2 by omega] at az ⊢
  rw [show d - 2 = 1 by omega] at bx ⊢
  trop [az, bx]

end

variable [Fintype κ] (s : Sites m κ) (f : Frame κ)

def allowance (κ : Type) [Fintype κ] (L : Ul ℝ) :=
  if Fintype.card κ = 2 then L ^ 2 else L ^ 4 * log L

def price (x : Ul (Config κ d)) := rate (f.Z s x) (f.X x) (f.Y s x)

theorem position (hd : 0 < d)
    (hc : Fintype.card κ = 2 ∨ Fintype.card κ = 3 ∧ d = 3)
    (hL : 1 ≺⟦g⟧ L) {D : Set (Ul (Config κ d))} (h : ∀ x ∈ D, un x ≼⟦g⟧ L) :
    Code g D id (fun x => allowance κ L * f.price s x) := by
  have hz (x) (hx : x ∈ D) : un (f.Z s x) ≼⟦g⟧ L := by utrop <Z> [h x hx]
  have hx (x) (hx : x ∈ D) : un (f.X x) ≼⟦g⟧ L := by utrop <X> [h x hx]
  have hy (x) (hx : x ∈ D) : un (f.Y s x) ≼⟦g⟧ L := by utrop <Y> [h x hx]
  rcases hc with hc | ⟨hc, h₃⟩
  · rw [allowance, ite_eq_left hc]
    refine Code.change (f.pos₂ s hc) (((Code.vradial hd hz).prod_of
      (Code.vradial hd hx)).mono fun x _ => ?_)
    utrop <price, rate> [gain_lower (f.Z s x) (f.X x) (f.Y s x)]
  · rw [allowance, ite_eq_right (by omega)]
    exact Code.change (f.pos₃ s hc) (charge_xyz hL h₃ hz hx hy)

/-! ## Velocity cost -/

/-- Transverse speed. -/
@[ultra] def width (x v : Ul (V d)) := un (uwedge x v) / un x

theorem width_eq {x : Ul (V d)} {a : Axis d} (ha : a.Along x) (hx : un x ≠ 0)
    (p : Ul (V d)) : width x p = un (a.tang p) := by
  rw [width, ha.norm_wedge, mul_div_cancel_left₀ _ hx]

section
variable {α : Type*} {D : Set α} {p q r : α → Ul (V d)}

theorem charge_q (hL : 1 ≺⟦g⟧ L) (t : Ul (V d)) (ht : un t ≠ 0)
    (hq : ∀ i ∈ D, un (q i) ≼⟦g⟧ 1) :
    Code g D q (fun i => 1 * (log L * (width t (q i) + |L|⁻¹) ^ (d - 1))) := by
  obtain ⟨a, ha⟩ := Axis.exists_along_of_ne (mt un_eq_zero.mpr ht)
  simp only [width_eq ha ht]
  refine Code.axis a ((Code.real ?_).prod_of (Code.vlog_ball hL 1 0 ?_ ?_))
  · exact fun i hi => by trop [hq i hi]
  · intro i _; rw [sub_zero]; trop
  · intro i hi j _
    trop [hq i hi, hL]

/-- At fixed Q and extras. Given small width for P, charge transverse
P, then longitudinal P with leverage gain; finally R. -/
theorem charge_pr (z x y : Ul (V d)) (hx : un x ≠ 0) (hz : un z ≠ 0)
    {w : Ul ℝ} (hp : ∀ i ∈ D, un (p i) ≼⟦g⟧ 1) (hr : ∀ i ∈ D, un (r i) ≼⟦g⟧ 1)
    (hw : ∀ i ∈ D, width x (p i) ≼⟦g⟧ 1 / (un x * w))
    (hang : ∀ i ∈ D, ∀ j ∈ D, un (uwedge y (p i - p j) + uwedge z (r i - r j)) ≼⟦g⟧ 1) :
    Code g D (fun i => pair (p i) (r i)) (fun _ => 1 / (rate z x y * w ^ (d - 1))) := by
  have cp : Code g D p (fun _ => (1 / (un x * w)) ^ (d - 1) * (1 / gain z x y)) := by
    obtain ⟨a, ha⟩ := Axis.exists_along_of_ne (mt un_eq_zero.mpr hx)
    simp only [width_eq ha hx] at hw
    refine Code.axis a ((Code.vnorm hw).prod (fun _ _ => Code.real_diam ?_)).swap
    rintro i ⟨hi, e⟩ j ⟨hj, e'⟩
    rw [← a.long_sub]
    exact charge_gain ha (by trop [hp i hi, hp j hj])
      (by rw [a.tang_sub, e, e', sub_self]) (hang i hi j hj)
  refine (cp.prod (σ := fun _ => 1 * (1 / un z) ^ (d - 1)) ?_).mono ?_
  · intro _ _
    refine Code.wedge (mt un_eq_zero.mpr hz)
      (fun i hi j hj => by trop [hr i hi.1, hr j hj.1]) ?_
    rintro i ⟨hi, e⟩ j ⟨hj, e'⟩
    have he := hang i hi j hj
    rw [e, e', sub_self] at he
    trop [he]
  · intro _ _
    rw [div_pow, mul_pow, div_pow, one_pow]
    utrop <rate>

/-- Velocity accounting at fixed extras. The rate for Q charges its
own width; truncate at 1/L since smaller widths buy no more freedom for P
(the first edge length is at most order L). -/
theorem charge_qpr (hL : 1 ≺⟦g⟧ L)
    (z x y t : Ul (V d)) (hx : un x ≠ 0) (hz : un z ≠ 0) (ht : un t ≠ 0)
    (hb : un x ≼⟦g⟧ L)
    (hp : ∀ i ∈ D, un (p i) ≼⟦g⟧ 1) (hq : ∀ i ∈ D, un (q i) ≼⟦g⟧ 1)
    (hr : ∀ i ∈ D, un (r i) ≼⟦g⟧ 1)
    (hw : ∀ i ∈ D, un x * width x (p i) * width t (q i) ≼⟦g⟧ 1)
    (hang : ∀ i ∈ D, ∀ j ∈ D, q i = q j →
      un (uwedge y (p i - p j) + uwedge z (r i - r j)) ≼⟦g⟧ 1) :
    Code g D (fun i => pair (q i) (pair (p i) (r i))) (fun _ => log L / rate z x y) := by
  refine (charge_q hL t ht hq).peel fun a _ nz => ?_
  refine (charge_pr z x y hx hz (w := width t (q a) + |L|⁻¹)
    (fun i hi => hp i hi.1) (fun i hi => hr i hi.1) ?_ ?_).mono ?_
  · intro i hi
    rw [← hi.2]
    utrop <width> [hb, hx, hL, hp i hi.1, hw i hi.1]
  · exact fun i hi j hj => hang i hi.1 j hj.1 (hi.2.trans hj.2.symm)
  · intro i hi
    rw [hi.2]
    trop [nz]

end

/-! ## Cost of a failed test -/

@[ultra] def score (x : Ul (Config κ d)) (v : Ul (Vel κ d)) :=
  un (f.X x) * width (f.X x) (f.P s v) * width (f.T x) (f.Q s v)

/-- Failure of this frame test on a packet. -/
structure Bad (g : Gauge (Ul ℝ)) (L : Ul ℝ) (j : Ul (Biv d))
    (x : Ul (Config κ d)) (v : Ul (Vel κ d)) : Prop where
  pos : un x ≼⟦g⟧ L
  vel : un v ≼⟦g⟧ 1
  ang : un (s.urootJ x v.fst - j) ≼⟦g⟧ 1
  first : un (f.X x) ≠ 0
  second : un (f.T x) ≠ 0
  small : f.score s x v ≼⟦g⟧ 1

variable {j : Ul (Biv d)}

theorem fiber (hd : 2 ≤ d) (hL : 1 ≺⟦g⟧ L) (x : Ul (Config κ d))
    (hx : f.price s x ≠ 0)
    {D : Set (Ul (Vel κ d))} (h : ∀ v ∈ D, f.Bad s g L j x v) :
    Cost g D (log L / f.price s x) := by
  apply Code.cost_id
  refine Code.change (f.velocity s) ?_
  have hf : Code g D (f.F s) (fun _ => 1) :=
    Code.unit fun v hv => by utrop <F> [(h v hv).vel]
  refine hf.peel fun a ha _ => ?_
  have hz : un (f.Z s x) ≠ 0 := by
    intro he
    rw [price, rate, he, zero_pow (by omega), zero_mul, zero_mul] at hx
    exact hx rfl
  rw [div_one]
  refine charge_qpr hL (f.Z s x) (f.X x) (f.Y s x) (f.T x)
    (h a ha).first hz (h a ha).second
    (by utrop <X> [(h a ha).pos])
    (fun v hv => by utrop <P> [(h v hv.1).vel])
    (fun v hv => by utrop <Q> [(h v hv.1).vel])
    (fun v hv => by utrop <R> [(h v hv.1).vel])
    (fun v hv => (h v hv.1).small) ?_
  intro v hv w hw hq
  simp only [id_eq]
  rw [← f.angular s x v w (hv.2.trans hw.2.symm) hq]
  vtrop [(h v hv.1).ang, (h w hw.1).ang]

/-- Pack the position and velocity bounds together. -/
theorem total (hd : 2 ≤ d) (hc : Fintype.card κ = 2 ∨ Fintype.card κ = 3 ∧ d = 3)
    (hL : 1 ≺⟦g⟧ L)
    {D : Set (Ul (Packet κ d))} (h : ∀ p ∈ D, f.Bad s g L j p.fst p.snd) :
    Cost g D (allowance κ L * log L) := by
  refine Cost.peel (f.position s (by omega) hc hL
    (Set.forall_mem_image.mpr fun p hp => (h p hp).pos)) fun x _ hx => ?_
  have hn : allowance κ L ≠ 0 := by trop [hx]
  rw [mul_div_mul_left _ _ hn]
  refine f.fiber s hd hL x (by trop [hx]) (j := j) fun v hv => ?_
  simpa only [fst_pair, snd_pair] using h (pair x v) hv

theorem impossible [Fintype ι]
    (hd : 2 ≤ d) (hc : Fintype.card κ = 2 ∨ Fintype.card κ = 3 ∧ d = 3)
    {B : Ul ℝ} (b : Budget (Fintype.card ι) g L B) (C : Cloud (Packet κ d))
    (hm : B ≼⟦g⟧ C.mass)
    (h : ∀ p ∈ C.set, f.Bad s g L j p.fst p.snd) : False := by
  have upper := f.total s hd hc b.large h C (Set.Subset.refl _)
  unfold allowance at upper
  rw [s.card] at b
  split at upper
  · trop [b.five (by omega), hm, upper]
  · trop [b.six (by omega), hm, upper]

end OAI.MathematicalPhysics.NewtonianGravity.One.SC.Frame

namespace OAI.MathematicalPhysics.NewtonianGravity.One.SC
open Ul Site Sites
open scoped Gauge

variable {κ : Type} [Fintype κ]

/-! ## Which edge comparisons are tested? -/

open Finset

theorem avoid {α : Type} [Fintype α] (a b c : α)
    (h : 3 < Fintype.card α) :
    ∃ u, a ≠ u ∧ b ≠ u ∧ c ≠ u := by
  classical
  have lt : ({a, b, c} : Finset α).card < Fintype.card α :=
    lt_of_le_of_lt card_le_three h
  rw [← card_univ] at lt
  obtain ⟨u, _, hu⟩ := exists_mem_notMem_of_card_lt_card lt
  simp only [mem_insert, mem_singleton, not_or] at hu
  exact ⟨u, Ne.symm hu.1, Ne.symm hu.2.1, Ne.symm hu.2.2⟩

omit [Fintype κ] in
theorem onto (r : Option κ) : ∃ i : Site κ, i.root = r := by
  cases r with
  | none => exact ⟨A, rfl⟩
  | some k => exact ⟨out k, rfl⟩

variable {i j k : Site κ}

theorem third (hc : 2 ≤ Fintype.card κ) (h : i.root ≠ j.root) :
    ∃ l : Site κ, i.root ≠ l.root ∧ j.root ≠ l.root := by
  classical
  have lt : ({i.root, j.root} : Finset _).card < (univ : Finset (Option κ)).card := by
    rw [card_pair h, card_univ, Fintype.card_option]; omega
  obtain ⟨r, _, hr⟩ := exists_mem_notMem_of_card_lt_card lt
  obtain ⟨l, rfl⟩ := onto r
  simp only [mem_insert, mem_singleton, not_or] at hr
  exact ⟨l, Ne.symm hr.1, Ne.symm hr.2⟩

omit [Fintype κ] in
theorem different (h : i.root ≠ j.root) : i ≠ j := mt (congrArg _) h

omit [Fintype κ] in
theorem twin (h : k.root = none) : ∃ u : Site κ, k ≠ u ∧ u.root = k.root := by
  cases k using Site.cases
  · exact ⟨B, A_ne_B, rfl⟩
  · exact ⟨A, B_ne_A, rfl⟩
  · cases h

theorem spare (hc : 2 ≤ Fintype.card κ) (i j l : Site κ) :
    ∃ u : Site κ, i ≠ u ∧ j ≠ u ∧ l ≠ u ∧
      (Fintype.card κ = 3 → i.root ≠ u.root ∧ j.root ≠ u.root) := by
  by_cases h : Fintype.card κ = 3
  · obtain ⟨r, hi, hj, hl⟩ := avoid i.root j.root l.root
      (by rw [Fintype.card_option, h]; decide)
    obtain ⟨u, rfl⟩ := onto r
    exact ⟨u, different hi, different hj, different hl, fun _ => ⟨hi, hj⟩⟩
  · obtain ⟨u, hi, hj, hl⟩ := avoid i j l (by rw [Site.card]; omega)
    exact ⟨u, hi, hj, hl, fun e => (h e).elim⟩

section
variable [World] {g : Gauge (Ul ℝ)}

theorem tests (hc : 2 ≤ Fintype.card κ)
    (r w : Site κ → Site κ → Ul ℝ)
    (rr : ∀ ⦃i k : Site κ⦄, i.root = k.root → ∀ j, r i j = r k j)
    (rs : ∀ i j, r i j = r j i)
    (ws : ∀ i j, w i j = w j i) (wb : ∀ i j, w i j ≼⟦g⟧ 1)
    (test : ∀ f : Frame κ, 1 ≺⟦g⟧ r f.i f.j * w f.i f.j * w f.k f.l) :
    Tests g r w := by
  have pair {i j l : Site κ} (ij : i.root ≠ j.root) (il : i.root ≠ l.root) (jl : j ≠ l) :
      1 ≺⟦g⟧ r i j * w i j * w i l := by
    obtain ⟨u, hi, hj, hl, hs⟩ := spare hc i j l
    exact test ⟨i, j, i, l, u, ij, il, different il, jl, different ij, hi, hj, hi, hl, hs⟩
  have large {i j : Site κ} (ij : i.root ≠ j.root) :
      1 ≺⟦g⟧ r i j * w i j := by
    obtain ⟨l, il, jl⟩ := third hc ij
    trop [pair ij il (different jl), wb i l]
  have common {i j k l : Site κ} (ij : i.root ≠ j.root)
      (kl : k.root ≠ l.root) (ik : i.root = k.root) :
      1 ≺⟦g⟧ r i j * w k l := by
    rw [rr ik]
    rw [ik] at ij
    by_cases jl : j = l
    · rw [jl]; exact large kl
    trop [pair ij kl jl, wb k j]
  refine ⟨@large, @pair, fun i j k l ij kl hk => ?_⟩
  by_cases ik : i.root = k.root
  · exact common ij kl ik
  by_cases jk : j.root = k.root
  · rw [rs]; exact common ij.symm kl jk
  by_cases il : i.root = l.root
  · rw [ws]; exact common ij kl.symm il
  by_cases jl : j.root = l.root
  · rw [rs, ws]; exact common ij.symm kl.symm jl
  obtain ⟨u, ku, e⟩ := twin hk
  have iu : i.root ≠ u.root := by rwa [e]
  have ju : j.root ≠ u.root := by rwa [e]
  have lu : u.root ≠ l.root := by rwa [e]
  have score : 1 ≺⟦g⟧ r i j * w i j * w k l :=
    test ⟨i, j, k, l, u, ij, kl, different il, different jl, (different jk).symm,
      different iu, different ju, ku, (different lu).symm, fun _ => ⟨iu, ju⟩⟩
  trop [score, wb i j]

end

/-! ## Applying the tests -/

variable {ι : Type} {m : Mass ι} {d : ℕ}

section

variable [World] {g : Gauge (Ul ℝ)} {s : Sites m κ}
    {q v : Ul (Config ι d)} {x : Ul (Config κ d)}

theorem width_swap (r w : Ul (V d)) : Frame.width (-r) (-w) = Frame.width r w := by
  transfer
  rw [clm_neg, clm_neg, neg_apply, neg_neg, norm_neg]

theorem vel_edge (s : Sites m κ) (v : Ul (Config ι d)) (i j) :
    act (eVel s i j) (pair (s.uX v) (s.uY v)) = s.uedge i j v := by
  rw [s.uedge_lift]
  transfer
  rfl

theorem pass (hc : 2 ≤ Fintype.card κ) (cut : s.Cut g q v)
    (test : ∀ f : Frame κ,
      1 ≺⟦g⟧ f.score s x (pair (s.uX v) (s.uY v))) :
    Pass g x (fun i j => s.uedge i j v) := by
  apply tests hc _ (fun i j => Frame.width (uredge i j x) (s.uedge i j v))
  · intro i k e j
    transfer; rw [redge_eq, redge_eq, e]
  · intro i j
    rw [uredge_swap x j i, un_neg]
  · intro i j
    rw [uredge_swap x j i, s.uedge_swap v j i, width_swap]
  · intro i j
    utrop <Frame.width, uedge> [cut.vel i, cut.vel j]
  · intro f
    have h := test f
    rw [Frame.score, Frame.P, Frame.Q, vel_edge, vel_edge] at h
    exact h

theorem pos_bound (hc : 2 ≤ Fintype.card κ)
    {L : Ul ℝ} (h : ∀ i j : Site κ, i.root ≠ j.root → un (uredge i j x) ≼⟦g⟧ L) :
    un x ≼⟦g⟧ L := by
  have : Nonempty κ := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨k, e⟩ := exists_un_at x
  have eq : uredge A (out k) x = x.at k := by
    transfer; exact sub_zero _
  rw [e, ← eq]
  exact h _ _ nofun

end

/-! ## The failing-score probe -/

open Filter Topology

variable (s : Sites m κ) (f : Frame κ)

/-- Probe for a small product in this frame. -/
def probe (L : ℝ) : Probe (Packet κ d) where
  hit h := {p |
    let x := redge f.i f.j p.1
    let t := redge f.k f.l p.1
    0 < ‖x‖ ∧ 0 < ‖t‖ ∧ ‖p.1‖ / L < h ∧
      ‖x‖ * (‖wedge x (eVel s f.i f.j p.2)‖ / ‖x‖) *
        (‖wedge t (eVel s f.k f.l p.2)‖ / ‖t‖) < h}
  mono := by
    rintro _ _ le _ ⟨a, b, c, d⟩
    exact ⟨a, b, c.trans_le le, d.trans_le le⟩
  isOpen h := by
    rw [isOpen_iff_mem_nhds]
    rintro p ⟨a, b, c, d⟩
    have c1 := continuous_fst.continuousAt (x := p)
    have c2 := continuous_snd.continuousAt (x := p)
    have cx := (redge f.i f.j).continuous.continuousAt.comp c1
    have ct := (redge f.k f.l).continuous.continuousAt.comp c1
    have cp := (eVel s f.i f.j).continuous.continuousAt.comp c2
    have cq := (eVel s f.k f.l).continuous.continuousAt.comp c2
    have cw1 := ((wedge.continuous.continuousAt.comp cx).clm_apply cp).norm.div cx.norm a.ne'
    have cw2 := ((wedge.continuous.continuousAt.comp ct).clm_apply cq).norm.div ct.norm b.ne'
    exact (continuousAt_const.eventually_lt cx.norm a).and <|
      (continuousAt_const.eventually_lt ct.norm b).and <|
      ((c1.norm.div_const L).eventually_lt continuousAt_const c).and <|
      ((cx.norm.mul cw1).mul cw2).eventually_lt continuousAt_const d

public instance : Finite (Frame κ) := Finite.of_injective
  (fun f => (f.i, f.j, f.k, f.l, f.u)) (by
    rintro ⟨⟩ ⟨⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
    rfl)

section

variable [World] {g : Gauge (Ul ℝ)} {L h : Ul ℝ}

theorem hit {p : Ul (Packet κ d)} :
    p ∈ Probe.uhit (std (probe s f) L) h ↔
      0 < un (f.X p.fst) ∧ 0 < un (f.T p.fst) ∧ un p.fst / L < h ∧ f.score s p.fst p.snd < h := by
  transfer; rfl

variable {s} {p : Ul (Packet κ d)}

theorem small_hit (hc : 2 ≤ Fintype.card κ)
    (hr : ∀ i j : Site κ, i.root ≠ j.root →
      1 ≺⟦g⟧ un (uredge i j p.fst) ∧ un (uredge i j p.fst) ≼⟦g⟧ L)
    (h : f.score s p.fst p.snd ≼⟦g⟧ 1) :
    ∃ h, h ≼⟦g⟧ 1 ∧ p ∈ Probe.uhit (std (probe s f) L) h := by
  have bound := pos_bound hc (fun i j hij => (hr i j hij).2)
  have hx : 1 ≺⟦g⟧ un (f.X p.fst) := (hr _ _ f.ij).1
  have ht : 1 ≺⟦g⟧ un (f.T p.fst) := (hr _ _ f.kl).1
  exact ⟨max (un p.fst / L) (f.score s p.fst p.snd) + 1, by trop [bound, h],
    (hit s f).mpr ⟨by trop [hx], by trop [ht],
      lt_of_le_of_lt (le_max_left ..) (lt_add_one _),
      lt_of_le_of_lt (le_max_right ..) (lt_add_one _)⟩⟩

theorem bad (hL : 0 < L) (hh : h ≼⟦g⟧ 1) {j : Ul (Biv d)}
    (hp : s.Regular g j p ∧ p ∈ Probe.uhit (std (probe s f) L) h) :
    f.Bad s g L j p.fst p.snd := by
  obtain ⟨hx, ht, hb, hs⟩ := (hit s f).mp hp.2
  exact ⟨by trop [hb, hL, hh], by rw [un_prod]; trop [hp.1.vel, hp.1.speed],
    hp.1.ang, hx.ne', ht.ne', by utrop <Frame.score, Frame.width> [hs, hh]⟩

end

/-! ## Assembly -/

variable [Fintype ι] {s}

/-- Packet targets lifted to phase-dummy gate probes. -/
public def edgeProbe (i : Sites m κ × Frame κ × Site κ × Site κ) (L : ℝ) :
    Probe (Phase ι d × ℝ) :=
  i.1.gate i.2.2.1 i.2.2.2 (probe i.1 i.2.1 L)

/-- At paid cuts with large but controlled root lengths, the packet
passes edge tests. The finite family of probes has one parameter, the
maximum length scale L; all the needed tests are built in. -/
public theorem pass_of_paid [World]
    {g : Gauge (Ul ℝ)} {L B u : Ul ℝ} {z : Ul (Phase ι d)}
    (hd : d = 2 ∨ d = 3) (hc : Fintype.card κ = 2 ∨ Fintype.card κ = 3 ∧ d = 3)
    (b : Budget (Fintype.card ι) g L B)
    (pay : ∀ i, Paid m B (std (edgeProbe (m := m) (κ := κ) i) L) z u)
    (he : m.uH z ≼⟦g⟧ 1)
    (cut : s.Cut g z.fst z.snd)
    (hu : s.uclock z.fst z.snd * u ≼⟦g⟧ 1)
    (hr : ∀ i k : Site κ, i.root ≠ k.root →
      let r := un (uredge i k (s.uretro z.fst z.snd))
      1 ≺⟦g⟧ r ∧ r ≼⟦g⟧ L) :
    Pass g (s.uretro z.fst z.snd) (fun i k => s.uedge i k z.snd) := by
  have hc2 : 2 ≤ Fintype.card κ := by omega
  refine pass hc2 cut fun f => ?_
  let p := s.upacket z.fst z.snd
  have pf : p.fst = s.uretro z.fst z.snd := fst_pair ..
  rw [← pf] at hr ⊢
  rw [← show p.snd = _ from snd_pair ..]
  by_contra fail
  obtain ⟨h, hh, hit⟩ := small_hit f hc2 hr (s := s) (by trop [fail])
  have paid (i k) :
      Paid m B (std (s.gate i k) (std (probe s f) L)) z u := by
    have e : std (s.gate i k) (std (probe s f) L) =
        std (edgeProbe (d := d) (s, f, i, k)) L := by transfer; rfl
    rw [e]
    exact pay (s, f, i, k)
  obtain ⟨_, hh', C, hm, hc'⟩ := cut.pay hd paid he hu hh hit
  exact f.impossible s (by omega) hc b C hm (fun p hp => bad f b.pos hh' (hc' p hp))

end OAI.MathematicalPhysics.NewtonianGravity.One.SC
