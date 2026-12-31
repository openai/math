module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal.Hierarchy
public import OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal.Certificate
import OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal.FinOrder.Visit
import OAI.MathematicalPhysics.NewtonianGravity.Est
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal
open Set Filter FinOrder
open scoped Topology

set_option maxSynthPendingDepth 3

variable {d : ℕ} {m : Machine d}

variable {x : PC d} {K L M : ℝ}
local notation "Aut" d:arg => PC d ≃ PC d

section
open scoped FastNormed Two.Fast

namespace Tame

variable {f g : Aut d}

theorem mono (h : Tame x K f) (le : K ≤ L) : Tame x L f :=
  ⟨h.regular, h.regular_symm, h.bound.trans le, h.bound_symm.trans le⟩

theorem refl (x : PC d) : Tame x 1 (.refl _) := by
  have h : ‖fderiv ℝ id x‖ ≤ 1 := by rw [fderiv_id]; exact ContinuousLinearMap.norm_id_le
  exact ⟨contDiffAt_id, contDiffAt_id, h, h⟩

theorem symm (h : Tame x K f) : Tame (f x) K f.symm :=
  ⟨h.regular_symm, by rw [Equiv.symm_apply_apply]; exact h.regular, h.bound_symm,
    by rw [Equiv.symm_apply_apply]; exact h.bound⟩

theorem trans_bound (h : Tame x K f) (k : Tame (f x) L g) :
    ContDiffAt ℝ 1 (f.trans g) x ∧ ‖fderiv ℝ (f.trans g) x‖ ≤ K * L := by
  refine ⟨k.regular.comp x h.regular, ?_⟩
  rw [Equiv.coe_trans, fderiv_comp _ (k.regular.differentiableAt one_ne_zero)
    (h.regular.differentiableAt one_ne_zero), mul_comm]
  exact (ContinuousLinearMap.opNorm_comp_le ..).trans
    (mul_le_mul k.bound h.bound (norm_nonneg _) ((norm_nonneg _).trans k.bound))

theorem trans (h : Tame x K f) (k : Tame (f x) L g) : Tame x (K*L) (f.trans g) := by
  have fh : Tame (g.symm (g (f x))) K f.symm := by
    rw [Equiv.symm_apply_apply]
    exact h.symm
  have sk := k.symm.trans_bound fh
  rw [mul_comm] at sk
  exact ⟨(h.trans_bound k).1, sk.1, (h.trans_bound k).2, sk.2⟩

end Tame

/-! ## Controlling prefixes of routes -/

variable {T : Table m}

theorem cursor_append (T : Table m) (f : Aut d) (l u : List m.Edge) :
    cursor T f (l ++ u) = (cursor T f l).trans (run T.act u) := by
  rw [cursor, run_append]; rfl

namespace Route

/-- We will propagate this invariant at each expansion. -/
structure Carries (r : Route m) (T : Table m) (x : PC d) (K : ℝ) : Prop
    extends r.Valid T x where
  access (u : List m.Edge) : u <+: r.path → Tame x K (cursor T r.enter u)

namespace Carries

variable {r : Route m}

theorem fast (h : r.Carries T x K) (le : 1 ≤ K) (sq : K^2 ≤ L)
    (len : r.path.length ≤ L) : r.Fast T x L := by
  have ge : K ≤ L := (le_self_pow₀ le (by decide : (2 : ℕ) ≠ 0)).trans sq
  refine ⟨h.toValid, len, fun u hu => (h.access u hu).mono ge, ?_⟩
  intro u v hv
  have a := h.access u ((List.prefix_append ..).trans hv)
  have b := h.access _ hv
  rw [cursor_append] at b
  rw [pow_two] at sq
  have c := (a.symm.trans (g := (cursor T r.enter u).trans (run T.act v))
    (L := K) (by rw [Equiv.symm_apply_apply]; exact b)).mono sq
  rw [← Equiv.trans_assoc, Equiv.symm_trans_self] at c
  exact c

theorem enter (h : r.Carries T x K) : Tame x K r.enter :=
  h.access [] List.nil_prefix

theorem leave (h : r.Carries T x K) : Tame x K r.leave := by
  rw [← h.endpoint]
  exact h.access _ (List.prefix_refl _)

-- precompose by change of frame
theorem pre {g : Aut d} (h : r.Carries T (g x) L) (hg : Tame x K g) :
    Carries ⟨r.src, g.trans r.enter, r.path, r.tgt, g.trans r.leave⟩ T x (K*L) where
  trail := h.trail
  endpoint := congrArg (fun a => g.trans a) h.endpoint
  reads _ _ hv := h.reads _ _ hv
  exit := h.exit
  access _ hu := hg.trans (h.access _ hu)

variable {p q t : m.Phase} {f g i : Aut d} {l v : List m.Edge} {e : m.Edge}

theorem nil_iff :
    Carries ⟨p, f, [], q, g⟩ T x K ↔ p = q ∧ f = g ∧ g x ∈ m.disk ∧ Tame x K f := by
  refine ⟨fun h => ⟨h.trail, h.endpoint, h.exit, h.enter⟩, ?_⟩
  rintro ⟨rfl, rfl, ex, h⟩
  refine ⟨⟨rfl, rfl, ?_, ex⟩, ?_⟩
  · simp
  · intro u hu
    rw [List.prefix_nil.mp hu]
    exact h

theorem cons_iff :
    Carries ⟨p, f, e::l, q, g⟩ T x K ↔
      p = e.src ∧ f x ∈ e.K ∧ Tame x K f ∧
      Carries ⟨e.tgt, f.trans (T.act e), l, q, g⟩ T x K := by
  constructor
  · intro h
    have ⟨p_eq, tr⟩ := h.trail
    refine ⟨p_eq, h.reads [] e ⟨l, rfl⟩, h.enter,
      ⟨tr, h.endpoint, ?_, h.exit⟩, ?_⟩
    · rintro u a ⟨w, ew⟩
      exact h.reads (e::u) a ⟨w, congrArg (e :: ·) ew⟩
    · rintro u ⟨w, ew⟩
      exact h.access (e::u) ⟨w, congrArg (e :: ·) ew⟩
  · rintro ⟨rfl, hx, hf, h⟩
    refine ⟨⟨⟨rfl, h.trail⟩, h.endpoint, ?_, h.exit⟩, ?_⟩
    · rintro (_|⟨a, u⟩) b hb
      · obtain ⟨rfl, _⟩ := List.cons_prefix_cons.mp hb
        exact hx
      obtain ⟨rfl, hb'⟩ := List.cons_prefix_cons.mp hb
      exact h.reads u b hb'
    · rintro (_|⟨a, u⟩) hu
      · exact hf
      obtain ⟨rfl, hu'⟩ := List.cons_prefix_cons.mp hu
      exact h.access u hu'

theorem append (h : Carries ⟨p, f, l, q, g⟩ T x K) (k : Carries ⟨q, g, v, t, i⟩ T x K) :
    Carries ⟨p, f, l++v, t, i⟩ T x K := by
  induction l generalizing p f with
  | nil =>
    obtain ⟨rfl, rfl, -⟩ := nil_iff.mp h
    exact k
  | cons e l ih =>
    obtain ⟨a, b, c, d⟩ := cons_iff.mp h
    exact cons_iff.mpr ⟨a, b, c, ih d⟩

-- establish Carries from estimates at each step
theorem of_valid (h : r.Valid T x) (ident : r.enter = Equiv.refl _)
    (act : ∀ (e : m.Edge) (x), x ∈ e.K → Tame x L (T.act e)) (hL : 1 ≤ L)
    (hk : L ^ r.path.length ≤ K) : r.Carries T x K := by
  refine ⟨h, fun u hu => ?_⟩
  have hk' : L ^ u.length ≤ K := (pow_le_pow_right₀ hL hu.length_le).trans hk
  refine Tame.mono ?_ hk'
  clear hk'
  induction u using List.reverseRecOn with
  | nil =>
    rw [List.length_nil, pow_zero, ident]
    exact Tame.refl x
  | append_singleton u e ih =>
    rw [cursor_append, List.length_append, List.length_singleton, pow_succ]
    exact (ih ((List.prefix_append ..).trans hu)).trans (act e _ (h.reads _ _ hu))

-- likewise, given control before every read on a nonempty path
theorem of_reads (tr : m.Trail p l q) (pos : 0 < l.length) (ep : cursor T f l = g)
    (read : ∀ u (e : m.Edge), u ++ [e] <+: l →
      cursor T f u x ∈ e.K ∧ Tame x L (cursor T f u))
    (act : ∀ (e : m.Edge) (x), x ∈ e.K → Tame x L (T.act e))
    (inside : ∀ e, MapsTo (T.act e) e.K (interior m.disk))
    (ge : L ≤ K) (sq : L*L ≤ K) : Carries ⟨p, f, l, q, g⟩ T x K := by
  subst g
  have next (u : List m.Edge) (hp : 0 < u.length) (hu : u <+: l) :
      cursor T f u x ∈ m.disk ∧ Tame x K (cursor T f u) := by
    cases u using List.reverseRecOn with
    | nil => simp at hp
    | append_singleton u e =>
      have ⟨hx, h⟩ := read u e hu
      rw [cursor_append]
      exact ⟨interior_subset (inside e hx), (h.trans (act e _ hx)).mono sq⟩
  refine ⟨⟨tr, rfl, fun u e hu => (read u e hu).1, (next l pos (List.prefix_refl _)).1⟩, ?_⟩
  rintro (_|⟨e, u⟩) hu
  · cases l with
    | nil => simp at pos
    | cons e l => exact (read [] e ⟨l, rfl⟩).2.mono ge
  exact (next _ (by simp) hu).2

end Carries
end Route

/-! ## Cost reduction to local estimates -/

namespace Scheme

open Route

/-- Economical at one substitution step. -/
structure Economy (s : Scheme m) (a : Door d) (M : ℝ) (T : Table m) : Prop where
  radix : 2 ≤ M
  sub_length (e) : (s.sub e).length ≤ M
  link_length (b) : (s.linkPath b).length ≤ M
  act (e : m.Edge) (x : PC d) : x ∈ e.K → Tame x (M^16) (T.act e)
  emb (p) (x : PC d) : x ∈ m.disk →
    s.emb T p x ∈ m.disk ∧ Tame x (M^32) (s.emb T p)
  through (e : m.Edge) (x : PC d) : x ∈ e.K →
    Carries ⟨m.cut, s.emb T e.src, s.sub e, m.cut,
      ((s.step T).act e).trans (s.emb T e.tgt)⟩ T x (M^32)
  send (x : PC d) : x ∈ a.band M false →
    Carries ⟨m.cut, s.emb T m.gate, s.linkPath false, m.gate, s.link T false⟩ T x (M^32)
  recv (x : PC d) : x ∈ a.band M true →
    Carries ⟨m.next m.gate, s.link T true, s.linkPath true, m.cut,
      s.emb T (m.next m.gate)⟩ T x (M^32)

namespace Economy

variable {s : Scheme m} {a : Door d} (h : s.Economy a M T) {r : Route m}
include h

theorem ge : 1 ≤ M := one_le_two.trans h.radix

theorem cost : s.Cost a M T := by
  have sq : (M^32)^2 ≤ M^64 := by rw [← pow_mul]
  have go {r : Route m} {x} (len : r.path.length ≤ M)
      (hc : r.Carries T x (M^32)) : r.Fast T x (M^64) :=
    hc.fast (one_le_pow₀ h.ge) sq (len.trans (le_self_pow₀ h.ge (by decide)))
  exact ⟨fun e x hx => go (h.sub_length e) (h.through e x hx),
    fun x hx => go (h.link_length false) (h.send x hx),
    fun x hx => go (h.link_length true) (h.recv x hx)⟩

theorem expand_carries (hc : r.Carries (s.step T) x K) :
    (s.expand T r).Carries T x (K * M^32) := by
  obtain ⟨p, f, l, q, g⟩ := r
  induction l generalizing p f with
  | nil =>
    obtain ⟨rfl, rfl, hx, hf⟩ := Carries.nil_iff.mp hc
    exact Carries.nil_iff.mpr ⟨rfl, rfl, (h.emb p _ hx).1, hf.trans (h.emb p _ hx).2⟩
  | cons e l ih =>
    obtain ⟨rfl, hx, hf, ht⟩ := Carries.cons_iff.mp hc
    rw [Scheme.expand]
    simp only [List.flatMap_cons]
    have htail := ih _ _ ht
    simp only [Scheme.expand, Equiv.trans_assoc] at htail
    exact ((h.through e _ hx).pre hf).append htail

theorem send_carries (hc : r.Carries (s.step T) x K)
    (he : r.tgt = m.gate) (ha : r.leave x ∈ a.band M false) :
    (s.send T r).Carries T x (K * M^32) := by
  have hb := h.expand_carries hc
  unfold Scheme.expand at hb
  rw [he] at hb
  exact hb.append ((h.send _ ha).pre hc.leave)

theorem recv_carries (hc : r.Carries (s.step T) x K)
    (he : r.src = m.next m.gate) (ha : r.enter x ∈ a.band M true) :
    (s.recv T r).Carries T x (K * M^32) := by
  have hb := h.expand_carries hc
  unfold Scheme.expand at hb
  rw [he] at hb
  exact ((h.recv _ ha).pre hc.enter).append hb

-- all three expansions grow length (plus one) by ≤ M^32
theorem lengths (g : (r.path.length : ℝ) + 1 ≤ K) :
    ↑(s.expand T r).path.length + 1 ≤ K * M^32 ∧
    ↑(s.send T r).path.length + 1 ≤ K * M^32 ∧
    ↑(s.recv T r).path.length + 1 ≤ K * M^32 := by
  have flat (l : List m.Edge) : (l.flatMap s.sub).length ≤ (l.length : ℝ) * M := by
    induction l with
    | nil => simp
    | cons e l ih =>
      rw [List.flatMap_cons, List.length_append, Nat.cast_add, List.length_cons, Nat.cast_add,
        Nat.cast_one, add_comm _ (1 : ℝ), add_mul, one_mul]
      exact add_le_add (h.sub_length e) ih
  have c : (r.path.flatMap s.sub).length + M + 1 ≤ K * M^32 := calc
    _ ≤ (r.path.length + 1 : ℝ) * M^2 := by est [flat r.path, h.radix]
    _ ≤ _ := mul_le_mul g (pow_le_pow_right₀ h.ge (by decide)) (sq_nonneg _)
      ((by positivity : 0 ≤ (r.path.length + 1 : ℝ)).trans g)
  simp only [Scheme.send, Scheme.recv, Scheme.expand, List.length_append, Nat.cast_add]
  rw [add_comm (↑(s.linkPath true).length : ℝ)]
  exact
    ⟨(add_le_add_left (le_add_of_nonneg_right (zero_le_one.trans h.ge)) _).trans c,
      (add_le_add_left (add_le_add le_rfl (h.link_length false)) _).trans c,
      (add_le_add_left (add_le_add le_rfl (h.link_length true)) _).trans c⟩

omit h

/-- Initial allowance for the cost of the deepest-level itinerary. -/
def allowance (m : Machine d) (M : ℝ) : ℝ :=
  max ((M^16)^Nat.card m.Phase) (Nat.card m.Phase + 1)

theorem bills (good : ∀ i, s.Economy a M (s.level T i))
    {C : ℝ} (price : (allowance m M)^2 ≤ C) : s.Bills a M C T := by
  refine ⟨fun i => (good i).cost, ?_⟩
  let R n := allowance m M * (M^32)^n
  have hm := (good 0).ge
  have inc (n : ℕ) : R (n+1) = R n * M^32 := by simp only [R, pow_succ, mul_assoc]
  intro x i n r ex
  have claim : r.Carries (s.level T i) x (R n) ∧ (r.path.length : ℝ) + 1 ≤ R n := by
    induction ex with
    | @start i r id len v =>
      simp only [R, pow_zero, mul_one]
      have hw := one_le_pow₀ hm (n := 16)
      exact ⟨.of_valid v id (good i).act hw
        ((pow_le_pow_right₀ hw len).trans (le_max_left ..)),
        (add_le_add_left (Nat.cast_le.mpr len) _).trans (le_max_right ..)⟩
    | @plain i n r _ ih =>
      rw [inc]
      rw [level_succ] at ih
      exact ⟨(good i).expand_carries ih.1, ((good i).lengths ih.2).1⟩
    | @out i n r _ e hx ih =>
      rw [inc]
      rw [level_succ] at ih
      exact ⟨(good i).send_carries ih.1 e hx, ((good i).lengths ih.2).2.1⟩
    | @via i n r _ e hx ih =>
      rw [inc]
      rw [level_succ] at ih
      exact ⟨(good i).recv_carries ih.1 e hx, ((good i).lengths ih.2).2.2⟩
  have sq : (R n)^2 ≤ C * (M^64)^n := by
    dsimp only [R]
    rw [mul_pow, pow_right_comm _ n, ← pow_mul M]
    exact mul_le_mul_of_nonneg_right price (zero_le_one.trans
      (one_le_pow₀ (one_le_pow₀ hm)))
  have ge := (le_add_of_nonneg_left (Nat.cast_nonneg _)).trans claim.2
  exact claim.1.fast ge sq (((le_add_of_nonneg_right zero_le_one).trans claim.2).trans
    ((le_self_pow₀ ge (by decide : (2 : ℕ) ≠ 0)).trans sq))

end Economy
end Scheme

/-! ## Local estimates -/

open Symp Metric

/-- Inverse costs from conformality, by symplectic transposition. -/
theorem tame_of_ratio (hm : 2 ≤ M) (mate_bound : ‖mate d‖ ≤ M)
    {a : ℝ} (ha : 0 < a) (size : a⁻¹ ≤ 4*M^2)
    {f : Aut d} (cd : ContDiffAt ℝ 1 f x)
    (pr : Preserves (a • std d) (std d) (fderiv ℝ f x))
    (bound : ‖fderiv ℝ f x‖ ≤ M^3) :
    Tame x (M^8) f := by
  have inv := pr.isInvertible ((isSymp_std d).smul ha.ne')
  have cs : ContDiffAt ℝ 1 f.symm (f x) := by
    obtain ⟨A, hA⟩ := inv
    have hs := cd.hasStrictFDerivAt one_ne_zero
    rw [← hA] at hs
    exact (cd.to_localInverse hs.hasFDerivAt one_ne_zero).congr_of_eventuallyEq
      (hs.localInverse_unique (g := f.symm) (Eventually.of_forall f.left_inv))
  have left := leftInverse_fderiv (cs.differentiableAt one_ne_zero)
    (cd.differentiableAt one_ne_zero) (Eventually.of_forall f.left_inv)
  have right := left.rightInverse_of_surjective inv.surjective
  have one := one_le_two.trans hm
  refine ⟨cd, cs, bound.trans (pow_le_pow_right₀ one (by decide)), ?_⟩
  rw [eq_mate ha.ne' pr right, norm_smul_of_nonneg (inv_pos.mpr ha).le]
  calc
    _ ≤ (4*M^2)*(M*M^3) :=
      mul_le_mul size (((mate d).le_opNorm _).trans
        (mul_le_mul mate_bound bound (norm_nonneg _) (zero_le_one.trans one)))
        (norm_nonneg _) (by positivity)
    _ ≤ _ := by est [hm]

theorem bound_derivative {f g : Aut d} {k : ℕ} (hm : 2 ≤ M) (hk : 1 ≤ k)
    (cf : ContDiffAt ℝ 1 f x)
    (diff : CBound k (⇑f - ⇑g) x 1) (bound : ‖fderiv ℝ g x‖ ≤ M^2) :
    ‖fderiv ℝ f x‖ ≤ M^3 := by
  have df := cf.differentiableAt one_ne_zero
  have dd := diff.contDiffAt.differentiableAt (by exact_mod_cast (Nat.ne_zero_of_lt hk))
  have dg := df.sub dd
  rw [sub_sub_cancel] at dg
  have h := diff.norm_fderiv_le hk
  rw [fderiv_sub df dg] at h
  exact (norm_le_norm_sub_add _ (fderiv ℝ g x)).trans ((add_le_add h bound).trans (by est [hm]))

theorem Along.read {f g : Aut d} {l : List (Read m)} {u : List m.Edge} {e : m.Edge}
    (h : Along f l g) (hu : u ++ [e] <+: l.map Read.edge) :
    ∃ r ∈ l, cursor nominal f u = r.before := by
  induction l generalizing u f with
  | nil => simp at hu
  | cons r l ih =>
    rw [Along] at h
    obtain ⟨rfl, h⟩ := h
    cases u with
    | nil => exact ⟨r, .head _, rfl⟩
    | cons a u =>
      obtain ⟨rfl, hv⟩ := List.cons_prefix_cons.mp hu
      obtain ⟨t, ht, eq⟩ := ih h hv
      exact ⟨t, .tail _ ht, eq⟩

namespace Scheme

variable {s : Scheme m} {p : Problem d} {a : Door d}
  {k : ℕ} {N R ε δ : ℝ}

theorem Certified.cost_linkPlace
    (hc : s.Certified p a k R N M ε)
    {b : Bool} {u : List m.Edge} {e : m.Edge} (hu : u ++ [e] <+: s.linkPath b)
    (hx : x ∈ a.band M b) :
    ‖fderiv ℝ (s.linkPlace nominal b u) x‖ ≤ M^2 := by
  obtain ⟨r, hr, eq⟩ : ∃ r ∈ s.links b, s.linkPlace nominal b u = r.before := by
    unfold linkPlace linkStart
    rw [emb_nominal, hc.link_nominal]
    cases b
    · exact hc.send_along.read hu
    · exact hc.recv_along.read hu
  rw [eq]
  exact hc.link_cost b _ hr x hx

/-- Local estimate criterion: through comparisons small enough to control
derivatives also at moved inputs. -/
theorem Certified.economy
    (hc : s.Certified p a k R N M ε) (hk : 2 ≤ k) (mate_bound : ‖mate d‖ ≤ M)
    (hδ : δ ≤ 1)
    (zone : ∀ (e : m.Edge) (x), x ∈ cthickening δ e.K → ‖fderiv ℝ e.G x‖ ≤ M^3)
    (safe : FinOrder.Safe s a M 1 T k)
    (close : FCompared s a M T nominal (k-1) δ) : s.Economy a M T := by
  have km : 1 ≤ k-1 := by omega
  have ge := one_le_two.trans hc.radix
  have k1 : (1 : WithTop ℕ∞) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have big : (1 : ℝ)⁻¹ ≤ 4*M^2 := by est [ge]
  have act (e : m.Edge) (x) (hx : x ∈ e.K) : Tame x (M^16) (T.act e) := by
    have diff := close.bound (.entry e) x hx
    have reg := ((safe.regular e).smooth x hx).of_le k1
    have bT : ‖fderiv ℝ (T e) x‖ ≤ M^3 := by
      apply bound_derivative hc.radix km reg (diff.mono hδ)
      change ‖fderiv ℝ id x‖ ≤ _
      rw [fderiv_id]
      exact ContinuousLinearMap.norm_id_le.trans (one_le_pow₀ ge)
    have bg := zone e (T e x) (mem_cthickening_of_dist_le _ x _ _ hx (by
      rw [dist_eq_norm]
      exact diff.norm_le))
    rw [show 16 = (8+8 : ℕ) from rfl, pow_add]
    exact (tame_of_ratio hc.radix mate_bound one_pos big reg
      (((safe.regular e).preserves x hx).self_of_nhds) bT).trans
      (tame_of_ratio hc.radix mate_bound one_pos big
        (word_ratio e).contDiff.contDiffAt ((word_ratio e).preserves _) bg)
  have rp : 0 < s.ratio M T := by unfold ratio; est [ge, safe.factor.1]
  have rc : (s.ratio M T)⁻¹ ≤ 4*M^2 := by unfold ratio; est [ge, safe.factor.1]
  have tame {f : Aut d} {K} (reg : CSym k f K (s.ratio M T)) {x} (hx : x ∈ K)
      (bound : ‖fderiv ℝ f x‖ ≤ M^3) : Tame x (M^16) f :=
    (tame_of_ratio hc.radix mate_bound rp rc ((reg.smooth _ hx).of_le k1)
      ((reg.preserves x hx).self_of_nhds) bound).mono (pow_le_pow_right₀ ge (by decide))
  have link_read (b : Bool) {x} (hx : x ∈ a.band M b)
      (u) (e : m.Edge) (hu : u ++ [e] <+: s.linkPath b) :
      s.linkPlace T b u x ∈ e.K ∧ Tame x (M^16) (s.linkPlace T b u) := by
    obtain ⟨read, reg⟩ := safe.link_read b u e hu
    exact ⟨interior_subset (read hx), tame reg hx
      (bound_derivative hc.radix km ((reg.smooth _ hx).of_le k1)
        ((close.bound (.linkPlace b u e hu) x hx).mono hδ) (hc.cost_linkPlace hu hx))⟩
  have one : 1 ≤ M^3 := one_le_pow₀ ge
  have le : M^16 ≤ M^32 := pow_le_pow_right₀ ge (by decide)
  have sq : M^16 * M^16 ≤ M^32 := by rw [← pow_add]
  refine ⟨hc.radix, fun e => by rw [hc.length]; exact hc.len_ub,
    fun b => (hc.link_length b).2, act,
    fun p x hx => ⟨interior_subset (safe.emb_in p hx),
      (tame (safe.emb p) hx ((safe.emb_contracts p _ hx).le.trans one)).mono le⟩,
    ?_, ?_, ?_⟩
  · intro e x hx
    have pos : 0 < (s.sub e).length := by
      rw [hc.length]
      exact Nat.lt_of_lt_of_le (by decide) hc.len_lb
    refine .of_reads (hc.trail e) pos (s.place_sub T e) ?_ act safe.actual_in le sq
    intro u g hu
    obtain ⟨read, reg, shrink⟩ := safe.through e u g hu
    exact ⟨interior_subset (read hx), tame reg hx ((shrink x hx).le.trans one)⟩
  · exact fun x hx => .of_reads hc.send (hc.link_length false).1
      (s.linkPlace_full T false) (link_read false hx) act safe.actual_in le sq
  · exact fun x hx => .of_reads hc.recv (hc.link_length true).1
      (s.linkPlace_full T true) (link_read true hx) act safe.actual_in le sq

end Scheme

private theorem collar {K U : Set (PC d)} (hk : IsCompact K) (hu : U ∈ 𝓝ˢ K) :
    ∀ᶠ δ in 𝓝 0, cthickening δ K ⊆ U := by
  obtain ⟨δ, hd, h⟩ := (hasBasis_nhdsSet_cthickening hk).mem_iff.mp hu
  exact (ge_mem_nhds hd).mono fun _ hx => (cthickening_mono hx K).trans h

end

open Symp Metric

theorem buffer_zone {p : Problem d} {B} (valid : p.Valid) (buffer : p.Buffers B) :
    ∀ᶠ M in atTop, ∀ a ∈ p.doors, ∀ᶠ δ in 𝓝 (0 : ℝ),
      ∀ b x, x ∈ a.band M b → ∀ y, ‖y - a.model M b x‖ ≤ δ → y ∈ B a b := by
  refine (eventually_all_finite valid.finite).mpr fun a ha => ?_
  have door := valid.door a ha
  choose U compact around fits using fun b =>
    exists_compact_between (door.axis_compact b) isOpen_interior
      (subset_interior_iff_mem_nhdsSet.mpr (buffer a ha b))
  refine (door.model_thin U (fun b =>
    subset_interior_iff_mem_nhdsSet.mp (around b))).mono fun M hm =>
    eventually_all.mpr fun b => ?_
  exact (collar (compact b) (subset_interior_iff_mem_nhdsSet.mp (fits b))).mono
    fun δ hδ x hx y hy => hδ (mem_cthickening_of_dist_le _ _ _ _ (hm b hx)
      (by rwa [dist_eq_norm]))

/-- At large radix, cost bounds and link landings follow from the through
estimates (for sufficiently small tolerance). -/
public theorem costs {p : Problem d} {B} (valid : p.Valid) (buffer : p.Buffers B)
    {k : ℕ} (hk : 2 ≤ k) (D : ℕ) (R : ℝ) :
    ∀ᶠ M in atTop, ∀ {m : Machine d} {s : Scheme m} {a N ε},
      s.Certified p a k R N M ε →
      ∀ {η C}, 0 < η → 0 < C → Through s a M 1 k D η C →
      ∀ᶠ z in 𝓝[>] (0 : ℝ) ×ˢ atTop, ∀ T, FRoot T k z.1 →
        (∀ i b, MapsTo (s.link (s.level T i) b) (a.band M b) (B a b)) ∧
        s.Bills a M z.2 T := by
  filter_upwards [eventually_ge_atTop ‖mate d‖, eventually_gt_atTop R, buffer_zone valid buffer]
    with M hb hr buf m s a N ε cert η C hp hC th
  have ok := cert.enlarges
  have ge := one_le_two.trans cert.radix
  have := ok.finite_edge
  have zone : ∀ᶠ δ in 𝓝 0, ∀ (e : m.Edge),
      cthickening δ e.K ⊆ {x | ‖fderiv ℝ e.G x‖ ≤ M^3} := by
    refine eventually_all.mpr fun e =>
      collar (ok.edge e).compact (mem_nhdsSet_iff_forall.mpr fun x hx => ?_)
    have hx' := ((cert.bounded e x hx).norm_fderiv_le (by omega)).trans_lt
      (hr.trans_le (le_self_pow₀ ge (by decide : (3 : ℕ) ≠ 0)))
    exact ((word_ratio e).contDiff.continuous_fderiv one_ne_zero).norm.continuousAt
      (ge_mem_nhds hx')
  have box := buf a cert.door
  have small : Tendsto (fun x => C*x) (𝓝[>] 0) (𝓝 0) := by
    simpa only [id_eq, mul_zero] using
      (continuousWithinAt_id (x := (0 : ℝ)) (s := Ioi 0)).tendsto.const_mul C
  have u : ∀ᶠ x in 𝓝[>] (0 : ℝ), 0 < x ∧ x ≤ η :=
    (show ∀ᶠ x in 𝓝[>] (0 : ℝ), 0 < x from self_mem_nhdsWithin).and
      (mem_nhdsWithin_of_mem_nhds (ge_mem_nhds hp))
  filter_upwards [tendsto_fst.eventually u,
    tendsto_fst.eventually (small.eventually ((ge_mem_nhds one_pos).and (zone.and box))),
    tendsto_snd.eventually (eventually_ge_atTop ((Scheme.Economy.allowance m M)^2))]
    with z hz hδ price T ht
  have safe := th.safe (ht.mono le_rfl hz.2)
  have cmp := th.error ht hz.1.le hz.2
  have le (i : ℕ) : C * z.1 * (M⁻¹ ^ i)^D ≤ C * z.1 := by
    rw [← pow_mul]
    exact mul_le_of_le_one_right (mul_nonneg hC.le hz.1.le)
      (pow_le_one₀ (inv_pos.mpr (zero_lt_one.trans_le ge)).le
        (inv_le_one_of_one_le₀ ge))
  constructor
  · intro i b x hx
    have diff := ((cmp i).bound (.link b) x hx).norm_le.trans (le i)
    rw [cert.link_nominal] at diff
    exact hδ.2.2 b x hx _ diff
  · refine Scheme.Economy.bills (fun i => ?_) price
    exact cert.economy hk hb ((le i).trans hδ.1)
      (fun e _ hx => hδ.2.1 e (cthickening_mono (le i) _ hx)) (safe i) (cmp i)

end OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal
