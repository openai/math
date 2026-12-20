module
public import OAI.NumberTheory.BSD.RADCOM.C08.Approx.Rig
public import OAI.NumberTheory.BSD.RADCOM.C08.Approx.Repair
import Mathlib.Tactic.Linarith

/-!
# The repair seed and the unary star conclusion
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C08.Approx

open Finset Tag
open scoped Classical BigOperators

/-- Total output rank charged to exceptional cells. On such a cell,
charge only one row. -/
private lemma charge {R : Type*} [Ring R] [Lab R] {J L : Type} [Fintype L]
    {V : J → Cut R} {s : Finset J} {U : Cut R}
    (sub : ∀ j, V j ≤ U) (dir : Cut.Direct V)
    {gap : ℝ} (total : mass U - (∑ j ∈ s, mass (V j)) ≤ gap)
    (f : L → R) (key : J → L) (bad : J → Prop) [DecidablePred bad]
    (zero : ∀ j a, (a = key j → ¬bad j) → ∀ w ∈ V j, f a * w = 0) :
    ∑ a, out (f a) U ≤ size L * gap + ∑ j ∈ s.filter bad, mass (V j) := by
  have one a : out (f a) U ≤ gap + ∑ j ∈ s, out (f a) (V j) := by
    have hv : s.sup V ≤ U := Finset.sup_le fun j _ ↦ sub j
    refine (out.lipschitz _ hv).trans ?_
    rw [dir.mass_sup, add_comm gap]
    refine add_le_add ?_ total
    rw [out,Cut.map_sup_finset]
    exact Cut.mass_sup_finset_le ..
  have free j a (h : a = key j → ¬bad j) : out (f a) (V j) = 0 := by
    rw [out,Cut.map_eq_bot (zero j a h),mass_bot]
  refine (sum_le_sum fun a _ ↦ one a).trans ?_
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul]
  refine add_le_add le_rfl ?_
  rw [sum_comm, sum_filter]
  refine sum_le_sum fun j _ ↦ ?_
  rw [sum_eq_single_of_mem (key j) (mem_univ _) (fun a _ h ↦
    free j a (fun he ↦ (h he).elim))]
  split
  · exact out.le ..
  · next h => exact (free j _ (fun _ ↦ h)).le

variable {K L I : Type} [MetricSpace K] [Group K] [Fintype L]
variable {g : Grid K} {t : Tune g L}
variable {R : Type*} [Ring R] [Lab R]
variable {E : Input t R} {G : Web I t.d}

variable [LinearOrder I] [Fintype I] {W : Arena E G} {η : ℝ} {P : Plan W η}

namespace Rig

variable [Nonempty I] [Nonempty L]

omit [Nonempty I] in
private lemma err_site (H : Rig P) (D : Rule g L I) (hj : P.good D.j)
    {i} (hi : P.good i) {r : ℝ}
    (pred : ∀ s : Finset (Tag → L), (∀ l ∈ s, D.error E.k i (obs₁ l) (obs₂ l)) →
      ∑ l ∈ s, mass (H.sq.joint i D.j l) ≤ r * mass H.sq.A.cut) :
    ∑ k, out (H.diff D i k) H.sq.A.cut ≤
      (r + size (Sel L t.d) * t.ξ) * mass H.sq.A.cut := by
  rw [Fintype.sum_sum_type,size.sel]
  have ordinary := charge (H.sq.sub i D.j) (H.sq.direct i D.j)
    (s := H.sq.heavy i D.j) (gap := t.ξ * mass H.sq.A.cut)
    (by linarith only [H.sq.heavy_bound hi hj])
    (fun a ↦ H.diff D i (.inl a)) (fun l ↦ l (link .x))
    (fun l ↦ D.error E.k i (obs₁ l) (obs₂ l))
    (fun _ a h _ hw ↦ H.ordinary D hw a h)
  exact (add_le_add (ordinary.trans (add_le_add le_rfl
    (pred _ fun _ h ↦ (mem_filter.mp h).2)))
    (size.sum_le (H.penalty D hi))).trans_eq (by ring)

private lemma err [Bi K] (H : Rig P) :
    ∃ D : Rule g L I, P.good D.j ∧
      𝔼 k : I × Sel L t.d, out (H.diff D k.1 k.2) H.sq.A.cut ≤
        5*g.ρ / size (Sel L t.d) * mass H.sq.A.cut := by
  obtain ⟨D,hj,r,nn,havg,pred⟩ := H.sq.predict H.sep P.hits P.most
  let bad i := ¬ P.good i ∨ i = D.j
  have hb : 𝔼 i, mark (bad i) ≤ t.ξ + t.ξ := by
    refine le_trans (expect_le_expect fun i _ ↦ mark.or (p := bad i)
      (q := ¬ P.good i) (r := i = D.j) id) ?_
    rw [expect_add_distrib]
    refine add_le_add P.most (le_of_mul_le_mul_left ?_ (size.pos I))
    rw [size.mul_avg]
    refine le_trans ?_ P.diag
    rw [sum_eq_single_of_mem D.j (mem_univ _) (fun _ _ h ↦ mark.zero h)]
    exact mark.le_one
  refine ⟨D,hj,le_of_mul_le_mul_left ?_ (size.pos (Sel L t.d))⟩
  rw [pair_avg, mul_expect, ← mul_assoc, mul_div_cancel₀ _ (size.pos _).ne']
  simp only [size.mul_avg]
  have step i : ∑ k, out (H.diff D i k) H.sq.A.cut ≤
      (r i + size (Sel L t.d) * (t.ξ + mark (bad i))) * mass H.sq.A.cut := by
    by_cases h : bad i
    · rw [mark.one h, mul_add, mul_one]
      refine (size.sum_le (fun _ ↦ out.le ..)).trans
        (mul_le_mul_of_nonneg_right ?_ H.sq.A.mass_pos.le)
      exact le_add_of_nonneg_left (mul_nonneg (size.nn _) t.hξ.le)
        |>.trans (le_add_of_nonneg_left (nn i))
    rw [mark.zero h, add_zero]
    unfold bad at h
    push Not at h
    exact H.err_site D hj h.1 (pred i h.1 h.2)
  refine le_trans (expect_le_expect fun i _ ↦ step i) ?_
  rw [← expect_mul, expect_add_distrib, ← mul_expect, expect_add_distrib, Fintype.expect_const]
  refine mul_le_mul_of_nonneg_right ((add_le_add havg
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl hb) (size.nn _))).trans ?_) H.sq.A.mass_pos.le
  linarith only [t.fine]

end Rig

namespace Rig

private def frame (H : Rig P) (D : Rule g L I) : Frame R (I × Sel L t.d) where
  core := P.A.zone
  wing := H.wing
  A := P.A.p
  B := H.B.p
  m := H.model D
  patch k := G.patch P.s k.1
  rate := P.rate
  κ := P.κ
  ζ := 5*g.ρ / size (Sel L t.d)
  cutA := P.A.idem
  cutB := H.B.idem
  locA := P.A.on
  locB := H.B.on.mono Set.subset_union_left
  locM := H.model_on D
  preserveM := H.preserve D
  core_fin := P.A.fin
  wing_fin := H.wing_fin
  apart := H.wing_apart
  patch_core k := P.nice.patch k.1
  κ_pos := P.hκ

variable [Nonempty I] [Nonempty L]

private lemma seed [Bi K] (H : Rig P) :
    ∃ D : Rule g L I, P.good D.j ∧ ∃ u v, (H.frame D).Seed P.zone u v := by
  obtain ⟨D, hj, err⟩ := H.err
  refine ⟨D,hj,W.rows P.s P.x P.z,fun k ↦ H.ins D k.1 k.2,
    ⟨⟨by simp [Plan.zone],H.free⟩,?_,fun k ↦ H.ins_on D k.1 k.2,
      fun k ↦ H.ins_fix D k.1 k.2,?_,err,P.low⟩⟩
  · intro k
    exact W.on (.inr (.inr (.inl rfl))) (.inr (.inr (.inr rfl)))
      Set.subset_union_left k.2
  · change W.mean P.s P.x P.z (P.A.join H.B H.apart).cut ≤
      (P.rate + P.κ) * mass (P.A.join H.B H.apart).cut
    rw [P.nice.mean_join _ H.away, Corner.mass_join, mul_left_comm (P.rate + P.κ)]
    exact mul_le_mul_of_nonneg_left P.high H.B.pos.le

private lemma congestion (H : Rig P) (D : Rule g L I) :
    (H.frame D).congestion ≤ P.κ := by
  let clash i j := ¬Disjoint (G.patch P.s i) (G.patch P.s j)
  unfold Frame.congestion
  refine expect_le univ_nonempty fun k _ ↦ ?_
  have one a : (if Disjoint ((H.frame D).patch k) ((H.frame D).patch a) then (0:ℝ) else 1) ≤
      mark (clash k.1 a.1) := by
    split
    · exact mark.nn
    · next h => exact (mark.one h).ge
  refine le_trans (expect_le_expect fun a _ ↦ one a) ?_
  rw [pair_avg]
  simp only [Fintype.expect_const]
  refine le_of_mul_le_mul_left ?_ (size.pos I)
  rw [size.mul_avg]
  exact (G.clash P.nice.inj k.1).trans P.sparse

end Rig

/-- Sharing a core A, a wing has a spectator projector r, away
from a designated color y. The digit d has tiny commutator on
pairs of wings, and is close to the link digit between a good
site j and y. -/
structure Solution (W : Arena E G) (η : ℝ) where
  A : Corner R
  s : I → ℕ
  good : I → Prop
  j : I
  nice : Nice W good A s
  hj : good j
  q : K → Fin g.n
  close : ∀ x, dist x (g.v (q x)) ≤ g.ε / 10
  y : ℕ
  side : Set ℕ
  r : R
  d : R
  σ : Equiv.Perm ℕ
  star : Star A.zone side A.p r y d σ η
  error :
    out (d - A.p * E.digit q (s j) y) (A.cut ⊓ im r) ≤
      20*g.ρ * mass (A.cut ⊓ im r)

variable [Bi K] [Nonempty L] [HasCodes R]

lemma Plan.solve [Nonempty I] (P : Plan W η) : Nonempty (Solution W η) := by
  obtain ⟨H⟩ := P.rig
  obtain ⟨D,hj,u,v,h⟩ := H.seed
  obtain ⟨_,_,hk,hn,large,rate⟩ := P.code
  obtain ⟨side,r,d,σ,star,error⟩ := h.star hk hn large rate P.A.pos H.B.pos H.ym
    (H.B.on.mono fun _ hm ↦
      ⟨.inl hm, fun he ↦ H.yout ((Set.mem_singleton_iff.mp he) ▸ hm)⟩)
    ((add_le_add (H.congestion D) le_rfl).trans P.sat) P.ok
  exact ⟨⟨P.A,P.s,P.good,D.j,P.nice,hj,D.q,D.close,H.y,side,r,d,σ,star,error⟩⟩

theorem Input.solve (E : Input t R) (hη : 0 < η) :
    ∃ (J : Type) (_ : LinearOrder J) (G : Web J t.d) (W : Arena E G),
      Nonempty (Solution W η) := by
  obtain ⟨J,_,_,_,G,W,⟨P⟩⟩ := E.plan hη
  exact ⟨J,inferInstance,G,W,P.solve⟩

end OAI.NumberTheory.BSD.RADCOM.C08.Approx
