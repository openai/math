module
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import OAI.NumberTheory.BSD.RADCOM.EC.H.Serre
public import OAI.NumberTheory.BSD.RADCOM.EC.Unary.RR
public import OAI.NumberTheory.BSD.RADCOM.EC.Unary.Cube
public import OAI.NumberTheory.BSD.RADCOM.EC.Ell.Positive
import OAI.NumberTheory.BSD.RADCOM.EC.H.Exact
import OAI.NumberTheory.BSD.RADCOM.EC.H.Pull
import OAI.NumberTheory.BSD.RADCOM.EC.Ell.Basis
import OAI.NumberTheory.BSD.RADCOM.EC.Ell.Cartier
import OAI.NumberTheory.BSD.RADCOM.EC.Unary.Points

/-!
Unary Riemann–Roch by adding or subtracting origins.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM
open AG AG.Space Function Module

variable {F : Type} [Field F]

private structure Step (u v : ℕ → ℕ) (r : ℕ) : Prop where
  bound : r ≤ 1
  more : v 0 = u 0 + r
  less : u 1 + r = v 1 + 1
  high (n) : u (n+2) = v (n+2)

private lemma exact_rank {A B C : Type*}
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [Module F A] [Module F B] [Module F C]
    [Module.Finite F B] {f : A →ₗ[F] B} {g : B →ₗ[F] C} (h : Exact f g) :
    finrank F B = finrank F f.range + finrank F g.range := by
  rw [← h.linearMap_ker_eq, add_comm, g.finrank_range_add_finrank_ker]

private lemma stepLES {A B C : ℕ → Type*}
    [∀ n, AddCommGroup (A n)] [∀ n, AddCommGroup (B n)] [∀ n, AddCommGroup (C n)]
    [∀ n, Module F (A n)] [∀ n, Module F (B n)] [∀ n, Module F (C n)]
    [∀ n, Module.Finite F (A n)] [∀ n, Module.Finite F (B n)] [∀ n, Module.Finite F (C n)]
    {i : ∀ n, A n →ₗ[F] B n} {p : ∀ n, B n →ₗ[F] C n} {δ : ∀ n, C n →ₗ[F] A (n+1)}
    (h : LES i p δ) (h0 : finrank F (C 0) = 1) (hs : ∀ n, finrank F (C (n+1)) = 0) :
    Step (fun n => finrank F (A n)) (fun n => finrank F (B n)) (finrank F (p 0).range) := by
  have c n := exact_rank (h.exact_c n)
  have t n : finrank F (p (n+1)).range = 0 ∧ finrank F (δ (n+1)).range = 0 :=
    Nat.add_eq_zero_iff.mp ((c _).symm.trans (hs n))
  constructor
  · rw [← h0, c]
    exact Nat.le_add_right ..
  · rw [exact_rank (h.exact_b 0), LinearMap.finrank_range_of_inj h.inj_zero]
  · rw [exact_rank (h.exact_a 0),exact_rank (h.exact_b (0+1)),(t 0).1]
    have := c 0
    omega
  · intro n
    rw [exact_rank (h.exact_a (n+1)),exact_rank (h.exact_b (n+2)),(t (n+1)).1,(t n).2,
      zero_add, add_zero]

private def pointH (L : Line (pt F)) : L.H 0 ≃ₗ[F] F :=
  let f : L.sects →ₗ[F] F := (Fn.eval (X := pt F) (R := .self F) ()).toLinearMap.comp
    (L.sects.restrictScalars F).subtype
  L.equivH0.symm.trans (.ofBijective f (L.eval_bijective (.pt _)))

private lemma point_finite (L : Line (pt F)) : ∀ q, Module.Finite F (L.H q)
  | 0 => Module.Finite.equiv (pointH L).symm
  | q+1 => by have := L.acyclic_of_affine (.pt _) (q+1) q.succ_ne_zero; infer_instance

variable {E : Curve} [E.Smooth F]

private def RRline (a : E.Point F) (d : ℤ) : Line (E.X F) :=
  (d - 1) • E.theta F + E.thetaAt a.toProj

private def β (a : E.Point F) (d : ℤ) (q : ℕ) : ℕ :=
  finrank F ((RRline a d).H q)

private def rank (L : Line (E.X F)) : ℕ :=
  finrank F (L.Hpull (E.origin F) 0).range

omit [E.Smooth F] in
private lemma rank_pos [Curve.ThetaPositive] (L : Line (E.X F)) {s : (E.X F).Fn} (hs : s ∈ L.sects)
    (hne : s (R := .self F) (0 : E.Proj F) ≠ 0) :
    0 < rank L := by
  let f := L.Hpull (E.origin F) 0
  have := point_finite (L.pull (E.origin F)) 0
  unfold rank
  by_contra! hz
  have ht : f.range = ⊥ := Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero hz)
  have he : L.Hpull (E.origin F) 0 (L.toH0 ⟨s,hs⟩) = 0 := by
    have : f (L.toH0 ⟨s,hs⟩) ∈ f.range := ⟨_,rfl⟩
    rw [ht] at this
    exact this
  rw [Line.Hpull_toH0, ← map_zero (L.pull (E.origin F)).toH0] at he
  exact hne (congrArg (fun z => z.val (R := .self F) ())
    ((L.pull (E.origin F)).toH0_bijective.1 he))

private lemma RRline_one (a : E.Point F) : RRline a 1 = E.thetaAt a.toProj := by
  simp [RRline]

private lemma RRline_zero : RRline (0 : E.Point F) 0 = 0 := by
  simp [RRline]

omit [E.Smooth F] in
private lemma theta_rank [Curve.ThetaPositive] (n : ℕ) : finrank F ((n • E.theta F).H 0) = max n 1 := by
  rw [← (n • E.theta F).equivH0.finrank_eq, finrank_eq_card_basis (E.monoBasis F n)]
  simp

section
variable [Curve.ThetaPositive] (a : E.Point F)

private lemma beta_one (q : ℕ) : β a 1 q = if q = 0 then 1 else 0 := by
  let e := translateIso (-(E.points F a))
  rw [β, RRline_one]
  change finrank F (((E.theta F).pull e.hom).H q) = _
  rw [← ((E.theta F).HpullEquiv e q).finrank_eq]
  split_ifs with h
  · subst q
    have t := theta_rank (E := E) (F := F) 1
    rw [one_smul] at t
    exact t
  · have := E.theta_acyclic F q h
    exact finrank_zero_of_subsingleton

private lemma step (d : ℤ) : Step (β a d) (β a (d+1)) (rank (RRline a (d+1))) := by
  have fin (L : Line (E.X F)) (q) : Module.Finite F (L.H q) := Bundle.finite_H_field L.bundle _
  have hm : E.sz F ∈ (RRline a (d+1) - RRline a d).sects := by
    have : RRline a (d+1) - RRline a d = E.theta F := by
      simp only [RRline, add_sub_cancel_right, sub_smul, one_smul]
      abel
    rw [this]
    exact E.sz_mem F
  let N := (RRline a (d+1)).pull (E.origin F)
  have := point_finite N
  exact stepLES (Line.les hm (E.divisor_origin F))
    ((pointH N).finrank_eq.trans (finrank_self _))
    (fun q => by
      have := N.acyclic_of_affine (.pt _) (q+1) q.succ_ne_zero
      exact finrank_zero_of_subsingleton)

private lemma prev (d : ℤ) : Step (β a (d-1)) (β a d) (rank (RRline a d)) := by
  simpa using step a (d-1)

private lemma euler (d : ℤ) : (β a d 0 : ℤ) - β a d 1 = d := by
  induction d using Int.inductionOn' with
  | b => exact 1
  | zero => simp [beta_one]
  | succ k _ _ => obtain ⟨_,_,_,_⟩ := step a k; omega
  | pred k _ _ => obtain ⟨_,_,_,_⟩ := prev a k; omega

private lemma high (d : ℤ) (q : ℕ) : β a d (q+2) = 0 := by
  induction d using Int.inductionOn' with
  | b => exact 1
  | zero => simp [beta_one]
  | succ k _ ih => rwa [← (step a k).high]
  | pred k _ ih => rwa [(prev a k).high]

open Classical in
private lemma beta_zero : β a 0 0 = if a = 0 then 1 else 0 := by
  split_ifs with ha
  · subst a
    rw [β, RRline_zero]
    have t := theta_rank (E := E) (F := F) 0
    rw [zero_smul] at t
    exact t
  · have he := (prev a 1).more
    rw [beta_one, RRline_one, sub_self, ite_eq_left rfl] at he
    have hn := rank_pos _ (E.zAt_mem a.toProj)
      (fun h => ha ((E.zAt_eq_zero_point a 0).mp h).symm)
    omega

private lemma beta_neg_one : β a (-1) 0 = 0 := by
  have he := (prev a 0).more
  rw [beta_zero, zero_sub] at he
  split_ifs at he with ha
  · subst a
    rw [RRline_zero] at he
    have hn : 0 < rank (0 : Line (E.X F)) := rank_pos _ Line.one_mem one_ne_zero
    omega
  · omega

private lemma beta_pos (d : ℤ) (hd : 0 < d) : β a d 1 = 0 := by
  induction d using Int.inductionOn' with
  | b => exact 1
  | zero => simp [beta_one]
  | pred => omega
  | succ k hk ih =>
    obtain ⟨_,_,_,_⟩ := step a k
    omega

private lemma beta_neg (d : ℤ) (hd : d < 0) : β a d 0 = 0 := by
  induction d using Int.inductionOn' with
  | b => exact -1
  | zero => exact beta_neg_one a
  | succ => omega
  | pred k hk ih =>
    have := (prev a k).more
    omega

open Line.HasDiv in
private lemma beta_table (d : ℤ) (q : ℕ) : β a d q = hq d a q := by
  have he := euler a d
  match q with
  | 0 | 1 =>
    rw [hq, h0]
    rcases lt_trichotomy d 0 with hd|rfl|hd
    · have := beta_neg a d hd
      split_ifs <;> omega
    · rw [beta_zero] at he
      have := beta_zero a
      by_cases ha : a = 0 <;> simp only [neg_zero, true_and, ha, ↓reduceIte] at * <;> omega
    · have := beta_pos a d hd
      split_ifs <;> omega
  | q+2 => exact high a d q

end

public theorem unaryRR [Curve.ThetaPositive] : UnaryRR where
  table {E F} _ _ {L d a} h q := by
    have h' : (RRline a d).HasDiv d a := by
      rw [Line.HasDiv, RRline, map_add, map_zsmul]
      rfl
    obtain ⟨e⟩ := Line.nonempty_H_equiv (h.pic_eq h') q
    exact ⟨Bundle.finite_H_field L.bundle _, e.finrank_eq.trans (beta_table ..)⟩

open Line.HasDiv

private lemma unique_zero [UnaryRR] {d : ℤ} {a : E.Point F}
    (h : (0 : Line (E.X F)).HasDiv d a) : d = 0 ∧ a = 0 := by
  have eq q := (h.finrank_H q).symm.trans (zero.finrank_H q)
  by_contra hn
  have i := eq 0
  have j := eq 1
  simp [hq,h0,hn] at i j
  omega

public theorem unary [Curve.ThetaPositive] [CubeLaw] [UnaryRR] : Unary where
  sections {_ _} _ _ {L _ _} h :=
    have := h.finite_H 0
    ⟨Module.Finite.equiv L.equivH0.symm, L.equivH0.finrank_eq.trans (h.finrank_H 0)⟩
  unique h h' := by
    have hh := h.sub h'
    rw [sub_self] at hh
    obtain ⟨i,j⟩ := unique_zero hh
    exact ⟨sub_eq_zero.mp i,sub_eq_zero.mp j⟩

end OAI.NumberTheory.BSD.RADCOM
