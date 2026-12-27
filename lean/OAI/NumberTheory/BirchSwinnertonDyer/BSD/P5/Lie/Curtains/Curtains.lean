module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Bin
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Hol.Witness
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.XY.Scale

/-!
# Shortening the holomorphic test

Directly compare long and short mixture expressions. Their difference
contains a long-deck tag contrast, hence is dark. The reading of the
short expression factors through contrasts at moving functions.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Curtains

open Swatch BSD.P4.Hol
open scoped Matrix

variable {p : Nat.Primes} {O : Ops p} {s : Log.Shape}
  {R : Type*} [Ring R] {V M T : Log.Shape} {σ : Bool} {r : V → ℂ} {K : ℕ}

section
variable {n : ℕ} {B : Bridge} {c : B.Cloud n σ}
  (q : Sec (View V M T c)) (e : Dyad R B σ)

def start (u : M) : Cards (B.E σ) ℤ := fun i => q.map (fun v => v.init i u)
def stop (v : V) (u : M) : Cards B.J ℤ := fun j => q.map (fun x => x.final j v u)
def dlong (u t : M) : Cards c.tag ℤ := fun z => q.map (fun x => x.toLong z u t)
def dshort (u t : M) : Cards c.tag ℤ := fun z => q.map (fun x => x.toShort z u t)

def short (v : V) : Sec R :=
  ∑ u, e.b.ink (stop q v u) * e.eligible.ink (start q u)

def long (v : V) : Sec R :=
  ∑ i : B.E σ, ∑ j, daub (q.map (fun x => x.label i j v)) (e.b.at' j * e.eligible.at' i)

def right (u : M) : Cards (B.E σ) ℤ :=
  ∑ t, ((tag c.tagA (dlong q u t)) ∘ (fun i : B.E σ => i.val)) * start q t

def left (v : V) (u : M) : Cards B.J ℤ :=
  ∑ t, stop q v t * tag c.tagB (dshort q t u)

lemma right_apply (u i γ) :
    right q u i γ = ((q γ).toLong (c.tagA i.val γ) *ᵥ (q γ).init i) u := by
  rw [right,Finset.sum_apply,LC.sum_apply]; rfl

lemma left_apply (v u j γ) :
    left q v u j γ = ((q γ).final j * (q γ).toShort (c.tagB j γ)) v u := by
  rw [left,Finset.sum_apply,LC.sum_apply]; rfl

lemma ink_right (u) :
    e.eligible.ink (right q u) =
      ∑ t, e.a.ink (tag c.tagA (dlong q u t)) * e.eligible.ink (start q t) := by
  rw [right,map_sum]
  exact Finset.sum_congr rfl fun t _ => (e.a.ink_mul_restrict ..).symm

def Fine (K : ℕ) (r : V → ℂ) : Prop :=
  ∀ γ, ∃ g lam, (q γ).Good K r γ g lam

lemma long_eq (h : Fine q K r) (v) :
    long q e v =
      ∑ u, e.b.ink (left q v u) * e.eligible.ink (right q u) := by
  ext γ
  obtain ⟨_,_,h⟩ := h γ
  simp only [long,LC.sum_apply,daub_apply,LocallyConstant.mul_apply,Bin.ink_apply,
    Finset.mul_sum,Finset.sum_mul]
  conv => rhs; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  change (q γ).label i j v • _ = _
  simp only [smul_mul_assoc]
  simp only [mul_smul_comm,← mul_smul,left_apply,right_apply]
  rw [← Finset.sum_smul,h.factor,← Matrix.mulVec_mulVec]
  rfl

lemma cancel (h : Fine q K r) (v u) :
    ∑ t, left q v t * tag c.tagB (dlong q t u) = stop q v u := by
  ext j γ
  obtain ⟨_,_,h⟩ := h γ
  rw [Finset.sum_apply,LC.sum_apply]
  simp only [Pi.mul_apply,LocallyConstant.mul_apply,left_apply]
  change ((q γ).final j * (q γ).toShort (c.tagB j γ) *
    (q γ).toLong (c.tagB j γ)) v u = _
  rw [Matrix.mul_assoc,h.undo,Matrix.mul_one]; rfl

lemma diff (h : Fine q K r) (v) :
    long q e v - short q e v =
      ∑ t, ∑ u, e.b.ink (left q v u) *
        (e.a.ink (tag c.tagA (dlong q u t)) - e.b.ink (tag c.tagB (dlong q u t))) *
        e.eligible.ink (start q t) := by
  simp only [mul_sub,sub_mul,Finset.sum_sub_distrib]
  refine congrArg₂ _ ?_ ?_
  · simp only [long_eq q e h,ink_right, Finset.mul_sum, mul_assoc]
    rw [Finset.sum_comm]
  · simp_rw [short, ← Finset.sum_mul, ← map_mul, ← map_sum, cancel q h]

end

open Spine _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

variable {I : Type*} {n : I → ℕ} {B : I → Bridge} {c : ∀ i, (B i).Cloud (n i) σ}
  {q : ∀ i, Sec (View V M T (c i))} {e : ∀ i, Dyad R (B i) σ}
  {S : Spine O R s} [O.Laws] [O.Complete] [S.Laws]

variable (hf : ∀ i, Fine (q i) K r) (h : S.Chill c e)
include h hf

lemma start_pc (u) :
    S.Pace (pc ∘ n) 1 (fun i => (e i).eligible.ink (start (q i) u)) :=
  h.eligible.pace (w := shortScale ∘ n) (x := fun i => start (q i) u) (fun i a γ =>
    let ⟨_,_,h⟩ := hf i γ; h.short_init a u)
    ((BSD.P4.XY.poly_log.pow 5).comp n)

lemma stop_pc (v u) :
    S.Pace (pc ∘ n) 1 (fun i => (e i).b.ink (stop (q i) v u)) :=
  h.b.pace (w := shortScale ∘ n) (x := fun i => stop (q i) v u) (fun i j γ =>
    let ⟨_,_,h⟩ := hf i γ; h.short_final j v u)
    ((BSD.P4.XY.poly_log.pow 5).comp n)

lemma short_pc (v) :
    S.Pace (pc ∘ n) 2 (fun i => short (q i) (e i) v) :=
  Pace.sum Finset.univ (fun u _ => (stop_pc hf h v u).mul (start_pc hf h u))

lemma left_base (v u) :
    S.Base n 2 (fun i => (e i).b.ink (left (q i) v u)) := by
  simp only [left,map_sum,map_mul]
  refine Pace.sum _ (fun t _ => ((stop_pc hf h v t).mono (BSD.P4.XY.poly_pc.comp n)).mul (e := 1) ?_)
  exact h.b.pace (x := fun i => tag (c i).tagB (dshort (q i) t u))
    (w := fun i => (n i : ℝ)^K)
    (fun i j γ => let ⟨_,_,h⟩ := hf i γ; h.deck_short _ _ _) (.pow (.refl _) K)

lemma long_dark (v) :
    S.Dark n 4 (fun i => long (q i) (e i) v - short (q i) (e i) v) := by
  simp_rw [diff _ _ (hf _)]
  refine Dark.sum _ fun t _ => Dark.sum _ fun u _ => ?_
  exact ((left_base hf h v u).mul_dark
    (h.bleak.bleak (x := fun i => dlong (q i) u t) (w := fun i => (n i : ℝ)^K)
      (fun i a γ => let ⟨_,_,h⟩ := hf i γ; h.deck_long a u t) (.pow (.refl _) K))).mul_base
        ((start_pc hf h t).mono (BSD.P4.XY.poly_pc.comp n))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Curtains
