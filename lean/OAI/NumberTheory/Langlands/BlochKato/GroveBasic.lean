module

public import OAI.NumberTheory.Langlands.BlochKato.GroveDefs
import OAI.NumberTheory.Langlands.Concave.MoreauMap

/-!
# Passive insertion API
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato
open Cal

variable {κ : Type} {E : κ → Type} {a b c ab ac t : Rack E}

namespace Cal.Join

open Probability.Langlands

/-- Join from empty to a. -/
def start (a : Rack E) : Join (.nil E) a a :=
  (nil a).swap

lemma assoc_start (j : Join a b c) : Assoc (.start _) j j (.start _) :=
  ⟨fun i => Empty.elim i, fun _ => rfl, fun _ => rfl⟩

lemma square_start (j : Join a b c) : Square (.start _) j (.start _) j.swap :=
  ⟨fun i => Empty.elim i, fun _ => rfl, fun _ => rfl⟩

lemma plain_block (P : Cov.Point a.ι) (Q : Cov.Point b.ι) :
    (plain a b).block P Q = P.prod Q := by
  ext i j; rfl

lemma swapped_block (j : Join a b c) (P : Cov.Point a.ι) (Q : Cov.Point b.ι) :
    j.swap.block Q P = j.block P Q := by
  ext i k
  change (Matrix.fromBlocks _ _ _ _) ((Equiv.sumComm ..) (j.equiv.symm i))
      ((Equiv.sumComm ..) (j.equiv.symm k)) =
    Matrix.fromBlocks _ _ _ _ (j.equiv.symm i) (j.equiv.symm k)
  cases j.equiv.symm i <;> cases j.equiv.symm k <;> rfl

end Cal.Join
namespace SR.Grove.Law

variable {G : Grove E}

lemma ins_dist (H : G.Law) (j : Join a b c) (x y) (P) :
    dist (G.ins j x P) (G.ins j y P) = dist x y := by
  refine (sq_eq_sq₀ dist_nonneg dist_nonneg).mp ?_
  rw [H.chart]; simp

lemma ins_iso (H : G.Law) (j : Join a b c) (P) :
    Isometry (fun x => G.ins j x P) :=
  Isometry.of_dist_eq fun _ _ => H.ins_dist ..

lemma square (H : G.Law) {j : Join a b ab} {k : Join ab c t}
    {l : Join a c ac} {m : Join ac b t}
    (q : j.Square k l m) (x) (P) (Q) :
    G.ins k (G.ins j x P) Q = G.ins m (G.ins l x Q) P := by
  have q' : l.Assoc m (Join.plain b c).swap (j.group k) :=
    ⟨fun _ => (q.one _).symm, fun _ => (q.three _).symm, fun _ => (q.two _).symm⟩
  rw [H.assoc q', Join.swapped_block, H.assoc (j.assoc_group k)]

lemma start_ins (H : G.Law) (j : Join a b c) (x) (P) (Q) :
    G.ins (.start c) x (j.block P Q) = G.ins j (G.ins (.start a) x P) Q :=
  (H.assoc (j.assoc_start) ..).symm

lemma drop_o (H : G.Law) (j : Join a b c) : G.drop j (G.o c) = G.o a := by
  rw [←H.ins_o j, H.drop_ins]

/-! ### Envelopes -/
private lemma dropCarries (H : G.Law) (j : Join a b c) (i) :
    Concave.Carries (side (G.d c) i) (side (G.d a) i) (G.drop j) :=
  ⟨H.drop_le j, fun x hx => (H.drop_good j i x hx).1, fun x hx => (H.drop_good j i x hx).2⟩

private lemma insCarries (H : G.Law) (j : Join a b c) (P) (i) :
    Concave.Carries (side (G.d a) i) (side (G.d c) i) (fun x => G.ins j x P) :=
  ⟨fun x y => (H.ins_dist j x y P).le, fun x hx => (H.ins_good j P i x hx).1,
    fun x hx => (H.ins_good j P i x hx).2⟩

lemma env_ins (H : G.Law) (j : Join a b c) (i) (x) (P) {r} (hr : 0 < r) :
    (side (G.d c) i).M r (G.ins j x P) = (side (G.d a) i).M r x :=
  (H.insCarries j P i).M_round (H.dropCarries j i) (H.drop_ins ..) hr

lemma prox_ins (H : G.Law) (j : Join a b c) (i) (x) (P) {r} (hr : 0 < r) :
    (side (G.d c) i).prox r (G.ins j x P) = G.ins j ((side (G.d a) i).prox r x) P :=
  (H.insCarries j P i).prox_round (H.dropCarries j i) (H.drop_ins ..) hr

private lemma mix_carries {X Y : Type} [MetricSpace X] [MetricSpace Y]
    {D : DegreePair X} {D' : DegreePair Y} {u v} (hu : 0 < u) (hv : 0 < v)
    {T : X → Y} (h : ∀ i, Concave.Carries (side D i) (side D' i) T) :
    Concave.Carries (D.mix u v) (D'.mix u v) T := by
  refine ⟨(h false).dist_le, fun x hx => ⟨(h false).mem hx.1,(h true).mem hx.2⟩, ?_⟩
  intro x hx
  rw [D.mix_apply hu hv, D'.mix_apply hu hv]
  exact add_le_add (mul_le_mul_of_nonneg_left ((h false).le hx.1) hu.le)
    (mul_le_mul_of_nonneg_left ((h true).le hx.2) hv.le)

lemma surplus_ins (H : G.Law) (j : Join a b c) (x) (P) {u v} (hu : 0 < u) (hv : 0 < v) :
    (G.d c).surplus u v (G.ins j x P) = (G.d a).surplus u v x := by
  unfold DegreePair.surplus
  congr 1
  · congr 1
    · exact (mix_carries hu hv (H.insCarries j P)).M_round
        (mix_carries hu hv (H.dropCarries j)) (H.drop_ins ..) one_pos
    · congr 1; exact H.env_ins j false x P hu
  · congr 1; exact H.env_ins j true x P hv

end SR.Grove.Law

end OAI.NumberTheory.Langlands.BlochKato
