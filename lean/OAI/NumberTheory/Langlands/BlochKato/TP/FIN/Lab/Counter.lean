module

public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab.Pilot

/-!
# Interface: a high raise is invertible up to a treble factor
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab


open BKF Local

variable {p : ℕ} {R : Type} [Ring R] {V U : Type} [AddCommGroup V] [Module R V]
  [AddCommGroup U] [Module R U]

section
variable {A I J : Type} [Fintype J]
variable {c : A → Module.End R V}

lemma via_apply (M : Matrix I J A) (v) (i) :
    via c M v i = ∑ j, c (M i j) (v j) := rfl

lemma via_natural {b : A → Module.End R U} (f : V →ₗ[R] U)
    (h : ∀ t v, f (c t v) = b t (f v)) (M : Matrix I J A) (v) :
    across f (via c M v) = via b M (across f v) := by
  funext i
  change f (via c M v i) = _
  simp only [via_apply,map_sum,h]
  rfl

lemma via_mem {S : Type*} [SetLike S V] [AddSubmonoidClass S V]
    {G : S} (h : ∀ t, ∀ v ∈ G, c t v ∈ G) {v : J → V}
    (hv : ∀ j, v j ∈ G) (M : Matrix I J A) (i) :
    via c M v i ∈ G :=
  sum_mem fun j _ => h _ _ (hv j)

lemma via_gain [Finite I] {g : Gauge R p V} {k}
    (h : ∀ t, g.Gain g k (c t)) (M : Matrix I J A) :
    (Gauge.pi fun _ => g).Gain (Gauge.pi fun _ => g) k (via c M) :=
  fun _ hv => (Gauge.pi_ball ..).mpr fun _ => sum_mem fun _ _ => h _ (hv _ trivial)
end

lemma via_comm {A I J : Type} [Fintype J] [CommRing A]
    (c : A →+* Module.End R V) (t) (M : Matrix I J A) (v) :
    via c M (across (c t) v) = across (c t) (via c M v) := by
  refine (via_natural _ (fun s v => ?_) M v).symm
  change (c t * c s) v = (c s * c t) v
  rw [← map_mul,← map_mul,mul_comm]

namespace Panel

variable [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]
variable (d : Panel p) (K : Kit p ι)

/-- A dual certificate for the high frequency raise. -/
structure Counter (M : Matrix ι ι (Light p)) : Prop where
  low_ok : ∀ k ∈ d.bass K.w, ∃ j : ℕ, k = p^j
  high_ok : ∀ k ∈ d.treble K.w, 2 ≤ k
  left {R V : Type} [Ring R] [AddCommGroup V] [Module R V]
    (c : Light p →+* Module.End R V) (v) :
    via c M (d.next K c v) = Gauge.high p (across (c d.beatZ)) (d.treble K.w) v
  right {R V : Type} [Ring R] [AddCommGroup V] [Module R V]
    (c : Light p →+* Module.End R V) (v) :
    d.next K c (via c M v) = Gauge.high p (across (c d.beatZ)) (d.treble K.w) v

end Panel

end OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab
