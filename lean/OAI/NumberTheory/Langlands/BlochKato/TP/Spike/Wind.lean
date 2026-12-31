module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Spike.Deck

/-!
# Projective translation family from single-axis movers
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Spike

open Pack Pad

variable {P R : Type} [AddCommGroup P] [Lattice P] [Module ℝ P] [Poles P]
variable [CommRing R] {n : ℕ}

def pointed (i : Fin n) (p : P) : Local P n :=
  (Pi.single i p, 0)

lemma offset_pointed (i : Fin n) (p : P) :
    offset (pointed i p) = pointed i (Poles.offset p) := by
  refine Prod.ext ?_ rfl
  funext j
  simp only [offset, LinearMap.coe_mk, AddHom.coe_mk, pointed]
  obtain rfl | h := eq_or_ne j i
  · simp
  · simp [h]

lemma cover_pointed (i : Fin n) (p : P) :
    cover (pointed i p) = Pi.single (.inl i) (Poles.cover p) := by
  funext j
  rcases j with j | j
  · obtain rfl | h := eq_or_ne j i
    · simp [cover, pointed]
    · simp [cover, pointed, h]
  · simp [cover, pointed]

lemma sum_cover_pointed (p : Fin n → P) :
    ∑ i, cover (pointed i (p i)) = cover ((p, 0) : Local P n) := by
  funext j
  rcases j with j | j <;> simp [cover_pointed, Pi.single_apply, cover]

structure Wind (B : Budget R (Flat n)) (w : Fin n → P → R) : Prop where
  zero (i) : w i 0 = 1
  off (i p) : w i (Poles.offset p) = w i p
  inv (i p) : w i p * w i (-p) = 1
  cor (i p q) : ∃ z ∈ B.box 0, w i p * w i q = w i (p+q) * z
  cost (i p) : w i p ∈ B.box (cover (pointed i (Poles.offset p)))
  static (i p) : B.Static (w i p)

def gust (w : Fin n → P → R) (p : Local P n) := ∏ i, w i (p.1 i)

namespace Wind

variable {B : Budget R (Flat n)} {w : Fin n → P → R}
variable (h : Wind B w)

private lemma prod_mem (f : Fin n → R) (c : Fin n → Flat n)
    (hf : ∀ i, f i ∈ B.box (c i)) (s : Finset (Fin n)) :
    ∏ i ∈ s, f i ∈ B.box (∑ i ∈ s, c i) := by
  induction s using Finset.induction_on with
  | empty => simpa using B.one_mem
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact B.mul_mem (hf i) ih

include h

lemma gust_pointed (i : Fin n) (p : P) : gust w (pointed i p) = w i p := by
  rw [gust, Finset.prod_eq_single i]
  · simp [pointed]
  · intro j _ hj
    simp [pointed, hj, h.zero]
  · simp

lemma projective : Projective B (gust w) where
  zero := by simp [gust, h.zero]
  inv p := by simp [gust, ←Finset.prod_mul_distrib, h.inv]
  off p := Finset.prod_congr rfl fun _ _ => h.off ..
  cost p := by
    simpa only [sum_cover_pointed] using!
      prod_mem _ _ (fun i => h.cost i (p.1 i)) Finset.univ
  cor p q := by
    choose z hz he using fun i => h.cor i (p.1 i) (q.1 i)
    refine ⟨∏ i, z i, by simpa using prod_mem _ _ hz Finset.univ, ?_⟩
    simp [gust, ←Finset.prod_mul_distrib, he]
  static _ := B.static.prod_mem (fun _ _ => h.static _ _)

lemma own (i : Fin n) (p : P) :
    w i p ∈ deck B (gust w) (pointed i (Poles.offset p)) := by
  simpa [h.gust_pointed, offset_pointed] using h.projective.own (pointed i p)

end Wind

omit [AddCommGroup P] [Lattice P] [Module ℝ P] [Poles P] in
lemma gust_equivar {E : Point} [Module E.R R] (w : Fin n → P → R)
    (he : ∀ i p, E.Equivar (w i p * ·)) (p) :
    E.Equivar (gust w p * ·) := by
  intro m x
  unfold gust
  dsimp
  generalize (Finset.univ : Finset (Fin n)) = s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, mul_assoc, mul_assoc, ih]
    exact he _ _ _ _

end OAI.NumberTheory.Langlands.BlochKato.TP.Spike
