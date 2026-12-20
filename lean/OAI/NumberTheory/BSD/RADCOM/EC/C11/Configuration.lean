module

public import OAI.NumberTheory.BSD.RADCOM.EC.C11.Parallel

/-!
# Simultaneous divisor configuration for incidence

Parallel families for two positive and two negative directions. One
common set of samples (and augmentation on negatives) including all
crossings. Multipliers and site-matching scalar matrices.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C11EC

open CategoryTheory AG AG.Space

variable {I J K : Type} {X Y : Space KB} {R : LR KB}

namespace Scene

variable {u v : BVec} (P : Parallel u) (Q : Parallel v)

abbrev Sample (P : Parallel u) (D : Finset Γ) := (_ : Fin P.k) × D

def site {D : Finset Γ} (x : Sample P D) : Tor2 := pathT (P.a x.1) u x.2

/-- Multipliers carry positive divisor to negative augmentation. -/
structure Link (D : Finset Γ) where
  c : Fin Q.k → M.Fn
  mem j : c j ∈ (divL D - P.Z.pull (Q.g j)).sects
  mul j : divS D = c j * (Q.g j).comap P.z
  coeff : Matrix (Sample Q D) (Sample P D) KB
  row (j : Fin Q.k) (x : D) :
    (evalT (c j) x = 0 ∧ ∀ y, coeff ⟨j,x⟩ y = 0) ∨
      ∃ y, site P y = site Q ⟨j,x⟩ ∧ coeff ⟨j,x⟩ y = evalT (c j) x ∧
        ∀ z, z ≠ y → coeff ⟨j,x⟩ z = 0

variable {P Q} {D : Finset Γ}

lemma Link.support (l : Link P Q D) {x y} (h : l.coeff x y ≠ 0) :
    site P y = site Q x := by
  rcases x with ⟨j,x⟩
  rcases l.row j x with k|⟨z,e,_,k⟩
  · exact (h (k.2 y)).elim
  · rwa [show y = z from by_contra (fun n => h (k y n))]

lemma perp_swap (u v : BVec) : perp v ⬝ᵥ u = -(perp u ⬝ᵥ v) := by
  rw [perp_dot, perp_dot]; ring

lemma exists_link [CodeFacts] (huv : perp u ⬝ᵥ v ≠ 0)
    (hu : ∀ j, P.crossings (Q.a j) v ⊆ D)
    (hv : ∀ i, Q.crossings (P.a i) u ⊆ D) :
    Nonempty (Link P Q D) := by
  classical
  choose c hc he using fun j => P.divide (Q.a j) v huv (hu j)
  have hex (j : Fin Q.k) (x : D) :
      ∃ r : Sample P D → KB,
        (evalT (c j) x = 0 ∧ ∀ y, r y = 0) ∨
          ∃ y, site P y = site Q ⟨j,x⟩ ∧ r y = evalT (c j) x ∧
            ∀ z, z ≠ y → r z = 0 := by
    have h := (evalT_divS_zero D x).mpr x.property
    rw [he j, map_mul, Pi.mul_apply, mul_eq_zero] at h
    rcases h with h|h
    · exact ⟨0, .inl ⟨h, fun _ => rfl⟩⟩
    rw [evalT_apply, Hom.comap_apply, path_torpt, P.image] at h
    obtain ⟨i,y,e⟩ := h
    have hy : y ∈ D := by
      apply hv i
      rw [← Q.crossing _ _ (by rwa [perp_swap, neg_ne_zero]),
        evalT_apply, Hom.comap_apply, path_torpt, Q.image, e]
      exact ⟨j, x, rfl⟩
    let z : Sample P D := ⟨i,⟨y,hy⟩⟩
    exact ⟨Pi.single z (evalT (c j) x),
      .inr ⟨z,e,Pi.single_eq_same _ _,fun _ n => Pi.single_eq_of_ne n _⟩⟩
  choose r hr using hex
  exact ⟨⟨c,hc,he, Matrix.of (fun x => r x.1 x.2), hr⟩⟩

/-- Shared positive/negative divisors with crossing data. -/
structure Config (p q : Bool → BVec) where
  pos i : Parallel (p i)
  neg j : Parallel (q j)
  samples : Finset Γ
  link (i j) : Link (pos i) (neg j) samples

structure Pos (P : Parallel u) (D : Finset Γ) (B : BMat) : Prop where
  val_pos : 0 < qval B u
  large : qval B u < D.card
  ample : BinPos (B + P.weight)

structure Neg (Q : Parallel v) (D : Finset Γ) (B : BMat) : Prop where
  val_neg : qval B v < 0
  large : -qval B v < D.card
  ample : BinPos (-(B - Q.weight))

variable {p q : Bool → BVec}

structure Config.Good (C : Config p q) (B : BMat) : Prop where
  pos i : Pos (C.pos i) C.samples B
  neg j : Neg (C.neg j) C.samples B

variable {α : Type} [Finite α]

open Filter

lemma exists_pos (hu : IsCoprime (u 0) (u 1))
    (B : α → BMat) (hs : ∀ t, (B t).IsSymm) (hp : ∀ t, 0 < qval (B t) u) :
    ∃ P : Parallel u, ∀ t, BinPos (B t + P.weight) := by
  have h : ∀ᶠ k : ℕ in atTop, ∀ t, -(B t).det < (k : ℤ) :=
    eventually_all.mpr fun t =>
      (eventually_gt_atTop (-(B t).det).toNat).mono fun _ hk => by omega
  obtain ⟨k,hk⟩ := h.exists
  obtain ⟨P,rfl⟩ := Parallel.exists_card hu k
  refine ⟨P, fun t => BinPos.of_det_pos ((hs t).add P.width.symm) ?_ (w := u) ?_⟩
  · rw [Parallel.weight, det_add_smul_outer_perp]
    have h1 : 1 ≤ qval (B t) u := hp t
    have h2 : (P.k : ℤ) ≤ P.k * qval (B t) u := by
      simpa using mul_le_mul_of_nonneg_left h1 (Int.natCast_nonneg P.k)
    rw [add_comm]
    exact neg_lt_iff_pos_add.mp ((hk t).trans_le h2)
  · rw [add_qval, P.qzero, add_zero]
    exact hp t

lemma transverse {B : BMat} (hs : B.IsSymm) (h : BinPos (B+P.weight)) (hv : qval B v < 0) :
    perp u ⬝ᵥ v ≠ 0 := by
  intro e
  have k := h.qval_nonneg (hs.add P.width.symm) v
  rw [add_qval, Parallel.weight, smul_qval, qval_outer, e] at k
  exact hv.not_ge (by simpa using k)

lemma exists_neg (hv : IsCoprime (v 0) (v 1))
    (B : α → BMat) (hs : ∀ t, (B t).IsSymm) (hn : ∀ t, qval (B t) v < 0) :
    ∃ Q : Parallel v, ∀ t, BinPos (-(B t - Q.weight)) := by
  obtain ⟨Q,hQ⟩ := exists_pos hv (fun t => -B t) (fun t => (hs t).neg)
    (fun t => by rw [neg_qval]; exact neg_pos.mpr (hn t))
  exact ⟨Q, fun t => by rw [sub_eq_add_neg, neg_add, neg_neg]; exact hQ t⟩

private lemma eventually_large (m : ℤ) : ∀ᶠ D : Finset Γ in atTop, m < D.card := by
  obtain ⟨s,_,hs⟩ := Infinite.exists_superset_card_eq (∅ : Finset Γ) (m.toNat + 1) (by simp)
  exact (eventually_ge_atTop s).mono fun _ h => by have := Finset.card_le_card h; omega

variable (P Q)

lemma eventually_link [CodeFacts] (huv : perp u ⬝ᵥ v ≠ 0) :
    ∀ᶠ D : Finset Γ in atTop, Nonempty (Link P Q D) :=
  ((eventually_all.mpr fun j => eventually_ge_atTop (P.crossings (Q.a j) v)).and
    (eventually_all.mpr fun i => eventually_ge_atTop (Q.crossings (P.a i) u))).mono
    fun _ h => exists_link huv h.1 h.2

lemma exists_config [CodeFacts] [Nonempty α] (B : α → BMat)
    (hp : ∀ i, IsCoprime (p i 0) (p i 1))
    (hq : ∀ j, IsCoprime (q j 0) (q j 1))
    (hs : ∀ t, (B t).IsSymm)
    (hpos : ∀ i t, 0 < qval (B t) (p i))
    (hneg : ∀ j t, qval (B t) (q j) < 0) :
    ∃ C : Config p q, ∀ t, C.Good (B t) := by
  classical
  choose P hP using fun i => exists_pos (hp i) B hs (hpos i)
  choose Q hQ using fun j => exists_neg (hq j) B hs (hneg j)
  let t₀ : α := Classical.ofNonempty
  obtain ⟨D,hsz,hsz',hl⟩ := ((eventually_all.mpr fun i => eventually_all.mpr fun t =>
      eventually_large (qval (B t) (p i))).and
    ((eventually_all.mpr fun j => eventually_all.mpr fun t =>
      eventually_large (-qval (B t) (q j))).and
    (eventually_all.mpr fun i => eventually_all.mpr fun j =>
      eventually_link (P i) (Q j) (transverse (hs t₀) (hP i t₀) (hneg j t₀))))).exists
  exact ⟨⟨P,Q,D,fun i j => (hl i j).some⟩, fun t =>
    ⟨fun i => ⟨hpos i t, hsz i t, hP i t⟩, fun j => ⟨hneg j t, hsz' j t, hQ j t⟩⟩⟩

end Scene
end OAI.NumberTheory.BSD.RADCOM.C11EC
