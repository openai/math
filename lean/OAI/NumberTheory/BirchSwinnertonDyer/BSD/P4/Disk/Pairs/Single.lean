module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Disk.Pairs.Sandwich
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Regularity
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Disk.Saturation

/-!
# Single-leg modification
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open BSD.Common.Hodge

namespace BSD.P4.Disk.Pairs

variable {p : Nat.Primes} {ι : Type} [Fintype ι] [DecidableEq ι]

abbrev plus (p : Nat.Primes) := algebraMap (BDRPlus p) (BDR p)

lemma sandwich_legs (A B : MIso ι ι (Mer p)) (s : AInf p) :
    Sandwich (Mer.of p) (Mer.of p s) A B ↔
      ∀ i, Sandwich (plus p) (plus p (legPlus p i s)) (A.map (Mer.eval p i)) (B.map (Mer.eval p i)) := by
  constructor
  · intro h i
    rw [show plus p _ = _ from (Mer.eval_of p i s).symm]
    exact h.transport _ fun _ k => (Mer.descends_iff _).mp k _
  intro h
  constructor
  · refine (Mer.descends_iff _).mpr fun i => ?_
    rw [Matrix.map_mul]; exact (h i).upper
  · refine (Mer.descends_iff _).mpr fun i => ?_
    rw [scaleMap,Mer.eval_of,Matrix.map_mul]; exact (h i).lower

section
variable {R S : Type} [CommRing R] [CommRing S]

private lemma get_iso (f : R →+* S) (s : R) (hs : IsUnit (f s))
    (P : Matrix ι ι R) (h : Spans P (s • (1 : Matrix ι ι R))) :
    ∃ Q : MIso ι ι S, P.map f = Q.val ∧ Sandwich f (f s) 1 Q := by
  obtain ⟨u,hu⟩ := hs
  obtain ⟨X,hX⟩ := h
  have e : P.map f * ((↑(u⁻¹) : S) • X.map f) = 1 := by
    rw [Matrix.mul_smul,← Matrix.map_mul,← hX,scaleMap,Matrix.map_one _ (map_zero f) (map_one f),
      smul_smul,← hu,Units.inv_mul,one_smul]
  refine ⟨⟨_,_,e,mul_eq_one_comm.mp e⟩,rfl,?_,?_⟩
  · rw [MIso.inv_one,Matrix.one_mul]; exact ⟨P,rfl⟩
  · rw [MIso.val_one,Matrix.mul_one]
    change (f s • ((↑(u⁻¹) : S) • X.map f)).Descends _
    rw [smul_smul,← hu,Units.mul_inv,one_smul]
    exact ⟨X,rfl⟩

private lemma span (f : R →+* S) {A B : MIso ι ι S} {X Y : Matrix ι ι R}
    (ex : X.map f = A.val) (ey : Y.map f = B.val) (h : Spans X Y) :
    (A.inv * B.val).Descends f := by
  obtain ⟨T,rfl⟩ := h
  rw [← ey,Matrix.map_mul,ex,A.inv_val_mul]
  exact ⟨_,rfl⟩

end

private lemma single (i : ℤ) (w : ℕ) (T : MIso ι ι (BDR p)) (h : T.val.Descends (plus p))
    (k : (plus p (legPlus p i (AInf.xi p i ^ w)) • T.inv).Descends (plus p)) :
    ∃ Q : MIso ι ι (Mer p), (Q.map (Mer.eval p i)).SameLattice (plus p) T ∧
      ∀ j ≠ i, (Q.map (Mer.eval p j)).Descends (plus p) := by
  let s := AInf.xi p i ^ w
  obtain ⟨U,hU⟩ := h
  obtain ⟨V,hV⟩ := k
  obtain ⟨P,hP,h₁,h₂⟩ := Saturation.descend ((thick_legPlus p i).pow w (legPlus_xi_regular p i))
    (by rw [map_pow]; exact (legPlus_xi_regular p i).pow _)
    (by rw [map_pow]; exact pow_ne_zero _ (AInf.red_xi_ne_zero p i)) U V
    (by
      apply Matrix.map_injective (BDRPlus.inj p)
      beta_reduce
      rw [Matrix.map_mul,hU,hV,Matrix.mul_smul,T.val_inv,scaleMap,
        Matrix.map_one _ (map_zero _) (map_one _)])
    (by
      apply Matrix.map_injective (BDRPlus.inj p)
      beta_reduce
      rw [Matrix.map_mul,hV,hU,Matrix.smul_mul,T.inv_val,scaleMap,
        Matrix.map_one _ (map_zero _) (map_one _)])
  obtain ⟨Q,hQ,hq⟩ := get_iso (Mer.of p) s (by unfold s; rw [map_pow]; exact (Mer.isUnit_xi p i).pow _) P hP
  refine ⟨Q,?_,?_⟩
  · have e : (P.map (legPlus p i)).map (plus p) = (Q.map (Mer.eval p i)).val := by
      rw [MIso.val_map,← hQ]
      exact Matrix.ext fun _ _ => (Mer.eval_of p i _).symm
    exact MIso.Descends.of_injective (BDRPlus.inj p) (span _ e hU h₂) (span _ hU e h₁)
  · intro j ne
    have v := (sandwich_legs ..).mp hq j
    rw [MIso.map_one] at v
    have u : IsUnit (legPlus p j s) := by unfold s; rw [map_pow]; exact (legPlus_xi_unit p ne).pow _
    exact (v.same (BDRPlus.inj p) u).descends_right (.one _)

/-- Modify A at leg i to achieve M there. -/
lemma modify (i : ℤ) (w : ℕ) (M : MIso ι ι (BDR p)) (A : MIso ι ι (Mer p))
    (h : Sandwich (plus p) (plus p (BDRPlus.t p ^ w)) (A.map (Mer.eval p i)) M) :
    ∃ B : MIso ι ι (Mer p), (B.map (Mer.eval p i)).SameLattice (plus p) M ∧
      ∀ j ≠ i, (B.map (Mer.eval p j)).SameLattice (plus p) (A.map (Mer.eval p j)) := by
  have le : BDRPlus.t p ^ w ∣ legPlus p i (AInf.xi p i ^ w) := by
    rw [map_pow]; exact (legPlus_xi_assoc p i).pow_pow.dvd'
  obtain ⟨Q,v,d⟩ := single i w ((A.map (Mer.eval p i)).symm * M) h.upper (h.increase le).lower
  refine ⟨A * Q,?_,fun j ne => ?_⟩
  · have t := v.mul_left (A.map (Mer.eval p i))
    rw [MIso.mul_symm_mul,← MIso.map_mul] at t; exact t
  · rw [MIso.map_mul]; exact (MIso.SameLattice.of_mul _ (d j ne)).symm

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Disk.Pairs
