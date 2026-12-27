module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Vapor.Bears

/-!
# Lifting a filtered column

A low-cutoff Bears lift of a column in negative filtration
after paying in-band legs.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Vapor
open CategoryTheory Common.Hodge Disk P3

variable {p : Nat.Primes} {a b c d : ℝ} {τ : ℕ} (A : Primary)

private lemma low_lift (ha : d ≤ a) (P : Matrix A.obj.ι Unit (BDRPlus p)) :
    ∃ v : Matrix A.obj.ι Unit (Vapor p a b τ), Bears (.ins (.plus A) () d) (P.map (incPlus p)) v := by
  have ex (i j : ℤ) :
      ∃ C : Matrix A.obj.ι Unit (BDRPlus p), j ≤ i → C.map (incPlus p) =
        (((A.obj.localRep p).frame j).map (Mer.eval p i)).inv * P.map (incPlus p) := by
    by_cases h : j ≤ i
    · obtain ⟨M,hM⟩ := ((A.isFrame p j).high h).inv
      exact ⟨M * P, fun _ => by rw [Matrix.map_mul,hM]⟩
    · exact ⟨0, fun h' => (h h').elim⟩
  choose C hc using ex
  choose v _ hv using fun l m =>
    realize a b (τ := τ) fun i => (freq p d).map
      (fun j => algebraMap _ _ (C i j l m))
  refine ⟨.of v, fun q i hi => ⟨_, hc i (freq p d q) ?_, ?_⟩⟩
  · exact (freq_mono q ha).trans (Finset.mem_Ico.mp hi).1
  · exact Matrix.ext fun l m => (hv l m q i hi).symm

private lemma low_lift_fil (ha : d ≤ a) (k : ℕ) {u : A.dR p}
    (hu : u ∈ DR.fil (base p) (A.obj.localRep p).V (-k)) :
    ∃ v : Matrix A.obj.ι Unit (Vapor p a b τ),
      Bears (.ins (.plus A) () d) (BDR.t p ^ k • A.periodCol u) v := by
  have ex (l m) : ∃ z, incPlus p z = (BDR.t p ^ k • A.periodCol u) l m := by
    rw [Matrix.smul_apply, smul_eq_mul, mul_comm]
    refine (BDR.mem_plus ..).mp ?_
    have hm := (Periods.mem_fil_iff_col (-k) _).mp hu l
    erw [BDR.mem_fil, zpow_neg,zpow_natCast,div_inv_eq_mul] at hm
    exact hm
  choose Z hz using ex
  rw [← show (Matrix.of Z).map (incPlus p) = _ from Matrix.ext hz]
  exact low_lift A ha _

private lemma push_smul {k l R S F : Type} [CommRing R] [CommRing S]
    [FunLike F R S] [RingHomClass F R S] (f : F) (r : R) (M : Matrix k l R) :
    (r • M).map f = f r • M.map f :=
  Matrix.ext fun i j => map_mul f r (M i j)

lemma Bears.t_pow {I J : Type} {x : Wrd I} {P : Matrix x.ι J (BDR p)}
    {v : Matrix x.ι J (Vapor p a b τ)} (h : Bears x P v) (k : ℕ) :
    Bears x (BDR.t p ^ k • P)
      (ofG p a b τ (.const _ (algebraMap _ _ (BDRPlus.t p))) ^ k • v) := by
  intro q i hi
  obtain ⟨C,hc,hj⟩ := h q i hi
  refine ⟨BDRPlus.t p ^ k • C, ?_, ?_⟩
  · rw [push_smul, map_pow,hc, Matrix.mul_smul]
    rfl
  · rw [push_smul,push_smul,hj,map_pow,map_pow,eval_ofG]
    rfl

lemma col_asc_fil (hb : b ≤ c) (ha : d ≤ a) (hd : d ≤ c)
    (k : ℕ) (u : A.dR p)
    (hu : u ∈ DR.fil (base p) (A.obj.localRep p).V (-k)) :
    ∃ v : Matrix A.obj.ι Unit (Vapor p a b τ),
      (Brume.asc p A d c).map (of p a b τ) * v =
        of p a b τ (Brume.xi p a b ^ k) • col A a b τ c u := by
  obtain ⟨v,hv⟩ := low_lift_fil (τ := τ) (b := b) A ha k hu
  have h := hv.map (y := Wrd.ins (.plus A) () c) (𝟙 A.obj) (Brume.dew_asc p A hd ())
  erw [show Coeff.Hom.matrix (𝟙 A.obj) = 1 from rfl, Matrix.castInt_one, Matrix.one_mul] at h
  have e := h.unique ((Bears.single A hb u ()).t_pow k)
  obtain ⟨z,hz⟩ := ((assoc_t p a b τ).pow_pow (n := k)).symm
  refine ⟨z.val • v, ?_⟩
  erw [Matrix.mul_smul,e,smul_smul,mul_comm z.val,hz,map_pow]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Vapor
