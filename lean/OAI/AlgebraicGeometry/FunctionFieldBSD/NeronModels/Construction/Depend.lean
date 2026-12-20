module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.NeronModels.Construction.Sample

/-! If no sample is available, find a dependence modulo the parameter. -/

@[expose] public section
noncomputable section

open CategoryTheory Limits _root_.AlgebraicGeometry

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Neron

open IsLocalRing

variable {B : Base} {X : SFT B.X} [Smooth X.π] {z : X.X} {n : ℕ} {v : B.V}

private lemma sample_of_nondvd (tz : FibTop X.π z)
    {a : (X.power n).X} (e : (X.power n).π a = X.π z) (ha : (X.power n).π a = v.x)
    {ψ : Fin n → X.X.Os z →+* (X.power n).X.Os a} (r : Reads (osPt a) ψ)
    {w : Fin n → X.X.Os z} (d : ¬ (overOs ha).par ∣ delta ψ w) :
    Sample z w := by
  let P := Ideal.span {(overOs ha).par}
  have : P.IsPrime := (Ideal.span_singleton_prime (os_prime ha).ne_zero).mpr (os_prime ha)
  let c := algebraMap ((X.power n).X.Os a) (Localization.AtPrime P)
  apply (r.map c rfl).sample tz
  · have h := ((overOs ha).map_or_horiz c).resolve_right (by
      rw [(overOs ha).horiz_map_iff]
      exact (IsLocalization.AtPrime.to_map_mem_maximal_iff _ P _).mpr (Ideal.subset_span rfl))
    rw [← e,ha]
    exact h
  · rw [← map_delta]
    exact (IsLocalization.AtPrime.isUnit_to_map_iff _ P _).mpr
      (fun h => d (Ideal.mem_span_singleton.mp h))

private lemma sample_ring (tz : FibTop X.π z) (hz : X.π z = v.x)
    {R : Type} [CommRing R] [IsLocalRing R]
    (c : v.O →+* R) (hc : c v.uniformizer = 0)
    {w : Fin n → X.X.Os z} (φ : Fin n → X.X.Os z →+* R)
    (d : delta φ w ≠ 0) (p : ∀ i, (φ i).comp (overOs hz).hom = c) :
    Sample z w := by
  let s := v.localPt.map c
  have u : Over v v.localPt := Scheme.pt.support_ptOs ..
  have i : u.hom = RingHom.id _ := Over.localPt_inj v (u.map_hom.trans v.localPt.map_id.symm)
  have hs : Over v s := (u.map_or_horiz c).resolve_right (by
    rw [u.horiz_map_iff, Over.par, i,RingHom.id_apply,hc]
    exact not_isUnit_zero)
  have zp : hs.par = 0 := by rwa [← u.map_par c rfl hs, Over.par, i,RingHom.id_apply]
  obtain ⟨x,r⟩ := reads_make (φ := φ) (s := s) (fun j => by
    rw [← (overOs hz).map_hom, Scheme.pt.map_map, p])
  have e : s.support = X.π z := by rw [hz]; exact hs
  obtain ⟨ψ,r',g⟩ := r.stalk tz e rfl
  have b := (base_loc x).trans e
  apply sample_of_nondvd tz b (b.trans hz) r'
  intro dd
  have := map_dvd (x.val.evalOs' (loc x) rfl) dd
  obtain ⟨k,_⟩ := mv_osPt x rfl
  rw [g, Over.map_par _ _ k hs, zp, zero_dvd_iff] at this
  exact d this

lemma dep_of_no_sample (tz : FibTop X.π z) (hz : X.π z = v.x)
    (w : Fin n → X.X.Os z) (h : ¬ Sample z w) :
    ∃ (c : Fin n → v.O) (i : Fin n), IsUnit (c i) ∧
      (overOs hz).par ∣ ∑ j, (overOs hz).hom (c j) * w j := by
  let f := (overOs hz).hom
  let := (ResidueField.map f).toAlgebra
  have h' : ¬ LinearIndependent (ResidueField v.O) (fun i => residue _ (w i)) := by
    intro lin
    obtain ⟨T,_,_,c,φ,d,p⟩ := exists_delta lin
    apply h
    refine sample_ring tz hz (c.comp (residue _)) ?_
      (fun i => (φ i).comp (residue _)) d ?_
    · rw [RingHom.comp_apply, (residue_eq_zero_iff _).mpr
        (show v.uniformizer ∈ maximalIdeal v.O from v.irreducible_uniformizer.not_isUnit),
        map_zero]
    · intro i
      rw [← p i]
      exact RingHom.ext fun x => congrArg (φ i) (ResidueField.map_residue f x).symm
  obtain ⟨g,e,i,ni⟩ := Fintype.not_linearIndependent_iff.mp h'
  choose c hc using fun j => residue_surjective (g j)
  refine ⟨c,i,(isUnit_map_iff (residue _) _).mp (by rw [hc]; exact ni.isUnit),?_⟩
  rw [← Ideal.mem_span_singleton, ← tz.span hz, ← residue_eq_zero_iff, map_sum, ← e]
  exact Finset.sum_congr rfl fun j _ => by
    rw [map_mul, ← hc j,Algebra.smul_def, ← ResidueField.map_residue]
    rfl

end OAI.AlgebraicGeometry.FunctionFieldBSD.Neron
