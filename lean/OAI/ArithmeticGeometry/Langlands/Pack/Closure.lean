module

public import OAI.ArithmeticGeometry.Langlands.Pack.Padic
import OAI.ArithmeticGeometry.Langlands.Pack.FF.Fall
import OAI.ArithmeticGeometry.Langlands.Pack.Algebraic
import OAI.ArithmeticGeometry.Langlands.Pack.NF.CornerFall
import OAI.ArithmeticGeometry.Langlands.Pack.Isolate

/-!
# Closure of both scalar arithmetic arguments
-/

namespace OAI.ArithmeticGeometry.Langlands.Pack

variable {K : Type} [NontriviallyNormedField K] [CharZero K] [Ground K] {b : PhaseBase K}

theorem realizes (hb : GoodPhase b)
    {d : ℤ} {s : Seq K} (ps : PowerSum s) (tr : Transfer (twisted d s))
    (no : NoDeep True b s ∨ (NoSpill b s ∧ NoTight b s))
    {z : K} (hz : IsAlgebraic ℚ z) :
    ∃ (E : IntermediateField ℚ K) (t : Seq E),
      FiniteDimensional ℚ E ∧ z ∈ E ∧ NF.Realizes E.val.toRingHom s t := by
  have alg : ∀ p j, 0 < j → IsAlgebraic ℚ (s p j) := by
    intro p j jp
    by_contra nt
    exact FF.no_world no (world_of_transcendental hb ps tr p j jp nt)
  obtain ⟨E,fd,ze,h⟩ := one_field hb tr alg hz
  refine ⟨E,(fun p j => if jp : 0 < j then ⟨_, h p j jp⟩ else 0),
      fd,ze,fun p j jp => ?_⟩
  simp only [dite_eq_left jp]
  rfl

theorem arithmetic (hb : GoodPhase b) :
    Theorem K b := by
  intro s ps d tr chain corner localPack shallow deep
  have zero_twist : twisted 0 s = s := by
    funext p j
    simp [twisted]
  have tr₀ : Transfer (twisted 0 s) := zero_twist.symm ▸ tr

  have house : House s := by
    intro z hz
    obtain ⟨E,t,fd,ze,r⟩ := realizes hb ps tr₀ (.inl deep) hz
    let := NumberField.of_module_finite ℚ E
    obtain ⟨C,cp,h⟩ := NF.sharp_house (r.rule tr₀ d chain)
    exact ⟨E,t,C,fd,ze,cp,fun p j jp => ⟨r p j jp,h p j jp⟩⟩
  refine ⟨house, roots_integral s house ?_⟩
  obtain ⟨E,t,fd,-,r⟩ := realizes hb ps tr₀ (.inl deep) isIntegral_zero.isAlgebraic
  let := NumberField.of_module_finite ℚ E
  have poly := (r.doubles tr₀).poly
  have rule := r.rule tr₀ d chain
  obtain ⟨S,broad,cheap⟩ := r.screen poly rule hb localPack
  have fr := r.frozen poly hb shallow S (broad.timely rule) cheap
  exact r.tinyDen poly rule broad fr corner

public theorem paper8Arithmetic : Paper8Arithmetic := by
  exact arithmetic goodPhase_realBase

theorem spill (hb : GoodPhase b) :
    SpillTheorem K b := by
  intro s ps d tr no tight shallow
  obtain ⟨E,t,fd,-,r⟩ := realizes hb ps tr (.inr ⟨no,tight⟩) isIntegral_zero.isAlgebraic
  let := NumberField.of_module_finite ℚ E
  have poly := (r.doubles tr).poly
  have lift (p) (n : ℕ) (h : IsIntegral ℤ ((n:E) * t p 1)) :
      IsIntegral ℤ ((n:K) * s p 1) := by
    rw [← r p 1 one_pos]
    have hi := h.map E.val.toRingHom.toIntAlgHom
    rw [map_mul,map_natCast] at hi
    exact hi
  constructor
  · obtain ⟨C,m,cp,h⟩ := NF.poly_house poly
    refine ⟨E,C,m,fd,cp,fun p => ?_⟩
    obtain ⟨bound,n,np,size,int⟩ := h p
    exact ⟨t p 1,r p 1 one_pos,bound,n,np,size,lift _ _ int⟩
  · obtain ⟨_,motor⟩ := NF.motor E.val.toRingHom hb
    have cheap := (r.spill motor).cheap (NF.fit poly) no
    obtain ⟨n,ε,np,ep,h⟩ := r.frozen poly hb shallow _ (timely_univ _) cheap
    refine ⟨n,ε,np,ep,?_⟩
    simp only [masked_univ] at h
    filter_upwards [h] with T hT
    obtain ⟨exc,small,frozen⟩ := hT
    have incl : band T (T+1) ⊆ window T := band_mono (by linarith) (by linarith)
    exact ⟨exc,small,fun p hp pe => lift p n (frozen p (incl hp) pe)⟩

public theorem spillArithmetic : SpillArithmetic := by
  exact fun _ _ => spill goodPhase_pfrac

end OAI.ArithmeticGeometry.Langlands.Pack
