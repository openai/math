module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.ThickenedCross.ScalarSystem
public import OAI.AlgebraicGeometry.FunctionFieldBSD.ThickenedCross.Adequate
public import OAI.AlgebraicGeometry.FunctionFieldBSD.ThickenedCross.ScalarPP

public section
noncomputable section
namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Panel

open _root_.AlgebraicGeometry BFlag Surf Jet Scheme

variable {k : Type} [Field k] [IsAlgClosed k] {d : ℕ} {P : Panel k d}
  [ExpansionLaw] [PrincipalLaw]

lemma Adequate.scalarSystem (h : P.Adequate) :
    ScalarSystem (fun n => P.merLine n 1) where
  sections n := by
    let E : (P.D n).TB Unit := 1
    have hE : E.Neutral := TB.neutral_one
    have := h.fd_sec hE
    let r := (LinearMap.proj ()) ∘ₗ P.secExp E
    have e : r.range = P.merLine n 1 ⊓ filtration k _ n none .vert 0 := by
      rw [LinearMap.range_comp, P.range_secExp hE]
      ext z
      constructor
      · rintro ⟨x,⟨hx,hv⟩,rfl⟩
        exact ⟨P.mem_merLine_one.mpr hx,hv ()⟩
      · rintro ⟨hz,hv⟩
        exact ⟨_, ⟨P.mem_merLine_one.mp hz, fun _ => hv⟩, rfl⟩
    rw [← e]
    infer_instance
  quotient n := by
    let E : (P.D n).TB Unit := 1
    have hE : E.Neutral := TB.neutral_one
    let := E.sheaf.scalar (P.baseD n).spSections
    have := h.fd_h hE
    let r := P.boundary E ∘ₗ LinearMap.pi (fun _ => LinearMap.id)
    have e : r.ker = P.zeroLine n 1 := by
      ext z
      exact (P.boundary_eq_zero_iff hE).trans P.mem_zeroLine_one.symm
    change FiniteDimensional k (_ ⧸ P.zeroLine n 1)
    rw [← e]
    exact r.quotKerEquivRange.symm.finiteDimensional
  lift h z hz := by
    change z ∈ (P.merLine _ 1).map (Jet.cut h).toLinearMap
    rwa [P.map_merLine_cut, map_one]

  multiplier n r := by
    let s := (r+1)/2
    let D : (Jet k (Mark d) n)ˣ := (prodAxis_isUnit.pow s).unit
    let g : Jet k (Mark d) n := (D⁻¹).val * Jet.x^r
    have e : prodAxis ^ s * g = Jet.x ^ r := D.mul_inv_cancel_left _
    have mem : g ∈ P.merLine n 1 := by
      rw [← P.prodAxis_pow_mul_merLine_iff s, e, one_mul]
      rw [show 2*s = r + (2*s - r) by omega, pow_add]
      simpa only [one_pow, mul_one] using
        P.merLine_mul (P.merLine_pow P.x_mem_merLine r)
          (P.merLine_pow (P.one_HD_mem_merLine (n := n)) (2*s-r))
    refine ⟨g, ?_, ⟨D, (mul_comm ..).trans e⟩, fun z hz => ?_⟩
    · rw [show ((r / 2 : ℕ) : ℤ) = r - (s : ℤ) by omega,
          ← hor_prodAxis_pow_mul, e]
      simpa using (hor_x (k := k) (d := n) (S := Mark d) (w := none)).pow r
    · simpa only [mul_one] using P.merLine_mul mem hz

end OAI.AlgebraicGeometry.FunctionFieldBSD.Panel
