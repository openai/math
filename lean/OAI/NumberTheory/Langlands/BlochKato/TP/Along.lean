module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Band.Lip
public import OAI.NumberTheory.Langlands.BlochKato.TP.Measured
public import Mathlib.Algebra.Module.LinearMap.Defs

/-! # Changing cost coordinates -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP

variable {R : Type} [CommRing R] {U V : Type}
variable [AddCommGroup U] [AddCommGroup V] [Module ℝ U] [Module ℝ V]

namespace Layer

variable {A : Spectrum R} [PartialOrder U] [PartialOrder V]
variable {L : Layer A U} {M : Layer A V}

/-- Transport closedness along a monotone linear cost map. -/
theorem Closed.of_map (hc : L.Closed)
    (f : V →ₗ[ℝ] U) (hf : Monotone f)
    (h : ∀ I d, M.level I d = L.level I (f d)) : M.Closed := by
  intro I d e x he hx
  rw [h]
  have h0 : 0 ≤ f e := (map_zero f).symm.le.trans (hf he)
  refine hc h0 (fun ε hε => ?_)
  simpa only [h, map_add, map_smul] using hx ε hε

/-- Transport variable levels along a monotone linear cost map. -/
theorem family_of_map [IsOrderedAddMonoid U] [IsOrderedAddMonoid V]
    [PosSMulMono ℝ V] (hc : L.Closed)
    (f : V →ₗ[ℝ] U) (hf : Monotone f)
    (h : ∀ I d, M.level I d = L.level I (f d))
    {I : Band} {p : ℝ → V} (hp : I.Lip p) :
    M.family I p = L.family I (fun r => f (p r)) := by
  apply le_antisymm
  · intro x hx
    obtain ⟨a, ha⟩ := hp
    have h0 : 0 ≤ f a := (map_zero f).symm.le.trans (hf ha.nonneg)
    refine ⟨hx.1, fun J hJ d hd => hc h0 (fun ε hε => ?_)⟩
    apply J.induction_small (fun K => A.slice K x ∈ L.level K (d + ε • f a)) hε
    · intro K hK hk
      have hi := hK.trans hJ
      have := hx.2 K hi _ (fun _ hr => (ha.mono hi).small hk hr K.lo_mem)
      rw [h, map_add, map_smul] at this
      exact L.mono le_rfl (add_le_add (hd _ (Band.range_mono hK K.lo_mem)) le_rfl) this
    · intro _ _ _ _ hs hL hH
      rw [A.slice_split hs, L.split hs]
      exact AddSubgroup.add_mem_sup hL hH
  · intro x hx
    refine ⟨hx.1, fun J hJ d hd => ?_⟩
    rw [h]
    exact hx.2 J hJ _ (fun r hr => hf (hd r hr))

end Layer

namespace Budget

variable [Lattice U] [Lattice V] (B : Budget R U)
variable (f : V →ₗ[ℝ] U) (hf : ∀ x y, f (x ⊓ y) = f x ⊓ f y)

include hf in
private theorem monotone : Monotone f := by
  intro _ _ h
  exact inf_eq_left.mp (by rw [← hf, inf_eq_left.mpr h])

include hf in
/-- Pull a budget back along a linear inf-preserving map. -/
def along : Budget R V where
  toSpectrum := B.toSpectrum
  box d := B.box (f d)
  box_inf _ _ := by rw [hf, B.box_inf]
  one_mem := by rw [map_zero]; exact B.one_mem
  cut_mem := B.cut_mem
  mul_mem hx hy := by rw [map_add]; exact B.mul_mem hx hy

theorem along_box (d : V) : (B.along f hf).box d = B.box (f d) := rfl
theorem along_wire (I : Band) (d : V) : (B.along f hf).wire I d = B.wire I (f d) := rfl

theorem along_closed (hc : B.Closed) : (B.along f hf).Closed :=
  hc.of_map f (monotone f hf) (fun _ _ => rfl)

section

variable [IsOrderedAddMonoid U] [IsOrderedAddMonoid V] [PosSMulMono ℝ V]

theorem along_family (hc : B.Closed) {I : Band} {p : ℝ → V} (hp : I.Lip p) :
    (B.along f hf).family I p = B.family I (fun r => f (p r)) :=
  Layer.family_of_map hc f (monotone f hf) (fun _ _ => rfl) hp

theorem along_ray (hc : B.Closed) (I : Band) (d : V) :
    (B.along f hf).ray I d = B.ray I (f d) :=
  (B.along_family f hf hc (I.lip_smul d)).trans
    (B.layer.family_congr fun _ _ => map_smul ..)

theorem along_ribbon (hc : B.Closed) (I : Band) (s d : V) :
    (B.along f hf).ribbon I s d = B.ribbon I (f s) (f d) :=
  (B.along_family f hf hc (I.lip_affine s d)).trans
    (B.layer.family_congr fun _ _ => by rw [map_add, map_smul])

theorem along_luminous (hc : B.Closed) (h : B.Luminous) : (B.along f hf).Luminous := by
  intro d x hx
  rw [B.along_ray f hf hc] at hx ⊢
  exact h hx

end

variable (E : Point) [Module E.R R]

instance [B.FiniteLength E] : (B.along f hf).FiniteLength E :=
  ⟨B.stone E, fun I d => B.wire_compact E I (f d), fun h d => B.wire_finite E h (f d)⟩

instance [h : B.toSpectrum.Resonates E] : (B.along f hf).toSpectrum.Resonates E := h

theorem along_radial (h : B.Radial E) : (B.along f hf).Radial E where
  closed := B.along_closed f hf h.closed
  calibrated := by
    intro I hi d n hn
    change E.size (B.wire _ (f (n • d))) = _
    rw [map_nsmul]
    exact h.calibrated hi (f d) n hn
  shrink hi d := h.shrink hi (f d)

end Budget
end OAI.NumberTheory.Langlands.BlochKato.TP
