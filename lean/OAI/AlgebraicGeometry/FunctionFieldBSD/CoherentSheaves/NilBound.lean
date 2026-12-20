module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.ClosedDevissage
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.BoundPush
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.BoundTensor
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.DualPB
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.EulerBasic

/-! Descent of bounds and Euler comparisons from a closed cover. -/

public section

open _root_.AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Transcendence

variable {X Z : Scheme.{0}} {ι : Type*} [Nonempty ι] {Y : ι → Scheme.{0}}
  (f : ∀ i, Y i ⟶ X) [∀ i, IsClosedImmersion (f i)]

namespace LineBundle.Polarized
open ModSh

variable {L : X.Line}

lemma regular_closed (pol : L.Polarized)
    (cover : ∀ x : X, ∃ i, x ∈ Set.range (f i)) :
    ∃ C : ℤ, 0 ≤ C ∧ ∀ {M : X.Mod} {b : ℤ}, M.VB →
      (∀ i, (M.pb (f i)).Regular ((f i).lineMap L) b) →
      M.Regular L (b+C) := by
  have := pol.noetherian
  suffices h : ∀ A : X.Mod, A.FP → ∃ C : ℤ, 0 ≤ C ∧
      ∀ {M : X.Mod} {b : ℤ}, M.VB →
      (∀ i, (M.pb (f i)).Regular ((f i).lineMap L) b) →
      (A.tensor M).Regular L (b+C) by
    obtain ⟨C,hC,t⟩ := h _ X.𝒪.vbOfRank_self.fp
    exact ⟨C,hC,fun v r => (t v r).of_equiv (tensorLid _)⟩
  apply closed_devissage f cover
  · intro i N h A e
    have p := pol.pull (f i)
    obtain ⟨c,hc,rn⟩ := h.exists_regular p
    obtain ⟨d,hd,t⟩ := p.regular_tensor
    refine ⟨c+d,by omega, ?_⟩
    intro M b v r
    rw [← add_assoc]
    refine Regular.of_equiv ?_ (((e.tensor (.refl _)).trans
      (projection (f i) h.qc v.fp.qc)).symm)
    exact ((isPush_counit _ _).regular_iff (h.tensor (v.pb _).fp).qc).mpr
      ((t (v.pb _) (r i) h.qc rn).of_equiv (tensorComm ..))
  · rintro A B C u v s _ _ _ ⟨c,hc,ta⟩ ⟨d,hd,tc⟩
    refine ⟨max c d,by omega, ?_⟩
    intro M b h r
    exact (s.rTensor M (.inl h)).regular_mid
      ((ta h r).mono (by omega)) ((tc h r).mono (by omega))

lemma bound_closed (pol : L.Polarized)
    (cover : ∀ x : X, ∃ i, x ∈ Set.range (f i)) :
    ∃ C : ℤ, 0 ≤ C ∧ ∀ {M : X.Mod} {b : ℤ}, M.VB →
      (∀ i, (M.pb (f i)).HasBound ((f i).lineMap L) b) →
      M.HasBound L (b+C) := by
  obtain ⟨C,hC,t⟩ := pol.regular_closed f cover
  exact ⟨C,hC, fun v r => ⟨v,t v (fun i => (r i).regular),
    t v.dual (fun i => (r i).regular_dual.of_equiv (v.pbDual _).symm)⟩⟩

lemma bound_nil (pol : L.Polarized)
    (i : Z ⟶ X) [IsClosedImmersion i] [Surjective i] :
    ∃ C : ℤ, 0 ≤ C ∧ ∀ {M : X.Mod} {b : ℤ}, M.VB →
      (M.pb i).HasBound (i.lineMap L) b →
      M.HasBound L (b+C) := by
  obtain ⟨C,hC,t⟩ := pol.bound_closed (Y := fun _ : Unit => Z) (fun _ => i)
    (fun x => ⟨(),i.surjective x⟩)
  exact ⟨C,hC,fun v r => t v (fun _ => r)⟩

end LineBundle.Polarized

namespace ModSh

variable {k : Type} [Field k] (π : X ⟶ Sp k) [IsProper π] {M N : X.Mod}

lemma euler_eq_closed (cover : ∀ x : X, ∃ i, x ∈ Set.range (f i))
    (h : M.VB) (h' : N.VB)
    (eq : ∀ i, Nonempty ((M.pb (f i)).Equiv (N.pb (f i)))) :
    M.euler π = N.euler π := by
  have := π.noetherian_dom
  suffices t : ∀ A : X.Mod, A.FP → (A.tensor M).euler π = (A.tensor N).euler π by
    simpa only [(tensorLid _).euler_eq] using t _ X.𝒪.vbOfRank_self.fp
  apply closed_devissage f cover
  · intro i P hp A e
    have p (M : X.Mod) (v : M.VB) :=
      ((e.tensor (.refl _)).trans (projection (f i) hp.qc v.fp.qc)).euler_eq π
    rw [p M h,p N h']
    exact (((Equiv.refl _).tensor (eq i).some).fwd _).euler_eq π
  · intro A B C u v s ha _ hc ea ec
    have p (M : X.Mod) (v : M.VB) :=
      (s.rTensor M (.inl v)).euler_add π (ha.tensor v.fp) (hc.tensor v.fp)
    rw [p M h,p N h',ea,ec]

lemma euler_eq_nil (i : Z ⟶ X) [IsClosedImmersion i] [Surjective i]
    (h : M.VB) (h' : N.VB) (e : (M.pb i).Equiv (N.pb i)) :
    M.euler π = N.euler π :=
  euler_eq_closed (Y := fun _ : Unit => Z) (fun _ => i) π
    (fun x => ⟨(),i.surjective x⟩) h h' (fun _ => ⟨e⟩)

end ModSh
end OAI.NumberTheory.Transcendence
