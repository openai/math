module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.BColim
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Killed

/-! # Vanishing for arbitrary constant coefficients -/

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Sh

open CategoryTheory NumberTheory.Langlands.AG Function

variable {S : Site} {X : Spc} {M : Ab} {n : ℕ}

variable (k : Type) [Field k] [Module k M]

private lemma finite_vanish
    (h : Subsingleton ((const S X (Ab.ul k)).H n)) [Module.Finite k M] :
    Subsingleton ((const S X M).H n) := by
  let b := Module.Free.chooseBasis k M
  let p i : M →+ Ab.ul k :=
    AddEquiv.ulift.symm.toAddMonoidHom.comp (b.coord i).toAddMonoidHom
  let q i : Ab.ul k →+ M :=
    (LinearMap.toSpanSingleton k M (b i)).toAddMonoidHom.comp AddEquiv.ulift.toAddMonoidHom
  have e : ∑ i, (q i).comp (p i) = AddMonoidHom.id M := by
    ext x
    rw [AddMonoidHom.finsetSum_apply]
    exact b.sum_repr x
  let C := constHom S X (M := M) (N := M)
  have z : AddMonoidHom.id ((const S X M).H n) = 0 := by
    rw [← id_H]
    change Hom.Hmap n (C (AddMonoidHom.id M)) = 0
    rw [← e, map_sum, map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    change ((constHom S X (q i)).comp (constHom S X (p i))).H n = 0
    rw [Hom.comp_H]
    ext x
    rw [AddMonoidHom.comp_apply, h.allEq ((constHom S X (p i)).H n x) 0, map_zero]
    rfl
  exact ⟨fun x y => (DFunLike.congr_fun z x).trans (DFunLike.congr_fun z.symm y)⟩

public theorem const_vanish [S.Spatial] [QcqsScheme X]
    (h : Subsingleton ((const S X (Ab.ul k)).H n)) :
    Subsingleton ((const S X M).H n) := by
  let V (i : Finset M) := Submodule.span k (i : Set M)
  let A i := const S X (Ab.of (V i))
  let t {i j} (a : i ≤ j) : (A i).Hom (A j) :=
    constHom S X (Submodule.inclusion (Submodule.span_mono a)).toAddMonoidHom
  let f i : (A i).Hom (const S X M) := constHom S X (V i).subtype.toAddMonoidHom
  constructor
  intro x y
  classical
  have hc := fixed_colim t f ?loc n
  case loc =>
    intro p
    exact {
      id := fun _ _ => rfl
      comp := fun _ _ _ => rfl
      w := fun _ _ => rfl
      rep := fun x => ⟨{x},⟨x, Submodule.subset_span (Finset.mem_singleton_self _)⟩,rfl⟩
      kill := fun _ hz => ⟨_, 𝟙 _, Subtype.ext hz⟩ }
  obtain ⟨i,z,e⟩ := hc.rep (x-y)
  have : Module.Finite k (V i) :=
    Module.Finite.iff_fg.mpr (Submodule.fg_span i.finite_toSet)
  have : Subsingleton ((A i).H n) := finite_vanish k h
  apply sub_eq_zero.mp
  rw [← e, this.allEq z 0, map_zero]

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Sh
