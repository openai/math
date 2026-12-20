module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.StableThick
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.CokerVB
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.H1Detect
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.Pull
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.BoundTensor

/-!
# Detection by a nonvanishing section

On high thickenings of a positive hypersurface, H¹ after restriction
detects via tensoring by a section of a fixed vector bundle which is a
local direct summand, assuming H¹ vanishes upstairs. Uniformly for a bounded class.
-/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory Filter
open scoped TensorProduct

namespace OAI.NumberTheory.Transcendence.ModSh

variable {X Y : Scheme.{0}} {L : X.Line} {P : X.Mod}

abbrev sectionTensor (s : P.Sections) (M : X.Mod) : M.Hom (P.tensor M) :=
  (P.tmul M).applySections s

def TensorDetect (L : X.Line) (b : ℤ) (s : P.Sections) (f : Y ⟶ X) (i : ℤ) : Prop :=
  ∀ ⦃M : X.Mod⦄, M.HasBound L b → Subsingleton (M.H i) →
    ∀ ⦃N : Y.Mod⦄ ⦃u : Map f.map𝒪 M N⦄, u.IsBC →
      ∀ ⦃Q : Y.Mod⦄ ⦃v : Map f.map𝒪 P Q⦄, v.IsBC →
        Function.Injective ((sectionTensor (v.sections s) N).H i)

variable {k : Type} [Field k] {d : ℕ} {t : X.Raw}

lemma detect_thick (h : X.CMPure d) (f : X ⟶ Sp k) [IsProper f] (ha : L.IsAmple)
    (ht : L.Reg t) (hn : ∀ x, IsRegular (t x))
    (hp : P.VB) (s : P.Sections)
    (hs : ∀ x, ∃ l : Module.Dual (X.𝒪 x) (P x), l (s x ()) = 1)
    (b : ℤ) {i : ℤ} (hi : i < d) :
    ∀ᶠ m : ℕ in atTop, TensorDetect L b s (X.thickι t m) i := by
  let pol := ha.polarized f
  have := pol.noetherian
  let a := (Pairing.smul P).flip.applySections s
  have split (x) : ∃ l, l ∘ₗ a x = LinearMap.id := by
    obtain ⟨l,e⟩ := hs x
    refine ⟨l, LinearMap.ext (fun r => ?_)⟩
    change X.𝒪 x at r
    change l (r • _) = r
    rw [map_smul, e, smul_eq_mul, mul_one]
  obtain ⟨C,p,hc,hp'⟩ := a.exists_coker_vb X.𝒪.vb_self.qc hp split
  obtain ⟨b₀,-,hb⟩ := hc.exists_bound pol
  obtain ⟨B,-,tens⟩ := pol.bound_tensor
  filter_upwards [h.stable_thick f ha ht hn (b₀+b+B) (i := i-1) (by omega)]
    with m hm M hM hh N u hu Q v hv
  let hb' := tens hb hM
  let se := (hp'.rTensor M (.inr hc)).equiv_left M.tensorLid.symm
  refine Hom.injective_H_of_pb hu (hv.tensor hu) ?_
    (se.injective_pull_H hb'.vb _ (sub_add_cancel i 1) hh (hm hb' ((C.tensor M).isBC_unit _)).2)
  intro y x
  let z := X.thickι t m y
  change _ = v.tensor u y
    (a.tensor (.id M) z ((1 : X.𝒪 z) ⊗ₜ[X.𝒪 z] x))
  rw [Hom.tensor_tmul, Map.tensor_tmul, show a z 1 = s z () from one_smul _ _]
  rfl

end OAI.NumberTheory.Transcendence.ModSh
