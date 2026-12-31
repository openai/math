module

public import OAI.NumberTheory.Langlands.Carta.Maps
public import OAI.NumberTheory.Langlands.IndSpec.CompactAPI
public import OAI.NumberTheory.Langlands.ArchGL.ModelAPI
import OAI.NumberTheory.Langlands.ArchGL.Discrete.Rep
import OAI.NumberTheory.Langlands.TensorRep

/-!
# Archimedean models
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Carta

open MeasureTheory.Langlands Langlands

open Filter _root_.MeasureTheory Topology _root_.NumberField
open scoped Matrix InnerProductSpace

set_option autoImplicit false



variable (F : Type) [Field F] [NumberField F] (n : ℕ)
local notation "A" => atlas F n

variable (v : Place F) {ι : Type} [Fintype ι] [LinearOrder ι] (s : Blocks n ι)


lemma parabolic : (A).Parabolic v s _ (s.lowerSpec v.Comp) where
  mem g := by
    rw [s.mem_lower_iff_transpose, s.mem_parabolic_iff_slice]
    constructor
    · intro h i j hij x y
      have eq := congrFun (congrFun (h j i hij) y) x
      exact eq
    · exact fun h i j hij => Matrix.ext (fun x y => h j i hij y x)
  compact := rfl
  emb := rfl
  proj := s.lowerProj_apply
  half p := by
    simp only [Atlas.delta, localNorm]
    rfl
  mean := by
    let P := s.lowerSpec v.Comp
    have : CompactSpace P.K := isCompact_iff_compactSpace.mp (MGL.isCompact_maxK n v.Comp)
    exact ⟨haarProb P.K, inferInstance, inferInstance, P.kMean_eq⟩

open Langlands.HilbRep

lemma external (σ : ∀ i, Local (s.size i) v) (u : ∀ i, (σ i).Unitary) :
    Atlas.IsExternal v s σ (tensor σ) :=
  ⟨unitary_tensor σ u, tensorPure σ, dense_tensorPure σ, inner_tensorPure σ, ρ_tensorPure σ⟩

theorem induced [(s.lowerSpec v.Comp).CompactSound]
    (σ : ∀ i, Local (s.size i) v) (u : ∀ i, (σ i).Unitary) :
    (A).Induced v s σ (s.lowerInd (tensor σ)) :=
  ⟨_, _, parabolic F n v s, _, external F n v s σ u, _,
    (s.lowerSpec v.Comp).compactModel _⟩


variable (w : InfinitePlace F)

lemma local_pow {l : ℕ} (g : MGL l w.Comp) (z : ℂ) :
    ((A).localNorm w g : ℂ) ^ z =
      Complex.exp (z * Real.log (modulus w.Comp (MGL.det g))) := by
  have hp := LocalChar.modulus_pos w.Comp (MGL.det g)
  have eq : (A).localNorm w g = modulus w.Comp (MGL.det g) := localNorm F n _ _
  rw [eq,
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hp.ne'),
    ← Complex.ofReal_log hp.le, mul_comm]

open Langlands.ArchGL

private lemma bare_plane (h : absDegree w.Comp = 1)
    (k : ℕ+) (z : ℂ) (g : MGL 2 w.Comp) :
    (A).bare w (.plane k z) g =
      discreteCoeff (k.val + 1) (MGL.map (toReal h).toRingHom g) := by
  have axis (x : w.Comp) : (A).axis w x = toReal h x := by
    obtain ⟨y, rfl⟩ := (toReal h).symm.surjective x
    rw [RingEquiv.apply_symm_apply]
    exact archEmb_realHom _ _
  simp only [Atlas.bare, axis, Complex.ofReal_re, discreteCoeff]
  have det : toReal h g.val.det =
      MGL.det (MGL.map (toReal h).toRingHom g) :=
    (toReal h).toRingHom.map_det g.val
  rw [← det]
  rfl


private lemma line_coeff (m : ℤ) (z : ℂ) :
    (fun g : MGL 1 w.Comp => ((A).localNorm w g : ℂ) ^ z *
      ((A).axis w g.val.det / ‖g.val.det‖) ^ m) ∈
        (line (LocalChar.arch w.Comp m z)).diagonal := by
  refine ⟨(1 : ℂ), ?_⟩
  ext g : 1
  change ⟪(1 : ℂ), (LocalChar.arch w.Comp m z (MGL.det g) : ℂ) • (1 : ℂ)⟫_ℂ = _
  rw [smul_eq_mul, mul_one, RCLike.inner_apply, map_one, mul_one, LocalChar.coe_arch, local_pow]
  exact mul_comm _ _


theorem block [Operations] [Irreducibility] (b : ArchBlock)
    (hd : b.degree = (A).degree w) (hu : b.Unitary) :
    (A).Block w b (b.rep w.Comp) := by
  have a := Operations.block (K := w.Comp) b hd hu
  refine ⟨a.unitary, a.irred, ?_⟩
  cases b with
  | complex m z => exact line_coeff F n w m z
  | real e z =>
    have h := line_coeff F n w e.val z
    simp only [zpow_natCast] at h
    exact h
  | plane k z =>
    have h : absDegree w.Comp = 1 := hd.symm
    erw [ArchBlock.rep, dite_eq_left h]
    obtain ⟨x, hx⟩ := (Discrete.isDiscrete k.val).2.2
    refine ⟨x, funext fun (g : MGL 2 w.Comp) => ?_⟩
    change ⟪x, (LocalChar.normPow w.Comp z (MGL.det g) : ℂ) •
      (discrete _).ρ (MGL.map (toReal h).toRingHom g) x⟫_ℂ =
      ((A).localNorm w g : ℂ) ^ z * (A).bare w (.plane k z) g
    rw [inner_smul_right, LocalChar.coe_normPow, local_pow, bare_plane F n w h]
    exact congrArg _ (congrFun hx _)


theorem model (s : Shape n) (h : (A).Valid w s) :
    Of ((A).model w s) s.labels :=
  of_induce s.b s.shape (fun i => (h i).1) (fun i => (h i).2)

def ArchInduction : Prop :=
  ∀ (w : InfinitePlace F) {ι : Type} [Fintype ι] [LinearOrder ι] (s : Blocks n ι),
    (s.lowerSpec w.Comp).CompactSound

theorem series [Operations] [Irreducibility] [WellDefined] [Injectivity]
    (cs : ArchInduction F n) : (A).Series where
  model w s h := by
    have o := model F n w s h
    have bl i := block F n w _ (h i).1 (h i).2
    have := cs w (shape s.b s.shape)
    exact ⟨o.unitary, o.irred, _, bl,
      induced F n w (shape s.b s.shape) _ (fun i => (bl i).unitary)⟩
  unique_labels w s t hs ht := by
    have o := model F n w s hs
    have p := model F n w t ht
    refine ⟨fun i => (o.congr i).unique p, fun e => ?_⟩
    rw [e] at o
    exact o.isIso p

end OAI.NumberTheory.Langlands.Carta
