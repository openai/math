module

public import OAI.NumberTheory.Langlands.Carta.LanglandsCorrespondence.Surface
public import OAI.NumberTheory.Langlands.Carta.Dictionary
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Fun.Transfer
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.LLCAPI
import OAI.NumberTheory.Langlands.Carta.LanglandsCorrespondence.Matrices
import OAI.NumberTheory.Langlands.Param.EulerRoots
import OAI.NumberTheory.Langlands.HilbRep.Basic

/-!
# Unramified comparison and transfer

Proof from P6's functoriality result. At each place, composition of parameters
gives a literal simultaneous choice of matrices; evaluate it at geometric
Frobenius. We also use the cusp-level dictionary below independently.
-/

public noncomputable section

set_option autoImplicit false

open NumberField

namespace OAI.NumberTheory.Langlands.Carta.LanglandsCorrespondence

open GlobalLanglandsGroup

variable {F : Type} [Field F] [NumberField F]

section

variable {n : ℕ} (d : Dictionary F n)
  {π : Global F n} (P : UCusp F n)

include d

private lemma cusp_rep : (atlas F n).Cusp P.rep :=
  (d.cusp _).mpr ⟨P, .refl _⟩

lemma unramified_iff (i : π.IsIso P.rep) (v : FinPlace F) :
    Unramified (atlas F n) π v ↔ (P.loc v).Spherical := by
  simp [Unramified, d.satake P i]

variable [LocalReciprocityGL] [Satake.Classify]

lemma unramified_params (i : π.IsIso P.rep) (v : FinPlace F) :
    Unramified (atlas F n) π v ↔ (P.params.finite v).Unramified :=
  (unramified_iff d P i v).trans
    (((LocalReciprocityGL.isRec v.Comp).unramified _).trans
      (HilbDual.spherical_toIrr _)).symm

lemma satake_params (i : π.IsIso P.rep) (v : FinPlace F)
    (h : (P.params.finite v).Unramified) :
    (atlas F n).SatakeMatch π v (P.params.finite v).eulerRoots := by
  have s := ((LocalReciprocityGL.isRec v.Comp).unramified _).mp h
  have t := (HilbDual.spherical_toIrr (P.loc v)).mp s
  exact (d.satake P i v _).mpr ⟨t,
    ((LocalReciprocityGL.isRec v.Comp).satake s).trans t.satake_toIrr⟩

end

open WeilDegree

private lemma compose {W : Type} [Group W] [TopologicalSpace W] [WeilDegree W]
    {J : Type} {n : J → ℕ} {m : ℕ} (r : Param.PiGL n →* GLC m)
    (P : J → Param (W × SU2)) (Q : Param (W × SU2))
    (hp : ∀ j, (P j).Unitary) (hq : Q.Unitary)
    (c : Param.IsComposite (asRep r) P Q) (h : ∀ j, (P j).Unramified) :
    Q.Unramified ∧
    ∃ s : Param.PiGL n,
      (∀ j, ConjugateUnitary (s j) ∧ roots (s j) = (P j).eulerRoots) ∧
      ConjugateUnitary (r s) ∧ roots (r s) = Q.eulerRoots := by
  obtain ⟨f, i, i'⟩ := c
  let proj j := (Pi.evalMonoidHom _ j).comp f.toMonoidHom
  let out := r.comp f.toMonoidHom
  change ∀ j, (P j).rep.Iso (asRep (proj j)) at i
  change Q.rep.Iso (asRep out) at i'
  have hu : Q.Unramified := by
    apply (unramified_matrix _ out i').mpr
    intro g hg
    have e : f g = 1 :=
      funext fun j => (unramified_matrix _ (proj j) (i j)).mp (h j) g hg
    exact (congrArg r e).trans (map_one _)
  let g : W × SU2 := ((frob W)⁻¹, 1)
  exact ⟨hu, f g,
    fun j => ⟨conjugateUnitary_matrix _ ((i j).unitary.mp (hp j)) g,
      (eulerRoots_matrix _ _ (i j) (h j)).symm⟩,
    conjugateUnitary_matrix _ (i'.unitary.mp hq) g,
    (eulerRoots_matrix _ _ i' hu).symm⟩

/-- Enumerate summands, for rank and finite parameters. -/
private lemma tuple (Q : Isobar F) :
    ∃ (k : ℕ) (p : Fin k → TotalCusp F),
      (∑ i, (p i).rank) = Q.rank ∧
      ∀ v, Q.params.finite v = ∑ i, (p i).cusp.params.finite v := by
  have : ∃ (k : ℕ) (p : Fin k → TotalCusp F), Q = Finset.univ.val.map p :=
    ⟨_, Q.toList.get, by rw [Fin.univ_val_map, List.ofFn_get, Multiset.coe_toList]⟩
  obtain ⟨k, p, rfl⟩ := this
  exact ⟨k, p, by rw [Isobar.rank, Multiset.map_map]; rfl,
    fun v => by simp only [Isobar.params, Multiset.map_map]; rfl⟩

theorem transfer [LocalReciprocityGL] [Satake.Classify]
    (d : HaveDictionary) (h : Fun.Transfer) :
    Transfer (atlas F) := by
  intro l n m π r hn _ hπ
  have (j : Fin l) : NeZero (n j) := ⟨hn j⟩
  choose p iso using fun j => ((d F _).cusp _).mp (hπ j)
  let I j := Isobar.of (p j)
  let Q := Isobar.transfer (asRep r.toMonoidHom) I
  obtain ⟨rank, tr⟩ := h.main _ I (continuous_asRep r) (fun j => Isobar.rank_of (p j))
  obtain ⟨k, q, rk, eq⟩ := tuple Q
  refine ⟨k, _, fun i => (q i).cusp.rep, fun i => (q i).ne,
    rk.trans (rank.trans (dim_asRep _)), fun i => cusp_rep (d F _) _, ?_⟩
  intro v hv
  have un (j) : ((I j).params.finite v).Unramified := by
    rw [show (I j).params = (p j).params from Isobar.params_of _]
    exact (unramified_params (d F _) _ (iso j) _).mp (hv j)
  obtain ⟨hu, s, hs, ju, ro⟩ :=
    compose r.toMonoidHom _ _ (fun j => (h.unitary _).finite v) ((h.unitary _).finite v)
      (((tr Q).mpr rfl).finite v) un
  refine ⟨s, fun i => ((q i).cusp.params.finite v).eulerRoots, fun j => ⟨(hs j).1, ?_⟩,
    ju, ro.trans ?_, ?_⟩
  · have uj := un j
    rw [(hs j).2]
    rw [show (I j).params = (p j).params from Isobar.params_of _] at uj ⊢
    exact satake_params (d F _) _ (iso j) _ uj
  · rw [eq, Param.eulerRoots_sum]
  · rw [eq, Param.unramified_sum] at hu
    exact fun i => satake_params (d F _) _ (.refl _) _ (hu i (Finset.mem_univ _))

end OAI.NumberTheory.Langlands.Carta.LanglandsCorrespondence
