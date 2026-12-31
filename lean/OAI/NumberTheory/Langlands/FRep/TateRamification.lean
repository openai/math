module

public import OAI.NumberTheory.Langlands.CycloFrob
public import OAI.NumberTheory.Langlands.TateBasic
public import OAI.NumberTheory.Langlands.FRep.GlobalBasic
public import OAI.NumberTheory.Langlands.FRep.LocBasic

/-!
# Ramification of Tate twists
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.FRep


variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  {F : Type} [Field F] [NumberField F] {v : FinPlace F}
  {p : ℕ} [Fact p.Prime]

lemma unramified_tateLine (hne : (resChar K).val ≠ p) (n : ℤ) :
    (tateLine K p n).Unramified := by
  intro σ hσ
  refine LinearMap.ext (fun x => (ρ_line_apply (cycloPow K p n) σ x).trans ?_)
  rw [cycloPowOver_apply', cycloQ_inertia hne hσ,
    map_one, one_zpow, one_mul]
  rfl

lemma Unramified.tate {X : FRep (QpBar p) (AbsGal K)}
    (h : X.Unramified) (hne : (resChar K).val ≠ p) (n : ℤ) :
    (X.tate n).Unramified :=
  (X.tensor_tateLine n).unramified_iff.mp (h.tensor (unramified_tateLine hne n))

lemma good_tateLine_iff (n : ℤ) : (tateLine F p n).Good v ↔ v.p.val ≠ p := by
  refine ⟨Good.ne, fun h => ⟨h, ?_⟩⟩
  rw [UnramifiedAt, loc_tateLine]
  exact unramified_tateLine (by rwa [v.resChar_comp]) n

variable {X : FRep (QpBar p) (AbsGal F)}

lemma Good.tate (h : X.Good v) (n : ℤ) : (X.tate n).Good v :=
  (X.tensor_tateLine n).good_iff.mp (h.tensor ((good_tateLine_iff n).mpr h.1))

lemma good_tate_iff (n : ℤ) : (X.tate n).Good v ↔ X.Good v := by
  refine ⟨fun h => ?_, fun h => h.tate n⟩
  simpa only [tate_tate, add_neg_cancel, tate_zero] using h.tate (-n)

lemma FinitelyRamified.tate (h : X.FinitelyRamified) (n : ℤ) : (X.tate n).FinitelyRamified :=
  h.eventually_good.mono (fun _ hv => (hv.tate n).2)

lemma finitelyRamified_tateLine (n : ℤ) : (tateLine F p n).FinitelyRamified :=
  finitelyRamified_one.tate n

end OAI.NumberTheory.Langlands.FRep
