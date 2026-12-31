module

public import OAI.NumberTheory.Langlands.AG.Todd.Series
public import OAI.NumberTheory.Langlands.AG.ChargeScale
public import OAI.NumberTheory.Langlands.AG.WPerfBundle
public import OAI.NumberTheory.Langlands.AG.Todd.IsChar.Char
public import OAI.NumberTheory.Langlands.AG.ChargeRRAPI.ChargeRR
public import OAI.NumberTheory.Langlands.AG.Exp
import OAI.NumberTheory.Langlands.AG.KoszProof
import OAI.NumberTheory.Langlands.AG.Affine

/-! Bundle character and Frobenius scaling. -/

@[expose] public section
noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG.Todd

open Space

variable {k : Type} [Field k] [ChowBM k] [Biv (Space k)] [ChowCharge k]
variable {X Y : Space k}

def ch (E : Bund X) : A X :=
  charge (𝟙 X) Set.univ (WK.bundle E)

lemma ch_iso {E F : Bund X} (e : E.obj ≅ F.obj) : ch E = ch F := by
  rw [ch, ch, WK.bundle_iso e]

lemma ch_one [ChargeAPI k] : ch (Bund.unit X) = 1 := charge_one _

lemma ch_pull [ChargeAPI k] (E : Bund Y) (f : X ⟶ Y) :
    A.pull f (ch E) = ch ((Bund.pull f).obj E) := by
  rw [ch, ch, A.pull_apply, charge_base (.id Y), ← WK.pull_bundle]; rfl

variable (p : ℕ) [Fact p.Prime] [ZeroCast k p]

def Fpull (E : Bund X) : Bund X :=
  ⟨(QC.frobPull p X).obj E.obj, fun _ x ↦ E.property (X.map (relFrobAlg p _) x)⟩

omit [ChowBM k] [Biv (Space k)] [ChowCharge k] in
lemma bundle_Fpull (E : Bund X) :
    WK.bundle (Fpull p E) = WK.frobPull p (WK.bundle E) := by
  simp only [WK.bundle, WK.frobPull_of]
  rfl

open PowerSeries

lemma record_ch_Fpull [ChargeScale k] [PerfectRing k p] (E : Bund X) :
    record (ch (Fpull p E)) = rescale (p : A X) (record (ch E)) := by
  apply ext
  intro n
  rw [coeff_record, coeff_rescale, coeff_record, ch, ch, bundle_Fpull,
      ChargeScale.part p (.id X), zpow_natCast, Algebra.smul_def, map_pow, map_natCast]

end OAI.NumberTheory.Langlands.AG.Todd
end
end

/-! Character properties. -/

public section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG.Todd

open Space

variable {k : Type} [Field k] {X : Space k}

section

variable [ChowBM k] [Biv (Space k)] [ChowCharge k] [ChargeAPI k]

private lemma mul (x y : WK (Set.univ : Set X.Pt)) :
    charge (𝟙 X) Set.univ (WK.mul Set.inter_subset_left x y) =
      charge (𝟙 X) _ x * charge (𝟙 X) _ y := by
  have h : ∀ s, Set.univ ∩ Set.univ = s →
      ∀ t, charge (𝟙 X) s (WK.mul t x y) = charge (𝟙 X) _ x * charge (𝟙 X) _ y := by
    rintro _ rfl t
    rw [charge_mul (.id _) isClosed_univ (.id X) (Category.id_comp _), mul_comm, A.mul_def]
    congr 1
    exact congrArg (charge (𝟙 X) Set.univ) (WK.pull_id (Set.subset_univ _) y)
  exact h _ (Set.inter_univ _) _

lemma isChar : IsChar (ch (X := X)) where
  iso := ch_iso
  unit := ch_one
  tensor E F := by
    have := WK.koszAPI k
    rw [ch, KoszAPI.bundle_tensor, mul]; rfl
  prod E F _ := by
    rw [ch, ch, ch, ← map_add]
    congr 1
    exact WK.bundle_ses E _ F (QC.inl ..) (QC.snd ..) fun _ _ ↦
      ⟨fun _ _ ↦ congrArg Prod.fst, fun (x,_y) ↦
        ⟨fun h ↦ ⟨x, Prod.ext rfl h.symm⟩, fun ⟨_, h⟩ ↦ congrArg Prod.snd h.symm⟩,
       fun y ↦ ⟨(0,y), rfl⟩⟩

end

variable [CapResolveAPI k] [QP X]

private lemma bundle (E : Bund X) : WK.gclass (WK.bundle E) = G.cl Set.univ E.obj := by
  refine CapResolveAPI.resolves_gclass _ ⟨fun _ x ↦ (E.property x).finite, Set.subset_univ _⟩ ?_
  refine ⟨fun _ _ ↦ BComplex.id _, fun _ _ _ i ↦ ?_, fun _ _ _ _ _ _ ↦ ?_⟩
  · exact Function.bijective_iff_has_inverse.mpr ⟨id, BComplex.id_H, BComplex.id_H⟩
  · rfl

variable [ChowBM k] [Biv (Space k)] [ChowCharge k] [ChowModelAPI k]
  [ChargeRRAPI k] [GPushAPI k]

lemma rr_ch (E : Bund X) : (ch E).eval (rrClass X) = G.rr X (G.cl Set.univ E.obj) := by
  apply ChargeRRAPI.charge_rr (ClosedImm.of_isIso _) _ (WK.bundle E)
  · rw [G.push_id Set.Subset.rfl, G.incl_id]
    exact (bundle E).symm
  · exact Set.range_eq_univ.mpr (fun x ↦ ⟨x, ptMap_id x⟩)

end OAI.NumberTheory.Langlands.AG.Todd
end

/-!
Pass from the equation for Riemann–Roch on Frobenius to Todd normalization,
using splitting of the cotangent on an affine test.
-/

@[expose] public section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG.Todd

open Space

variable {k : Type} [Field k] [ChowBM k] [Biv (Space k)] [ChowCharge k]
variable {X Y : Space k}
variable {B : CommAlgCat.{0} k} {x : X B}
variable {p n : ℕ}

open PowerSeries

/-- Functional equation for the multiplier m. Here E will be F^*F_*O. -/
structure Equation (p n : ℕ) (m : A X) (E : Bund X) : Prop where
  init : m.part 0 = 1
  eq : record (ch E) * rescale (p : A X) (record m) = p ^ n * record m

/-- E at x is p-nil augmented of appropriate rank with cotangent conormal. -/
def Jet (p n : ℕ) (E : QC X) (x : X B) : Prop :=
  ∃ D : Aug B, Nonempty (E.obj x ≃ₗ[B] D.B) ∧ HasRank B D.B (p^n) ∧
    (∀ b ∈ D.I, b ^ p = 0) ∧ IsCotangent x D.Omega

private lemma jet_formula {E : Bund X} (he : Jet p n E.obj x)
    (hp : 0 < p) (hc : IsChar (ch (X := Spec B))) [ChargeAPI k]
    (L : Fin n → QC.Line (Spec B)) (split : IsCotangent x (∀ i, (L i).sheaf.obj (𝟙 B))) :
    A.pull (ofPoint x) (ch E) = ∏ i, ∑ j ∈ Finset.range p, ch (L i).bund ^ j := by
  rw [ch_pull]
  obtain ⟨D, iso, rank, nil, cot⟩ := he
  rw [← ofPoint_id x] at iso
  exact hc.augmented D _ iso.some hp nil rank L (split.unique cot).some

variable [GradeLaw (Space k)] [HomogeneousSeeds (Space k)]

private lemma equation_pull {m : A X} {E : Bund X} (eq : Equation p n m E) (f : Y ⟶ X) :
    record (A.pull f (ch E)) * rescale (p : A Y) (record (A.pull f m)) =
      p ^ n * record (A.pull f m) := by
  rw [record_pull, record_pull, ← map_natCast (A.pull f).toRingHom p, rescale_map,
      ← map_mul, eq.eq, map_mul, map_pow, map_natCast]

variable [Orientation k] [ChowModelAPI k] [LineChargeAPI k]

omit [GradeLaw (Space k)] [HomogeneousSeeds (Space k)] in
lemma line_exp (L : QC.Line X) :
    record (ch L.bund) = rescale (c1 L) (exp _) := by
  apply ext
  intro i
  rw [coeff_record, coeff_rescale, coeff_exp]
  change (lineCharge L).part _ = _
  rw [lineCharge_part, Algebra.smul_def, mul_comm]
  simp

variable [ChargeAPI k] [Fact p.Prime]

lemma bridge (hc : IsChar (ch (X := Spec B))) (pos : Positive (Spec B))
    {m : A X} {E : Bund X} (eq : Equation p n m E) (he : Jet p n E.obj x)
    (L : Fin n → QC.Line (Spec B)) (split : IsCotangent x (∀ i, (L i).sheaf.obj (𝟙 B))) :
    record (A.pull (ofPoint x) m) * ∏ i, factor (c1 (L i)) = 1 := by
  have hp : p.Prime := Fact.out
  apply normalize hp.one_lt
  · rw [record_pull, ← coeff_zero_eq_constantCoeff, coeff_map, coeff_record, Nat.cast_zero,
      eq.init, map_one]
  · rw [← equation_pull eq, jet_formula he hp.pos hc L split]
    congr 1
    have (L : QC.Line (Spec B)) : rescale (c1 L) (exp _) = recordHom pos (ch L.bund) :=
      (line_exp L).symm
    simp_rw [this, ← map_pow, ← map_sum, ← map_prod]
    rfl

end OAI.NumberTheory.Langlands.AG.Todd
