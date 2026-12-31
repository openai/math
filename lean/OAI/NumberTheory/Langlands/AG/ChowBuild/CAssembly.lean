module

public import OAI.NumberTheory.Langlands.AG.ChowBuild.Newton
public import OAI.NumberTheory.Langlands.AG.ChargeScale
public import OAI.NumberTheory.Langlands.AG.PrePB
public import OAI.NumberTheory.Langlands.AG.OpDetectAPI.Detection
public import OAI.NumberTheory.Langlands.AG.A.PartMul
public import OAI.NumberTheory.Langlands.AG.KoszProof
public import OAI.NumberTheory.Langlands.AG.QC.Line

import OAI.NumberTheory.Langlands.HasRank.AlgebraBasic

/-!
# Chern data via Adams-compatible charge
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

namespace ChowBuild
open Space PowerSeries

variable {k : Type} [Field k] [ChowBM k] [Biv (Space k)]
variable {X Y Z : Space k}

section

def series (a : A X) : PowerSeries (A X) :=
  mk fun n => a.part n

lemma coeff_series (a : A X) (n : ℕ) : coeff n (series a) = a.part n :=
  coeff_mk _ _

variable [GradeLaw (Space k)] [HomogeneousSeeds (Space k)]

lemma series_add (a b : A X) : series (a+b) = series a + series b := by
  ext n : 1
  simp only [map_add,coeff_series,Op.part_add (.id _)]

lemma series_one : series (1 : A X) = 1 := by
  ext n : 1
  rw [coeff_series,coeff_one]
  split
  · subst n
    exact (Op.HasDegree.one X).part_self (.id _)
  · exact (Op.HasDegree.one X).part_zero (.id _) (by omega)

variable [OpDetectAPI k]

lemma series_mul (a b : A X) : series (a*b) = series a * series b := by
  have h (c : A X) (d) (hd : d < 0) : c.part d = 0 :=
    OpDetectAPI.neg (c.part_degree (.id _) _) hd
  ext n : 1
  rw [coeff_series,coeff_mul,A.part_mul _ _ (h a) (h b)]
  simp only [coeff_series]

lemma series_pow (a : A X) (n : ℕ) : series (a^n) = series a ^ n := by
  induction n with
  | zero => rw [pow_zero,series_one,pow_zero]
  | succ n ih => rw [pow_succ,pow_succ,series_mul,ih]

end

variable [ChowCharge k]

def vb (E : Bund X) : A X :=
  charge (𝟙 X) _ (WK.bundle E)

open Classical in
def characteristic (E : QC X) (i : ℕ) : A X :=
  if h : E.IsBundle then coeff i (Newton.total (series (vb ⟨E,h⟩))) else 0

variable (k) [Orientation k] in
class MatchC : Prop where
  eq (X : Space k) (E : QC X) (i : ℕ) : chern E i = characteristic E i

lemma vb_iso {E F : Bund X} (e : E.obj ≅ F.obj) : vb E = vb F := by
  rw [vb,vb,WK.bundle_iso e]

section
variable [ChargeAPI k] [BMLaws (Space k)]

lemma pull_vb (E : Bund X) (f : Y ⟶ X) :
    A.pull f (vb E) = vb ((Bund.pull f).obj E) := by
  rw [A.pull_apply,vb,vb,charge_base (Carries.id X)]
  exact congrArg _ (WK.pull_bundle ..)

omit [BMLaws (Space k)] in
lemma charge_meet {i : Y ⟶ X} {j : Z ⟶ Y} {l : Z ⟶ X} {s t u : Set X.Pt}
    (hi : Carries i s) (ht : IsClosed t) (hj : Carries j (ptMap i ⁻¹' t))
    (e : j ≫ i = l) (h : s ∩ t = u) (x : WK s) (y : WK t) :
    charge l u (WK.mul h.subset x y) =
      (charge i s x).thenAs (charge j _ (WK.pull i Set.Subset.rfl y)) e := by
  subst u
  exact charge_mul hi ht hj e x y


lemma vb_line_mul (L M : QC.Line X) :
    vb (L.mul M).bund = vb L.bund * vb M.bund := by
  have hu := Carries.id X
  have := WK.koszAPI k
  rw [mul_comm,A.mul_def]
  change charge (𝟙 X) _ (WK.bundle (L.bund.tensor M.bund)) = _
  rw [KoszAPI.bundle_tensor,
    charge_meet hu isClosed_univ hu (Category.id_comp _) (Set.inter_self _) ]
  change (vb L.bund).thenAs (charge _ Set.univ (WK.pull (𝟙 X) _ _)) _ = _
  erw [WK.pull_id]
  rfl

lemma vb_line_pow (L : QC.Line X) (n : ℕ) : vb (L.pow n).bund = vb L.bund ^ n := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact charge_one X
  | succ n ih =>
    cases n with
    | zero => rw [pow_one]; rfl
    | succ n =>
      rw [pow_succ,← ih]
      exact vb_line_mul (L.pow n.succ) L

section
variable (p : ℕ) [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]

omit [PerfectRing k p] [ChargeAPI k] [BMLaws (Space k)] [ChowCharge k] [Biv (Space k)] [ChowBM k] in
lemma frob_bundle_line (L : QC.Line X) :
    WK.frobPull p (WK.bundle L.bund) = WK.bundle (L.pow p).bund := by
  rw [WK.bundle,WK.frobPull_of]
  let M := (QC.frobPull p X).obj L.sheaf
  have hm : M.IsBundle := fun A x =>
    L.isLine.isBundle (A := restrictAlg (pfrob k p) A) ((X.relFrob p).app x)
  exact WK.bundle_iso (E := ⟨M,hm⟩) (L.frobPowerIso p)

lemma adams_line [GradeLaw (Space k)] [HomogeneousSeeds (Space k)] [OpDetectAPI k]
    [ChargeScale k] (L : QC.Line X) :
    rescale (p : A X) (series (vb L.bund)) = series (vb L.bund)^p := by
  rw [← series_pow, ← vb_line_pow]
  ext n : 1
  rw [coeff_rescale,coeff_series,coeff_series,vb,vb,← frob_bundle_line,
    ChargeScale.part p (Carries.id X), zpow_natCast,Algebra.smul_def,map_pow,map_natCast]

end
end

lemma vb_ses (E F G : Bund X)
    (f : E.obj ⟶ F.obj) (g : F.obj ⟶ G.obj)
    (h : ∀ ⦃R⦄ (x : X R), Function.Injective (f.app x) ∧
        Function.Exact (f.app x) (g.app x) ∧ Function.Surjective (g.app x)) :
    vb F = vb E + vb G := by
  simp only [vb,WK.bundle_ses E F G f g h,map_add]

lemma vb_zero (E : Bund X) (he : E.obj.HasRank 0) : vb E = 0 := by
  have e := vb_ses E E E (𝟙 _) (𝟙 _) (fun _ x =>
    have := (he x).subsingleton
    ⟨fun _ _ _ => Subsingleton.elim ..,
      fun y => ⟨fun _ => ⟨y,rfl⟩,fun _ => Subsingleton.elim ..⟩,fun y => ⟨y,rfl⟩⟩)
  exact add_left_cancel (e.symm.trans (add_zero _).symm)

variable [Orientation k] [MatchC k]

lemma match_bund (E : Bund X) (n : ℕ) :
    chern E.obj n = coeff n (Newton.total (series (vb E))) := by
  rw [MatchC.eq,characteristic,dite_eq_left E.property]

lemma match_c1 (L : QC.Line X) :
    c1 L = (vb L.bund).part 1 := by
  rw [c1]
  change chern L.bund.obj 1 = _
  rw [match_bund, Newton.total_coeff_one, coeff_series]
  rfl

variable [GradeLaw (Space k)] [HomogeneousSeeds (Space k)]

omit [Orientation k] [MatchC k] [ChowCharge k] in
private lemma coeff_degree (a : A X) (n : ℕ) :
    coeff n (Newton.total (series a)) ∈ Op.graded _ n := by
  induction n using Nat.strong_induction_on with | h n ih =>
  cases n with
  | zero =>
    rw [Newton.total_coeff_zero]
    exact Op.HasDegree.one X
  | succ n =>
    rw [Newton.total_coeff_succ]
    apply Submodule.smul_mem
    apply Submodule.sum_mem
    intro i hi
    have := Finset.mem_antidiagonal.mp hi
    rw [coeff_series,show (n.succ : ℤ) = ((i.1+1 : ℕ) : ℤ) + i.2 by omega]
    apply Op.mem_graded.mpr
    apply Op.HasDegree.mul
    · apply Op.mem_graded.mp
      apply Submodule.smul_mem
      exact a.part_degree (.id _) _
    · exact ih _ (by omega)

variable [ChargeAPI k] [BMLaws (Space k)] [ChargeScale k] [OpDetectAPI k]

theorem prePB
    (p : ℕ) [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]
    (const : ∀ {X : Space k} (L : QC.Line X), (vb L.bund).part 0 = 1)
    (eu : ∀ {X : Space k} (L : QC.Line X) (s : L.sheaf.Sec),
      (euler s).post s.zeros.ι (Category.comp_id _) = (vb L.bund).part 1)
    (sm : ∀ {X : Space k} {E F : QC X} {m n : ℕ}
      (_ : E.HasRank m) (_ : F.HasRank n) (q : E ⟶ F)
      (_ : ∀ ⦃R⦄ (x : X R), Function.Surjective (q.app x)),
      BSmooth (QC.totalMap q) (m-n)) :
    PrePB k where
  chern_iso {X E F} h e i := by
    have h' : F.IsBundle := fun _ x => (h x).equiv (QC.appEquiv e x)
    exact (match_bund ⟨E,h⟩ _).trans (by
      rw [vb_iso (F := ⟨F,h'⟩) e,← match_bund])
  chern_pull {X Y E} h f i := by
    refine (match_bund ((Bund.pull f).obj ⟨E,h⟩) _).trans ?_
    change _ = A.pull f (chern (⟨E,h⟩ : Bund X).obj i)
    rw [match_bund,← pull_vb]
    apply Newton.total_map
    intro n
    rw [coeff_series,coeff_series]
    exact (Op.part_base _ (.id _) _ _).symm
  chern_degree {X E} h i := by
    change (chern (⟨E,h⟩ : Bund X).obj i).HasDegree _
    rw [match_bund]
    exact coeff_degree ..
  chern_zero h := (match_bund ⟨_,h⟩ _).trans (Newton.total_coeff_zero _)
  chern_above_low {X E r i} h hr hi := by
    refine (match_bund ⟨_,h.isBundle⟩ _).trans ?_
    rcases (show r = 0 ∨ r = 1 by omega) with rfl|rfl
    · have : series (0 : A X) = 0 :=
        add_left_cancel ((series_add (0 : A X) 0).symm.trans (by rw [add_zero,add_zero]))
      rw [vb_zero _ h,this,Newton.total_zero,coeff_one]
      split <;> first | rfl | omega
    · exact Newton.total_adams_above (Fact.out (p := p.Prime)).one_lt
        (adams_line p ⟨E,h⟩) ((coeff_series _ _).trans (const ⟨E,h⟩)) hi
  chern_ses he hf hg f g h n := by
    refine (match_bund ⟨_,hf⟩ _).trans ?_
    rw [vb_ses ⟨_,he⟩ _ ⟨_,hg⟩ f g h,series_add,Newton.total_add,coeff_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [← match_bund,← match_bund]
  c1_mul L M := by
    rw [match_c1,match_c1,match_c1,vb_line_mul]
    have neg {X : Space k} (a : A X) (i : ℤ) (hi : i < 0) : a.part i = 0 :=
      OpDetectAPI.neg (a.part_degree (.id _) _) hi
    refine (A.part_mul _ _ (neg _) (neg _) 1).trans ?_
    rw [show Finset.antidiagonal (1:ℕ) = {(1,0),(0,1)} by decide]
    simp [const]
  euler_line {X E} h s := (eu ⟨E,h⟩ s).trans (match_c1 _).symm
  smooth_totalMap := sm

end ChowBuild
end OAI.NumberTheory.Langlands.AG
