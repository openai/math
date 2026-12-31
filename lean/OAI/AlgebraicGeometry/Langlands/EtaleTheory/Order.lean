module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.CurveBasics
public import OAI.NumberTheory.Langlands.AG.QC.Generated
public import OAI.NumberTheory.Langlands.AG.MorphismsAPI
import OAI.NumberTheory.Langlands.AG.Pencil
import OAI.NumberTheory.Langlands.AG.LinearSystem
import OAI.NumberTheory.Langlands.AG.QC.Avoid
import OAI.NumberTheory.Langlands.AG.CurveTopology
import OAI.NumberTheory.Langlands.AG.NormalP.NormalBasic
import OAI.NumberTheory.Langlands.AG.ImClosed
import OAI.NumberTheory.Langlands.AG.QIdeal.Defines.DefinedRange
import OAI.NumberTheory.Langlands.AG.T0
import OAI.NumberTheory.Langlands.AG.Spectral
import OAI.NumberTheory.Langlands.AG.Finite
import OAI.NumberTheory.Langlands.AG.Noetherian

/-! # Order via a pencil on a smooth curve -/

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

open CategoryTheory NumberTheory.Langlands.AG Space QC QIdeal

@[expose] public def CurveGeneration : Prop :=
  ∀ {K : Type} [Field K] {C : Space ℤ} {f : C ⟶ spec K},
    Curve f → ∀ m : Pic C, ∃ L N : Line C,
      L.sheaf.Generated ∧ N.sheaf.Generated ∧ N.cls = m + L.cls

open TopologicalSpace

variable {C : Space ℤ}

attribute [local instance] pt_quasiSober

lemma finite_nonconstant [ProperFiniteAPI ℤ]
    [NoetherianScheme C] [IrreducibleSpace C.Pt] (hd : dim C ≤ 1)
    {Y : Space ℤ} [NoetherianScheme Y]
    {g : C ⟶ Y} (hg : Proper g)
    (hn : ¬ (Set.range (ptMap g)).Subsingleton) :
    FiniteMap g := by
  apply hg.finite_of_specializes
  intro y
  obtain ⟨z,hz,hc⟩ := isClosed_closure.exists_closed_singleton (Set.singleton_nonempty y).closure
  refine ⟨z, specializes_iff_mem_closure.mpr hz,
    finite_of_curve hd (hc.preimage (continuous_ptMap g)) (fun e => hn ?_)⟩
  exact (Set.subsingleton_singleton (a := z)).anti (by
    rintro _ ⟨u,rfl⟩; exact e.ge trivial)

lemma good_power (I : QIdeal C) (a : ℕ) :
    I.good ⊆ (I ^ a).good := by
  induction a with
  | zero => rw [pow_zero,show (1 : QIdeal C) = ⊤ from rfl, good_top]; exact Set.subset_univ _
  | succ a ih => rw [pow_succ,good_mul]; exact Set.subset_inter ih .rfl

variable {K : Type} [Field K] {f : C ⟶ spec K}

lemma separate [Infinite K] [NoetherianScheme C] [IrreducibleSpace C.Pt]
    (hd : dim C ≤ 1) (L N : Line C) (hL : L.sheaf.Generated) (hN : N.sheaf.Generated)
    (w : Stamp C) (hw : w.ideal.good.Nonempty)
    (a n : ℕ) (h : a • (-w.L.cls) = n • (N.cls - L.cls))
    (f : C ⟶ spec K) :
    ∃ (u v : Stamp C) (I J : QIdeal C),
      u.ideal = w.ideal ^ a * I ^ n ∧ v.ideal = J ^ n ∧
      u.ideal.good.Nonempty ∧ u.L.cls = v.L.cls ∧
      ∀ p, p ∈ u.ideal.good ∨ p ∈ v.ideal.good := by
  obtain ⟨x,hx⟩ := hw
  obtain ⟨s,hs⟩ := L.generated_iff.mp hL x
  let u := (w.pow a).mul ((Stamp.ofSec L s).pow n)
  have hx' : x ∈ u.ideal.good := by
    rw [← Stamp.good_ofSec] at hs
    rw [Stamp.ideal_mul, Stamp.ideal_pow, Stamp.ideal_pow, good_mul]
    exact ⟨good_power _ _ hx,good_power _ _ hs⟩
  have hc := finite_of_curve hd u.ideal.isClosed_vanishing (fun e => hx' (e.ge trivial))
  obtain ⟨t,ht⟩ := Line.avoid_finite (K := K) f hN hc
  refine ⟨u, (Stamp.ofSec N t).pow n, (Stamp.ofSec L s).ideal, _,
    by rw [Stamp.ideal_mul,Stamp.ideal_pow,Stamp.ideal_pow], Stamp.ideal_pow .., ⟨_,hx'⟩,?_,?_⟩
  · rw [Stamp.L_mul, Line.cls_mul, Stamp.cls_pow, Stamp.cls_pow, Stamp.cls_pow]
    change a • _ + n • (-L.cls) = n • (-N.cls)
    rw [smul_neg, smul_sub] at h
    rw [smul_neg,smul_neg]
    rw [← neg_inj, neg_add, h, neg_neg, sub_add_cancel, neg_neg]
  · intro p
    refine or_iff_not_imp_right.mpr fun he hp => he ?_
    rw [Stamp.ideal_pow]
    rw [← Stamp.good_ofSec] at ht
    exact good_power _ _ (ht hp)

lemma good_section [IsScheme C] (hd : PureDim C 1)
    {x : spec K ⟶ C} (hc : ClosedImm x) : (imIdeal x).good.Nonempty := by
  let p : (spec K).Pt := (ptSpec _).symm ⊥
  by_contra hn
  have hs (y : C.Pt) : y ∈ Set.range (ptMap x) := by
    rw [(imIdeal.defines hc).pt_range]
    exact by_contra fun he => hn ⟨y,he⟩
  have : Subsingleton (spec K).Pt := (ptSpec _).injective.subsingleton
  have : Subsingleton C.Pt := Function.Surjective.subsingleton hs
  have hz := dimCl_eq_zero.mpr (show IsMax (ptMap x p) from fun _ _ => le_of_eq (Subsingleton.elim ..))
  rw [hd _ (fun _ _ => le_of_eq (Subsingleton.elim ..))] at hz
  simp at hz

public theorem curveOrder [ProperFiniteAPI ℤ] [LynFacts] (gen : CurveGeneration) :
    CurveOrder := by
  intro K _ _ C f h hc x hx stamp n a _ m hm
  by_cases ha : a = 0
  · simp [ha]
  have := h.proper.finiteType.noetherian
  have hn := (NormalP.spec _).smooth h.smooth
  have := hn.irreducible hc
  have hp := h.fibers (Field.toIsField K) .of_id_fst
  have hd : dim C ≤ 1 := by simpa using hp.dim_le
  have hx' := h.basics_closed hx
  obtain ⟨L,N,hL,hN,r⟩ := gen h m
  obtain ⟨w,hw,ew⟩ := stamp
  obtain ⟨u,v,I,J,eu,ev,⟨p,he⟩,ecls,hdj⟩ :=
    separate hd L N hL hN w (by rw [ew]; exact good_section hp hx') a n (by
      rw [r, add_sub_cancel_right, ← hw.pic_eq, ew]
      exact hm) f
  obtain ⟨g,rfl,e₀,e₁⟩ := Lyn.shifted f u v ecls hdj
  rw [ew] at eu
  have hv := imIdeal.defines (Lyn.graph_closed (X := spec K) 0 0)
  obtain ⟨t,et⟩ := (hv.lift (x ≫ g)).mpr (by
    rw [QIdeal.pull_comp, e₀, eu, pull_mul, pull_pow, pull_imIdeal]
    apply QIdeal.ext
    intro A z
    rw [val_mul,val_pow,val_bot, ← Ideal.zero_eq_bot, zero_pow ha, zero_mul])
  have ex : x ≫ g = Lyn.graph 0 0 := by
    have e := congrArg (· ≫ Lyn.π _) et
    simp only [Category.assoc, Lyn.graph_π, Category.comp_id, hx] at e
    rw [← et,e, Category.id_comp]
  have hπ := (Lyn.facts (spec K)).proper
  have := hπ.finiteType.noetherian
  have hg : FiniteMap g := by
    apply finite_nonconstant hd (h.proper.of_comp hπ.separated)
    intro hs
    let z : (spec K).Pt := (ptSpec _).symm ⊥
    have hz : ptMap g p ∈ Set.range (ptMap (Lyn.graph 0 0)) := by
      refine ⟨z,?_⟩
      rw [← ex,ptMap_comp]
      exact hs ⟨_,rfl⟩ ⟨_,rfl⟩
    rw [hv.pt_range] at hz
    rw [← e₀, good_pull] at he
    exact he hz
  refine Pencil.dvd hn hg ex hx' ?_ I J (e₀.trans eu) (e₁.trans ev)
  rw [e₀]
  exact u.ideal.isOpen_good.dense ⟨p,he⟩

end OAI.AlgebraicGeometry.Langlands.EtaleTheory
