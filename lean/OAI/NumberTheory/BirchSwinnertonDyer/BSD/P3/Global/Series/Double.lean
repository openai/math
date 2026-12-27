module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Global.Cycles

/-!
# The double computation

Use the cycle/boundary description of the inner cohomology, including
residual action by the ring of a disjoint support. This file also makes
explicit the comparison with the canonical action on Mathlib cohomology.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory CategoryTheory.Limits

namespace BSD.P3.Global.Series

open SharedCat Filter SharedCat.FM
attribute [local instance] Abelian.hasFiniteBiproducts

variable {I : Type} {R : Type*} [Ring R] {σ : Supports I R}
variable {C : Type*} [Category* C] [Abelian C]

variable (S : Series σ) (W : RObj R C) (a b : Block I)

/-- Residual action on inner cohomology (cycle/boundary model). -/
abbrev inner (i : ℤ) := S.co a (Act.full σ W) i

lemma residual {s : Set I} (h : Disjoint a.s s) (i) :
    (S.inner W a i).Valid s :=
  S.valid_co (Act.valid_full ..) h i

/-- Coefficient object for residual action on any disjoint support. -/
abbrev coefficient {s : Set I} (h : Disjoint a.s s) (i) :=
  (S.residual W a h i).obj

/-- Cohomology of b on a's cohomology. -/
abbrev double (h : Disjoint a.s b.s) (i j) :=
  (S.H b j).obj (S.coefficient W a h i)

/-- Right-support scalar acting equivariantly for the left support. -/
def scalar {p s : Set I} (h : Disjoint p s) (r : σ.R s) :
    σ.on p W ⟶ σ.on p W :=
  ⟨W.act r, fun x =>
    (σ.commute h x.property r.property |>.map W.ρ).symm.eq⟩

/-- Identification with scalar action on cohomology. -/
lemma coefficient_iso {s : Set I} (h : Disjoint a.s s) (i) :
    ∃ e : (S.coefficient W a h i).X ≅ S.hw W a i, ∀ r,
      (S.coefficient W a h i).act r ≫ e.hom =
        e.hom ≫ (S.H a i).map (scalar W h r) := by
  let K := (S.eval a).obj (σ.on a.s W)
  let π := Subobject.gradeπ (S.bd a (Act.full σ W) i) (S.cyc a (Act.full σ W) i)
  obtain ⟨e,he⟩ := iso_homology K i (S.bd_le (Act.valid_full σ W a.s) i)
  refine ⟨e,fun r => ?_⟩
  rw [← cancel_epi π]
  have v := Act.valid_full σ W (a.s ∪ s)
  have z := S.inv_cyc v h i
  rw [← Category.assoc]
  have sq : (S.onCyc a (Act.full σ W) i) r ≫ π =
      π ≫ (S.coefficient W a h i).act r :=
    ((S.inv_bd v h i).gradeπ z).here r.property
  rw [← sq, Category.assoc, ← Category.assoc π]
  apply ap_ext
  intro x
  rw [ap_comp, ap_comp (π ≫ _)]
  let f := (S.eval a).map (scalar W h r)
  apply (he _).unique
  change IsClass K i (ap (S.cyc a (Act.full σ W) i).arrow _) _
  rw [← ap_comp, z.arrow.here r.property, ap_comp]
  exact (he x).map f

variable [S.Bond C]

lemma inner_compare (ab : Disjoint a.s b.s) (i) :
    ∃ e, (S.inner W a i).Eqv (S.inner W b i) ∅ (Iso.hom e) := by
  let g := a.s ∪ b.s
  have da : Disjoint a.s gᶜ := disjoint_compl_right.mono_left Set.subset_union_left
  have db : Disjoint b.s gᶜ := disjoint_compl_right.mono_left Set.subset_union_right
  obtain ⟨u,hu⟩ := S.coefficient_iso W a da i
  obtain ⟨v,hv⟩ := S.coefficient_iso W b db i
  obtain ⟨m⟩ := Bond.relate (S := S) (C := C) a b ab i
  let e : S.hw W a i ≅ S.hw W b i := m.app (σ.on _ W)
  let k := (u ≪≫ e) ≪≫ v.symm
  suffices h : ∀ r, (S.coefficient W a da i).act r ≫ k.hom =
      k.hom ≫ (S.coefficient W b db i).act r from
    ⟨k, ⟨⟨g,a.countable.union b.countable,fun _ sub r hr =>
      h ⟨r,σ.mono (by simpa using sub) hr⟩⟩⟩⟩
  intro r
  have nat : (S.H a i).map (scalar W da r) ≫ e.hom =
      e.hom ≫ (S.H b i).map (scalar W db r) :=
    m.hom.naturality (scalar W (p:=g) disjoint_compl_right r)
  rw [← cancel_mono v.hom,Category.assoc,Category.assoc,hv,← Category.assoc k.hom]
  rw [show k.hom ≫ v.hom = u.hom ≫ e.hom by simp [k]]
  rw [← Category.assoc,hu,Category.assoc,nat,Category.assoc]

variable [Uncountable I]

def doubleIso (h : Disjoint a.s b.s) (i j) :
    S.double W a b h i j ≅ S.coh (S.inner W a i) j :=
  (S.cohIso (S.residual W a h i) j).symm

end BSD.P3.Global.Series

end OAI.NumberTheory.BirchSwinnertonDyer
