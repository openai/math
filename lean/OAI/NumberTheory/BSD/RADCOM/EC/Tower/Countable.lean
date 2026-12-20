module
public import OAI.NumberTheory.BSD.RADCOM.EC.Tower.Width

/-! Countability of some graded matrix sets. -/

@[expose] public noncomputable section

open scoped Quaternion

namespace OAI.NumberTheory.BSD.RADCOM

instance : Countable qRatH := by
  let f (v : ℚ × ℚ × ℚ × ℚ) : ℍ := ⟨v.1, v.2.1, v.2.2.1, v.2.2.2⟩
  have h : (qRatH : Set ℍ) ⊆ Set.range f := by
    intro x hx
    obtain ⟨⟨a,ha⟩,⟨b,hb⟩,⟨c,hc⟩,⟨d,hd⟩⟩ := mem_qRatH.mp hx
    exact ⟨(a,b,c,d), by ext <;> assumption⟩
  exact ((Set.countable_range f).mono h).to_subtype

instance : Countable qRatI :=
  (Set.countable_coe_iff.mp (show Countable qRatH from inferInstance) |>.mono
    qRatI_le_qRatH).to_subtype

instance : Countable qRat :=
  (Set.countable_coe_iff.mp (show Countable qRatH from inferInstance) |>.mono
    (qRat_le _)).to_subtype

instance (a : Color) : Countable a.coeff := by
  cases a
  · exact inferInstanceAs (Countable qRat)
  · exact inferInstanceAs (Countable qRatI)

instance (g : Prop) (a : Color) : Countable (Color.intCoeff g a) :=
  (Set.countable_coe_iff.mp (show Countable a.coeff from inferInstance) |>.mono
    (Color.intCoeff_subset a)).to_subtype

variable {ι κ C S : Type} [Countable ι] [Countable κ] [SetLike S ℍ]

namespace QMat

lemma countable_of_entries {P : QMat ι κ → Prop} (K : ι → κ → Set ℍ)
    [∀ i j, Countable (K i j)] (h : ∀ A, P A → ∀ i j, A i j ∈ K i j) :
    Countable {A // P A} := by
  let U (s : Finset ι) (t : Finset κ) :=
    {A | P A ∧ ∀ ⦃i j⦄, A i j ≠ 0 → i ∈ s ∧ j ∈ t}
  have hu s t : (U s t).Countable := by
    let f (A : U s t) (i : s) (j : t) : K i j :=
      ⟨A.val i j, h _ A.property.1 _ _⟩
    refine Set.countable_coe_iff.mp (Function.Injective.countable (f := f) ?_)
    intro A B e
    apply Subtype.ext
    apply QMat.ext
    intro i j
    by_cases he : i ∈ s ∧ j ∈ t
    · exact congrArg Subtype.val (congrFun (congrFun e ⟨i,he.1⟩) ⟨j,he.2⟩)
    · have hz (A : U s t) : A.val i j = 0 :=
        not_ne_iff.mp fun hn => he (A.property.2 hn)
      exact (hz A).trans (hz B).symm
  have hc := Set.countable_iUnion fun s => Set.countable_iUnion fun t => hu s t
  refine (hc.mono (s₁ := {A | P A}) ?_).to_subtype
  intro A hA
  obtain ⟨s,t,hst⟩ := A.isFinite
  exact Set.mem_iUnion₂.mpr ⟨s,t,hA,hst⟩

instance (K : S) [Countable K] :
    Countable {A : QMat ι κ // A.EntriesIn K} :=
  countable_of_entries (fun _ _ => K) (fun _ h => h)

instance (K : C → S) [∀ i, Countable (K i)] (c : ι → C) (d : κ → C) :
    Countable {A : QMat ι κ // A.Graded K c d} :=
  countable_of_entries (fun i _ => K (c i)) (fun _ h => h.mem)

lemma countable_allowed : {A : QMat ℕ ℕ | A.Allowed}.Countable :=
  Set.countable_coe_iff.mp (inferInstanceAs (Countable {A // Allowed A}))

lemma countable_ray (a : Color) : {x : QRow ℕ | x.Ray a}.Countable :=
  Set.countable_coe_iff.mp (inferInstanceAs (Countable {x // Ray x a}))

end QMat

namespace HMat

omit [Countable ι] in
lemma countable_of_mat {P : HMat ι → Prop} (Q : QMat ι ι → Prop) [Countable {A // Q A}]
    (h : ∀ A, P A → Q A.mat) : Countable {A // P A} :=
  Function.Injective.countable (f := fun A => (⟨_,h _ A.property⟩ : {B // Q B}))
    (fun _ _ e => Subtype.ext (HMat.ext (congrArg Subtype.val e)))

instance (K : S) [Countable K] : Countable {A : HMat ι // A.EntriesIn K} :=
  countable_of_mat (fun B => B.EntriesIn K) fun _ h => h

instance (K : C → S) [∀ i, Countable (K i)] (c : ι → C) :
    Countable {A : HMat ι // A.Graded K c} :=
  countable_of_mat (fun B => B.Graded K c c) fun _ h => h

lemma countable_allowed : {A : HMat ℕ | A.Allowed}.Countable :=
  Set.countable_coe_iff.mp (inferInstanceAs (Countable {A // Allowed A}))

lemma countable_width (s : Finset ℕ) : {A | Width A s}.Countable :=
  countable_allowed.mono fun _ h => h.allowed

instance (s : Finset ℕ) : Countable {A // Width A s} :=
  (countable_width s).to_subtype

end HMat
end OAI.NumberTheory.BSD.RADCOM
