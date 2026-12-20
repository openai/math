module
public import OAI.NumberTheory.BSD.RADCOM.Hub.Positive.Step

/-!
# Positive diagram lemma, part II

Choose a large supply of names in fast-growing stages,
and build the diagram by transfinite recursion.
-/

@[expose] public section
namespace OAI.NumberTheory.BSD.RADCOM.Positive
open Set Cardinal
universe u

/-- Stages growing at least like beths, with room for μ before any
expansion, and no cofinality problem with sets of μ names. -/
structure Scale (μ : Cardinal.{u}) (X : Type u) where
  I : Type u
  [order : LinearOrder I]
  [wf : WellFoundedLT I]
  s : I → Set X
  t : I → Set X
  infinite : ℵ₀ ≤ μ
  large (i) : μ ≤ #(s i)
  forward (i) : s i ⊆ t i
  later {i j} : i < j → t i ⊆ s j
  room (i) : 2 ^ (#(s i)) ≤ #(t i \ s i : Set X)
  bound {Y : Type u} (g : Y → X) : #Y ≤ μ → ∃ i, ∀ y, g y ∈ s i

attribute [instance] Scale.order Scale.wf

variable {μ : Cardinal.{u}} {X Y Z : Type u}

namespace Scale
variable (S : Scale μ X)

lemma mono : Monotone S.s := monotone_iff_forall_lt.mpr fun i _ h =>
  (S.forward i).trans (S.later h)

instance : Nonempty S.I := by
  obtain ⟨i,_⟩ := S.bound (PEmpty.elim : PEmpty → X)
    (mk_le_aleph0.trans S.infinite)
  exact ⟨i⟩

lemma cover (x : X) : ∃ i, x ∈ S.s i := by
  obtain ⟨i,h⟩ := S.bound (fun _ : PUnit => x) (mk_le_aleph0.trans S.infinite)
  exact ⟨i,h .unit⟩

include S in
lemma big : μ ≤ #X :=
  (S.large Classical.ofNonempty).trans (mk_subtype_le _)

lemma card_index : #S.I ≤ #X := by
  have (i : S.I) : (S.t i \ S.s i).Nonempty := by
    have := aleph0_le_mk_iff.mp (S.infinite.trans ((S.large i).trans
      ((cantor _).le.trans (S.room i))))
    exact nonempty_coe_sort.mp inferInstance
  choose x hx using this
  apply mk_le_of_injective (f := x)
  intro i j h
  rcases lt_trichotomy i j with e | e | e
  · exact ((hx j).2 (h ▸ S.later e (hx i).1)).elim
  · exact e
  · exact ((hx i).2 (h.symm ▸ S.later e (hx j).1)).elim

include S in
lemma power : #X ^ μ ≤ #X := by
  let A := Quotient.out μ
  have hA : #A = μ := mk_out μ
  let f (p : Σ i, A → S.s i) : A → X := fun a => p.2 a
  have hf : Function.Surjective f := by
    intro y
    obtain ⟨i,h⟩ := S.bound y hA.le
    exact ⟨⟨i,fun a => ⟨y a,h a⟩⟩,rfl⟩
  have h := mk_le_of_surjective hf
  rw [mk_sigma, mk_arrow, lift_id, lift_id, hA] at h
  refine h.trans ((sum_le_mk_mul_iSup _).trans
    (mul_le_of_le (S.infinite.trans S.big) S.card_index (ciSup_le' fun i => ?_)))
  rw [mk_arrow, lift_id, lift_id, hA]
  apply (power_le_power_right (cantor _).le).trans
  rw [← power_mul]
  exact (power_le_power_left two_ne_zero
    (mul_le_of_le (S.infinite.trans (S.large i)) le_rfl (S.large i))).trans
      ((S.room i).trans (mk_subtype_le _))

lemma exists_index (h : ℵ₀ ≤ μ) :
    ∃ (I : Type u) (_ : LinearOrder I) (_ : WellFoundedLT I) (_ : Nonempty I),
      ∀ {A : Type u} (g : A → I), #A ≤ μ → ∃ i, ∀ a, g a < i := by
  let I := (Order.succ μ).ord.ToType
  have hI : μ < #I := by
    unfold I
    rw [mk_toType, card_ord]
    exact Order.lt_succ _
  have := aleph0_le_mk_iff.mp (h.trans hI.le)
  have hcard (i : I) : #(Iic i) ≤ μ := by
    rw [← Iio_union_right]
    refine (mk_union_le ..).trans (add_le_of_le h ?_ (mk_le_aleph0.trans h))
    have h' := Ordinal.typein_lt_type LT.lt i
    unfold I at h'
    rw [Ordinal.type_toType] at h'
    have hb := lt_ord.mp h'
    rw [Ordinal.card_typein] at hb
    exact Order.lt_succ_iff.mp hb
  refine ⟨I,inferInstance,inferInstance,inferInstance, ?_⟩
  intro A g hA
  by_contra! hc
  have eq : (⋃ a, Iic (g a)) = Set.univ :=
    eq_univ_of_forall fun i => mem_iUnion.mpr (hc i)
  apply hI.not_ge
  rw [← mk_univ (α := I), ← eq]
  exact (mk_iUnion_le _).trans (mul_le_of_le h hA (ciSup_le' fun _ => hcard _))

lemma exists_scale (h : ℵ₀ ≤ μ) : ∃ X, Nonempty (Scale μ X) := by
  obtain ⟨I,o,w,n,reg⟩ := exists_index h
  let A := Quotient.out μ
  have hA : #A = μ := mk_out μ
  -- A new power set's worth of names after each stage.
  let B : I → Type u := wellFounded_lt.fix fun i b =>
    Set (A ⊕ (Σ j : Iio i, b j j.2))
  let Pool (i : I) := A ⊕ (Σ j : Iio i, B j)
  have hB (i : I) : #(B i) = 2 ^ #(Pool i) := by
    have e : B i = Set (Pool i) := wellFounded_lt.fix_eq _ i
    rw [e, mk_set]
  let X := A ⊕ (Σ i, B i)
  let st (p : Set I) : Set X := {x | Sum.elim (fun _ => True) (fun z => z.1 ∈ p) x}
  let s i := st (Iio i)
  let t i := st (Iic i)
  have mono : Monotone st := by
    rintro p q h' (x | x) hx
    · trivial
    · exact h' hx
  have hs (i : I) : #(s i) ≤ #(Pool i) := by
    let f : Pool i → s i :=
      Sum.elim (fun a => ⟨.inl a,trivial⟩) (fun z => ⟨.inr ⟨_,z.2⟩, z.1.2⟩)
    apply mk_le_of_surjective (f := f)
    rintro ⟨a | z,hz⟩
    · exact ⟨.inl a,rfl⟩
    · exact ⟨.inr ⟨⟨z.1,hz⟩,z.2⟩,rfl⟩
  refine ⟨X, ⟨{
    I := I
    s := s
    t := t
    infinite := h
    large := ?_
    forward := fun _ => mono Iio_subset_Iic_self
    later := fun hij => mono (Iic_subset_Iio.mpr hij)
    room := ?_
    bound := ?_
  }⟩⟩
  · intro i
    exact hA.ge.trans (mk_le_of_injective (f := fun a => (⟨.inl a,trivial⟩ : s i))
      (fun _ _ e => Sum.inl.inj (congrArg Subtype.val e)))
  · intro i
    apply (power_le_power_left two_ne_zero (hs i)).trans
    rw [← hB]
    let f : B i → ↥(t i \ s i) := fun b => ⟨.inr ⟨i,b⟩, le_rfl, lt_irrefl i⟩
    exact mk_le_of_injective (f := f) (fun _ _ e =>
      sigma_mk_injective (Sum.inr.inj (congrArg Subtype.val e)))
  · intro Y g hY
    let idx : X → I := Sum.elim (fun _ => Classical.ofNonempty) Sigma.fst
    obtain ⟨i,hi⟩ := reg (idx ∘ g) hY
    have ok : ∀ x, idx x < i → x ∈ s i
      | .inl _ => fun _ => trivial
      | .inr _ => id
    exact ⟨i,fun y => ok _ (hi y)⟩

end Scale

/-- Elementary transfinite choice for building chains. -/
lemma build {I : Type u} [LinearOrder I] [WellFoundedLT I] [Nonempty X]
    (P : I → X → Prop) (R : I → X → X → Prop)
    (step : ∀ i (f : Iio i → X),
      (∀ j : Iio i, P j (f j)) → (∀ j k : Iio i, j < k → R j (f j) (f k)) →
      ∃ x, P i x ∧ ∀ j : Iio i, R j (f j) x) :
    ∃ g : I → X, (∀ i, P i (g i)) ∧ (∀ i j, i < j → R i (g i) (g j)) := by
  let Next (i) (f : Iio i → X) (x : X) :=
    P i x ∧ ∀ j : Iio i, R j (f j) x
  let g : I → X := wellFounded_lt.fix fun i f =>
    Classical.epsilon (Next i (fun j => f j j.2))
  have hg (i) : Next i (fun j => g j) (g i) := by
    induction i using WellFoundedLT.induction with | ind i ih =>
    have e : g i = Classical.epsilon (Next i (fun j => g j)) :=
      wellFounded_lt.fix_eq _ i
    rw [e]
    exact Classical.epsilon_spec (step i (fun j => g j)
      (fun j => (ih j j.2).1)
      (fun j k h => (ih k k.2).2 ⟨j,h⟩))
  exact ⟨g, fun i => (hg i).1, fun i j h => (hg j).2 ⟨i,h⟩⟩

namespace Theory
open Language

variable {L : Language.{u}} {T : Theory L} (S : Scale μ X)

/-- Build a rich diagram by extending over the stages. -/
lemma exists_diagram {D : L.Diagram X} (hd : T.Consistent D)
    (hs : ∀ i, Supported (S.s i) D) (hc : L.cost ≤ μ) :
    ∃ E : L.Diagram X, D ⊆ E ∧ T.Consistent E ∧
      ∀ i, T.Rich E (S.s i) (S.t i) := by
  let P (i) (d : L.Diagram X) :=
    T.Consistent d ∧ D ⊆ d ∧ Supported (S.t i) d ∧ T.Rich d (S.s i) (S.t i)
  refine (build P (fun _ => (· ⊆ ·)) ?_).elim ?_
  swap
  · rintro g ⟨hg,hmono⟩
    have mono : Monotone g := monotone_iff_forall_lt.mpr hmono
    exact ⟨⋃ i, g i,
      subset_iUnion_of_subset (Classical.ofNonempty : S.I) (hg _).2.1,
      directed mono.directed_le (fun i => (hg i).1),
      fun i => Rich.mono (hg i).2.2.2 (subset_iUnion g i)⟩
  · intro i f hf hm
    obtain ⟨d,hc',hsub,hsp,hf'⟩ :
        ∃ d : L.Diagram X, T.Consistent d ∧ D ⊆ d ∧
          Supported (S.s i) d ∧ (∀ j, f j ⊆ d) := by
      rcases isEmpty_or_nonempty (Iio i) with _|_
      · exact ⟨D,hd,Subset.rfl,hs i,isEmptyElim⟩
      · have mono : Monotone f := monotone_iff_forall_lt.mpr hm
        exact ⟨⋃ j, f j, directed mono.directed_le (fun j => (hf j).1),
          subset_iUnion_of_subset (Classical.ofNonempty : Iio i) (hf _).2.1,
          supported_iUnion fun j => (hf j).2.2.1.mono (S.later j.2),
          subset_iUnion f⟩
    obtain ⟨e,hde,he,hse,hr⟩ := exists_rich hc' hsp
      (S.infinite.trans (S.large i)) (hc.trans (S.large i))
      (S.forward i) (S.room i)
    exact ⟨e, ⟨he,hsub.trans hde,hse,hr⟩, fun j => (hf' j).trans hde⟩

lemma extend_rich [Nonempty Y] (hy : #Y ≤ μ)
    {D : L.Diagram Y} (hd : T.Consistent D) (hc : L.cost ≤ μ) :
    ∃ (E : L.Diagram X) (f : Y ↪ X),
      MapsTo (L.map f) D E ∧ T.Consistent E ∧
        ∀ i, T.Rich E (S.s i) (S.t i) := by
  let i : S.I := wellFounded_lt.min Set.univ univ_nonempty
  obtain ⟨b⟩ := hy.trans (S.large i)
  let f := b.trans (Function.Embedding.subtype _)
  have hs (j) (y) : f y ∈ S.s j :=
    S.mono (show i ≤ j from WellFoundedLT.min_le (mem_univ j)) (b y).2
  have h : T.Consistent (L.map f '' D) := by
    obtain ⟨g,hg⟩ := f.injective.hasLeftInverse
    refine T.maps g ?_ hd
    rintro _ ⟨a,ha,rfl⟩
    rw [← map_comp, hg.id, map_id]
    exact ha
  obtain ⟨E,hE,hc',hr⟩ := exists_diagram S h
    (fun i => supported_image (hs i) D) hc
  exact ⟨E,f,mapsTo_iff_image_subset.mpr hE,hc',hr⟩

end Theory
end OAI.NumberTheory.BSD.RADCOM.Positive
