module
public import OAI.NumberTheory.BSD.RADCOM.EC.Unary.Mechanism

/-! Evaluation on a product grid. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.UnaryAux
open CategoryTheory AG AG.Space Function

section
variable {F : Type} [CommRing F] {ι : Type} [Fintype ι] {X : ι → Space F}
variable (L : ∀ i, Line (X i)) {J : ι → Type}

def box : Line (pi X) := ∑ i, (L i).pull (proj X i)

lemma pull_box {Y : ι → Space F} (f : ∀ i, Y i ⟶ X i) (g : pi Y ⟶ pi X)
    (hg : ∀ i, g ≫ proj X i = proj Y i ≫ f i) :
    (box L).pull g = box (fun i => (L i).pull (f i)) := by
  change Line.pullAdd g (∑ i, _) = _
  rw [map_sum]
  unfold box
  refine Finset.sum_congr rfl fun i _ => ?_
  change ((L i).pull (proj X i)).pull g = _
  rw [← Line.pull_comp, hg]
  rfl

lemma nsmul_box (d : ℕ) :
    d • box L = box (fun i => d • L i) := by
  simp [box, Finset.smul_sum]

variable [IsLocalRing F]

def ev {Y : Space F} (L : Line Y) {K : Type} (x : K → Y (.self F)) :
    L.sects →ₗ[F] (K → F) :=
  LinearMap.pi fun k => L.Γeval (x k)

@[simp] lemma ev_apply {Y : Space F} (L : Line Y) {K : Type} (x : K → Y (.self F))
    (s : L.sects) (k : K) :
    ev L x s k = s.val (x k) := rfl

variable (x : ∀ i, J i → X i (.self F))

def grid (j : ∀ i, J i) : pi X (.self F) := fun i => x i (j i)

lemma ev_box_surjective [∀ i, Finite (J i)] (hs : ∀ i, Surjective (ev (L i) (x i))) :
    Surjective (ev (box L) (grid x)) := by
  classical
  let := Fintype.ofFinite (∀ i, J i)
  have ex (j : ∀ i, J i) : ∃ s, ev (box L) (grid x) s = Pi.single j 1 := by
    choose s he using fun i => hs i (Pi.single (j i) 1)
    refine ⟨⟨_, Line.prod_mem Finset.univ _ (fun i _ =>
      Line.comap_mem _ (proj X i) (s i).property)⟩, ?_⟩
    funext k
    change (Fn.eval (grid x k) (∏ i, (proj X i).comap (s i).val) : F) = _
    rw [map_prod]
    change ∏ i, ev (L i) (x i) (s i) (k i) = _
    simp_rw [he]
    by_cases h : k = j
    · simp [h]
    rw [Pi.single_eq_of_ne h]
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (Pi.single_eq_of_ne hi _)
  intro v
  choose s he using ex
  refine ⟨∑ j, v j • s j, ?_⟩
  rw [map_sum]
  simp_rw [map_smul, he]
  ext
  simp [Finset.sum_apply, Pi.single_apply]

end

variable {F : Type} [Field F] {ι : Type} [Fintype ι] {X : ι → Space F}
variable (L : ∀ i, Line (X i)) {J : ι → Type} (x : ∀ i, J i → X i (.self F))

lemma box_vary (hp : ∀ i (p : pt F ⟶ X i), (L i).pull p = 0)
    (p : pt F ⟶ pi X) (i : ι) :
    (box L).pull (vary p i) = L i := by
  change Line.pullAdd _ (∑ i, _) = _
  rw [map_sum, Finset.sum_eq_single i]
  · change (L i).pull (vary p i ≫ proj X i) = _
    rw [show vary p i ≫ proj X i = 𝟙 _ from Hom.ext _ _ (fun _ => vary_same ..)]
    rfl
  · intro j _ h
    change (L j).pull (vary p i ≫ proj X j) = _
    rw [show vary p i ≫ proj X j = toPt _ ≫ p ≫ proj X j from
      Hom.ext _ _ (fun _ => vary_ne _ h _), Line.pull_comp, hp]
    rfl
  · simp

lemma ev_box_injective (hd : Detect (pi X))
    (hp : ∀ i (p : pt F ⟶ X i), (L i).pull p = 0)
    (hi : ∀ i, Injective (ev (L i) (x i))) :
    Injective (ev (box L) (grid x)) := by
  classical
  intro s t he
  apply Subtype.ext
  apply hd.line s.property t.property
  suffices h : ∀ (S : Finset ι) (y : pi X (.self F)),
      (∀ i, i ∉ S → y i ∈ Set.range (x i)) → s.val y = t.val y from
    fun y => h Finset.univ y (by simp)
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro y h
    choose j hj using fun i => h i (by simp)
    rw [show y = grid x j from (funext hj).symm]
    exact congrFun he j
  | @insert i S _ ih =>
    intro y h
    let f := vary (ofValue y) i
    have hi' : Injective (ev ((box L).pull f) (x i)) := by
      rw [box_vary _ hp]; exact hi i
    have e : (box L).Γpull f s = (box L).Γpull f t := by
      apply hi'
      funext j
      apply ih (f (x i j))
      intro k hk
      by_cases hki : k = i
      · subst k
        rw [show f _ i = _ from vary_same ..]
        exact ⟨j,rfl⟩
      rw [show f _ k = _ from vary_ne _ hki _]
      change value (ofValue y) k ∈ _
      rw [value_ofValue]
      exact h k (by simp [hki,hk])
    rw [← vary_eq y y i (fun _ _ => rfl)]
    exact congrArg (fun v => v.val (y i)) e

variable [∀ i, (X i).Group]

lemma descends_box_of_samples (n : ℤ) [∀ i, Finite (J i)]
    (hd : Detect (pi X))
    (hp : ∀ i (p : pt F ⟶ X i), (L i).pull p = 0)
    (hs : ∀ i, Surjective (ev (L i) (fun j => n • x i j)))
    (hi : ∀ i, Injective (ev ((L i).pull (n • 𝟙 _))
      (fun z : {z : X i (.self F) // ∃ j, n • z = n • x i j} => z.val))) :
    Descends n (box L) := by
  intro s hmem hinv
  obtain ⟨t,et⟩ := ev_box_surjective L (fun i j => n • x i j) hs (fun j => s (grid x j))
  refine ⟨_, t.property, ?_⟩
  let u : ∀ i, {z : X i (.self F) // ∃ j, n • z = n • x i j} → X i (.self F) :=
    fun _ z => z.val
  have h : Injective (ev ((box L).pull (n • 𝟙 _)) (grid u)) := by
    rw [pull_box L (fun i => n • 𝟙 (X i)) _ (fun _ => rfl)]
    exact ev_box_injective _ _ hd (fun i p => hp i (p ≫ (n • 𝟙 (X i)))) hi
  suffices e : (box L).Γpull (n • 𝟙 _) t = ⟨s,hmem⟩ from congrArg Subtype.val e
  apply h
  funext z
  choose j hj using fun i => (z i).property
  have eq : n • grid u z = n • grid x j := funext hj
  change t.val (n • grid u z) = s (grid u z)
  rw [eq, hinv _ _ eq]
  exact congrFun et j

end OAI.NumberTheory.BSD.RADCOM.UnaryAux
