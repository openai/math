module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC.Divisor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC.ComparatorSACSections
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Synthetic.Stats
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Synthetic.Frame
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Allowance

/-! Synthetic Riemann–Roch. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC

open BSD

open _root_.CategoryTheory CategoryTheory Limits MonoidalCategory

attribute [local instance 2000] Preorder.smallCategory

variable {C : Type 1} [SmallCategory C] [Abelian C]

open P2.Synthetic


lemma zigzag [MonoidalCategory C] [SharedCat.TensorExact C] [SharedCat.Length C]
    [SharedCat.Length.Multiplicative C] [SharedCat.Length.Complete C]
    {I : Type} [SmallCategory I] {X Y : SharedCat.ChDiagram I (Ind C)}
    (h : SharedCat.DQRel X Y) :
    Relation.EqvGen (fun A B : SharedCat.ChDiagram I (Ind C) => ∃ f : A ⟶ B, ∀ i, QuasiIso (f.app i)) X Y := by
  induction h with
  | step f hf => exact .rel _ _ ⟨f,hf⟩
  | symm _ ih => exact .symm _ _ ih
  | trans _ _ ih ih' => exact .trans _ _ _ ih ih'


lemma reflect_zero [MonoidalCategory C] [SharedCat.TensorExact C] [SharedCat.Length C]
    [SharedCat.Length.Multiplicative C] [SharedCat.Length.Complete C]
    {X : C} (h : IsZero (Ind.yoneda.obj X)) : IsZero X := by
  apply (IsZero.iff_id_eq_zero _).mpr
  exact Ind.yoneda.map_injective (h.eq_of_src _ _)

variable [MonoidalCategory C]
  [SharedCat.TensorExact C] [SharedCat.Length C]
  [SharedCat.Length.Multiplicative C] [SharedCat.Length.Complete C]

abbrev Systems (W : P2.Wire C) := ∀ n, System W 1 (Fin n)

variable {W : P2.Wire C} (S : Systems W)

def cohomology : Cohomology C where
  R n := twist_mono.functor ⋙ (S n).R
  models {n _} _ _ F := by
    obtain ⟨M,b,h⟩ := (S n).stat.models.diagram (F ⋙ twist_mono.functor)
    exact ⟨M,fun i => (b i).finite,zigzag h⟩
  H {n} D k := ((S n).stat.representable (twist D) k).choose
  iso {n} D k := ((S n).stat.representable (twist D) k).choose_spec
  vanishing {n} D k h := reflect_zero (IsZero.of_iso
    ((S n).stat.degree_bounds (twist D) (k := k) (by
      simp only [Set.mem_Icc] at h; rw [Fintype.card_fin]; omega))
    ((S n).stat.representable _ _).choose_spec.some)

variable {n : ℕ}

lemma len_cohomology (D : Divisor n) (k : ℤ) :
    len ((cohomology S).H D k) = hLength (S n).R (twist D) k :=
  (hLength_eq ((cohomology S).iso D k).some).symm

lemma zero_cohomology {D : Divisor n} {k : ℤ}
    (h : IsZero (((S n).R.obj (twist D)).homology k)) :
    IsZero ((cohomology S).H D k) :=
  reflect_zero (h.of_iso ((cohomology S).iso _ _).some)

lemma concentrate {D : Divisor n} {k} {l}
    (h : InDegree (S n).R (twist D) k l) :
    Concentrated (cohomology S) D k l :=
  ⟨(len_cohomology ..).trans h.len, fun _ i => zero_cohomology S (h.vanish i)⟩

lemma chi_eq (D : Divisor n) : chi (cohomology S) D = euler (S n).R (twist D) := by
  rw [chi,euler,Fintype.card_fin]
  refine Finset.sum_bij' (fun k _ => (k : ℤ)) (fun k _ => k.toNat) ?_ ?_ (by simp) ?_ ?_
  · simp
  · simp
  · simp
    omega
  · simp [len_cohomology]

/-! ## Numerical formulas -/

lemma forest (D : Divisor n) (h : (graph weights D).IsAcyclic) :
    chi (cohomology S) D = (rrMatrix weights D).det := by
  rw [← twist_graph] at h
  rw [chi_eq, (S n).stat_one.forest h, one_mul, twist_matrix]

lemma star (D : Divisor n) (i : Fin n)
    (h : ∀ a b, (graph weights D).Adj a b → i = a ∨ i = b) :
    chi (cohomology S) D = (∏ j, width weights D j)
      - ∑ e : Edge n, weights.energy (D.2 e) *
          ∏ j ∈ (Finset.univ.erase e.l).erase e.r, width weights D j := by
  rw [← twist_graph] at h
  have star : (twist D).seam.StarOn Set.univ i := by
    intro a ha b hb
    by_contra hab
    rcases h a b hab with e | e
    · exact ha.2 e.symm
    · exact hb.2 e.symm
  rw [chi_eq, (S n).stat_one.star star, one_mul]
  simp_rw [twist_width]
  symm
  refine congrArg (_ - ·) (edge_sum i _ _ ?_ ?_)
  · intro e he
    have z : weights.energy (D.2 e) = 0 := by
      rw [energy_eq,← twist_seam,P2.Seam.energy_eq_zero]
      by_contra hab
      exact he (h _ _ hab)
    rw [z,zero_mul]
  · intro j h
    rw [← twist_energy]
    refine congrArg (_ * ·) ?_
    rcases h.lt_or_gt with l | l
    · rw [edge,_root_.dite_eq_left l]
    · rw [edge,_root_.dite_eq_right l.not_gt,Finset.erase_right_comm]

/-! ## Tracking rectangle isomorphisms -/

def compare {D : Divisor n} {T : Internal n} (e : twist D = T)
    {X} (k : (P2.H0 (S n).R).obj T ≅ X) :
    sections (cohomology S) D ≅ X :=
  by subst T; exact k

lemma compare_natural {D D' : Divisor n} {T T'} (e : twist D = T) (e' : twist D' = T')
    {X X'} (k : (P2.H0 (S n).R).obj T ≅ X) (k' : (P2.H0 (S n).R).obj T' ≅ X')
    (h : D ≤ D') (l : T ≤ T') (f : X ⟶ X')
    (w : (P2.H0 (S n).R).map (homOfLE l) ≫ k'.hom = k.hom ≫ f) :
    sectionsMap (cohomology S) h ≫ (compare S e' k').hom = (compare S e k).hom ≫ f := by
  subst T T'
  exact w

lemma compare_image {D D' : Divisor n} {T T'} (e : twist D = T) (e' : twist D' = T')
    {X} (k : (P2.H0 (S n).R).obj T' ≅ X)
    (h : D ≤ D') (l : T ≤ T') (Z : Subobject X)
    (m : Mono ((P2.H0 (S n).R).map (homOfLE l) ≫ k.hom))
    (w : imageSubobject ((P2.H0 (S n).R).map (homOfLE l) ≫ k.hom) = Z) :
    let f := sectionsMap (cohomology S) h ≫ (compare S e' k).hom
    Mono f ∧ imageSubobject f = Z := by
  subst T T'
  exact ⟨m,w⟩

-- For defeq of the two recursive tensorPi's.
set_option smartUnfolding false in
lemma rectangles (n : ℕ) :
    ∃ e : ∀ B : Fin n → Pole,
        sections (cohomology S) (rect B) ≅ Ind.yoneda.obj (rectangle (wire W) B),
      ∀ {A B} (h : A ≤ B),
        sectionsMap (cohomology S) (show rect A ≤ rect B from ⟨h, le_refl _⟩) ≫ (e B).hom =
          (e A).hom ≫ Ind.yoneda.map (transition (wire W) h) := by
    let k (B : Fin n → Pole) : (P2.H0 (S n).R).obj (P2.Twist.rectangle (fun i => poles (B i))) ≅
        Ind.yoneda.obj (rectangle (wire W) B) :=
      (S n).rect.symm.app (fun i => poles (B i))
    refine ⟨fun B => compare S (twist_rect B) (k B), ?_⟩
    intro A B h
    refine compare_natural S (twist_rect A) (twist_rect B) (k A) (k B)
      _ ⟨fun i => poles_mono (h i),le_refl _⟩ _ ?_
    exact (S n).rect.inv.naturality (homOfLE (show
      (fun i => poles (A i)) ≤ fun i => poles (B i) from fun i => poles_mono (h i)))

theorem riemannRoch [SymmetricCategory C] (hs : W.square.IsSharp 1) :
    RiemannRoch weights (wire W) (cohomology S) where
  rectangles := rectangles S
  forest := forest S
  star := star S
  joint_kernel := by
    let K := (S 2).square orient
    have hk : K.Realizes := (S 2).realizes orient (by simpa using hs)
    refine ⟨fun A B => compare S (twist_pair_zero A B) (K.atPair (poles A,poles B)).symm, ?_, ?_⟩
    · intro A B A' B' a b
      have h : (poles A,poles B) ≤ (poles A',poles B') := ⟨poles_mono a,poles_mono b⟩
      apply compare_natural S _ _ _ _ _ (pairRect_mono orient h)
      exact K.atPair_inv_naturality h
    · intro A B p hp hc
      rw [jointKernel_eq]
      let x := (poles A,poles B)
      let s : SharedCat.Cut P2.Seam := ⟨seams p,(seams_nonneg _).mpr hp⟩
      exact compare_image S (twist_pair_impose A B p) (twist_pair_zero ..)
        (K.atPair x).symm _ (sub_le_self _ (pairCut orient s).2) _
        (hk.mono x s) (hk.image x s ((seams_compact p).mpr hc))
  two_axes s := by
    have : ∃ a b, P2.Allowance (seams s) a b ∧ (weights.energy s = 0 → max a b = 0) := by
      by_cases h : weights.energy s = 0
      · exact ⟨0,0,P2.Allowance.of_null (P2.Seam.energy_eq_zero.mp h),fun _ => max_self _⟩
      obtain ⟨a,b,l⟩ := allowance_seam (seams s)
      exact ⟨a,b,l,fun e => (h e).elim⟩
    obtain ⟨a,b,u,h⟩ := this
    refine ⟨max a b,h,fun A B => ?_⟩
    dsimp only
    rw [← twist_pair_w0 A B, ← twist_pair_w1 A B, energy_eq, ← twist_pair_seam A B]
    rw [← twist_pair_seam A B] at u
    refine ⟨fun ha hb => concentrate S ?_, fun hab => concentrate S ?_,
      fun ha hb => concentrate S ?_⟩
    · simpa only [one_mul,orient_fst,orient_snd] using (S 2).stat_one.pair_large orient u
        ((le_max_left ..).trans ha) ((le_max_right ..).trans hb)
    · simpa only [one_mul,orient_fst,orient_snd] using (S 2).stat_one.pair_mixed orient hab
    · simpa only [one_mul,orient_fst,orient_snd] using (S 2).stat_one.pair_small orient u
        (ha.trans (neg_le_neg (le_max_left ..))) (hb.trans (neg_le_neg (le_max_right ..)))

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC
