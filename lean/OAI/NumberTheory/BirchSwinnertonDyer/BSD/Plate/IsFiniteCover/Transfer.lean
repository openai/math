module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.Bundles
import Mathlib.Topology.Homotopy.Lifting

/-!
# Betti transfer

Finite topological covering (possibly not onto):
transfer on cubical chains via lifting, cochains, Betti.
Functoriality and pull-through. Any coefficients.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.IsFiniteCover
open _root_.Topology Topology Filter Sing

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable {p : X → Y} {n : ℕ} {ι : Type}
variable {M N L : Type} [AddCommGroup M] [AddCommGroup N] [AddCommGroup L]
variable {R : Type} [CommRing R]

variable (hp : IsFiniteCover p)
include hp

/-! We use families `s` of continuous lifts enumerating each fiber bijectively. -/

variable {c : Box n → Y}

/-- Lift a cube from any specified point. -/
theorem exists_cube_lift (hc : Continuous c) (z : Box n) (x : X) (e : p x = c z) :
    ∃ b : Box n → X, Continuous b ∧ (∀ a, p (b a) = c a) ∧ b z = x := by
  let I : Box n → (Fin n → ℝ) := fun a i => a i
  let P : (Fin n → ℝ) → Box n := fun a i => Set.projIcc 0 1 zero_le_one (a i)
  have EI : ∀ a, P (I a) = a := by
    intro a; funext i
    simp [I, P]
  have hP : Continuous P := continuous_pi fun i => continuous_projIcc.comp (continuous_apply i)
  have hI : Continuous I :=
    continuous_pi fun i => continuous_subtype_val.comp (continuous_apply i)
  let F : C(Fin n → ℝ, Y) := ⟨_, hc.comp hP⟩
  have hF (a) : F (I a) = c a := congrArg c (EI _)
  obtain ⟨B, h₀, h⟩ :=
    (hp.isCoveringMap.existsUnique_continuousMap_lifts F (I z) x (e.trans (hF _).symm)).exists
  exact ⟨_, B.continuous.comp hI, fun a => (congrFun h (I a)).trans (hF a), h₀⟩

theorem cube_lifts (hc : Continuous c) :
    ∃ s : ↑(p ⁻¹' {c 0}) → Box n → X, (∀ i, Continuous (s i)) ∧
      (∀ i a, p (s i a) = c a) ∧ (∀ i, s i 0 = i) ∧
      ∀ a, Set.BijOn (fun i => s i a) Set.univ (p ⁻¹' {c a}) := by
  choose s hs hw hs0 using fun x : p ⁻¹' {c 0} => hp.exists_cube_lift hc 0 x x.2
  refine ⟨s, hs, hw, hs0, fun a => ⟨fun i _ => hw i a, ?_, ?_⟩⟩
  · intro i _ j _ e
    apply Subtype.ext
    rw [← hs0, ← hs0]
    exact congrFun (hp.isCoveringMap.eq_of_comp_eq (hs i) (hs j)
      (funext fun t => (hw i t).trans (hw j t).symm) a e) 0
  · intro y ey
    obtain ⟨b, hb, hw', he⟩ := hp.exists_cube_lift hc a y ey
    let i : p ⁻¹' {c 0} := ⟨b 0, hw' 0⟩
    refine ⟨i, trivial, Eq.trans ?_ he⟩
    exact congrFun (hp.isCoveringMap.eq_of_comp_eq (hs i) hb
      (funext fun t => (hw i t).trans (hw' t).symm) 0 (hs0 i)) a

private noncomputable def give (hc : Continuous c) : Ch X :=
  let hs := (hp.cube_lifts hc).choose_spec.1
  ∑ᶠ i, cube (hs i)

private lemma give_eq [Fintype ι] (hc : Continuous c)
    {s : ι → Box n → X} (hs : ∀ i, Continuous (s i))
    (w : ∀ i a, p (s i a) = c a)
    (bij : Set.BijOn (fun i => s i 0) Set.univ (p ⁻¹' {c 0})) :
    give hp hc = ∑ i, cube (hs i) := by
  let := (hp.finite (c 0)).fintype
  symm
  unfold give
  dsimp only
  rw [finsum_eq_sum_of_fintype]
  let e := (Equiv.Set.univ _).symm.trans (bij.equiv _)
  refine Fintype.sum_equiv e _ _ fun i => ?_
  have h := (hp.cube_lifts hc).choose_spec
  have l := hp.isCoveringMap.eq_of_comp_eq (h.1 (e i)) (hs i)
    (funext fun t => (h.2.1 _ t).trans (w i t).symm) 0 (h.2.2.1 (e i))
  exact cube_congr _ _ (congrFun l.symm)

theorem degen_lift {b : Box n → X} (hb : Continuous b)
    (w : ∀ a, p (b a) = c a) (d : Degen c) : Degen b := by
  obtain ⟨i, hi⟩ := d
  refine ⟨i, fun x y e => ?_⟩
  let g (z) := b (Function.update x i z)
  have cg : Continuous g :=
    hb.comp ((continuous_update (A := fun _ => ↥unitInterval) i).comp
      ((continuous_const (y := x)).prodMk continuous_id))
  have eu : Function.update x i (y i) = y := by ext j; by_cases h : j = i <;> simp [h, e]
  simpa [g, eu] using hp.isCoveringMap.const_of_comp cg (by
    unfold g; intro _ _
    rw [w,w]; exact hi _ _ (by intro j h; simp [h])) (x i) (y i)

private lemma give_zero (hc : Continuous c) (d : Degen c) : give hp hc = 0 := by
  let := (hp.finite (c 0)).fintype
  obtain ⟨s,hs,w,_,bij⟩ := hp.cube_lifts hc
  rw [give_eq hp hc hs w (bij 0)]
  exact Finset.sum_eq_zero fun i _ => cube_zero _ (hp.degen_lift (hs i) (w i) d)

private noncomputable def chain : Ch Y →+ Ch X :=
  Shape.chainLift fun _ c => give hp c.good

private theorem chain_cube [Fintype ι] (hc : Continuous c)
    {s : ι → Box n → X} (hs : ∀ i, Continuous (s i))
    (w : ∀ i a, p (s i a) = c a)
    (bij : Set.BijOn (fun i => s i 0) Set.univ (p ⁻¹' {c 0})) :
    chain hp (cube hc) = ∑ i, cube (hs i) := by
  rw [← give_eq hp hc hs w bij, chain, cube]
  apply Shape.chainLift_gen
  exact give_zero hp hc

variable {f : Z → Y}

private theorem chain_push [Fintype ι] (hf : Continuous f)
    {s : ι → Z → X} (hs : ∀ i, Continuous (s i))
    (bij : ∀ z, Set.BijOn (fun i => s i z) Set.univ (p ⁻¹' {f z}))
    (b : Ch Z) :
    chain hp (push hf b) = ∑ i, push (hs i) b := by
  induction b using ch_induction
  case cube n c hc =>
    simp only [push_cube]
    exact chain_cube hp _ _ (fun i t => (bij _).1 (Set.mem_univ i)) (bij _)
  all_goals simp [*, Finset.sum_add_distrib]

/-- Sum of lifts on cubical chains. -/
noncomputable def chTransfer : (Ch Y).Hom (Ch X) := by
  refine .mkZero (chain hp) (.of_part fun j => ?_) ?_
  all_goals
    intro b
    induction b using ch_induction
    case cube n c hc =>
      let := (hp.finite (c 0)).fintype
      obtain ⟨s, hs, _, _, bij⟩ := hp.cube_lifts hc
      rw [show cube hc = push hc (cube (continuous_id (X := Box n))) by rw [push_cube]]
      simp only [chain_push hp hc hs bij, map_sum, DG.Hom.d_apply, DG.Hom.part_apply,
        sub_zero, tw_zero_apply]
    all_goals simp [*]

theorem chTransfer_push [Fintype ι] (hf : Continuous f)
    {s : ι → Z → X} (hs : ∀ i, Continuous (s i))
    (bij : ∀ z, Set.BijOn (fun i => s i z) Set.univ (p ⁻¹' {f z}))
    (b : Ch Z) :
    hp.chTransfer (push hf b) = ∑ i, push (hs i) b :=
  chain_push hp hf hs bij _

noncomputable def rTransfer (M : Type) [AddCommGroup M] : (Raw X M).Hom (Raw Y M) :=
  hp.chTransfer.dualMap M

theorem rTransfer_apply (a : Raw X M) (x) :
    hp.rTransfer M a x = a (hp.chTransfer x) := by rfl

theorem rTransfer_cube [Fintype ι] (hc : Continuous c)
    {s : ι → Box n → X} (hs : ∀ i, Continuous (s i))
    (w : ∀ i t, p (s i t) = c t)
    (bij : Set.BijOn (fun i => s i 0) Set.univ (p ⁻¹' {c 0}))
    (a : Raw X M) :
    hp.rTransfer M a (cube hc) = ∑ i, a (cube (hs i)) := by
  change a (chain hp _) = _
  rw [chain_cube hp hc hs w bij, map_sum]

private theorem raw_split [Fintype ι] (hf : Continuous f)
    {s : ι → Z → X} (hs : ∀ i, Continuous (s i))
    (bij : ∀ z, Set.BijOn (fun i => s i z) Set.univ (p ⁻¹' {f z}))
    (a : Raw X M) :
    Sing.pull hf M (q Y M (hp.rTransfer M a)) =
    ∑ i, Sing.pull (hs i) M (q X M a) := by
  simp only [pull_q, ← map_sum]
  congr 1
  ext x
  rw [DG.dualOver.sum_apply]
  change a (hp.chTransfer (push hf x)) = _
  rw [chTransfer_push hp hf hs bij, map_sum]
  rfl

/-- Locally split into branches. -/
theorem splits (y : Y) :
    ∃ U : Set Y, y ∈ U ∧ IsOpen U ∧ ∃ s : (p ⁻¹' {y}) → U → X,
      (∀ i, Continuous (s i)) ∧
      ∀ z, Set.BijOn (fun i => s i z) Set.univ (p ⁻¹' {z.val}) := by
  obtain ⟨U, h, o, e, w, -⟩ := hp.isBundle.exists_trivialization y
  refine ⟨U, h, o, fun i z => e.symm (z,i), fun i => by fun_prop, fun z => ⟨?_,?_,?_⟩⟩
  · intro i _
    change p _ = _
    rw [← w, e.apply_symm_apply]
  · intro i _ j _ hij
    exact (Prod.mk.inj (e.symm.injective (Subtype.ext hij))).2
  · intro x hx
    change p x = _ at hx
    let a : ↑(p ⁻¹' U) := ⟨x, Set.mem_preimage.mpr (hx.symm ▸ z.prop)⟩
    refine ⟨(e a).2, trivial,
      congrArg Subtype.val (show e.symm (z,(e a).2) = a from ?_)⟩
    have : (e a).1 = z := Subtype.ext ((w _).trans hx)
    rw [←this, Prod.mk.eta, e.symm_apply_apply]

/-- Detect equality locally where cover splits. -/
theorem co_ext_split {a b : Co Y M}
    (h : ∀ (ι Z : Type) (_ : Fintype ι) [TopologicalSpace Z]
      (f : Z → Y) (hf : Continuous f)
      (s : ι → Z → X), (∀ i, Continuous (s i)) →
      (∀ z, Set.BijOn (fun i => s i z) Set.univ (p ⁻¹' {f z})) →
      Sing.pull hf M a = Sing.pull hf M b) :
    a = b := by
  rw [← sub_eq_zero, ← forall_zeroNear]
  intro y
  obtain ⟨U,t,o,s,hs,bij⟩ := hp.splits y
  rw [zeroNear_iff]
  refine ⟨U,o.mem_nhds t,?_⟩
  rw [map_sub, sub_eq_zero]
  exact h _ _ (hp.finite y).fintype _ continuous_subtype_val s hs bij

private theorem raw_descent (a : Raw X M) (ha : q X M a = 0) :
    ((q Y M).comp (hp.rTransfer M)) a = 0 := by
  apply hp.co_ext_split
  intros ι Z instI instZ f hf s hs bij
  rw [DG.Hom.comp_apply, raw_split hp hf hs bij, ha]
  simp

/-- Transfer on cochains (finite topological covering). -/
noncomputable def transfer (M : Type) [AddCommGroup M] : (Co X M).Hom (Co Y M) :=
  (q X M).desc _ (q_surjective X M) hp.raw_descent

/-- Transfer in Betti cohomology. -/
noncomputable abbrev bTransfer (M : Type) [AddCommGroup M] :
    (Betti X M).Hom (Betti Y M) :=
  (hp.transfer M).H

theorem transfer_q (a : Raw X M) :
    hp.transfer M (q X M a) = q Y M (hp.rTransfer M a) := by
  rw [transfer, DG.Hom.desc_apply, DG.Hom.comp_apply]

theorem pull_transfer_split [Fintype ι] (hf : Continuous f)
    {s : ι → Z → X} (hs : ∀ i, Continuous (s i))
    (bij : ∀ z, Set.BijOn (fun i => s i z) Set.univ (p ⁻¹' {f z}))
    (a : Co X M) :
    Sing.pull hf M (hp.transfer M a) =
    ∑ i, Sing.pull (hs i) M a := by
  induction a using Co_induction
  rw [transfer_q]
  exact hp.raw_split hf hs bij _

theorem transfer_coeff (u : M →+ N) (a : Co X M) :
    hp.transfer N (coeff X u a) = coeff Y u (hp.transfer M a) := by
  apply hp.co_ext_split
  intros ι Z _ _ f hf s hs bij
  rw [pull_coeff]
  simp_rw [pull_transfer_split hp hf hs bij, pull_coeff, map_sum]

variable {W : Type} [TopologicalSpace W] {g : W → X} {p' : W → Z}

theorem pull_transfer (h : TopPB g p' p f) (a : Co X M) :
    Sing.pull h.continuous_bottom M (hp.transfer M a) =
      (hp.pull h).transfer M (Sing.pull h.continuous_fst M a) := by
  apply (hp.pull h).co_ext_split
  intros ι D _ _ v hv s hs bij
  rw [pull_transfer_split _ hv hs bij, pull_pull]
  have hh (i) := h.continuous_fst.comp (hs i)
  rw [hp.pull_transfer_split _ hh]
  · simp only [pull_pull]
  · exact fun z => (h.bijOn (v z)).comp (bij z)

theorem transfer_cupWith_left (m : M →+ N →+ L) (a : Co X M) (b : Co Y N) :
    hp.transfer L (cupWith X m a (Sing.pull hp.continuous N b)) =
      cupWith Y m (hp.transfer M a) b := by
  apply hp.co_ext_split
  intros ι Z _ _ f hf s hs bij
  have h (i : ι) :
      Sing.pull (hp.continuous.comp (hs i)) N = Sing.pull hf N :=
    pull_congr _ _ _ fun z => (bij z).1 (Set.mem_univ i)
  simp_rw [pull_cupWith, pull_transfer_split hp hf hs bij, pull_cupWith, pull_pull, h]
  rw [map_sum]
  rw [AddMonoidHom.finsetSum_apply]

theorem transfer_cupWith_right (m : M →+ N →+ L) (a : Co Y M) (b : Co X N) :
    hp.transfer L (cupWith X m (Sing.pull hp.continuous M a) b) =
      cupWith Y m a (hp.transfer N b) := by
  apply hp.co_ext_split
  intros ι Z _ _ f hf s hs bij
  have h (i : ι) :
      Sing.pull (hp.continuous.comp (hs i)) M = Sing.pull hf M :=
    pull_congr _ _ _ fun z => (bij z).1 (Set.mem_univ i)
  simp_rw [pull_cupWith, pull_transfer_split hp hf hs bij, pull_cupWith, pull_pull, h]
  rw [map_sum]

theorem zeroNear_transfer {a : Co X M} {y : Y}
    (h : ∀ x, p x = y → zeroNear x a) :
    zeroNear y (hp.transfer M a) := by
  let := (hp.finite y).fintype
  obtain ⟨U,t,o,s,hs,bij⟩ := hp.splits y
  apply (zeroNear_pull (x := ⟨y,t⟩) o.isOpenEmbedding_subtypeVal).mp
  rw [hp.pull_transfer_split _ hs bij]
  have hi i := (h _ ((bij ⟨y,t⟩).1 (Set.mem_univ i))).pull (hs i)
  exact (zeroNear.subgroup U M ⟨y,t⟩).sum_mem (fun i _ => hi i)

theorem chTransfer_comp (hg : IsFiniteCover g) (hc : IsFiniteCover (p ∘ g)) (x : Ch Y) :
    hg.chTransfer (hp.chTransfer x) = hc.chTransfer x := by
  induction x using ch_induction
  case cube n c h =>
    let := (hp.finite (c 0)).fintype
    obtain ⟨s,hs,sw,s₀,bij⟩ := hp.cube_lifts h
    choose r hr rw' r₀ rbij using fun i => hg.cube_lifts (hs i)
    let ι := Σ i, ↑(g ⁻¹' {s i 0})
    let := fun i => (hg.finite (s i 0)).fintype
    let u (k : ι) := r k.1 k.2
    have hu (k : ι) : Continuous (u k) := hr _ _
    have wu (k : ι) (t) : (p ∘ g) (u k t) = c t :=
      (congrArg p (rw' _ _ t)).trans (sw _ t)
    have bu : Set.BijOn (fun k => u k 0) Set.univ ((p ∘ g) ⁻¹' {c 0}) := by
      refine ⟨fun k _ => wu k 0, ?_, ?_⟩
      · rintro ⟨i,j⟩ _ ⟨i',j'⟩ _ (e : r _ _ 0 = r _ _ 0)
        have : i = i' := Subtype.ext (by rw [←s₀, ←s₀, ← rw' i j, e, rw'])
        subst i'
        have : j = j' := Subtype.ext (by rw [←r₀, ←r₀, e])
        cases this
        rfl
      · intro x ex
        let i : p ⁻¹' {c 0} := ⟨g x, ex⟩
        let j : g ⁻¹' {s i 0} := ⟨x, (s₀ i).symm⟩
        exact ⟨⟨i,j⟩, trivial, r₀ i j⟩
    change chain hg (chain hp (cube h)) = chain hc (cube h)
    rw [chain_cube hp _ hs sw (bij _), chain_cube hc _ hu wu bu, map_sum,
      Fintype.sum_sigma]
    exact Finset.sum_congr rfl fun i _ => chain_cube hg _ _ (rw' i) (rbij i _)
  all_goals simp [*]

theorem transfer_comp (hg : IsFiniteCover g) (hc : IsFiniteCover (p ∘ g)) (a : Co W M) :
    hp.transfer M (hg.transfer M a) = hc.transfer M a := by
  induction a using Co_induction
  simp only [transfer_q]
  congr 1
  ext x
  simp only [rTransfer_apply, hp.chTransfer_comp hg hc]

/-! Cohomology API. -/

theorem bPull_bTransfer (h : TopPB g p' p f) (a : Betti X M) :
    bPull h.continuous_bottom M (hp.bTransfer M a) =
      (hp.pull h).bTransfer M (bPull h.continuous_fst M a) := by
  induction a using DG.H_induction
  simp [hp.pull_transfer h]

theorem bTransfer_comp (hg : IsFiniteCover g) (hc : IsFiniteCover (p ∘ g)) (a : Betti W M) :
    hp.bTransfer M (hg.bTransfer M a) = hc.bTransfer M a := by
  induction a using DG.H_induction
  simp [hp.transfer_comp hg hc]

theorem bPull_bTransfer_split [Fintype ι] (hf : Continuous f)
    {s : ι → Z → X} (hs : ∀ i, Continuous (s i))
    (bij : ∀ z, Set.BijOn (fun i => s i z) Set.univ (p ⁻¹' {f z}))
    (a : Betti X M) :
    bPull hf M (hp.bTransfer M a) =
    ∑ i, bPull (hs i) M a := by
  induction a using DG.H_induction
  simp only [DG.Hom.H_cl, ← DG.cl_sum]
  exact DG.cl_congr (hp.pull_transfer_split hf hs bij _)

theorem bTransfer_bCoeff (u : M →+ N) (a : Betti X M) :
    hp.bTransfer N (bCoeff X u a) = bCoeff Y u (hp.bTransfer M a) := by
  induction a using DG.H_induction
  simp [hp.transfer_coeff]

theorem bTransfer_cupWith_left (m : M →+ N →+ L) (a : Betti X M) (b : Betti Y N) :
    hp.bTransfer L (bCupWith X m a (bPull hp.continuous N b)) =
      bCupWith Y m (hp.bTransfer M a) b := by
  induction a using DG.H_induction
  induction b using DG.H_induction
  simp [hp.transfer_cupWith_left]

theorem bTransfer_cupWith_right (m : M →+ N →+ L) (a : Betti Y M) (b : Betti X N) :
    hp.bTransfer L (bCupWith X m (bPull hp.continuous M a) b) =
      bCupWith Y m a (hp.bTransfer N b) := by
  induction a using DG.H_induction
  induction b using DG.H_induction
  simp [hp.transfer_cupWith_right]

theorem bTransfer_bCup_left (a : Betti X R) (b : Betti Y R) :
    hp.bTransfer R (bCup X R a (bPull hp.continuous R b)) =
      bCup Y R (hp.bTransfer R a) b :=
  hp.bTransfer_cupWith_left _ _ _

theorem bTransfer_bCup_right (a : Betti Y R) (b : Betti X R) :
    hp.bTransfer R (bCup X R (bPull hp.continuous R a) b) =
      bCup Y R a (hp.bTransfer R b) :=
  hp.bTransfer_cupWith_right _ _ _

private theorem T_cube (hc : Continuous c) (a : Raw Y M) :
    hp.rTransfer M (Shape.rPull (space_map hp.continuous) M a) (cube hc) =
      Nat.card (p ⁻¹' {c 0}) • a (cube hc) := by
  let := (hp.finite (c 0)).fintype
  obtain ⟨s, hs, w, _, bij⟩ := hp.cube_lifts hc
  rw [hp.rTransfer_cube hc hs w (bij _), Nat.card_eq_fintype_card, ← Finset.card_univ,
    ← Finset.sum_const]
  refine Finset.sum_congr rfl fun i _ => ?_
  change a (push hp.continuous (cube _)) = _
  rw [push_cube]
  exact congrArg a (cube_congr _ _ (w i))

omit hp in
private theorem raw_mul (a : Raw Y M) [Module ℚ M] (d : Y → ℚ) :
    ∃ b : Raw Y M, ∀ n (c : Box n → Y) (hc : Continuous c),
      b (cube hc) = d (c 0) • a (cube hc) := by
  let f : Ch Y →+ M := Shape.chainLift fun _ c => d (c 0) • a c.gen
  have hf (n) (c : (space Y).Cube n) : f c.gen = d (c 0) • a c.gen := by
    apply Shape.chainLift_gen
    intro h
    simp [c.gen_zero h]
  have hf' : (Ch Y).DegFinite f := by
    obtain ⟨s,h⟩ := DG.dualOver.degFinite a
    refine ⟨s, fun i e x hx => ?_⟩
    induction x,hx using Shape.chain_ind_deg
    case gen n c g =>
      rw [hf, h _ e _ (c.deg_gen.cast g), smul_zero]
    all_goals simp [*]
  exact ⟨DG.dual.mk f hf', fun n c hc => hf n ⟨c,hc⟩⟩

theorem bPull_injective (h : Function.Surjective p)
    (M : Type) [AddCommGroup M] [Module ℚ M] :
    Function.Injective (bPull hp.continuous M) := by
  suffices q : ((hp.transfer M).comp (Sing.pull hp.continuous M)).QI by
    have l := q.injective
    rw [DG.Hom.H_comp] at l
    exact fun _ _ e => l (congrArg (hp.bTransfer M) e)
  apply DG.Hom.qi_of_bijective
  have pos (y : Y) : 0 < (Nat.card (p ⁻¹' {y}) : ℚ) := by
    obtain ⟨x,hx⟩ := h y
    let : Nonempty (p ⁻¹' {y}) := ⟨⟨x,hx⟩⟩
    let := (hp.finite y).fintype
    exact_mod_cast Nat.card_pos
  constructor
  · rw [injective_iff_map_eq_zero]
    intro a e
    refine forall_zeroNear.mp fun y => ?_
    obtain ⟨U,t,o,s,hs,bij⟩ := hp.splits y
    let := (hp.finite y).fintype
    let hv : Continuous (Subtype.val : U → Y) := continuous_subtype_val
    rw [zeroNear_iff]
    refine ⟨U,o.mem_nhds t,(smul_eq_zero.mp ?_).resolve_left (pos y).ne'⟩
    have g := congrArg (Sing.pull hv M) e
    rw [DG.Hom.comp_apply, hp.pull_transfer_split hv hs bij, map_zero] at g
    rw [Nat.cast_smul_eq_nsmul, Nat.card_eq_fintype_card, ← Finset.card_univ,
      ← Finset.sum_const, ← g]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [pull_pull]
    exact congrArg (· a) (pull_congr _ _ _ fun z => ((bij z).1 (Set.mem_univ i)).symm)
  · intro x
    obtain ⟨a,rfl⟩ := q_surjective _ _ x
    obtain ⟨b,hb⟩ := raw_mul a fun y => (Nat.card (p ⁻¹' {y}) : ℚ)⁻¹
    refine ⟨q Y M b,?_⟩
    rw [DG.Hom.comp_apply, pull_q, transfer_q]
    apply congrArg
    refine Shape.raw_ext fun n c => ?_
    let hc : Continuous (fun t => c t) := c.good
    change hp.rTransfer M _ (cube hc) = _
    rw [hp.T_cube hc, hb]
    rw [← Nat.cast_smul_eq_nsmul ℚ, smul_inv_smul₀ (pos _).ne']
    rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.IsFiniteCover
