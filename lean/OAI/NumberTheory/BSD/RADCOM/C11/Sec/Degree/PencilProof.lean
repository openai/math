module

public import OAI.NumberTheory.BSD.RADCOM.C11.Sec.Service.Pencil
public import OAI.NumberTheory.BSD.RADCOM.C11.Sec.Service.Compare
public import OAI.NumberTheory.BSD.RADCOM.EC.C11.CodeFacts
import OAI.NumberTheory.BSD.RADCOM.C11.Sec.Scalar.Mask
import OAI.NumberTheory.BSD.RADCOM.C11.Sec.Degree.IntQuad

/-!
# Binary pencil fork

Variant proof that only needs costs (no exact sequence or pair of
copies). Lift daughter maps aᵢ (left code → middle) and bᵢ (middle →
right). Then bᵢ jointly span the right and every bᵢaⱼ is zero.
Given cut T of middle sections and W of right sections with
bᵢ(T) ≤ W, let M ≥ T be the common preimage of W. Then:

* testing aᵢ into T costs at most twice the gap M→T,
* testing for membership in W costs at most twice the gap middle→M.

Total at most twice the codimension of T. Apply to through-sections.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C11
open C11EC Sheet SectCode OAI.NumberTheory.HeckeWeil.AR Ob Hom

variable {C : Sheet} [C.Length] [C.Complete] {V : C.Ob}

omit [C.Complete] in
private lemma fork_len {L N R : C.Ob}
    (f : Bool → L.Hom N) (g : Bool → N.Hom R)
    (cross : ∀ i j, g i ⊚ₜ f j = 0)
    (span : R.full ≤ (g false).arr.im ⊔ (g true).arr.im)
    (dim : L.rk + R.rk = 2 * N.rk)
    {T U W : C.Cut} (ht : T ≤ N.full) (hu : U ≤ L.full) (hw : W ≤ R.full)
    (low : ∀ Z, Z ≤ L.full → (∀ i, (f i).arr.map Z ≤ T) → Z ≤ U)
    (high : ∀ i, (g i).arr.map T ≤ W) :
    2 * len T ≤ len U + len W := by
  let M := (g false).arr.comap W ⊓ (g true).arr.comap W
  have hm : M ≤ N.full := inf_le_left.trans (by wt)
  have ht' : T ≤ M :=
    le_inf ((Arr.map_le_iff_le_comap (by wt)).mp (high false))
      ((Arr.map_le_iff_le_comap (by wt)).mp (high true))
  have mf j : (f j).arr.im ≤ M := by
    have h (i) : (f j).arr.im ≤ (g i).arr.comap W := by
      rw [← Arr.map_le_iff_le_comap (by wt), ← Arr.im_comp, ← arr_comp, cross]
      simp
    exact le_inf (h false) (h true)
  let Z i := (f i).arr.comap T
  have hZ : Z false ⊓ Z true ≤ U :=
    low _ (inf_le_left.trans (by unfold Z; wt)) (fun i ↦ by
      rw [Arr.map_le_iff_le_comap (by unfold Z; wt)]
      cases i; exact inf_le_left; exact inf_le_right)
  have left i : gap L.full (Z i) ≤ gap M T := by
    unfold Z
    rw [← Arr.gap_map _ (by wt), Arr.map_full (by wt)]
    exact gap_mono (mf i) le_rfl
  have right i : gap (g i).arr.im W ≤ gap N.full M := by
    rw [← Arr.map_full (g i).on.src, Arr.gap_map _ (by wt)]
    refine gap_mono le_rfl ?_
    cases i; exact inf_le_left; exact inf_le_right
  have l : gap L.full U ≤ 2 * gap M T := by
    have h := gap_inf_le L.full L.full (Z false) (Z true)
    rw [inf_idem] at h
    rw [two_mul]
    exact (gap_mono le_rfl hZ).trans (h.trans (add_le_add (left _) (left _)))
  have r : gap R.full W ≤ 2 * gap N.full M := by
    have h := gap_sup_le (g false).arr.im (g true).arr.im W W
    rw [sup_idem] at h
    rw [two_mul]
    exact (gap_mono span le_rfl).trans (h.trans (add_le_add (right _) (right _)))
  rw [gap, inf_eq_right.mpr hu, len_full, gap, inf_eq_right.mpr ht'] at l
  rw [gap, gap, inf_eq_right.mpr hw, inf_eq_right.mpr hm, len_full, len_full] at r
  linarith only [dim,l,r]

section Codes
variable {T : Type} {L N R : SectCode V T}

private def Link (L N : SectCode V T) (a : V.End) : Prop :=
  ∃ f, L.Intertwines N a f

private lemma fork_codes (a b : Bool → V.End)
    (links : (∀ i, Link L N (a i)) ∧ (∀ i, Link N R (b i)))
    (det : R.Detects Set.univ)
    (cross : ∀ i j, b i * a j = 0)
    (span : ∀ g : Bool → N.obj.Hom R.obj, (∀ i, N.Intertwines R (b i) (g i)) →
      R.obj.full ≤ (g false).arr.im ⊔ (g true).arr.im)
    (dim : L.obj.rk + R.obj.rk = 2 * N.obj.rk)
    {Y lo hi : C.Cut}
    (ha : ∀ Z, Z ≤ V.full → (∀ i, (a i).arr.map Z ≤ Y) → Z ≤ lo)
    (hb : ∀ i, (b i).arr.map Y ≤ hi) :
    2 * len (N.through Y) ≤ len (L.through lo) + len (R.through hi) := by
  unfold Link at links
  choose f hf using links.1
  choose g hg using links.2
  refine fork_len f g ?_ (span _ hg) dim (by wt) (by wt) (by wt) ?_
    (fun i ↦ ((hg i).map_through Y).trans (R.through_mono (hb i)))
  · intro i j
    refine Hom.ext (det.arrow_ext (Hom.on _) (by wt) fun t _ ↦ ?_)
    have h : R.eval t ⊚ₜ g i ⊚ₜ f j = R.eval t ⊚ₜ (0 : L.obj.Hom R.obj) := by
      rw [← comp_assoc, hg i t, comp_assoc, hf j t, ← comp_assoc, ← mul_def, cross,
        zero_comp, comp_zero]
    exact congrArg arr h
  · intro Z hZ im
    refine (L.le_through_iff _).mpr ⟨hZ,fun t ↦ ha _ (by wt) (fun i ↦ ?_)⟩
    rw [← Arr.map_comp, ← (hf i).ev, Arr.map_comp]
    exact ((N.le_through_iff _).mp (im i)).2 t

omit [C.Length] [C.Complete] in
private lemma Link.mul {a b} (hb : Link N R b) (ha : Link L N a) : Link L R (b * a) := by
  obtain ⟨f,hf⟩ := ha
  obtain ⟨g,hg⟩ := hb
  exact ⟨g ⊚ₜ f, fun t ↦ by rw [← comp_assoc, hg t, comp_assoc, hf t, mul_def, comp_assoc]⟩

omit [C.Length] [C.Complete] in
private lemma Link.add {a b} (ha : Link L N a) (hb : Link L N b) : Link L N (a + b) := by
  obtain ⟨f,hf⟩ := ha
  obtain ⟨g,hg⟩ := hb
  exact ⟨f + g, fun t ↦ by rw [comp_add, hf t, hg t, add_comp]⟩

omit [C.Length] [C.Complete] in
private lemma Link.neg {a} (ha : Link L N a) : Link L N (-a) := by
  obtain ⟨f,hf⟩ := ha
  exact ⟨-f, fun t ↦ by rw [comp_neg, hf t, neg_comp]⟩

end Codes

namespace Grid
open AG

variable [C.Linear KB] [C.Ab] [CodeFacts]
  {I Λ : Type} [Fintype I] [Fintype Λ]
  (g : Grid V I Λ) (A J : Atlas I Λ) (x : I → ℤ) (H : Twist)

local notation "S" A:arg => g.sec A x H
local notation "ρ" => g.curveReturn x 0

private def mult (P : Λ → (mp I).Fn) (w : GridBase I Λ) :=
  evalT ((path (w.2+0) x).comap (P w.1))

private def pen (P : Λ → (mp I).Fn) : V.End :=
  g.B (fun w ↦ evalTs (P w.1) w.2)

omit [C.Length] [C.Complete] [C.Ab] [Fintype I] [Fintype Λ] [CodeFacts] in
private lemma pen_eval (P : Λ → (mp I).Fn) (t) :
    g.pen P * ρ t = ρ t * g.B (fun w ↦ mult x P w t) := by
  rw [pen, curveReturn, g.B_mul_σ]
  congr 2
  funext w
  have e : w.2 + pathT 0 x t = pathT (w.2 + 0) x t := by funext i; simp [pathT]
  simp only [mult, evalT_path, Function.comp_apply, e]

omit [Fintype Λ] [CodeFacts] in
private lemma add_line (w) :
    (A + J).curveLine x 0 H.L w =
      A.curveLine x 0 H.L w + (J.L w.1).pull (path (w.2 + 0) x) := by
  rw [Atlas.curveLine, Atlas.curveLine, Atlas.add_L, Line.pull_add, add_assoc]

omit [C.Length] [C.Complete] in
private lemma pen_link {P} (h : ∀ i, P i ∈ (J.L i).sects) :
    Link (S A) (S (A + J)) (g.pen P) := by
  apply g.lift_mul A _ x (mult x P) (fun _ ↦ g.pen P) (g.pen_eval x P)
  intro w u hu
  rw [Atlas.curveCode, add_line, add_comm]
  exact code_mul (evalT_mem ((J.L w.1).comap_mem _ (h _))) hu

variable {P Q : Λ → (mp I).Fn}
  (hP : ∀ i, P i ∈ (J.L i).sects) (hQ : ∀ i, Q i ∈ (J.L i).sects)
  (hpq : ∀ i, IsCoprime (P i) (Q i))

include hP hQ hpq in
omit [C.Length] [C.Complete] in
private lemma pen_split (rich : (A - J).Rich x H.deg)
    (u) (hu : ∀ w, u w ∈ (A+J).curveCode x 0 H.L w)
    (k) (hk : (S (A+J)).Gen g.B ρ u k) :
    ∃ a b, ∀ t, (S (A+J)).eval t ⊚ₜ k =
      (g.pen P ⊚ₜ (S A).eval t ⊚ₜ a) + (g.pen Q ⊚ₜ (S A).eval t ⊚ₜ b) := by
  have split w : ∃ v ∈ A.curveCode x 0 H.L w, ∃ z ∈ A.curveCode x 0 H.L w,
      mult x P w * v + mult x Q w * z = u w := by
    let π := path (w.2 + 0) x
    have he : A.curveLine x 0 H.L w - (J.L w.1).pull π = (A-J).curveLine x 0 H.L w := by
      apply sub_eq_iff_eq_add.mpr
      unfold π
      rw [← add_line, sub_add_cancel]
    have ht := (A-J).curveLine_twist x 0 H.isTwist w
    rw [← he] at ht
    exact CodeFacts.code_pencil ht (rich w.1)
      ((J.L w.1).comap_mem π (hP _)) ((J.L w.1).comap_mem π (hQ _))
      ((hpq w.1).map (Space.Hom.comap π).toRingHom) (by unfold π; rw [← add_line]; exact hu w)
  choose v hv z hz he using split
  obtain ⟨a,ha⟩ := (g.sec_model A x H).generate v hv
  obtain ⟨b,hb⟩ := (g.sec_model A x H).generate z hz
  refine ⟨a,b,fun t ↦ ?_⟩
  rw [hk t, ← comp_assoc, g.mul_gen A x ha t _ _ (g.pen_eval x P t),
    ← comp_assoc, g.mul_gen A x hb t _ _ (g.pen_eval x Q t), ← mul_add, ← map_add]
  congr 2
  funext w
  exact congrFun (he w).symm t

section algebra

variable {R : Type*} [Ring R] (μ : MatrixUnits Bool R) (p q : R)

private def branchL (i) := -q * μ.e false i + p * μ.e true i
private def branchR (i) := p * μ.e i false + q * μ.e i true

omit [CodeFacts] in
private lemma branch_sum (a b : R) :
    (∑ i, branchR μ p q i * (μ.e false i * a + μ.e true i * b)) = p*a + q*b := by
  have eq (i) : branchR μ p q i * (μ.e false i * a + μ.e true i * b) =
      p * μ.e i i * a + q * μ.e i i * b := by
    rw [mul_add, ← mul_assoc, ← mul_assoc (branchR ..), branchR,
      add_mul (p * _), add_mul (p * _) (q * _) (μ.e true i)]
    simp [mul_assoc _ (μ.e _ _) (μ.e _ _), μ.mul]
  simp only [eq, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, μ.sum, mul_one]

omit [CodeFacts] in
private lemma branch_cross (cp : ∀ i j, Commute (μ.e i j) p) (cq : ∀ i j, Commute (μ.e i j) q)
    (c : Commute p q) (i j) :
    branchR μ p q i * branchL μ p q j = 0 := by
  have pm i j k l : μ.e i j * (p * μ.e k l) = p * (μ.e i j * μ.e k l) := by
    rw [← mul_assoc, (cp ..).eq, mul_assoc]
  have qm i j k l : μ.e i j * (q * μ.e k l) = q * (μ.e i j * μ.e k l) := by
    rw [← mul_assoc, (cq ..).eq, mul_assoc]
  simp [branchL, branchR, mul_add, add_mul, mul_assoc, pm,qm,μ.mul]
  rw [← mul_assoc, c.eq, mul_assoc, neg_add_cancel]

end algebra

variable (μ : MatrixUnits Bool V.End) (hc : ∀ i j, g.Commutes (μ.e i j))

omit [C.Length] [C.Complete] in
include hc in
private lemma link_unit (i j) : Link (S A) (S A) (μ.e i j) :=
  (g.sec_model A x H).exists_intertwines (hc i j).B (fun _ ↦ (hc i j).σ _)

include hP hQ hpq hc

local notation "aa" => branchL μ (pen g P) (pen g Q)
local notation "bb" => branchR μ (pen g P) (pen g Q)

omit [C.Length] [C.Complete] in
private lemma fork_span (rich : (A-J).Rich x H.deg)
    (f : Bool → (S A).obj.Hom (S (A+J)).obj)
    (hf : ∀ i, (S A).Intertwines (S (A+J)) (bb i) (f i)) :
    (S (A+J)).obj.full ≤ (f false).arr.im ⊔ (f true).arr.im := by
  have h := g.sec_model (A+J) x H
  apply h.full_le
  intro u hu k hk
  obtain ⟨a,b,e⟩ := g.pen_split A J x H hP hQ hpq rich u hu k hk
  have lifts := g.link_unit A x H μ hc
  unfold Link at lifts
  choose m hm using lifts
  let w i := (m false i ⊚ₜ a) + (m true i ⊚ₜ b)
  have eq : k = ∑ i, f i ⊚ₜ w i := by
    apply h.eval_ext
    intro t
    rw [e, comp_finset_sum]
    have s := branch_sum μ (g.pen P) (g.pen Q) ((S A).eval t ⊚ₜ a) ((S A).eval t ⊚ₜ b)
    simp only [Hom.mul_def] at s
    rw [← s]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    conv_rhs => rw [← comp_assoc, hf i t, comp_assoc]
    unfold w
    rw [comp_add ((S A).eval t), ← comp_assoc ((S A).eval t), ← comp_assoc ((S A).eval t) _ b,
      hm _ _ t, hm _ _ t, comp_assoc, comp_assoc]
  apply Arr.map_le_iff.mpr
  intro z _
  rw [eq, Hom.arr_sumAll, sumAll_apply (fun i ↦ (f i ⊚ₜ w i).on)]
  apply Cut.sum_mem
  intro i _
  rw [arr_comp, Arr.comp_apply]
  have hi : (f i).arr.im ≤ (f false).arr.im ⊔ (f true).arr.im := by
    cases i; exact le_sup_left; exact le_sup_right
  exact hi ((f i).arr.apply_mem_im _)

variable {Y lo hi : C.Cut}
  (ha : ∀ Z, Z ≤ V.full → (∀ i, (branchL μ (g.pen P) (g.pen Q) i).arr.map Z ≤ Y) → Z ≤ lo)
  (hb : ∀ i, (branchR μ (g.pen P) (g.pen Q) i).arr.map Y ≤ hi)

include ha hb

omit [C.Length] [C.Complete] ha hb hpq in
private lemma fork_links :
    (∀ i, Link (S (A-J)) (S A) (aa i)) ∧ (∀ i, Link (S A) (S (A+J)) (bb i)) := by
  have h₁ i : Link (S (A-J)) (S A) (aa i) := by
    have p := g.pen_link (A-J) J x H hP
    have q := g.pen_link (A-J) J x H hQ
    rw [sub_add_cancel] at p q
    unfold branchL
    exact (q.neg.mul (g.link_unit (A-J) x H μ hc false i)).add
      (p.mul (g.link_unit (A-J) x H μ hc true i))
  have h₂ i : Link (S A) (S (A+J)) (bb i) :=
    ((g.pen_link A J x H hP).mul (g.link_unit A x H μ hc i false)).add
      ((g.pen_link A J x H hQ).mul (g.link_unit A x H μ hc i true))
  exact ⟨h₁,h₂⟩

omit ha hb hpq hc hP hQ in
private lemma fork_rank (hm : A.Rich x H.deg)
    (hl : (A-J).Rich x H.deg) (hr : (A+J).Rich x H.deg) :
    (S (A-J)).obj.rk + (S (A+J)).obj.rk = 2 * (S A).obj.rk := by
  rw [g.sec_rk _ _ hl, g.sec_rk _ _ hr, g.sec_rk _ _ hm, add_add_add_comm, mul_add, ← two_mul,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  rw [add_right_inj]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [Atlas.sub_width, Atlas.add_width]
    push_cast
    ring

omit [C.Length] [C.Complete] [C.Ab] [CodeFacts] [Fintype I] [Fintype Λ] ha hb hpq hP hQ in
private lemma fork_cross : ∀ i j, bb i * aa j = 0 := by
  unfold pen
  exact branch_cross μ _ _ (fun i j ↦ (hc i j).B _) (fun i j ↦ (hc i j).B _) (g.commute_B ..)

private lemma fork_len_sec (hm : A.Rich x H.deg)
    (hl : (A-J).Rich x H.deg) (hr : (A+J).Rich x H.deg) :
    2 * len ((S A).through Y) ≤
      len ((S (A-J)).through lo) + len ((S (A+J)).through hi) := by
  exact fork_codes aa bb (g.fork_links A J x H hP hQ μ hc)
    (g.sec_model (A+J) x H).detects (g.fork_cross μ hc)
    (g.fork_span A J x H hP hQ hpq μ hc hl)
    (g.fork_rank A J x H hm hl hr) ha hb

private lemma delta_fork (hy : (g.delta A x).Reg Y)
    (hl : lo ≤ V.full) (hr : hi ≤ V.full)
    (he : len lo + len hi = 2 * len Y) :
    (g.delta (A-J) x).Reg lo ∧ (g.delta (A+J) x).Reg hi ∧
      2 * (g.delta A x).deg Y ≤
        (g.delta (A-J) x).deg lo + (g.delta (A+J) x).deg hi := by
  apply of_rate_pair hl hr
  filter_upwards [A.high_rich x, (A-J).high_rich x, (A+J).high_rich x] with G hm hl' hr'
  rw [rate_def, rate_def, sub_add_sub_comm, ← mul_add, he]
  have l := g.fork_len_sec A J x G hP hQ hpq μ hc ha hb hm hl' hr'
  linarith only [l,(deg_lower hy).through G]

end Grid

public theorem sectionPencil [CodeFacts] [DeltaQuad] : SectionPencil where
  fork g A J μ hc P Q hP hQ hpq p q ep eq Y hy lo hi hl hr ha hb he := by
    subst p; subst q
    have h x := g.delta_fork A J x hP hQ hpq μ hc ha hb (hy x) hl hr he
    have h₁ : (g.d (A-J)).Reg lo := fun x ↦ (h x).1
    have h₂ : (g.d (A+J)).Reg hi := fun x ↦ (h x).2.1
    refine ⟨h₁,h₂, QuadInt.le_of_sq fun x ↦ ?_⟩
    rw [map_add, map_smul, Beta.sq_dot, Beta.sq_dot, Beta.sq_dot,
      DeltaQuad.quad hy, DeltaQuad.quad h₁, DeltaQuad.quad h₂]
    exact (h x).2.2

end OAI.NumberTheory.BSD.RADCOM.C11
