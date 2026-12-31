module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Actual.Quadratic

/-!
# Heights via Picard charges
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Actual

open _root_.CategoryTheory AG Space ED

lemma flat_quot {A B : Type} [CommRing A] [CommRing B]
    (h : IsFlatRing A) (f : A →+* B) (hf : Function.Surjective f) : IsFlatRing B := by
  intro n u hu
  choose v hv using fun i => hf (u i)
  have hm : 1 ∈ Ideal.map f (Ideal.span (Set.range v)) := by
    rw [Ideal.map_span, ← Set.range_comp, show f ∘ v = u by exact funext hv, hu]
    trivial
  obtain ⟨y, hy, hy'⟩ := (Ideal.mem_map_iff_of_surjective f hf).mp hm
  let w : Fin (n+1) → A := Fin.cons (1-y) v
  have hw : Ideal.span (Set.range w) = ⊤ := by
    have h₁ : Ideal.span (Set.range v) ≤ Ideal.span (Set.range w) := by
      apply Ideal.span_mono
      rintro _ ⟨i, rfl⟩
      exact ⟨i.succ, rfl⟩
    apply (Ideal.eq_top_iff_one _).mpr
    rw [← sub_add_cancel 1 y]
    exact Ideal.add_mem _ (Ideal.subset_span ⟨0, rfl⟩) (h₁ hy)
  obtain ⟨x, hx⟩ := h _ w hw
  have hx' := hx.map f
  simp [Fin.sum_univ_succ, w, hy', hv, pow_succ', mul_assoc, ← Finset.mul_sum] at hx'
  exact ⟨_, hx'.2⟩

section
open Trop

variable {k : Type} [Field k] {R S : CommAlgCat.{0} k}

def classMap (f : R ⟶ S) : Classes R →ₗ[ℚ] Classes S :=
  Submodule.mapQ _ _ (Trop.map f.hom) (fun _ h => map_mem_principals _ h)

lemma classMap_cl (f : R ⟶ S) (D : Trop k R) : classMap f (cl D) = cl (Trop.map f.hom D) := rfl

/-- Joint injectivity under passage to product factors. -/
class JointClass (k : Type) [Field k] : Prop where
  ext {ι : Type} [Finite ι] {R} {B : ι → CommAlgCat.{0} k}
      (f : ∀ i, R ⟶ B i) (hf : Function.Bijective (fun r : R => fun i => f i r)) {D E} :
    (∀ i, classMap (f i) D = classMap (f i) E) → D = E

end

variable [Curve] {k : Type} [Field k] [Algebra K0 k] {R S T : CommAlgCat.{0} k}
  [Theta k] [Valid k] [Good k] [Pieces k]

open Trop

variable [ProperTest k]

lemma price_pic_nonneg (a : Price k R) (h : ManyUnits k R) (p : Phi R) :
    0 ≤ priceL a (Phi.picBil R p p) := by
  obtain ⟨q, x, hx⟩ := RPt.frac p
  change p = q • (RPt.of x : Phi R) at hx
  have hx0 := (charge_pic h.isFlatRing x).price_nonneg h a
  rw [map_smul, Rat.smul_def] at hx0
  rw [hx, map_smul (Phi.picBil R), LinearMap.smul_apply, map_smul (Phi.picBil R _),
    smul_smul, map_smul,
    Rat.smul_def, Rat.cast_mul]
  exact mul_nonneg (mul_self_nonneg _) (nonneg_of_mul_nonneg_right hx0 (by norm_num))

lemma q_exists (a : Price k R) (h : ManyUnits k R) :
    ∃ q : RatPSD (Phi R), q.TurnInvariant ∧ ∀ p D, Phi.Lift p D → q p = a D := by
  have hs := pic_spec h.isFlatRing
  let q : RatPSD (Phi R) := {
    bil := (Phi.picBil R).compr₂ (priceL a)
    comm x y := congrArg (priceL a) (hs.comm x y)
    nonneg_diag x := price_pic_nonneg a h x }
  refine ⟨q, ⟨fun p => congrArg (priceL a) (hs.i_self p)⟩, ?_⟩
  exact fun p D hD => congrArg (priceL a) (hs.lift hD)

lemma q_spec (a : Price k R) (h : ManyUnits k R) :
    a.q.TurnInvariant ∧ ∀ p D, Phi.Lift p D → a.q p = a D := by
  rw [Price.q, dite_eq_left (q_exists a h)]
  exact (q_exists a h).choose_spec

lemma q_pic (a : Price k R) (h : ManyUnits k R) (p : Phi R) :
    a.q p = priceL a (Phi.picBil R p p) := by
  obtain ⟨D, hD⟩ := exists_lift h.isFlatRing p
  rw [(q_spec a h).2 p D hD, (pic_spec h.isFlatRing).lift hD]
  rfl

lemma term_bound [AmpleAPI] {n} (b : Atom k n) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {R : CommAlgCat.{0} k} (a : Price k R), ManyUnits k R →
        ∀ {p D}, BillAtom.Term b (𝟙 _) p D → a.q p ≤ C * a D := by
  obtain ⟨C, hC, hb⟩ := Charge.ample_bound b.J.proper b.ample ((L2 k).pull b.u)
  refine ⟨C / 2, by positivity, ?_⟩
  intro R a h p D hD
  obtain ⟨s⟩ := b.basis
  have hs := generates_basis s b.generated
  obtain ⟨x, rfl, e, rfl⟩ := (term_id_iff b hs).mp hD
  have hc := Charge.pull b.u x (charge_pic h.isFlatRing _)
  rw [Pic.pull_cls] at hc
  have he := hb h a (Charge.pay e hs) hc
  rw [priceL_cl, map_smul, ← q_pic a h, Rat.smul_def] at he
  push_cast at he
  linarith

lemma pic_map (h : IsFlatRing R) (h' : IsFlatRing S) (f : R ⟶ S) (p : Phi R) :
    classMap f (Phi.picBil R p p) = Phi.picBil S (Phi.map f p) (Phi.map f p) := by
  obtain ⟨D, hD⟩ := exists_lift h p
  rw [(pic_spec h).lift hD, (pic_spec h').lift (hD.map f)]
  rfl

variable [JointClass k]

/-- Evaluate the quadratic form by components after a finite ring-product
decomposition. We only need flatness of the factors, not decomposition of prices. -/
lemma q_split (a : Price k R) (h : ManyUnits k R)
    {ι : Type} [Fintype ι] {B : ι → CommAlgCat.{0} k}
    (f : ∀ i, R ⟶ B i) (hf : Function.Bijective (fun r : R => fun i => f i r)) (p : Phi R) :
    ∃ u : ι → Phi R, ∀ (z : ι → ℚ) (p' : Phi R),
      (∀ i, Phi.map (f i) p' = z i • Phi.map (f i) p) →
      a.q p' = ∑ i, (z i : ℝ)^2 * a.q (u i) := by
  classical
  choose u hu using fun i => (Phi.bijective_pi f hf).surjective
    (fun j => if i = j then Phi.map (f j) p else 0)
  have e (i j) : Phi.map (f j) (u i) = if i = j then Phi.map (f j) p else 0 := congrFun (hu i) j
  refine ⟨u, ?_⟩
  intro z p' hp
  have H : Phi.picBil R p' p' = ∑ i, (z i)^2 • Phi.picBil R (u i) (u i) := by
    refine JointClass.ext f hf fun j => ?_
    have hj : IsFlatRing (B j) := by
      refine flat_quot h.isFlatRing (f j).hom.toRingHom ?_
      intro x
      obtain ⟨r, hr⟩ := hf.surjective (Pi.single j x)
      exact ⟨r, (congrFun hr j).trans (Pi.single_eq_same ..)⟩
    simp only [map_sum, map_smul, pic_map h.isFlatRing hj, hp, e]
    rw [Finset.sum_eq_single j]
    · simp [smul_smul, pow_two]
    · intro i _ hij
      simp [hij]
    · simp
  simp only [q_pic a h, H, map_sum, map_smul, Rat.smul_def, Rat.cast_pow]

lemma q_lcq_le (a : Price k R) (h : ManyUnits k R) (z : LCQ R) (p : Phi R) :
    a.q (z • p) ≤ ‖z‖ ^ 2 * a.q p := by
  have := z.range_finite.fintype
  obtain ⟨B, f, hf, hc, -⟩ := Pieces.split z
  obtain ⟨u, hu⟩ := q_split a h f hf p
  rw [hu Subtype.val (z • p) (fun i => RPt.const_smul (hc i) p),
    hu (fun _ => 1) p (by simp), Finset.mul_sum]
  apply Finset.sum_le_sum
  rintro ⟨_, x, rfl⟩ -
  simp only [Rat.cast_one, one_pow, one_mul]
  refine mul_le_mul_of_nonneg_right (sq_le_sq.mpr ?_) (a.q.nonneg _)
  rw [abs_of_nonneg (norm_nonneg _)]
  exact z.norm_apply_le x

theorem heightAPI [AmpleAPI] : Points.HeightAPI k where
  fresh_coord' := fresh_coord
  unit_coord' := unit_coord
  exists_lift' := exists_lift
  pic_spec' := pic_spec
  q_lift' a h := (q_spec a h).2 _ _
  q_i' a h := (q_spec a h).1.eval_turn'
  term_bound' := term_bound
  q_lcq_le' := q_lcq_le

end OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Actual
