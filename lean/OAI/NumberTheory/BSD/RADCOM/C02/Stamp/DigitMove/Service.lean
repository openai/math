module
public import OAI.NumberTheory.BSD.RADCOM.C02.Stamp.DigitMove
public import OAI.NumberTheory.BSD.RADCOM.C02.Stamp.Shear
import OAI.NumberTheory.BSD.RADCOM.C02.Stamp.DigitMove.Shift
import OAI.NumberTheory.BSD.RADCOM.C02.Stamp.DigitMove.Code
import OAI.NumberTheory.BSD.RADCOM.C02.Stamp.Center
import OAI.NumberTheory.HeckeWeil.T.Score.Reindex

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Stamp.Digit
open OAI.NumberTheory.HeckeWeil.T
open OAI.NumberTheory.ExtendedRiemannHypothesis (View)
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open Layout
open scoped Classical

variable {τ : Type}

def axis (D : Decor τ) : Site := cloud 1 (-D.dir)

lemma axis_unit (D : Decor τ) : ‖axis D‖ = 1 := by
  simp [axis, cloud, D.unit]

lemma axis_spot (D : Decor τ) (a : ℝ) : cloud 1 (D.spot a) = a • axis D := by
  apply WithLp.ofLp_injective
  simp [axis, Decor.spot, cloud]

def group {ι : Type} {A B : ι → Type} {Z I J : Type} (σ : I ≃ J) :
    (I × (Z × (∀ i, A i)) × I × (∀ i, B i)) ≃
      (Z × (∀ i, A i × B i) × J × J) where
  toFun := fun (d,(z,a),c,b) => (z,(fun i => (a i,b i)),σ c,σ d)
  invFun := fun (z,w,p,q) => (σ.symm q,(z,fun i => (w i).1),σ.symm p,fun i => (w i).2)
  left_inv := by intro x; simp
  right_inv := by intro x; simp

variable {K : Type} [Field K] {C : Tariff K} {D : Decor τ}
  {ι : Type} [Fintype ι] {L : ι → Layout τ} {R : ι → Type} [∀ i, Fintype (R i)]

variable (H : ι → ℝ) (x : ∀ i, Gen K (R i)) (y : ∀ i, Gen K (R i × D.Let (L i)))
  (z : Gen K (D.Let (Layout.join L)))

@[instance_reducible] def bundle : Card K D (Layout.join L) :=
  D.pi (fun i => Gen.contract D.dir (H i) (x i) (y i))

@[instance_reducible] def bg :=
  z.prod (Gen.pi fun i => (x i).move (· - H i • D.dir))

def coeff (p : Hom (Layout.join L) (Layout.join L))
    (a : z.X × (∀ i, (x i).X)) (b : ∀ i, (y i).X) : K :=
  ∑ ω : D.Let (Layout.join L) × (∀ i, R i),
    (z.T ω.1 a.1 * ∏ i, (x i).T (ω.2 i) (a.2 i)) *
      ∏ i, (y i).T (readRow p ω i) (b i)

lemma coeff_eq (p : Hom (Layout.join L) (Layout.join L))
    (r : z.X) (a : ∀ i, (x i).X) (b : ∀ i, (y i).X) :
    coeff x y z p (r,a) b =
      ∑ᶠ u, z.T u r * (D.rename p (bundle H x y)).T u (fun i => (a i,b i)) := by
  rw [coeff, Fintype.sum_prod_type, finsum_eq_sum_of_fintype]
  refine Finset.sum_congr rfl (fun u _ => ?_)
  change _ = z.T u r * ∏ i, ∑ v, (x i).T v (a i) *
    (y i).T (v, fun j => (p.relabel D.alpha).symm u ⟨i,j⟩) (b i)
  rw [Fintype.prod_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun v _ => ?_)
  rw [mul_assoc, ← Finset.prod_mul_distrib]
  rfl

lemma base_rel (hy : ∀ i, (y i).Centered) (t : Plane)
    (r r' : z.X) (a a' : ∀ i, (x i).X) (b b' : ∀ i, (y i).X) :
    (z.view.rel t r r' ∧ (bundle H x y).view.rel t
      (fun i => (a i, b i)) (fun i => (a' i, b' i))) ↔
    ((bg H x z).view.rel t (r,a) (r',a') ∧ (t = 0 → b = b')) := by
  let v (i : ι) := ((x i).move (· - H i • D.dir)).view.rel t (a i) (a' i)
  change (_ ∧ ∀ i, v i ∧ (y i).view.rel t (b i) (b' i)) ↔
    ((z.view.rel t r r' ∧ ∀ i, v i) ∧ _)
  simp only [fun i => (hy i).view_eq, forall_and, ← and_assoc]
  refine and_congr_right' ?_
  exact ⟨fun h ht => funext fun i => h i ht, fun h i ht => congrFun (h ht) i⟩

variable {E : (Layout.join L).idx → Type}
  (σ : (∀ s, E s) ≃ Hom (Layout.join L) (Layout.join L))

lemma rel (hy : ∀ i, (y i).Centered) (J : ℝ) (t : Site)
    (r r' : z.X) (a a' : ∀ i, (x i).X) (b b' : ∀ i, (y i).X)
    (c c' d d' : ∀ s, E s) :
    ((∀ s, t = J • axis D → d s = d' s) ∧
        ((bg H x z).view.map (cloud 1)).rel t (r,a) (r',a') ∧
        (t = 0 → (c,b) = (c',b'))) ↔
    (∀ u, cloud 1 u = t →
      z.view.rel u r r' ∧
      (bundle H x y).view.rel u (fun i => (a i,b i)) (fun i => (a' i,b' i)) ∧
      (u = 0 → σ c = σ c') ∧
      (u = D.spot J → σ d = σ d')) := by
  have h0 : cloud 1 0 = 0 := by simp [cloud]
  simp only [σ.injective.eq_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨hd,h,hc⟩ u rfl
    have hh := (base_rel H x y z hy u r r' a a' b b').mpr
      ⟨h _ rfl, fun e => (hc (by rw [e, h0])).2⟩
    exact ⟨hh.1, hh.2, fun e => (hc (by rw [e, h0])).1,
      fun e => funext fun s => hd s (by rw [e, axis_spot])⟩
  · intro h
    have hh (u) (hu : cloud 1 u = t) := (base_rel H x y z hy u r r' a a' b b').mp
      ⟨(h u hu).1, (h u hu).2.1⟩
    refine ⟨?_, fun u hu => (hh u hu).1, ?_⟩
    · rintro s rfl; exact congrFun ((h _ (axis_spot D J)).2.2.2 rfl) s
    · rintro rfl; exact ⟨(h 0 h0).2.2.1 rfl, (hh 0 h0).2 rfl⟩

lemma pin_eq [∀ s, Finite (E s)] (hy : ∀ i, (y i).Centered)
    (P : Price Site C) (J : ℝ) :
    Gen.pin P z (D.mark J (bundle H x y)) =
      raw P ((bg H x z).view.map (cloud 1)) (bg H x z).s (Gen.pi y).s
        (fun d => coeff x y z (σ d)) (axis D) (fun _ => J) := by
  symm
  unfold raw Gen.pin
  refine P.sc_iso (group (A := fun i => (x i).X) (B := fun i => (y i).X) (Z := z.X) σ)
    ?_ ?_ ?_
  · rintro t ⟨d,⟨r,a⟩,c,b⟩ ⟨d',⟨r',a'⟩,c',b'⟩
    exact rel H x y z σ hy J t r r' a a' b b' c c' d d'
  · rintro ⟨d,⟨r,a⟩,c,b⟩
    change z.s r + (∑ i, (x i).s (a i)) + (∑ i, (y i).s (b i)) =
      z.s r + ((∑ i, ((x i).s (a i) + (y i).s (b i))) + (0 + 0))
    rw [add_assoc, Finset.sum_add_distrib, add_zero, add_zero]
  · rintro ⟨d,⟨r,a⟩,c,b⟩
    change _ = ∑ᶠ u, z.T u r * if σ c = σ d then
      (D.rename (σ c) (bundle H x y)).T u (fun i => (a i,b i)) else 0
    by_cases h : c = d
    · subst c
      simp
      exact coeff_eq H x y z (σ d) r a b
    · simp [h]

lemma moves (na : ¬ C.arch)
    {b : ι → ℝ} (nn : ∀ i, 0 ≤ b i)
    (close : ∀ i, Gen.Close C (y i) (Gen.wire K _ 0) (b i))
    (sm : Smooth (L := Layout.join L) (fun s => b s.1) σ)
    (s : (Layout.join L).idx) (d d' : ∀ s, E s)
    (eq : ∀ j, j ≠ s → d j = d' j) :
    Moves C (Gen.pi y).s (6 * b s.1)
      (coeff x y z (σ d)) (coeff x y z (σ d')) := by
  obtain ⟨S,h3,hm,ho⟩ := sm s d d' eq
  exact (rowMoves na close (nn s.1) h3 hm ho).mix
    (fun (a : z.X × (∀ i, (x i).X)) ω => z.T ω.1 a.1 * ∏ i, (x i).T (ω.2 i) (a.2 i))

lemma loss_sum (L : ι → Layout τ) (b : ι → ℝ) (J : ℝ) :
    (∑ i, cutLoss (L i) (b i) J) =
      ∑ s : (Layout.join L).idx, 288 * b s.1 ^ 2 / J := by
  change _ = ∑ s : Σ i, (L i).idx, _
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [cutLoss, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card]
  ring

end OAI.NumberTheory.BSD.RADCOM.Stamp.Digit

namespace OAI.NumberTheory.BSD.RADCOM.Stamp.Digit
open OAI.NumberTheory.HeckeWeil.T
open scoped Classical

public theorem digitMove [Shear.Estimate] : DigitMove := by
  constructor
  intro K _ _ C na τ D ι _ L R _ _ H x y b nn close J A pos le
  change Gen.Cheaper C (D.mark J (bundle H x y)) (D.mark A (bundle H x y)) _
  intro P z
  obtain ⟨E,σ,fin,ne,sm⟩ := code (L := Layout.join L) (fun s => b s.1)
  have eq := pin_eq H x y z σ (fun i => (close i).fwd.left) P
  rw [eq, eq, rent, rent, ← sub_mul, ← Nat.card_congr σ, loss_sum]
  exact shift na P ((bg H x z).sep.map _) ((bg H x z).hs.map _) (axis_unit D)
    (T := fun d => coeff x y z (σ d))
    (b := fun s : (Layout.join L).idx => b s.1) (fun s => nn s.1)
    (moves x y z σ na nn close sm) pos le

end OAI.NumberTheory.BSD.RADCOM.Stamp.Digit
