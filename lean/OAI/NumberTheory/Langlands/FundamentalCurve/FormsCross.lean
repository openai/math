module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Meter.Stable
public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Columns
public import OAI.NumberTheory.Langlands.FundamentalCurve.Meter.Joint

/-!
# Independent inner products on a pool

Any invariant functorial height gives a real cross inner product:
read two points in independent columns and polarize their height.
This file develops that kernel including positivity on the diagonal.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open CategoryTheory Forms Shadow

namespace Shadow.Pool

open Cardinal

variable {W : Type} (P : Pool W)

/-- Universal pair of disjoint columns. -/
structure Fork where
  l : P.Move
  r : P.Move
  apart (i j) : l i ≠ r j
  factors {a b : P.Move} (h : ∀ i j, a i ≠ b j) : ∃ c, c * l = a ∧ c * r = b

instance : Nonempty P.Fork := by
  let s := Sum.elim P.wire P.wire
  obtain ⟨f⟩ := Place.nonempty_of_large s P.wire fun t => by
    rw [P.fiber, mk_sum, lift_id]
    exact add_le_of_le P.aleph0_le P.size P.size
  obtain ⟨g, hg, hw⟩ := Function.Embedding.schroeder_bernstein_of_rel f.injective
    Sum.inl_injective (fun x y => P.wire y = s x) f.label (fun _ => rfl)
  let e := Equiv.ofBijective g hg
  refine ⟨⟨⟨⟨e ∘ Sum.inl, e.injective.comp Sum.inl_injective⟩, fun i => hw (.inl i)⟩,
    ⟨⟨e ∘ Sum.inr, e.injective.comp Sum.inr_injective⟩, fun i => hw (.inr i)⟩,
    fun i j h => (by cases e.injective h), ?_⟩⟩
  intro a b h
  have hi := Sum.elim_injective.mpr ⟨a.injective, b.injective, h⟩
  have lab (i : P.I) : P.wire (Sum.elim a b (e.symm i)) = P.wire i := by
    obtain ⟨i, rfl⟩ := e.surjective i
    rw [e.symm_apply_apply, show P.wire (e i) = _ from hw i]
    exact Sum.rec a.label b.label i
  refine ⟨⟨⟨_ ∘ e.symm, hi.comp e.symm.injective⟩, lab⟩, Place.ext fun i => ?_, Place.ext fun j => ?_⟩
  · exact congrArg (Sum.elim a b) (e.symm_apply_apply (.inl i))
  · exact congrArg (Sum.elim a b) (e.symm_apply_apply (.inr j))

def fork : P.Fork := Classical.ofNonempty

end Shadow.Pool

namespace Meter

open scoped TensorProduct
open Algebra.TensorProduct

variable {k W : Type} [Field k] {P : Pool W}
  (d : Model k P)

lemma commute (x y : d.R) : Commute (d.move P.fork.l x) (d.move P.fork.r y) := by
  obtain ⟨_, hx⟩ := d.cover x
  obtain ⟨_, hy⟩ := d.cover y
  apply d.commute (d.move_mem _ hx) (d.move_mem _ hy)
  rw [Finset.disjoint_left]
  intro i hil hir
  obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hil
  obtain ⟨j, _, he⟩ := Finset.mem_map.mp hir
  exact P.fork.apart i j he.symm

variable {R S T : CommAlgCat.{0} k}

variable (ρ : R →ₐ[k] d.R) (σ : S →ₐ[k] d.R)

def pair : pairRing R S →ₐ[k] d.R :=
  joint ((d.move P.fork.l).comp ρ) ((d.move P.fork.r).comp σ) (fun _ _ => commute d ..)

lemma pair_left (x) : pair d ρ σ (left R S x) = d.move P.fork.l (ρ x) :=
  joint_left ..

lemma pair_right (y) : pair d ρ σ (right R S y) = d.move P.fork.r (σ y) :=
  joint_right ..

variable [Points k]

structure Compatible (m : Meter k d.R) : Prop where
  exists_rat : ∃ (R : CommAlgCat.{0} k) (ρ : R →ₐ[k] d.R), m.Rational ρ
  rat_move {R : CommAlgCat.{0} k} {ρ : R →ₐ[k] d.R} (h : m.Rational ρ) (a) :
    m.Rational ((d.move a).comp ρ)
  rat_pair {R S : CommAlgCat.{0} k} {ρ : R →ₐ[k] d.R} {σ : S →ₐ[k] d.R} :
    m.Rational ρ → m.Rational σ → m.Rational (pair d ρ σ)
  q_map {R T : CommAlgCat.{0} k} {ρ : R →ₐ[k] d.R} {τ : T →ₐ[k] d.R}
      (hr : m.Rational ρ) (ht : m.Rational τ) (f : R ⟶ T)
      (a : P.Move) (hf : ∀ x, τ (f x) = d.move a (ρ x)) (p : Phi R) :
    m.q τ (Phi.map f p) = m.q ρ p
  q_i {R : CommAlgCat.{0} k} {ρ : R →ₐ[k] d.R} (hr : m.Rational ρ) (p : Phi R) :
    m.q ρ (Phi.i p) = m.q ρ p

def cross (m : Meter k d.R) (ρ : R →ₐ[k] d.R) (σ : S →ₐ[k] d.R) :
    Phi R →ₗ[ℚ] Phi S →ₗ[ℚ] ℝ :=
  ((m.q (pair d ρ σ)).bil.compl₁₂ (Phi.map (left R S)) (Phi.map (right R S)))

namespace Compatible

variable {d} {m : Meter k d.R} (h : m.Compatible d)
variable {ρ σ} {τ : T →ₐ[k] d.R}

include h

lemma cross_eq (hr : m.Rational ρ) (hs : m.Rational σ) (ht : m.Rational τ)
    (f : R ⟶ T) (g : S ⟶ T) (a b : P.Move) (hab : ∀ i j, a i ≠ b j)
    (hf : ∀ x, τ (f x) = d.move a (ρ x))
    (hg : ∀ y, τ (g y) = d.move b (σ y))
    (p : Phi R) (q : Phi S) :
    m.cross d ρ σ p q = (m.q τ).bil (Phi.map f p) (Phi.map g q) := by
  obtain ⟨c, rfl, rfl⟩ := P.fork.factors hab
  let u : pairRing R S ⟶ T :=
    CommAlgCat.ofHom (joint f.hom g.hom (fun _ _ => Commute.all ..))
  have hl : left R S ≫ u = f :=
    CommAlgCat.hom_ext (AlgHom.ext fun _ => joint_left f.hom g.hom (fun _ _ => Commute.all ..) _)
  have hr' : right R S ≫ u = g :=
    CommAlgCat.hom_ext (AlgHom.ext fun _ => joint_right f.hom g.hom (fun _ _ => Commute.all ..) _)
  have hpost : τ.comp u.hom = (d.move c).comp (pair d ρ σ) := by
    apply joint_ext
    · intro x
      change τ ((left R S ≫ u) x) = d.move _ (pair d ρ σ _)
      rw [hl, hf, pair_left, d.move_mul]
    · intro x
      change τ ((right R S ≫ u) x) = d.move _ (pair d ρ σ _)
      rw [hr', hg, pair_right, d.move_mul]
  have hk : (m.q τ).comp (Phi.map u) = m.q (pair d ρ σ) :=
    RatPSD.ext (h.q_map (h.rat_pair hr hs) ht u c (DFunLike.congr_fun hpost))
  change (m.q (pair d ρ σ)).bil _ _ = _
  rw [← hk, ← hl, ← hr', Phi.map_comp, Phi.map_comp]
  rfl

lemma cross_comm (hr : m.Rational ρ) (hs : m.Rational σ)
    (p : Phi R) (q : Phi S) :
    m.cross d ρ σ p q = m.cross d σ ρ q p := by
  rw [h.cross_eq hr hs (h.rat_pair hs hr) (right S R) (left S R) _ _
    (fun i j => (P.fork.apart j i).symm) (pair_right _ _ _) (pair_left _ _ _)]
  exact RatPSD.comm _ _ _

lemma cross_map (hr : m.Rational ρ) (hs : m.Rational σ) (ht : m.Rational τ)
    (f : R ⟶ T) (a : P.Move) (hf : ∀ x, τ (f x) = d.move a (ρ x))
    (p : Phi R) (q : Phi S) :
    m.cross d τ σ (Phi.map f p) q = m.cross d ρ σ p q := by
  symm
  rw [h.cross_eq hr hs (h.rat_pair ht hs)
    (f ≫ left T S) (right T S) (P.fork.l * a) P.fork.r
    (fun i j => P.fork.apart (a i) j) _ (pair_right _ _ _), Phi.map_comp]
  · rfl
  · intro x
    rw [CommAlgCat.comp_apply, pair_left, hf, d.move_mul]

lemma cross_i (hr : m.Rational ρ) (hs : m.Rational σ) (p : Phi R) (q : Phi S) :
    m.cross d ρ σ (Phi.i p) (Phi.i q) = m.cross d ρ σ p q := by
  let z := m.q (pair d ρ σ)
  have hi : z.comp Phi.i = z := by
    refine RatPSD.ext fun x => ?_
    rw [RatPSD.comp_apply]
    exact h.q_i (h.rat_pair hr hs) x
  change z.bil _ _ = z.bil _ _
  rw [Phi.map_i, Phi.map_i]
  exact congrArg (fun t => RatPSD.bil t _ _) hi

lemma cross_le (hr : m.Rational ρ) (p : Phi R) :
    m.cross d ρ ρ p p ≤ m.q ρ p := by
  let ψ := pair d ρ ρ
  let z := m.q ψ
  let l := Phi.map (left R R) p
  let r := Phi.map (right R R) p
  have hl : z l = m.q ρ p := h.q_map hr (h.rat_pair hr hr) _ _ (pair_left _ _ _) _
  have hr : z r = m.q ρ p := h.q_map hr (h.rat_pair hr hr) _ _ (pair_right _ _ _) _
  have hz := z.nonneg (l + -r)
  have hn : z (-r) = z r := by simp [RatPSD.square, -RatPSD.bil_diag]
  rw [RatPSD.add, hl, map_neg, hn, hr] at hz
  change z.bil l r ≤ _
  linarith only [hz]

lemma cross_density (hr : m.Rational ρ) (p : Phi R) {c : ℝ}
    (hc : m.cross d ρ ρ p p < c) :
    ∃ (S : CommAlgCat.{0} k) (σ : S →ₐ[k] d.R) (q : Phi S),
      m.Rational σ ∧
      (∀ {T : CommAlgCat.{0} k} {τ : T →ₐ[k] d.R}, m.Rational τ → ∀ r,
        m.cross d σ τ q r = m.cross d ρ τ p r) ∧
      m.q σ q < c := by
  let s : Set ℝ := {x | ∃ (S : CommAlgCat.{0} k) (σ : S →ₐ[k] d.R) (q : Phi S),
    m.Rational σ ∧
    (∀ {T : CommAlgCat.{0} k} {τ : T →ₐ[k] d.R}, m.Rational τ → ∀ r,
      m.cross d σ τ q r = m.cross d ρ τ p r) ∧
    m.q σ q = x}
  have sne : s.Nonempty := ⟨_, R, ρ, p, hr, fun _ _ => rfl, rfl⟩
  have lb : BddBelow s := by
    use 0
    rintro _ ⟨S, σ, q, _, _, rfl⟩
    exact RatPSD.nonneg ..
  have hle : 2*sInf s - m.cross d ρ ρ p p ≤ sInf s := by
    apply le_csInf sne
    rintro _ ⟨S, σ, q, hs, hq, rfl⟩
    have hj := h.rat_pair hs hs
    let l := Phi.map (left S S) q
    let r := Phi.map (right S S) q
    have hmem : m.q (pair d σ σ) ((1/2:ℚ) • (l+r)) ∈ s := by
      refine ⟨_, _, ((1/2:ℚ) • (l+r)), hj, ?_, rfl⟩
      intro T τ ht t
      rw [map_smul, map_add, LinearMap.smul_apply, LinearMap.add_apply]
      unfold l r
      rw [h.cross_map hs ht hj _ _ (pair_left _ _ _),
        h.cross_map hs ht hj _ _ (pair_right _ _ _), hq ht, Rat.smul_def]
      push_cast
      ring
    have hd : (m.q (pair d σ σ)).bil l r = m.cross d ρ ρ p p := by
      change m.cross d σ σ q q = _
      rw [hq hs, h.cross_comm hr hs, hq hr]
    have hm := csInf_le lb hmem
    rw [RatPSD.smul, RatPSD.add, hd] at hm
    unfold l r at hm
    rw [h.q_map hs hj _ _ (pair_left _ _ _), h.q_map hs hj _ _ (pair_right _ _ _)] at hm
    push_cast at hm
    linarith only [hm]
  obtain ⟨_, hx, hx'⟩ := exists_lt_of_csInf_lt sne (show sInf s < c by linarith only [hc, hle])
  obtain ⟨_, _, _, hs, hq, rfl⟩ := hx
  exact ⟨_, _, _, hs, hq, hx'⟩

lemma cross_nonneg (hr : m.Rational ρ) (p : Phi R) : 0 ≤ m.cross d ρ ρ p p := by
  by_contra! hc
  obtain ⟨_, _, _, _, _, hn⟩ := h.cross_density hr p hc
  exact hn.not_ge (RatPSD.nonneg ..)
