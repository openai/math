module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.GlowPitch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Music
public import Mathlib.LinearAlgebra.Determinant

/-!
# Relative valuation of bases and exact sequences
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps

open Function (Injective Surjective Bijective)
open Module
variable {R S : Type} [CommRing R] [CommRing S]
  (p : Nat.Primes) {K : Type} [NormedField K]


variable {ι κ μ M N : Type}

section

variable [Fintype ι] [AddCommGroup M] [Module K M]
  (a : Basis ι K M) (b : Basis κ K M)

/-- Valuation of basis `b` relative to basis `a`. -/
@[no_expose]
def weigh : ℝ := by
  classical
  exact pitch p (a.det (b ∘ a.indexEquiv b))

lemma weigh_eq [de : DecidableEq ι] (e : ι ≃ κ) :
    weigh p a b = pitch p (a.det (b ∘ e)) := by
  let d := a.indexEquiv b
  let σ : Equiv.Perm ι := d.trans e.symm
  have em : b ∘ d = (b ∘ e) ∘ σ := funext fun i =>
    congrArg b (e.apply_symm_apply _).symm
  have : de = (fun _ _ => Classical.propDecidable _) := Subsingleton.elim ..
  subst de
  classical
  change pitch p (a.det (b ∘ d)) = _
  rw [em, a.det.map_perm]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h|h <;> simp [h]

lemma weigh_eq_det [DecidableEq ι] (d : Basis ι K M) :
    weigh p a d = pitch p (a.det d) :=
  weigh_eq p a d (.refl _)

@[simp] lemma weigh_self : weigh p a a = 0 := by
  classical
  rw [weigh_eq_det, Basis.det_self, pitch_one]

lemma weigh_reindex (e : κ ≃ μ) :
    weigh p a (b.reindex e) = weigh p a b := by
  classical
  let d := a.indexEquiv b
  rw [weigh_eq _ _ _ (d.trans e), weigh_eq _ a b d]
  congr 2
  ext
  simp


lemma weigh_reindex_left [Fintype μ] (e : ι ≃ μ) :
    weigh p (a.reindex e) b = weigh p a b := by
  classical
  let d := (a.reindex e).indexEquiv b
  rw [weigh_eq _ _ _ d, weigh_eq _ a b (e.trans d), Basis.det_reindex]
  rfl

lemma weigh_trans [Fintype κ] (c : Basis μ K M) :
    weigh p a b + weigh p b c = weigh p a c := by
  classical
  let i := b.indexEquiv a
  let j := c.indexEquiv a
  rw [← weigh_reindex p a b i, ← weigh_reindex_left p b c i,
    ← weigh_reindex p (b.reindex i) c j, ← weigh_reindex p a c j,
    weigh_eq_det, weigh_eq_det, weigh_eq_det, ← pitch_mul p (Basis.isUnit_det ..).ne_zero
      (Basis.isUnit_det ..).ne_zero, Basis.det_mul_det]

lemma weigh_map [AddCommGroup N] [Module K N] (e : M ≃ₗ[K] N) :
    weigh p (a.map e) (b.map e) = weigh p a b := by
  classical
  rw [weigh_eq _ _ _ (a.indexEquiv b), weigh_eq _ a b (a.indexEquiv b), Basis.det_map]
  congr 2
  ext
  simp

lemma weigh_smul (d : Basis ι K M)
    (r : ι → K) (hr : ∀ i, r i ≠ 0) (h : ∀ i, d i = r i • a i) :
    weigh p a d = ∑ i, pitch p (r i) := by
  classical
  rw [weigh_eq_det, funext h, AlternatingMap.map_smul_univ, Basis.det_self, smul_eq_mul,
    mul_one, pitch_prod p (fun i _ => hr i)]

end

section

variable [AddCommGroup M] [AddCommGroup N]

lemma InTune.det [Module R M] [Module S N] [Fintype ι] [DecidableEq ι]
    {a : Basis ι R M} {b : Basis ι S N}
    {σ : R →+* S} {f : M →ₛₗ[σ] N} (h : InTune a b f) (v : ι → M) :
    b.det (f ∘ v) = σ (a.det v) := by
  rw [Basis.det_apply, Basis.det_apply, σ.map_det]
  congr 1
  ext
  exact h.repr_apply ..

lemma InTune.weigh {L : Type} [NormedField L] [Module K M] [Module L N]
    [Fintype ι]
    {a : Basis ι K M} {b : Basis ι L N}
    {a' : Basis κ K M} {b' : Basis κ L N}
    {σ : K →+* L} {f : M →ₛₗ[σ] N}
    (h : InTune a b f) (h' : InTune a' b' f)
    (hσ : ∀ x, ‖σ x‖ = ‖x‖) :
    weigh p b b' = weigh p a a' := by
  classical
  let i := a.indexEquiv a'
  rw [weigh_eq _ _ _ i, weigh_eq _ _ _ i, show ⇑b' ∘ i = f ∘ (a' ∘ i) from
    funext fun j => (h' (i j)).symm, h.det]
  exact pitch_congr p (hσ _)

end

variable {P : Type} [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]

section
variable [Module R M] [Module R N] [Module R P]
  (f : M →ₗ[R] N) (g : N →ₗ[R] P)
  (a : Basis ι R M) (c : Basis κ R P) (b : Basis (ι ⊕ κ) R N)

/-- Compatible bases for maps in a short exact sequence. -/
structure Interlude : Prop where
  left (i) : f (a i) = b (.inl i)
  zero (i) : g (b (.inl i)) = 0
  right (i) : g (b (.inr i)) = c i

lemma Interlude.exists_lift (hf : Injective f) (he : Function.Exact f g)
    (y : κ → N) (hy : ∀ i, g (y i) = c i) :
    ∃ b, Interlude f g a c b ∧ ∀ i, b (.inr i) = y i := by
  let l : P →ₗ[R] N := c.constr R y
  have hl : g.comp l = LinearMap.id := c.ext (fun i => by simp [l, hy])
  have r t : g (l t) = t := DFunLike.congr_fun hl t
  have k t : g (f t) = 0 := (he _).mpr ⟨_,rfl⟩
  have h : Bijective (f.coprod l) := by
    constructor
    · rw [injective_iff_map_eq_zero]
      rintro ⟨u,v⟩ (hz : f u + l v = 0)
      have hv : v = 0 := by simpa [k, r] using congrArg g hz
      subst v
      exact Prod.ext (hf (by simpa using hz)) rfl
    · intro t
      obtain ⟨u,hu⟩ := (he (t - l (g t))).mp (by rw [map_sub, r, sub_self])
      exact ⟨(u,g t), eq_sub_iff_add_eq.mp hu⟩
  let b' := (a.prod c).map (LinearEquiv.ofBijective _ h)
  have e i : f (a i) = b' (.inl i) := by simp [b']
  have d i : b' (.inr i) = y i := by simp [b', l]
  exact ⟨b', ⟨e, fun i => by rw [← e, k], fun i => by rw [d, hy]⟩, d⟩

lemma Interlude.exists (hf : Injective f) (he : Function.Exact f g) (hg : Surjective g) :
    ∃ b, Interlude f g a c b := by
  choose y hy using fun i => hg (c i)
  obtain ⟨b,h,-⟩ := Interlude.exists_lift f g a c hf he y hy
  exact ⟨b,h⟩

variable {f g a b c}

lemma Interlude.reindex {ν : Type} (h : Interlude f g a c b)
    (i : ι ≃ μ) (j : κ ≃ ν) :
    Interlude f g (a.reindex i) (c.reindex j) (b.reindex (i.sumCongr j)) :=
  ⟨fun _ => by simp [h.left], fun _ => by simp [h.zero], fun _ => by simp [h.right]⟩

lemma Interlude.fst (h : Interlude f g a c b) (x : M) (i) :
    b.repr (f x) (.inl i) = a.repr x i := by
  classical
  have e : (b.coord (.inl i)).comp f = a.coord i :=
    a.ext (fun j => by simp [h.left, Finsupp.single_apply])
  exact DFunLike.congr_fun e x

lemma Interlude.snd (h : Interlude f g a c b) (x : N) (i) :
    b.repr x (.inr i) = c.repr (g x) i := by
  classical
  have e : b.coord (.inr i) = (c.coord i).comp g :=
    b.ext (by rintro (j|j) <;> simp [h.right, h.zero, Finsupp.single_apply])
  exact DFunLike.congr_fun e x

lemma Interlude.rows [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (h : Interlude f g a c b)
    (x : ι → M) (y : ι ⊕ κ → N) (z : κ → P)
    (hl : ∀ i, f (x i) = y (.inl i)) (h0 : ∀ i, g (y (.inl i)) = 0)
    (hr : ∀ i, g (y (.inr i)) = z i) :
    b.det y = a.det x * c.det z := by
  rw [Basis.det_apply, Basis.det_apply, Basis.det_apply,
    ← Matrix.det_fromBlocks_zero₂₁ _ ((b.toMatrix y).submatrix Sum.inl Sum.inr)]
  congr 1
  ext (i|i) (j|j)
  · rw [Basis.toMatrix_apply, ← hl, h.fst]; rfl
  · rfl
  · rw [Basis.toMatrix_apply, h.snd, h0, map_zero]; rfl
  · rw [Basis.toMatrix_apply, h.snd, hr]; rfl

lemma Interlude.det [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (h : Interlude f g a c b)
    {a' : Basis ι R M} {c' : Basis κ R P} {b' : Basis (ι ⊕ κ) R N}
    (h' : Interlude f g a' c' b') :
    b.det b' = a.det a' * c.det c' := by
  exact h.rows _ _ _ h'.left h'.zero h'.right

end

lemma Interlude.weigh {ν : Type} [Module K M] [Module K N] [Module K P]
    {f : M →ₗ[K] N} {g : N →ₗ[K] P} [Fintype ι] [Fintype κ]
    {a : Basis ι K M} {c : Basis κ K P} {b : Basis (ι ⊕ κ) K N}
    {a' : Basis μ K M} {c' : Basis ν K P} {b' : Basis (μ ⊕ ν) K N}
    (h : Interlude f g a c b) (h' : Interlude f g a' c' b') :
    weigh p b b' = weigh p a a' + weigh p c c' := by
  classical
  let i := a'.indexEquiv a
  let j := c'.indexEquiv c
  rw [← weigh_reindex _ _ _ (i.sumCongr j), ← weigh_reindex _ _ _ i,
    ← weigh_reindex _ _ _ j, weigh_eq_det, weigh_eq_det, weigh_eq_det,
    h.det (h'.reindex i j)]
  exact pitch_mul p (Basis.isUnit_det ..).ne_zero (Basis.isUnit_det ..).ne_zero

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps
