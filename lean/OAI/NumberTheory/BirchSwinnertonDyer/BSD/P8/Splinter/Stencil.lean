module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Splinter.Voice
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Joint.Channels.Bridge
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.HomFinite
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Aut

/-!
# Splitting a projected factor into single embeddings
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Splinter

open Common CategoryTheory
open scoped TensorProduct

open P5.Joint.Channels

/-- The joint-channel lemma, in the finite-dimensional case. In particular there are
only finitely many idempotents up to conjugacy in the complexification. -/
lemma exists_spanning_palette {R D : Type*} [Ring R] [Ring D] [Algebra ℚ R] [Algebra ℚ D]
    [FiniteDimensional ℚ R] [Algebra ℂ D] (f : R →ₐ[ℚ] D)
    (hf : Function.Surjective (AlgHom.liftEquiv ℚ ℂ _ _ f)) :
    ∃ P : Palette R, P.Spans f := by
  let b := Module.finBasis ℚ R
  let σ := ((algebraMap ℚ ℂ).mapMatrix.toRatAlgHom).comp (Algebra.leftMulMatrix b)
  have h : P5.Joint.MatrixData σ := by
    refine ⟨fun _ _ h => (Algebra.leftMulMatrix_injective b)
      (Matrix.map_injective (algebraMap ℚ ℂ).injective h), fun x => ?_⟩
    exact sum_mem fun i _ => Subalgebra.algebraMap_mem _ _
  obtain ⟨P, hP⟩ := Palette.exists_maximal h
  exact ⟨P, P.spans f h hP hf⟩

variable (A : AV ℚ)

lemma always : ∃ P : Palette (EndQ A), P.Spans (vivid A) := by
  have : Module.Finite ℤ (End A.toGS) := GS.hom_finite _ _
  apply exists_spanning_palette
  intro y
  induction y using _root_.TensorProduct.inductionOn with
  | add _ _ h k =>
    obtain ⟨x, rfl⟩ := h
    obtain ⟨y, rfl⟩ := k
    exact ⟨x+y, map_add _ _ _⟩
  | tmul z x =>
    refine ⟨z ⊗ₜ (1 ⊗ₜ x), ?_⟩
    change z • (algebraMap ℚ ℂ 1 ⊗ₜ[ℤ] x) = _
    rw [TensorProduct.smul_tmul', map_one, smul_eq_mul, mul_one]

variable {A} (P : Palette (EndQ A))

/-- A cut for each corner. -/
abbrev Masks := ∀ j : P.J, Cut A (P.corner j (1, 0))

lemma corner_idem (j : P.J) : IsIdempotentElem (P.corner j (1, 0)) := by
  simp [IsIdempotentElem, ← map_mul]

lemma masks : Nonempty (Masks P) :=
  ⟨fun j => (Cut.nonempty (corner_idem P j)).some⟩

/-- A choice of channels diagonalizing the projector. -/
def Stencil (e : EndC A) (s : Finset P.Color) : Prop :=
  IsConj e (∑ c ∈ s, P.channel (vivid A) c)

def action (m : Masks P) (j : P.J) : P.K j →ₐ[ℚ] EndQ (m j).obj :=
  (m j).light (P.corner j)

theorem splinter (m : Masks P) {e : EndC A} (he : IsIdempotentElem e)
    {s : Finset P.Color} (hs : Stencil P e s) :
    voice A e = ∏ c ∈ s, voice (m c.1).obj (ray (action P m c.1) c.2) := by
  have h := (P.complete (vivid A)).toOrthogonalIdempotents
  rw [voice_conj he h.isIdempotentElem_sum hs, voice_sum h]
  exact Finset.prod_congr rfl fun c _ => (m c.1).voice_ray _ _

theorem whole (m : Masks P) (j : P.J) :
    voice (m j).obj 1 = ∏ i, voice (m j).obj (ray (action P m j) i) := by
  have h := P.complete (vivid A)
  have h' : OrthogonalIdempotents (fun i => P.channel (vivid A) ⟨j, i⟩) :=
    ⟨fun _ => h.idem _, fun _ _ ne => h.ortho (by simpa using ne)⟩
  rw [← (m j).voice_corner (corner_idem P j), ← P.sum_channel, voice_sum h']
  exact Finset.prod_congr rfl fun _ _ => (m j).voice_ray _ _

variable (g : Gal(ℂ/ℚ))

/-- Move the complex coefficients of a projector. -/
def dye (g : Gal(ℂ/ℚ)) : EndC A →ₐ[ℤ] EndC A :=
  Algebra.TensorProduct.map g.toRingHom.toIntAlgHom (AlgHom.id ℤ _)

private lemma dye_smul (z : ℂ) (x : EndC A) : dye g (z • x) = g z • dye g x := by
  induction x using _root_.TensorProduct.inductionOn with
  | add _ _ ih ik => simp [smul_add, ih, ik]
  | tmul => simp [dye, TensorProduct.smul_tmul']

private lemma dye_vivid (x : EndQ A) : dye g (vivid A x) = vivid A x := by
  induction x using _root_.TensorProduct.inductionOn with
  | add _ _ ih ik => simp [ih, ik]
  | tmul q f =>
    change g (algebraMap ℚ ℂ q) ⊗ₜ[ℤ] f = algebraMap ℚ ℂ q ⊗ₜ[ℤ] f
    rw [g.commutes]

def turn : Gal(ℂ/ℚ) →* ∀ j, Equiv.Perm (E (P.K j)) where
  toFun g _ := AlgEquiv.arrowCongr .refl g
  map_one' := by ext; rfl
  map_mul' x y := by ext; rfl

def whirl (π : ∀ j, Equiv.Perm (E (P.K j))) : Equiv.Perm P.Color :=
  Equiv.sigmaCongrRight π

private lemma dye_channel (c : P.Color) : dye g (P.channel (vivid A) c) =
    P.channel (vivid A) (whirl P (turn P g) c) := by
  classical
  rcases c with ⟨j, i⟩
  let q := turn P g j
  let ρ := (vivid A).comp (P.corner j)
  let move (x : Split (P.K j)) : Split (P.K j) :=
    (fun k => g (x.1 (q.symm k)), g x.2)
  have key (x : Split (P.K j)) : dye g (split ρ x) = split ρ (move x) := by
    induction x using split_induction with
    | zero =>
      rw [show move 0 = 0 by ext <;> simp [move]]
      simp
    | add x y hx hy =>
      rw [show move (x+y) = move x + move y by ext <;> simp [move]]
      simp only [map_add, hx, hy]
    | gen x r z =>
      have h : move (z • ((fun i : E (P.K j) => i x), (r : ℂ))) =
          g z • ((fun i : E (P.K j) => i x), (r : ℂ)) := by
        have h (k) : q.symm k x = g.symm (k x) := rfl
        ext <;> simp [move, h]
      rw [h, map_smul, dye_smul, map_smul, split_rat]
      simp [ρ, dye_vivid]
  change dye g (split ρ (projector i)) = split ρ (projector (q i))
  rw [key]
  have : move (projector i) = projector (q i) := by
    ext
    · simp [move, projector, Pi.single_apply, Equiv.symm_apply_eq]
    · simp [move, projector]
  rw [this]

lemma Stencil.move {P : Palette (EndQ A)} {e : EndC A} {s : Finset P.Color}
    (h : Stencil P e s) :
    Stencil P (dye g e) (s.map (whirl P (turn P g)).toEmbedding) := by
  have hc : IsConj (dye g e) (dye g (∑ c ∈ s, P.channel (vivid A) c)) :=
    (dye g).toMonoidHom.map_isConj h
  simp_rw [map_sum, dye_channel] at hc
  rw [Stencil, Finset.sum_map]
  exact hc

private lemma swing {j : P.J} (x y : E (P.K j)) : ∃ g, turn P g j x = y := by
  let e := AlgEquiv.ofInjectiveField x
  have := Countable.of_equiv _ ((Module.finBasis ℚ (P.K j)).equivFun.symm.trans
    e.toLinearEquiv).toEquiv
  let f (z : E (P.K j)) := (z.comp e.symm.toAlgHom).toRingHom
  have inj z : Function.Injective (f z) := z.injective.comp e.symm.injective
  obtain ⟨w, hw⟩ := Modular.Geo.exists_complex_equiv_ext _ _ (inj x) (inj y)
  refine ⟨{w with commutes' := fun r => map_ratCast w r}, DFunLike.ext _ _ (fun z => ?_)⟩
  exact (e.symm_apply_apply z ▸ show w (x (e.symm (e z))) = y (e.symm (e z)) from hw (e z))

/-- A finite orbit or multiset of orbits modulo inner conjugation. -/
def Stable {T : Type*} (e : T → EndC A) : Prop :=
  ∀ g : Gal(ℂ/ℚ), ∃ π : Equiv.Perm T, ∀ t, IsConj (dye g (e t)) (e (π t))

variable {T : Type*} [Fintype T] (e : T → EndC A)

open scoped Classical in
/-- Cover criterion. Repeat the projectors `n` times. Choose a stencil at each projector
of each copy; each color must appear exactly `q j` times, where `j` indexes its field. -/
def Cover (n : ℕ) (q : P.J → ℕ) : Prop :=
  ∃ s : Fin n → T → Finset P.Color, (∀ i t, Stencil P (e t) (s i t)) ∧
    ∀ c : P.Color, (∑ i, ∑ t, if c ∈ s i t then 1 else 0) = q c.1

/-- The Euler products for a balanced cover. -/
theorem voice_power (he : ∀ t, IsIdempotentElem (e t)) (m : Masks P)
    {n : ℕ} {q : P.J → ℕ} (h : Cover P e n q) :
    (∏ t, voice A (e t)) ^ n = ∏ j, voice (m j).obj 1 ^ q j := by
  classical
  obtain ⟨s, hs, hq⟩ := h
  let r (c : P.Color) := voice (m c.1).obj (ray (action P m c.1) c.2)
  calc
    _ = ∏ _ : Fin n, ∏ t, voice A (e t) := by simp
    _ = ∏ i, ∏ t, ∏ c, r c ^ (if c ∈ s i t then 1 else 0 : ℕ) := by
      refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun t _ => ?_
      rw [splinter P m (he t) (hs i t)]
      simp [pow_ite, Finset.prod_ite_mem, r]
    _ = ∏ c, r c ^ q c.1 := by
      conv_rhs =>
        enter [2, c]
        rw [← hq, ← Finset.prod_pow_eq_pow_sum]
        simp only [← Finset.prod_pow_eq_pow_sum]
      rw [Finset.prod_comm (s := (Finset.univ : Finset P.Color))]
      exact Finset.prod_congr rfl fun _ _ => Finset.prod_comm
    _ = _ := by
      rw [Fintype.prod_sigma]
      exact Finset.prod_congr rfl fun j _ => by rw [whole P m j, ← Finset.prod_pow]

/-- Balance any starting stencil choices by averaging over Galois. -/
theorem cover (stable : Stable e)
    (exists_s : ∀ t, ∃ s, Stencil P (e t) s) :
    ∃ n q, 0 < n ∧ Cover P e n q := by
  classical
  choose s hs using exists_s
  let G := (turn P).range
  let : Fintype G := Fintype.ofFinite _
  let W (g : G) := whirl P g.val
  let count (c) : ℕ := ∑ t, if c ∈ s t then 1 else 0
  have step (g : G) : ∃ u : T → Finset P.Color, (∀ t, Stencil P (e t) (u t)) ∧
      ∀ c, (∑ t, if c ∈ u t then 1 else 0) = count ((W g).symm c) := by
    rcases g with ⟨_, h, rfl⟩
    let w := whirl P (turn P h)
    obtain ⟨π, hπ⟩ := stable h
    refine ⟨fun t => (s (π.symm t)).map w.toEmbedding, fun t => ?_, fun c => ?_⟩
    · obtain ⟨t, rfl⟩ := π.surjective t
      simp only [Equiv.symm_apply_apply]
      exact (hπ t).symm.trans ((hs t).move h)
    · refine (Fintype.sum_equiv π _ _ (fun t => ?_)).symm
      change (if w.symm c ∈ s t then 1 else 0) = _
      simp
  choose u hu nu using step
  let q j := ∑ g, count ((W g).symm ⟨j, IsAlgClosed.lift⟩)
  let loop := (Fintype.equivFin G).symm
  refine ⟨_, q, Fintype.card_pos, fun i => u (loop i), fun i => hu _, ?_⟩
  rintro ⟨j, i⟩
  let k : E (P.K j) := IsAlgClosed.lift
  obtain ⟨g, hg⟩ := swing P i k
  let z : G := ⟨turn P g, g, rfl⟩
  refine Fintype.sum_equiv (loop.trans (Equiv.mulLeft z)) _ _ (fun a => ?_)
  rw [nu]
  congr 1
  change (⟨j, ((loop a).val j).symm i⟩ : P.Color) =
    Sigma.mk j (((loop a).val j).symm ((turn P g j).symm k))
  rw [← hg, Equiv.symm_apply_apply]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Splinter
