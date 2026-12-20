module
public import OAI.NumberTheory.BSD.C12.Amp.Growth
public import OAI.NumberTheory.BSD.C12.Amp.VB
import OAI.NumberTheory.BSD.AG.VB.Subquot

/-!
# Rank formula from amplification

An embedding into L^n gives a finite bijective cover by maps into
L^{rank}, by projecting onto full-size minors.
Under HasLines a direct-sum-additive invariant monotone on both
injections and surjections must therefore be a multiple of rank.

Monotonicity on injections suffices if we also have subadditivity
on exact sequences and boundedness on cofinal lines. Indeed
taking the difference from a sufficiently large multiple of rank
gives a superadditive nonnegative invariant.
-/

@[expose] public section

namespace OAI.NumberTheory.BSD.AG.VB

open Function Module

variable {X : Space} {V W : VB X} {v : VB X → ℝ}
variable {J : Type} [Fintype J] [DecidableEq J] {L : Line X}

/-- Finite family covering by fiberwise bijections. -/
def Covers (V W : VB X) : Prop :=
  ∃ (I : Type) (_ : Finite I) (f : I → (V ⟶ᵥ W)),
    ∀ p, ∃ i, Bijective ((f i).fiber p)

theorem Covers.of_iso (e : V ≃ᵥ W) : Covers V W :=
  ⟨Unit, inferInstance, fun _ => e.hom, fun p => ⟨(), e.bij p⟩⟩

theorem InjGrowth.covers (h : InjGrowth v) (h' : Covers V W) : v V ≤ v W := by
  obtain ⟨I, fin, f, hf⟩ := h'
  exact h.cover f (fun p => (hf p).imp fun _ => And.left)

theorem SurjGrowth.covers (h : SurjGrowth v) (h' : Covers V W) : v W ≤ v V := by
  obtain ⟨I, fin, f, hf⟩ := h'
  exact h.cover f (fun p => (hf p).imp fun _ => And.right)

theorem Hom.Inj.covers_line
    {f : V ⟶ᵥ VB.pi (fun _ : J => L.vb)}
    (h : f.Inj) :
    Covers V (VB.pi (fun _ : V.ι => L.vb)) := by
  let B := VB.pi (fun _ : J => L.vb)
  let C := VB.pi (fun _ : V.ι => L.vb)
  let g (a : V.ι → B.ι) : V ⟶ᵥ C :=
    Hom.pi fun i => (proj _ (a i).1).comp f
  refine ⟨_, inferInstance, g, ?_⟩
  intro p
  let b (U : VB X) := Pi.basisFun p.R U.ι
  obtain ⟨a,ha⟩ := (splitInj_iff_minor _ (b V) (b B)).mp (h.split p)
  refine ⟨a, SplitInj.bijective ?_ ?_⟩
  · apply (splitInj_iff_minor _ (b V) (b C)).mpr
    let i : V.ι → C.ι := fun t => ⟨t,()⟩
    have he :
        (LinearMap.toMatrix (b V) (b C) ((g a).fiber p)).submatrix i id =
        (LinearMap.toMatrix (b V) (b B) (f.fiber p)).submatrix a id := by
      ext j k
      simp [LinearMap.toMatrix_apply, b]
      rfl
    exact ⟨i, by rw [he]; exact ha⟩
  · rw [finrank_fiber, finrank_fiber]
    simp
    exact le_refl V.rank

theorem InjGrowth.le_rank (h : InjGrowth v)
    {f : V ⟶ᵥ VB.pi (fun _ : J => L.vb)} (hf : f.Inj) :
    v V ≤ V.rank * v L.vb :=
  (h.covers hf.covers_line).trans_eq (h.copies _)

theorem SurjGrowth.rank_le (h : SurjGrowth v)
    {f : V ⟶ᵥ VB.pi (fun _ : J => L.vb)} (hf : f.Inj) :
    V.rank * v L.vb ≤ v V :=
  (h.copies _).symm.trans_le (h.covers hf.covers_line)

theorem growth_rank (hi : InjGrowth v) (hs : SurjGrowth v)
    (hX : X.HasLines) (V : VB X) :
    v V = V.rank * v (0 : Line X).vb := by
  obtain ⟨M, n, f, hf⟩ := hX (V.prod (0 : Line X).vb)
  have h₁ := hf.comp (inj_inl _ _)
  have h₂ := hf.comp (inj_inr _ _)
  rw [le_antisymm (hi.le_rank h₁) (hs.rank_le h₁),
    le_antisymm (hi.le_rank h₂) (hs.rank_le h₂)]
  simp

theorem growth_rank_of_super
    (hX : X.HasLines) (h0 : ∀ V, 0 ≤ v V)
    (hp : ∀ V W, v (prod V W) = v V + v W)
    (hs : ∀ {V W Z : VB X} {f : V ⟶ᵥ W} {g : W ⟶ᵥ Z},
      SES f g → v V + v Z ≤ v W)
    (V : VB X) :
    v V = V.rank * v (0 : Line X).vb := by
  refine growth_rank ⟨hp, ?_⟩ ⟨hp, ?_⟩ hX V
  · intro V W f hf
    obtain ⟨Z,g,h⟩ := hf.coker
    exact (le_add_of_nonneg_right (h0 Z)).trans (hs h)
  · intro W Z g hg
    obtain ⟨V,f,h⟩ := hg.ker
    exact (le_add_of_nonneg_left (h0 V)).trans (hs h)

theorem growth_rank_of_ses
    (hX : X.HasLines) (h0 : ∀ V, 0 ≤ v V)
    (hs : ∀ {V W Z : VB X} {f : V ⟶ᵥ W} {g : W ⟶ᵥ Z},
      SES f g → v W = v V + v Z)
    (V : VB X) :
    v V = V.rank * v (0 : Line X).vb :=
  growth_rank_of_super hX h0 (fun U Z => hs (ses_inl_snd U Z))
    (fun h => (hs h).ge) V

theorem InjGrowth.isZero (h : InjGrowth v) (h' : V.IsZero) : v V = 0 :=
  growth_zero h.prod h.iso h'

/-- Boundedness on cofinal lines yields rank. -/
theorem InjGrowth.rank_of_bounded (hi : InjGrowth v)
    (hs : ∀ {V W Z : VB X} {f : V ⟶ᵥ W} {g : W ⟶ᵥ Z},
      SES f g → v W ≤ v V + v Z)
    {c : ℝ} (hb : ∀ V : VB X, ∃ (L : Line X) (n : ℕ)
      (f : V ⟶ᵥ VB.pi (fun _ : Fin n => L.vb)), f.Inj ∧ v L.vb ≤ c)
    (V : VB X) :
    v V = V.rank * v (0 : Line X).vb := by
  cases isEmpty_or_nonempty (Point X)
  · have h (W : VB X) : v W = 0 := hi.isZero (fun p => isEmptyElim p)
    rw [h, h, mul_zero]
  have hX : X.HasLines := by
    intro W
    obtain ⟨L,n,f,hf,-⟩ := hb W
    exact ⟨L,n,f,hf⟩
  let w (W : VB X) : ℝ := W.rank * c - v W
  have h0 (W) : 0 ≤ w W := by
    obtain ⟨L,n,f,hf,hL⟩ := hb W
    exact sub_nonneg.mpr ((hi.le_rank hf).trans
      (mul_le_mul_of_nonneg_left hL (Nat.cast_nonneg _)))
  have hr : w V = V.rank * w (0 : Line X).vb := by
    refine growth_rank_of_super hX h0 ?_ ?_ V
    · intro A B
      unfold w
      rw [rank_prod, hi.prod, Nat.cast_add]
      ring
    · intro A B D f g h
      unfold w
      rw [h.rank_eq (Classical.arbitrary _), Nat.cast_add]
      linarith [hs h]
  simp [w] at hr
  linarith

end OAI.NumberTheory.BSD.AG.VB
