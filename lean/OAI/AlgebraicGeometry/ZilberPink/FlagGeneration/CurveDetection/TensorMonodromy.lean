module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.Irreducibility
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.VerticalMonodromy

/-!
# Tensor products of monodromy representations

Cf release PeriodBounds MarkedSystems Polarizations joint_construction/full, especially GeneratesByMonodromy and Spectrum;
the tensor spanning and dual proofs adapt Spectrum (including code).
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Matrix

open Groups
open scoped Kronecker

variable {T H : Hall}
  {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
  {V : ArithmeticSystem 2 T n} {W : ArithmeticSystem 2 T m}
  {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

def MonodromySpan (f : C(T.Pt,X)) (V : ArithmeticSystem 2 T n) (x : T.Mark) : Prop :=
  ∃ R : Path (f (T.loc x)) (f (T.loc x)) → Matrix n n ℂ,
    Submodule.span ℂ (Set.range R) = ⊤ ∧
    ∀ (q : Path (T.loc x) (T.loc x)) p,
      (q.map f.continuous).Homotopic p → loopMatrix V x q = R p

variable {f : C(T.Pt,X)} {g : C(T.Pt,Y)}

lemma verticalSpan_of_response {b : Hom T H}
    (r : ∀ x, MonodromySpan f V x)
    (h : ∀ x (p : Path (f x) (f x)), ∃ q : Path x x,
      FixedBase b.pt q ∧ (q.map f.continuous).Homotopic p) :
    FullVerticalSpan b V := by
  intro x
  obtain ⟨R,t,s⟩ := r x
  refine top_unique (t.ge.trans (Submodule.span_mono ?_))
  rintro _ ⟨p,rfl⟩
  obtain ⟨q,q₁,q₂⟩ := h _ p
  exact ⟨q,q₁,s q p q₂⟩

local notation "η" => algebraMap ℚ ℂ

lemma Rich.response {W : ArithmeticSystem 2 H n} (h : Rich W) (p : Pass T H) (x) :
    MonodromySpan p.pt (W.pull p) x := by
  let y := p.lift x
  have e := p.loc_lift x
  refine ⟨fun q => loopMatrix W y (q.cast e e), ?_, ?_⟩
  · rw [rich_betti_iff W y] at h
    refine top_unique (h.ge.trans (Submodule.span_mono ?_))
    rintro _ ⟨q,rfl⟩
    induction q with
    | mk q =>
      refine ⟨q.cast e.symm e.symm, ?_⟩
      unfold loopMatrix
      rfl
  · intro q g hg
    unfold loopMatrix
    congr 2
    apply W.pull_betti
    rw [← Path.Homotopic.Quotient.mk_map,
      Path.Homotopic.Quotient.eq.mpr hg, Path.Homotopic.Quotient.mk_cast]
    exact (Path.Homotopic.Quotient.cast_heq ..).symm

lemma Rich.dual (h : Rich V) : Rich V.dual := by
  rw [rich_betti_iff _ T.zero] at *
  let S := Submodule.span ℂ (Set.range fun p => (V.dual.betti T.zero T.zero p).val.map η)
  have t : ⊤ ≤ S.comap (transposeLinearEquiv _ _ ℂ _).toLinearMap := by
    rw [← h,Submodule.span_le]
    rintro _ ⟨p,rfl⟩
    change _ ∈ S
    refine Submodule.subset_span ⟨p.symm,?_⟩
    dsimp only
    rw [V.dual_betti,V.betti_symm,glDual_val,inv_inv]
    rfl
  apply top_unique
  rintro A -
  rw [← transpose_transpose A]
  exact t (Submodule.mem_top (x := Aᵀ))

lemma kron_full {α β : Type} {a : α → Matrix n n ℂ} {b : β → Matrix m m ℂ}
    (h : Submodule.span ℂ (Set.range a) = ⊤)
    (k : Submodule.span ℂ (Set.range b) = ⊤)
    (S : Submodule ℂ (Matrix (n×m) (n×m) ℂ))
    (mem : ∀ i j, a i ⊗ₖ b j ∈ S) : S = ⊤ := by
  have all (A : Matrix n n ℂ) (B : Matrix m m ℂ) : A ⊗ₖ B ∈ S := by
    change A ∈ S.comap ((kroneckerBilinear (R := ℂ)).flip B)
    refine (h.ge.trans (Submodule.span_le.mpr ?_)) Submodule.mem_top
    rintro _ ⟨i,rfl⟩
    change B ∈ S.comap ((kroneckerBilinear (R := ℂ)) (a i))
    refine (k.ge.trans (Submodule.span_le.mpr ?_)) Submodule.mem_top
    rintro _ ⟨j,rfl⟩
    exact mem i j
  apply top_unique
  rintro A -
  refine Matrix.induction_on' A S.zero_mem (fun _ _ => S.add_mem) ?_
  rintro ⟨i,j⟩ ⟨k,t⟩ z
  rw [← mul_one z, ← single_kronecker_single]
  exact all _ _

lemma loopMatrix_tensor (x q) :
    loopMatrix (V.tensor W) x q = loopMatrix V x q ⊗ₖ loopMatrix W x q := by
  unfold loopMatrix
  rw [V.tensor_betti,glTens_val]
  ext i j; exact map_mul η _ _

lemma MonodromySpan.tensor {x} (h : MonodromySpan f V x) (k : MonodromySpan g W x) :
    MonodromySpan (f.prodMk g) (V.tensor W) x := by
  obtain ⟨R,t,s⟩ := h
  obtain ⟨P,u,r⟩ := k
  refine ⟨fun q => R (q.map continuous_fst) ⊗ₖ P (q.map continuous_snd),
    kron_full t u _ (fun a b => Submodule.subset_span ⟨a.prod b,rfl⟩), ?_⟩
  intro q a e
  rw [loopMatrix_tensor, s q _ (e.map ⟨_, continuous_fst⟩), r q _ (e.map ⟨_,continuous_snd⟩)]
