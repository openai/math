module

public import OAI.AlgebraicGeometry.ZilberPink.Jet.Diff.Slicing

/-!
# ReturnEstimates-dimensional visible part of a transverse flag

Applies the abstract differential-operator result to a pair of flat
connections and the trivial connection.
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Jet.Op
open Module

variable {F W Y : Type*} [Field F] [CharZero F]
    [AddCommGroup W] [Module F W] [AddCommGroup Y] [Module F Y]

/-- A flat connection. See OperatorSystem. -/
abbrev JetAction (F U : Type*) [Field F] [CharZero F] [AddCommGroup U] [Module F U] :=
  OperatorSystem F (End ℤ U)

theorem JetAction.scalar_apply (p : JetAction F W) (D) (b : F) (x : W) :
    p.X D (b • x) - b • p.X D x = D b • x :=
  LinearMap.congr_fun (p.scalar b D) x

def JetAction.write (p : JetAction F W) (x : W) : Dir F →ₗ[F] W :=
  p.X.flip x

/-- The block with a z-slot, a list of coefficient slots and a list of y-slots. -/
abbrev JetFlag (I F W Y : Type*) := (I → F) × W × (I → Y)

variable {I : Type*}

def deriv (p : JetAction F W) (q : JetAction F Y) (D : Dir F) (x : JetFlag I F W Y) :
    JetFlag I F W Y :=
  (fun i => D (x.1 i), p.X D x.2.1, fun i => q.X D (x.2.2 i))

/-- For a coefficient tuple b, display z and b⊗y. -/
def dot (b : I → F) (z : W) (y : Y) : JetFlag I F W Y := (b,z,fun i => b i • y)

private def jetImage (F : Type*) [Field F] [CharZero F] : JetAction F F where
  X := {
    toFun D := D.toLinearMap.restrictScalars ℤ
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  scalar b D := by
    ext x
    change D (b * x) - b * D x = D b * x
    rw [D.leibniz, smul_eq_mul, smul_eq_mul, add_sub_cancel_left, mul_comm]
  flat _ _ := rfl

private def joint {R S : Type*} [Ring R] [Module F R] [IsScalarTower F R R]
    [Ring S] [Module F S] [IsScalarTower F S S]
    (p : OperatorSystem F R) (q : OperatorSystem F S) : OperatorSystem F (R × S) where
  X := p.X.prod q.X
  scalar b D := Prod.ext (p.scalar b D) (q.scalar b D)
  flat D E := Prod.ext (p.flat D E) (q.flat D E)

local notation "R" => End ℤ F × End ℤ W × End ℤ Y

private def trio (p : JetAction F W) (q : JetAction F Y) : OperatorSystem F R :=
  joint (jetImage F) (joint p q)

private def margin (y : Y) (b : F) : R →ₗ[F] Y where
  toFun T := T.2.2 (b • y) - T.1 b • y
  map_add' S T := by simp [add_smul, add_sub_add_comm]
  map_smul' c T := by simp [smul_sub, smul_smul]

private def window (y : Y) : Submodule F R :=
  ⨅ b, (margin y b).ker

omit [CharZero F] in
private theorem window_mem {y : Y} {T : R} :
    T ∈ window y ↔ ∀ b : F, T.2.2 (b • y) = T.1 b • y := by
  simp only [window, Submodule.mem_iInf, LinearMap.mem_ker]
  exact forall_congr' fun _ => sub_eq_zero

omit [CharZero F] in
private theorem window_stamp (y : Y) : OperatorSystem.Stamp (window y : Submodule F R) where
  one := window_mem.mpr fun _ => rfl
  mul {S T} hs ht := window_mem.mpr fun b => by
    change S.2.2 (T.2.2 _) = S.1 (T.1 _) • y
    rw [window_mem.mp ht, window_mem.mp hs]

variable (p : JetAction F W) (q : JetAction F Y)

private theorem tangent_eq (y : Y) :
    (trio p q).tangent (window y) = (JetAction.write q y).ker := by
  ext D
  change (trio p q).X D ∈ window y ↔ q.X D y = 0
  rw [window_mem]
  change (∀ b : F, q.X D (b • y) = D b • y) ↔ _
  constructor
  · intro h
    simpa using h 1
  · intro h b
    simpa [h] using JetAction.scalar_apply q D b y

private def eval (z : W) : R →ₗ[F] W :=
  ((LinearMap.fst F _ _).comp (LinearMap.snd F _ _)).flip z

private def bind (b : I → F) (z : W) (y : Y) : R →ₗ[F] JetFlag I F W Y where
  toFun T := (fun i => T.1 (b i), T.2.1 z, fun i => T.2.2 (b i • y))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable [FiniteDimensional F (Dir F)]

/-- Take a z-vector in one connection and a y-vector in another.
Given an order bound n, and sufficiently many exists_legendre slots,
there is a transverse increasing filtration on the page with:

* step 0 contains a displayed z: a coefficient list b, the z-vector
  and the list b⊗y;
* the z-slot vectors displayable (with any coefficients) by step n
  span dimension at most (n+1)^d.

Here d is the rank on ker ∇y of an allowed test σ; σ must determine
∇z (kernel inclusion). In particular one may take σ = ∇z itself;
applications may use a smaller-slot test underlying z. -/
theorem visible (z : W) (y : Y) {A : Type*} [AddCommGroup A] [Module F A]
    (σ : Dir F →ₗ[F] A)
    (hs : ∀ D, σ D = 0 → p.X D z = 0) (n : ℕ) :
    ∃ k, ∀ (J : Type*) [Fintype J], k ≤ Fintype.card J →
      ∃ g : ℕ → Submodule F (JetFlag J F W Y),
        Monotone g ∧
        (∀ m D, ∀ x ∈ g m, deriv p q D x ∈ g (m+1)) ∧
        (∃ b, dot b z y ∈ g 0) ∧
        ∃ small : Submodule F W, FiniteDimensional F small ∧
          finrank F small ≤ (n+1) ^ finrank F ((JetAction.write q y).ker.map σ) ∧
          ∀ b w, dot b w y ∈ g n → w ∈ small := by
  classical
  let t := trio p q
  have := t.finite n
  let m b := ((margin y b).comp (t.orderSpan n).subtype).ker
  obtain ⟨s,h⟩ := OperatorSystem.cutout m
  refine ⟨Fintype.card s, fun J _ hJ => ?_⟩
  obtain ⟨i⟩ := Function.Embedding.nonempty_of_card_le hJ
  let b := Function.extend i Subtype.val (fun _ => 0)
  refine ⟨fun l => (t.orderSpan l).map (bind b z y),
    fun _ _ h => Submodule.map_mono (t.orderSpan_mono h), ?_,
    ⟨b,1,t.one _,rfl⟩,
    (window y ⊓ t.orderSpan n).map (eval z), ?_, ?_, ?_⟩
  · rintro l D _ ⟨T,hT,rfl⟩
    exact ⟨_,t.left D hT,rfl⟩
  · have := (t.weight (window_stamp y) n).1
    infer_instance
  · rw [← tangent_eq p]
    apply t.payload _ (window_stamp y) σ
    intro D hD S
    change S.2.1 (p.X D z) = 0
    rw [hs D hD, map_zero]
  · rintro a w ⟨T,hT,r⟩
    refine ⟨T, ⟨?_,hT⟩, congrArg (fun x => x.2.1) r⟩
    have e (j) : T ∈ (margin y (b j)).ker := by
      show T.2.2 (b j • y) - T.1 (b j) • y = 0
      have e : T.1 (b j) = a j := congrArg (fun x => x.1 j) r
      rw [e, sub_eq_zero]
      exact congrArg (fun x => x.2.2 j) r
    have u : (⟨T,hT⟩ : t.orderSpan n) ∈ ⨅ c ∈ s, m c := by
      simp only [Submodule.mem_iInf]
      intro c hc
      show T ∈ (margin y c).ker
      have be : b (i ⟨c,hc⟩) = c := i.injective.extend_apply _ _ _
      rw [← be]
      exact e _
    exact (Submodule.mem_iInf _).mpr fun c => (Submodule.mem_iInf _).mp (h u) c

end OAI.AlgebraicGeometry.ZilberPink.Jet.Op
