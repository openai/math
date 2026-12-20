module

public import OAI.NumberTheory.BSD.RADCOM.EC.AG.Split
import Mathlib.RingTheory.LocalRing.ResidueField.Basic

/-! # Exact sequences of bundles, and duality -/

@[expose] public section
set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.AG

open CategoryTheory

variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
variable {X Y Z : Space A}

open Space

variable {m n p q : Type}

open scoped Matrix

namespace Grid

variable {ι : Type} {R : ι → LR A} {S : LR A} (g : Grid R S)

lemma mat_transpose (M : ∀ i, Matrix m n (R i)) :
    g.mat (fun i => (M i)ᵀ) = (g.mat M)ᵀ := rfl

variable [Fintype m] [DecidableEq m] {M : ∀ i, Matrix m m (R i)}

lemma mat_inv_mul (h : ∀ i, IsUnit (M i)) :
    g.mat (fun i => (M i)⁻¹) * g.mat M = 1 := by
  simp_rw [← mat_mul, Mat.inv_mul (h _), mat_one]

lemma mat_unit (h : ∀ i, IsUnit (M i)) : IsUnit (g.mat M) :=
  Mat.SplitMono.unit ⟨_, mat_inv_mul g h⟩

lemma mat_inv (h : ∀ i, IsUnit (M i)) :
    g.mat (fun i => (M i)⁻¹) = (g.mat M)⁻¹ :=
  (Matrix.inv_eq_left_inv (mat_inv_mul g h)).symm

end Grid

variable [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
variable [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q]

namespace Mat

variable {R : Type*} [CommRing R] {M : Matrix m m R}

lemma unit_inv (h : IsUnit M) : IsUnit M⁻¹ := SplitMono.unit ⟨_,mul_inv h⟩

lemma unit_transpose (h : IsUnit M) : IsUnit Mᵀ := (SplitMono.of_unit h).transpose.unit

end Mat

namespace Bundle

variable (V : Bundle X m) (W : Bundle X n)

def dual : Bundle X m :=
  mkFast (fun t => (V.act t)⁻¹ᵀ)
    (fun t => Mat.unit_transpose (Mat.unit_inv (V.unit t)))
    (fun _ _ _ => by dsimp only; rw [V.proj, inv_one, Matrix.transpose_one])
    (fun _ _ _ => by dsimp only; rw [V.comp, Matrix.mul_inv_rev, Matrix.transpose_mul,
      Grid.mat_transpose, Grid.mat_inv _ (fun _ => V.unit _)])

lemma dual_act {S} (t : X.Test S) : V.dual.act t = (V.act t)⁻¹ᵀ := rfl

lemma pull_dual (u : Y ⟶ X) : V.dual.pull u = (V.pull u).dual := rfl

lemma base_dual (φ : A →+* B) : V.dual.base φ = (V.base φ).dual := rfl

lemma dual_free : (free X m).dual = free X m := by
  apply ext; intros; rw [dual_act, free_act, inv_one, Matrix.transpose_one]

lemma dual_dual : V.dual.dual = V := by
  apply ext
  intro S t
  rw [dual_act, dual_act, ← Matrix.transpose_nonsing_inv, Matrix.transpose_transpose]
  exact Matrix.inv_eq_left_inv (Mat.mul_inv (V.unit t))

lemma dual_twist (L : Line X) : (V.twist L).dual = V.dual.twist (-L) := by
  apply ext
  intro S t
  rw [dual_act, twist_act, twist_act, dual_act]
  have e : ((-L).act t).val * (L.act t).val = 1 := (L.act t).inv_val
  have k : (((-L).act t).val • (V.act t)⁻¹) * ((L.act t).val • V.act t) = 1 := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, e, one_smul, Mat.inv_mul (V.unit t)]
  rw [Matrix.inv_eq_left_inv k, Matrix.transpose_smul]

lemma _root_.OAI.NumberTheory.BSD.RADCOM.AG.Line.dual_bundle (L : Line X) : L.bundle.dual = (-L).bundle := by
  rw [← Line.free_twist, dual_twist, dual_free, Line.free_twist]

variable {V W} {f : Matrix n m X.Fn}

lemma mem_hom_inv : f ∈ V.hom W ↔
    ∀ ⦃S⦄ (t : X.Test S), (W.act t)⁻¹ * f.map t.tgt = f.map t.src * (V.act t)⁻¹ := by
  constructor
  · intro h S t
    apply Mat.cancel_right (V.unit t)
    rw [Matrix.mul_assoc, h t, ← Matrix.mul_assoc, Mat.inv_mul (W.unit t), Matrix.one_mul,
      Matrix.mul_assoc, Mat.inv_mul (V.unit t), Matrix.mul_one]
  · intro h S t
    apply Mat.cancel_left (Mat.unit_inv (W.unit t))
    rw [← Matrix.mul_assoc, h t, Matrix.mul_assoc, Mat.inv_mul (V.unit t), Matrix.mul_one,
      ← Matrix.mul_assoc, Mat.inv_mul (W.unit t), Matrix.one_mul]

lemma dual_mem (h : f ∈ V.hom W) : fᵀ ∈ W.dual.hom V.dual := by
  intro S t
  change (f.map t.tgt)ᵀ * _ = _ * (f.map t.src)ᵀ
  rw [dual_act, dual_act, ← Matrix.transpose_mul, mem_hom_inv.mp h t, Matrix.transpose_mul]

lemma mem_dual {d : Matrix m n X.Fn} :
    d ∈ W.dual.hom V.dual ↔ dᵀ ∈ V.hom W := by
  refine ⟨fun h => ?_, fun h => dual_mem h⟩
  simpa only [dual_dual] using dual_mem h

def dualEquiv (V : Bundle X m) (W : Bundle X n) :
    V.hom W ≃ₗ[X.Reg] W.dual.hom V.dual where
  toFun d := ⟨d.valᵀ, dual_mem d.property⟩
  invFun d := ⟨d.valᵀ, mem_dual.mp d.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma Frame.dual {e : Matrix m m X.Fn} (h : V.Frame e) : V.dual.Frame e⁻¹ᵀ where
  mem := by simpa only [dual_free] using dual_mem h.inv_mem
  unit := Mat.unit_transpose (Mat.unit_inv h.unit)

variable {P : Bundle X p} {Q : Bundle X q} {g : Matrix p n X.Fn}

lemma mem_of_mono (hg : g ∈ W.hom P) (i : Mat.SplitMono g)
    (h : g*f ∈ V.hom P) : f ∈ V.hom W := by
  intro S t
  apply (i.map t.tgt).cancel
  rw [← Matrix.mul_assoc, ← Matrix.map_mul, h t, Matrix.map_mul, ← Matrix.mul_assoc,
    ← hg t, Matrix.mul_assoc]

lemma mem_of_epi (hf : f ∈ V.hom W) (e : Mat.SplitEpi f)
    (h : g*f ∈ V.hom P) : g ∈ W.hom P := by
  intro S t
  apply (e.map t.src).cancel
  rw [Matrix.mul_assoc, ← hf t, ← Matrix.mul_assoc, ← Matrix.map_mul, h t, Matrix.map_mul,
    ← Matrix.mul_assoc]

lemma lift (hf : f ∈ V.hom W) (h : Mat.Split f g) {a : Matrix n q X.Fn}
    (ha : a ∈ Q.hom W) (z : g*a=0) : ∃ b ∈ Q.hom V, f*b=a := by
  obtain ⟨b,rfl⟩ := h.lift z
  exact ⟨_, mem_of_mono hf h.mono ha, rfl⟩

lemma desc (hg : g ∈ W.hom P) (h : Mat.Split f g) {a : Matrix q n X.Fn}
    (ha : a ∈ W.hom Q) (z : a*f=0) : ∃ b ∈ P.hom Q, b*g=a := by
  obtain ⟨b,rfl⟩ := h.desc z
  exact ⟨_, mem_of_epi hg h.epi ha, rfl⟩

lemma Γmap_injective (hf : f ∈ V.hom W) (h : Mat.SplitMono f) :
    Function.Injective (Γmap hf) :=
  fun _ _ e => Subtype.ext (h.cancel (congrArg Subtype.val e))

lemma Γmap_exact (hf : f ∈ V.hom W) (hg : g ∈ W.hom P) (h : Mat.Split f g) :
    Function.Exact (Γmap hf) (Γmap hg) := by
  intro s
  constructor
  · intro e
    obtain ⟨t,ht,k⟩ := lift hf h s.property (congrArg Subtype.val e)
    exact ⟨⟨t,ht⟩, Subtype.ext k⟩
  · rintro ⟨s,rfl⟩
    apply Subtype.ext
    rw [Γmap_val, Γmap_val, ← Matrix.mul_assoc, h.zero,
      Matrix.zero_mul]
    rfl

/-- To construct a subbundle of a given bundle, it suffices that its raw
columns be carried into their span on each test. -/
lemma exists_subbundle (h : Mat.SplitMono f)
    (k : ∀ {S} (t : X.Test S), ∃ a : Matrix m m S, f.map t.tgt * a = W.act t * f.map t.src) :
    ∃ V : Bundle X m, f ∈ V.hom W := by
  choose a e using @k
  refine ⟨mkFast @a ?_ ?_ ?_, fun _ t => e t⟩
  · intro S t
    apply Mat.SplitMono.unit
    apply Mat.SplitMono.of_mul (g := f.map t.tgt)
    rw [e]
    exact (Mat.SplitMono.of_unit (W.unit t)).mul (h.map _)
  · intro ι R i x
    let t : X.Test (R i) := ⟨.proj R i,x⟩
    apply (h.map t.tgt).cancel
    rw [e t, show W.act t = 1 from W.proj .., Matrix.one_mul, Matrix.mul_one]
    change _ = f.map (Fn.eval (X.map _ _))
    rw [Space.map_proj]
    rfl
  · intro ι κ R S T u v x
    let s : ∀ j, X.Test (S j) := fun j => ⟨u j,x⟩
    let t : X.Test T := ⟨v, fun j => X.map (u j) x⟩
    let b : X.Test T := ⟨.thenMap u v,x⟩
    apply (h.map b.tgt).cancel
    have tg : f.map b.tgt = f.map t.tgt := congrArg (fun y => f.map (Fn.eval y))
      (X.map_thenMap u v x)
    have wa : W.act b = W.act t * v.mat (fun j => W.act (s j)) := W.comp u v x
    change f.map b.tgt * a b = f.map b.tgt * (a t * v.mat (fun j => a (s j)))
    rw [e b, tg, ← Matrix.mul_assoc, e t, wa, Matrix.mul_assoc, Matrix.mul_assoc]
    change W.act t * (v.mat _ * v.mat (fun j => f.map (s j).src)) =
      W.act t * (v.mat (fun j => f.map (s j).tgt) * v.mat _)
    simp_rw [← Grid.mat_mul, e]

lemma exists_src_ker (hg : g ∈ W.hom P) (h : Mat.Split f g) :
    ∃ V : Bundle X m, f ∈ V.hom W := by
  apply exists_subbundle h.mono
  intro S t
  apply (h.map t.tgt).lift
  rw [← Matrix.mul_assoc, hg t, Matrix.mul_assoc, (h.map t.src).zero, Matrix.mul_zero]

lemma exists_ker (hg : g ∈ W.hom P) (e : Mat.SplitEpi g) :
    ∃ (k : ℕ) (U : Bundle X (Fin k)), ∃ i ∈ U.hom W, Mat.Split i g := by
  obtain ⟨i,h⟩ := e.ker_fn
  obtain ⟨U,hi⟩ := exists_src_ker hg h
  exact ⟨_,U,i,hi,h⟩

lemma exists_tgt_coker (hf : f ∈ V.hom W) (h : Mat.Split f g) :
    ∃ P : Bundle X p, g ∈ W.hom P := by
  obtain ⟨U,hu⟩ := exists_src_ker (dual_mem hf) h.transpose
  have k := dual_mem hu
  rw [dual_dual, Matrix.transpose_transpose] at k
  exact ⟨_,k⟩

lemma exists_coker (hf : f ∈ V.hom W) (m' : Mat.SplitMono f) :
    ∃ (k : ℕ) (U : Bundle X (Fin k)), ∃ p ∈ W.hom U, Mat.Split f p := by
  obtain ⟨i,h⟩ := m'.transpose.ker_fn
  obtain ⟨U,hi⟩ := exists_tgt_coker hf h.transpose
  exact ⟨_,U,_,hi,h.transpose⟩

lemma mapOne_hom (h : f ∈ V.hom W) {R S : LR A} (φ : R →ₐ[A] S) (x : X R) :
    f.map (Fn.eval (X.mapOne φ x)) * V.act (.one φ x) =
      W.act (.one φ x) * (f.map (Fn.eval x)).map φ := h (.one φ x)

lemma splitEpi_mapOne (h : f ∈ V.hom W) {R S : LR A} (φ : R →ₐ[A] S) (x : X R) :
    Mat.SplitEpi (f.map (Fn.eval (X.mapOne φ x))) ↔
      Mat.SplitEpi ((f.map (Fn.eval x)).map φ) := by
  have e := mapOne_hom h φ x
  constructor
  · intro k
    have a := k.mul (Mat.SplitEpi.of_unit (V.unit (.one φ x)))
    rw [e] at a
    have b := (Mat.SplitEpi.of_unit (Mat.unit_inv (W.unit (.one φ x)))).mul a
    rwa [← Matrix.mul_assoc, Mat.inv_mul (W.unit _), Matrix.one_mul] at b
  · intro k
    have a := (Mat.SplitEpi.of_unit (W.unit (.one φ x))).mul k
    rw [← e] at a
    exact a.of_mul

lemma splitMono_mapOne (h : f ∈ V.hom W) {R S : LR A} (φ : R →ₐ[A] S) (x : X R) :
    Mat.SplitMono (f.map (Fn.eval (X.mapOne φ x))) ↔
      Mat.SplitMono ((f.map (Fn.eval x)).map φ) := by
  have e := splitEpi_mapOne (dual_mem h) φ x
  exact ⟨fun k => (e.mp k.transpose).transpose, fun k => (e.mpr k.transpose).transpose⟩

open IsLocalRing in
lemma splitEpi_of_field (h : f ∈ V.hom W)
    (k : ∀ (K : Type) [Field K] [Algebra A K] (x : X (.of A K)),
      Mat.SplitEpi (f.map (Fn.eval x))) : Mat.SplitEpi f := by
  rw [Mat.splitEpi_fn]
  intro R x
  apply Mat.SplitEpi.of_local_map (residue R) residue_surjective
  let φ : R →ₐ[A] LR.of A (ResidueField R) := IsScalarTower.toAlgHom A R (ResidueField R)
  exact (splitEpi_mapOne h φ x).mp (k _ _)

lemma splitMono_of_field (h : f ∈ V.hom W)
    (k : ∀ (K : Type) [Field K] [Algebra A K] (x : X (.of A K)),
      Mat.SplitMono (f.map (Fn.eval x))) : Mat.SplitMono f :=
  (splitEpi_of_field (dual_mem h) (fun _ _ _ x => (k _ x).transpose)).transpose

end Bundle

end OAI.NumberTheory.BSD.RADCOM.AG
