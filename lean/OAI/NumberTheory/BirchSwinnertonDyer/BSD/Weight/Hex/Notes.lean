module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DGPair
public import Mathlib.LinearAlgebra.Eigenspace.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.BC.BC
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.TensorProduct.Finite

/-!
# Linear algebra for tracking eigenvalues by degree

`Tone f z` means z is an eigenvalue of f after base change.
`Note hf i z` is the same in degree i.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Weight.Hex

open TensorProduct Function Module
open BSD.Plate

variable {k L : Type} [Field k] [Field L] [Algebra k L]
variable {U V W : Type} [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W]

def Tone (s : End k U) (z : L) : Prop :=
  End.HasEigenvalue (s.baseChange L) z

namespace Tone

variable {s : End k U} {t : End k V} {r : End k W} {z : L}

lemma iff : Tone s z ↔ ∃ x, s.baseChange L x = z • x ∧ x ≠ 0 := by
  rw [Tone, End.hasEigenvalue_iff, Submodule.ne_bot_iff]
  simp_rw [End.mem_eigenspace_iff]

lemma ne_zero (h : Tone s z) (inj : Injective s) : z ≠ 0 := by
  rintro rfl
  obtain ⟨x,hx,nx⟩ := iff.mp h
  exact nx (((BC.injective_bc L).mpr inj) (by rw [hx, zero_smul, map_zero]))

lemma eq_one (h : Tone s z) (e : ∀ x, s x = x) : z = 1 := by
  obtain ⟨x,hx,nx⟩ := iff.mp h
  have hs : s = LinearMap.id := LinearMap.ext e
  rw [hs, LinearMap.baseChange_id, LinearMap.id_apply] at hx
  exact smul_left_injective L nx (hx.symm.trans (one_smul L x).symm)

private lemma heard_aux {x : L ⊗[k] U} (hx : s.baseChange L x = z • x)
    (a : k) (f : U →ₗ[k] V) (comm : ∀ x, t (f x) = a • f (s x))
    (ne : f.baseChange L x ≠ 0) :
    Tone t (algebraMap k L a * z) := by
  apply iff.mpr
  refine ⟨_, ?_, ne⟩
  have e : t ∘ₗ f = a • (f ∘ₗ s) := LinearMap.ext comm
  rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, e, LinearMap.baseChange_smul,
    LinearMap.smul_apply, LinearMap.baseChange_comp, LinearMap.comp_apply, hx,
    map_smul, mul_smul, algebraMap_smul]

/-- Some nonzero coefficient of the eigenvector detects maps the eigenvalue follows. -/
lemma heard (h : Tone s z) :
    ∃ x : U, x ≠ 0 ∧ ∀ {V : Type} [AddCommGroup V] [Module k V] {t : End k V}
      (f : U →ₗ[k] V), (∀ x, t (f x) = f (s x)) → f x ≠ 0 → Tone t z := by
  obtain ⟨x,hx,nx⟩ := iff.mp h
  obtain ⟨j,hj⟩ := not_forall.mp (mt BC.coeff_ext nx)
  rw [map_zero] at hj
  refine ⟨_,hj,?_⟩
  intro V _ _ t f comm ne
  rw [← BC.coeff_baseChange] at ne
  have hne : f.baseChange L x ≠ 0 := fun e => ne (by rw [e, map_zero])
  simpa using heard_aux (t := t) hx 1 f (by simp [comm]) hne

lemma of_injective (h : Tone s z) (f : U →ₗ[k] V)
    (comm : ∀ x, t (f x) = f (s x)) (inj : Injective f) :
    Tone t z := by
  obtain ⟨x,nx,test⟩ := heard h
  exact test f comm ((map_ne_zero_iff f inj).mpr nx)

private lemma inj_of_not (h : ¬Tone s z) :
    Injective (s.baseChange L - z • LinearMap.id : End L (L ⊗[k] U)) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  rw [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero] at hx
  exact by_contra fun ne => h (iff.mpr ⟨x,hx,ne⟩)

private lemma echo [FiniteDimensional k U] {y : L ⊗[k] V}
    (hy : t.baseChange L y = z • y) (ny : y ≠ 0) (f : U →ₗ[k] V)
    (comm : ∀ x, t (f x) = f (s x)) (mem : y ∈ LinearMap.range (f.baseChange L)) :
    Tone s z := by
  by_contra h
  obtain ⟨x,rfl⟩ := mem
  let g : End L (L ⊗[k] U) := s.baseChange L - z • LinearMap.id
  have inj : Injective g := inj_of_not h
  have cm (w) : f.baseChange L (g w) =
      t.baseChange L (f.baseChange L w) - z • (f.baseChange L w) := by
    have e : t ∘ₗ f = f ∘ₗ s := LinearMap.ext comm
    rw [← LinearMap.comp_apply (t.baseChange L), ← LinearMap.baseChange_comp, e,
      LinearMap.baseChange_comp]
    simp [g]
  let K := LinearMap.ker (f.baseChange L)
  have res : ∀ w ∈ K, g w ∈ K := by
    change ∀ (w), f.baseChange L w = 0 → f.baseChange L (g w) = 0
    exact fun w hw => by rw [cm, hw, map_zero, smul_zero, sub_self]
  have sur : Surjective (g.restrict res) := by
    refine LinearMap.surjective_of_injective (K := L) (V := ↥K) (f := g.restrict res) ?_
    exact fun _ _ e => Subtype.ext (inj (congrArg Subtype.val e))
  have : g x ∈ K := by simp [K, cm, hy]
  obtain ⟨w, hw⟩ := sur ⟨_,this⟩
  have e : w.val = x := inj (congrArg Subtype.val hw)
  exact ny (e ▸ (show f.baseChange L w = 0 from w.property))

lemma either [FiniteDimensional k U] (h : Tone t z) (f : U →ₗ[k] V)
    (g : V →ₗ[k] W) (a : k)
    (comm : ∀ x, t (f x) = f (s x))
    (comm' : ∀ y, r (g y) = a • g (t y)) (ex : Exact f g) :
    Tone s z ∨ Tone r (algebraMap k L a * z) := by
  obtain ⟨y,hy,ny⟩ := iff.mp h
  by_cases e : g.baseChange L y = 0
  · left
    apply echo hy ny f comm
    rw [← BC.bc_range, ← LinearMap.exact_iff.mp ex, BC.bc_ker]
    exact e
  · right
    exact heard_aux hy a g comm' e

private lemma tmul_ne (x : U) (y : V) (hx : x ≠ 0) (hy : y ≠ 0) : x ⊗ₜ[k] y ≠ 0 := by
  intro h
  obtain ⟨f,hf⟩ := Projective.exists_dual_eq_one k hx
  have h' := congrArg (TensorProduct.map f LinearMap.id) h
  rw [map_zero, map_tmul, hf, LinearMap.id_apply] at h'
  exact hy ((BC.one_tmul_injective k k) (by rw [map_zero]; exact h'))

lemma combine (hs : Tone s z) {z' : L} (ht : Tone t z')
    (p : U ⊗[k] V →ₗ[k] W) (inj : Injective p)
    (comm : ∀ x y, r (p (x ⊗ₜ y)) = p (s x ⊗ₜ t y)) :
    Tone r (z * z') := by
  let g := (AlgebraTensorModule.distribBaseChange k L U V).symm
  have e (x : L ⊗[k] U) (y : L ⊗[k] V) :
      r.baseChange L (p.baseChange L (g (x ⊗ₜ y))) =
        p.baseChange L (g (s.baseChange L x ⊗ₜ t.baseChange L y)) := by
    induction x with
    | add => simp [add_tmul, *]
    | tmul =>
      induction y with
      | add => simp [tmul_add, *]
      | tmul => simp [g, AlgebraTensorModule.distribBaseChange_symm_tmul, comm]
  obtain ⟨x,hx,nx⟩ := iff.mp hs
  obtain ⟨y,hy,ny⟩ := iff.mp ht
  apply iff.mpr
  refine ⟨p.baseChange L (g (x ⊗ₜ y)), ?_,
    (map_ne_zero_iff _ ((BC.injective_bc L).mpr inj)).mpr ?_⟩
  · rw [e, hx, hy, ← smul_tmul', tmul_smul, ← mul_smul, map_smul, map_smul]
  · exact (map_ne_zero_iff _ g.injective).mpr (tmul_ne x y nx ny)

lemma reply [FiniteDimensional k V] (hs : Tone s z) (hz : z ≠ 0)
    (p : U →ₗ[k] V →ₗ[k] k) (inj : Injective p) (a : k)
    (comm : ∀ x y, p (s x) (t y) = a * p x y) :
    Tone t (algebraMap k L a / z) := by
  obtain ⟨x,hx,nx⟩ := iff.mp hs
  let w := algebraMap k L a / z
  let g := TensorProduct.curry ((BC.line k L).toLinearMap ∘ₗ
    (TensorProduct.lift p).baseChange L ∘ₗ
    (AlgebraTensorModule.distribBaseChange k L U V).symm.toLinearMap)
  have tm (b c : L) (u : U) (v : V) : g (b ⊗ₜ u) (c ⊗ₜ v) =
      b * c * algebraMap k L (p u v) := by
    simp [g, AlgebraTensorModule.distribBaseChange_symm_tmul, BC.line_tmul]
  have row (y : L ⊗[k] U) (v : V) : g y (1 ⊗ₜ v) = BC.row (p.flip v) y := by
    induction y <;> simp [BC.row_tmul, *]
  have e (u : L ⊗[k] U) (v : L ⊗[k] V) :
      g (s.baseChange L u) (t.baseChange L v) = algebraMap k L a * g u v := by
    induction u with
    | add _ _ h1 h2 => simp [h1,h2,mul_add]
    | tmul =>
      induction v with
      | add _ _ h1 h2 => rw [map_add,map_add,h1,h2,map_add,mul_add]
      | tmul => simp [tm,comm]; ring
  change Tone t w
  by_contra h
  have annih (v : L ⊗[k] V) : g x v = 0 := by
    obtain ⟨v,rfl⟩ := LinearMap.surjective_of_injective (inj_of_not h) v
    apply (mul_right_inj' hz).mp
    specialize e x v
    rw [hx,map_smul,LinearMap.smul_apply,smul_eq_mul] at e
    rw [LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.id_apply,map_sub,map_smul,
      smul_eq_mul,mul_sub,e,← mul_assoc z w,
      show z * w = algebraMap k L a from mul_div_cancel₀ _ hz,sub_self,mul_zero]
  refine nx (BC.coeff_ext fun p' => ?_)
  rw [map_zero]
  apply inj
  rw [map_zero]
  apply LinearMap.ext
  intro v
  have hv := annih (1 ⊗ₜ v)
  rw [row, BC.row_eq_zero, BC.mem_iff_coeff] at hv
  exact hv p'

end Tone

variable {A B C : DG} [Module k A] [Module k B] [Module k C]
  [A.Linear k] [B.Linear k] [C.Linear k]
  {s : A.Hom A} {t : B.Hom B} {r : C.Hom C}

def Note (hs : s.Linear k) (i : ℤ) (z : L) :=
  Tone (hs.slice i) z

namespace Note

variable {hs : s.Linear k} {ht : t.Linear k} {hr : r.Linear k}
  {i : ℤ} {z : L}

lemma ne_zero (h : Note hs i z) (inj : Injective s) :
    z ≠ 0 :=
  Tone.ne_zero h (s.injective_iff_slice.mp inj i)

lemma eq_one (h : Note hs i z) (e : ∀ x, s x = x) : z = 1 :=
  Tone.eq_one h (fun x => Subtype.ext (e x))

lemma heard (h : Note hs i z) :
    ∃ x, A.Deg i x ∧ x ≠ 0 ∧
    ∀ {B : DG} [Module k B] [B.Linear k] {t : B.Hom B}
      (ht : t.Linear k) {f : A.Hom B},
      f.Linear k → (∀ x, t (f x) = f (s x)) → f x ≠ 0 → Note ht i z := by
  obtain ⟨x,nx,hx⟩ := Tone.heard h
  refine ⟨x,x.2,fun e => nx (Subtype.ext e),?_⟩
  intro B _ _ t ht f hf com ne
  exact hx (hf.slice i) (fun y => Subtype.ext (com y)) (fun e => ne (congrArg Subtype.val e))

lemma nonempty (h : Note hs i z) : ∃ x, A.Deg i x ∧ x ≠ 0 := by
  obtain ⟨x,d,n,-⟩ := h.heard
  exact ⟨x,d,n⟩

lemma along (h : Note hs i z) {f : A.Hom B} (hf : f.Linear k)
    (comm : ∀ x, t (f x) = f (s x))
    (inj : ∀ x, A.Deg i x → f x = 0 → x = 0) :
    Note ht i z := by
  obtain ⟨x,d,n,hx⟩ := h.heard
  exact hx ht hf comm (fun e => n (inj x d e))

lemma either [FiniteDimensional k A] (h : Note ht i z) {f : A.Hom B}
    {d : ℤ} {g : B.Hom C d} (hf : f.Linear k) (hg : g.Linear k)
    (a : k) (comm : ∀ x, t (f x) = f (s x))
    (comm' : ∀ y, r (g y) = a • g (t y)) (ex : Exact f g) :
    Note hs i z ∨ Note hr (i+d) (algebraMap k L a * z) := by
  let g' : B.slice i →ₗ[k] C.slice (i+d) :=
    { g.sliceMap i _ rfl with map_smul' := hg.sliceMap _ _ _ }
  have : FiniteDimensional k (A.slice i) :=
    inferInstanceAs (FiniteDimensional k (A.sliceSubmodule k i))
  refine Tone.either h (hf.slice i) g' a (fun x => Subtype.ext (comm x))
    (fun y => Subtype.ext (comm' y)) ?_
  intro y
  constructor
  · intro e
    have dy : B.Deg i y := y.2
    obtain ⟨x,dx,hx⟩ := f.lift_deg dy ((ex y).mp (congrArg Subtype.val e))
    rw [sub_zero] at dx
    exact ⟨⟨x,dx⟩,Subtype.ext hx⟩
  · rintro ⟨x,rfl⟩
    exact Subtype.ext ((ex _).mpr ⟨x,rfl⟩)

@[no_expose] private def incl (A : DG) (k : Type) [Field k] [Module k A]
    [A.Linear k] (i : ℤ) : A.slice i →ₗ[k] A :=
  (A.sliceSubmodule k i).subtype

lemma total (h : Note hs i z) : Tone hs.map z :=
  Tone.of_injective h (incl A k i) (fun _ => rfl)
    (fun _ _ e => Subtype.ext e)

/-- A Künneth injection on totals suffices for multiplying eigenvalues. -/
lemma combine (ha : Note hs i z) {z' : L} {j : ℤ} (hb : Note ht j z')
    (p : A ⊗[k] B →ₗ[k] C) (inj : Injective p)
    (deg : ∀ x y, A.Deg i x → B.Deg j y → C.Deg (i+j) (p (x ⊗ₜ y)))
    (comm : ∀ x y, r (p (x ⊗ₜ y)) = p (s x ⊗ₜ t y)) :
    Note hr (i+j) (z*z') := by
  let up := TensorProduct.map (incl A k i) (incl B k j)
  let down := TensorProduct.map (A.sliceProjLinear k i) (B.sliceProjLinear k j)
  let v := C.sliceProjLinear k (i+j) ∘ₗ p ∘ₗ up
  have du : LeftInverse down up := by
    intro x
    induction x with
    | tmul x y =>
      unfold up down
      rw [map_tmul,map_tmul]
      congr 1
      · exact Subtype.ext x.2
      · exact Subtype.ext y.2
    | add _ _ e e' => rw [map_add,map_add,e,e']
  have ve (x) : incl C k _ (v x) = p (up x) := by
    induction x with
    | tmul x y =>
      simp only [v, up, LinearMap.comp_apply, map_tmul]
      exact deg x y x.2 y.2
    | add _ _ e e' => rw [map_add,map_add,e,e',map_add,map_add]
  have vt (x y) : (v (x ⊗ₜ y) : C) = p ((x:A) ⊗ₜ (y:B)) := by
    refine (ve _).trans ?_
    simp only [up,map_tmul]
    rfl
  refine Tone.combine ha hb v (fun x y e => du.injective (inj ?_)) (fun x y => Subtype.ext ?_)
  · rw [← ve, ← ve, e]
  · change r (v _) = (v _ : C)
    rw [vt, vt, comm]
    rfl

lemma reply [FiniteDimensional k B] (h : Note hs i z) (hz : z ≠ 0) {j : ℤ}
    (p : A.slice i →ₗ[k] B.slice j →ₗ[k] k) (inj : Injective p) (a : k)
    (comm : ∀ x y, p (s.slice i x) (t.slice j y) = a * p x y) :
    Note ht j (algebraMap k L a / z) := by
  have : FiniteDimensional k (B.slice j) :=
    inferInstanceAs (FiniteDimensional k (B.sliceSubmodule k j))
  exact Tone.reply h hz p inj a comm

end Note

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Weight.Hex
