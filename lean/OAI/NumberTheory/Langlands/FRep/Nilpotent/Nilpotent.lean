module

public import OAI.NumberTheory.Langlands.FRep.Subrep
public import OAI.NumberTheory.Langlands.FRep.FRepHom
public import OAI.NumberTheory.Langlands.FRep.ScalarBasic
import OAI.NumberTheory.Langlands.FRep.ScalarOp
import OAI.NumberTheory.Langlands.FRep.Char

/-!
# Nilpotent equivariant endomorphisms of semisimple representations

A Jordan model by copies of the primitive pieces
`M_i = (ker d ∩ im d^i) / (ker d ∩ im d^(i+1))`. In characteristic
zero, isomorphism criterion by kernel characters.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FRep.Nilpotent

open RepresentationTheory.Langlands

open Function

variable {k : Type} [Field k] {G : Type*} [Group G]
  {X Y : FRep k G} (d : X.Hom X)

@[instance_reducible] def kernel (i : ℕ) : FRep k G := X.sub (d ^ i).ker

def stepSub (i : ℕ) : X.Subrep := d.ker ⊓ (d ^ i).range

@[instance_reducible] def step (i : ℕ) : FRep k G := X.sub (stepSub d i)

def factor (i : ℕ) : (step d i).Hom (X.quot (d ^ (i+1)).range) :=
  (X.mkQ _).comp (X.subtype _)

/-- Primitive piece counting blocks of length `i+1`. -/
@[instance_reducible] def piece (i : ℕ) : FRep k G :=
  (X.quot _).sub (factor d i).range

private lemma ses_aux {T S : X.Subrep} (h : T ≤ S) (p : (X.sub S).Hom Y) (hp : Surjective p)
    (hk : ∀ x, p x = 0 ↔ x.val ∈ T) :
    (X.sub T).SES (X.sub S) Y := by
  refine ⟨X.inclusion h, p, X.inclusion_injective _, hp, fun x => ?_⟩
  rw [hk]
  exact ⟨fun h => ⟨⟨_, h⟩, rfl⟩, by rintro ⟨z, rfl⟩; exact z.property⟩

private lemma pow_succ_apply (i : ℕ) (x : X) : (d ^ (i+1)) x = d ((d ^ i) x) := by
  rw [pow_succ']; rfl

lemma kernel_ses (i : ℕ) : (kernel d i).SES (kernel d (i+1)) (step d i) := by
  let p : (kernel d (i+1)).Hom (step d i) :=
    Hom.codRestrict ((d ^ i).comp (X.subtype _)) _
      (fun x => ⟨(pow_succ_apply d i x.val).symm.trans x.property, ⟨x.val, rfl⟩⟩)
  refine ses_aux ?_ p ?_ (fun x => Subtype.ext_iff)
  · intro x (hx : (d ^ i) x = 0)
    show (d ^ (i+1)) x = 0
    rw [pow_succ_apply, hx, map_zero]
  · rintro ⟨x, hx, y, rfl⟩
    exact ⟨⟨y, (pow_succ_apply d i y).trans hx⟩, rfl⟩

lemma step_ses (i : ℕ) : (step d (i+1)).SES (step d i) (piece d i) := by
  have h : stepSub d (i+1) ≤ stepSub d i := by
    rintro _ ⟨hx, x, rfl⟩
    exact ⟨hx, d x, by rw [pow_succ]; rfl⟩
  refine ses_aux h (factor d i).rangeRestrict (factor d i).rangeRestrict_surjective (fun x => ?_)
  rw [Subtype.ext_iff]
  exact (X.mkQ_eq_zero _).trans ⟨fun hx => ⟨x.property.1, hx⟩, And.right⟩

lemma piece_isSubquotient (i : ℕ) : (piece d i).IsSubquotient X :=
  ⟨_, (factor d i).rangeRestrict, (factor d i).rangeRestrict_surjective⟩

lemma piece_char (i : ℕ) :
    (piece d i).char = ((kernel d (i+1)).char - (kernel d i).char) -
      ((kernel d (i+2)).char - (kernel d (i+1)).char) := by
  rw [(kernel_ses d (i+1)).char, (kernel_ses d i).char, (step_ses d i).char]
  abel

abbrev Index (n : ℕ) := (i : Fin n) × Fin (i.val + 1)

variable (A : ℕ → FRep k G)

abbrev model (n : ℕ) := pi (fun i : Index n => A i.1)

variable {n : ℕ}

def shift (n : ℕ) : (model A n).Hom (model A n) :=
  piMk (fun ⟨i, j⟩ => Fin.lastCases (motive := fun _ => (model A n).Hom (A i))
    0 (fun j => proj (fun i : Index n => A i.1) ⟨_, j.succ⟩) j)

lemma shift_last (x : model A n) (i : Fin n) :
    shift A n x ⟨i, Fin.last _⟩ = 0 := by
  simp [shift]

lemma shift_castSucc (x : model A n) (i : Fin n) (j : Fin i.val) :
    shift A n x ⟨i, j.castSucc⟩ = x ⟨i, j.succ⟩ := by
  simp [shift]

private lemma dim_sum (n : ℕ) :
    (kernel d n).dim =
      (∑ i : Fin n, (i.val + 1) * (piece d i).dim) +
        n * (step d n).dim := by
  induction n with
  | zero =>
    have h : (d ^ 0).ker = ⊥ := by
      rw [pow_zero]
      exact (Representation.IntertwiningMap.ker_eq_bot _).mpr injective_id
    rw [kernel, h]; simp
  | succ n ih =>
    rw [(kernel_ses d n).dim, ih, (step_ses d n).dim, Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    ring

private lemma dim_eq (hn : d ^ n = 0) (h : ∀ i, (piece d i).Iso (A i)) :
    X.dim = (model A n).dim := by
  have hk : (kernel d n).dim = X.dim := by
    rw [kernel, hn, dim_sub_eq]; exact top_unique (fun _ _ => rfl)
  have hs : (step d n).dim = 0 := by
    rw [step, stepSub, hn, dim_sub_eq_zero]
    apply bot_unique
    rintro _ ⟨_, _, rfl⟩; rfl
  rw [← hk, dim_sum, hs, model, dim_pi, Fintype.sum_sigma]
  simp [fun i => (h i).dim]

private lemma project (hx : X.Semisimple) (i : ℕ) (h : (piece d i).Iso Y) :
    ∃ p : X.Hom Y, (∀ x ∈ (d^(i+1)).range, p x = 0) ∧
      ∀ x ∈ stepSub d i, p x = 0 → x ∈ stepSub d (i+1) := by
  obtain ⟨r, hr⟩ := (hx.quot (d^(i+1)).range).exists_leftInverse
    ((X.quot _).subtype (factor d i).range) ((X.quot _).subtype_injective _)
  obtain ⟨e⟩ := h
  refine ⟨e.toIntertwiningMap.comp (r.comp (X.mkQ _)), ?_, ?_⟩
  · intro x hx
    change e (r (X.mkQ _ x)) = 0
    rw [(X.mkQ_eq_zero _).mpr hx, map_zero, map_zero]
  · intro x hx (h : e (r _) = 0)
    refine ⟨hx.1, (X.mkQ_eq_zero _).mp ?_⟩
    let z := (factor d i).rangeRestrict ⟨x, hx⟩
    have hz : e z = 0 := (congrArg e (hr z).symm).trans h
    exact congrArg Subtype.val ((map_eq_zero_iff _ e.injective).mp hz)

def Related (e : Y.Hom Y) : Prop := ∃ f : X.Equiv Y, ∀ x, f (d x) = e (f x)

lemma Related.symm {d : X.Hom X} {e : Y.Hom Y} (h : Related d e) : Related e d := by
  obtain ⟨f, hf⟩ := h
  exact ⟨f.symm, fun x => f.injective (by
    change f (f.symm (e x)) = f (d (f.symm x))
    rw [hf]
    simp)⟩

lemma Related.trans {Z : FRep k G} {d : X.Hom X} {e : Y.Hom Y} {g : Z.Hom Z}
    (h : Related d e) (h' : Related e g) : Related d g := by
  obtain ⟨a, ha⟩ := h
  obtain ⟨b, hb⟩ := h'
  exact ⟨a.trans b, fun x => (congrArg b (ha x)).trans (hb _)⟩

lemma related_model (hx : X.Semisimple) (hn : d ^ n = 0) (h : ∀ i, (piece d i).Iso (A i)) :
    Related d (shift A n) := by
  choose p hp hp' using fun i => project d hx i (h i)
  let f : X.Hom (model A n) := piMk (fun i => (p i.1).comp (d ^ i.2.val))
  have hf (x) : f (d x) = shift A n (f x) := by
    funext ⟨i, j⟩
    cases j using Fin.lastCases with
    | last =>
      rw [shift_last]
      exact hp i ((d ^ i.val) (d x)) ⟨x, by rw [pow_succ]; rfl⟩
    | cast i' =>
      rw [shift_castSucc]
      change _ = p i ((d ^ (i'.val + 1)) x)
      rw [pow_succ]
      rfl
  have socle (x : X) (hd : d x = 0) (hfx : f x = 0) : x = 0 := by
    have hs (i : ℕ) (hi : i ≤ n) : x ∈ stepSub d i := by
      induction i with
      | zero => exact ⟨hd, x, by rw [pow_zero]; rfl⟩
      | succ i ih =>
        apply hp' i x (ih (Nat.le_of_succ_le hi))
        have : p i ((d ^ 0) x) = 0 := congrFun hfx ⟨⟨i, hi⟩, 0⟩
        rw [pow_zero] at this
        exact this
    obtain ⟨y, e⟩ := (hs n le_rfl).2
    rw [← e, hn]; rfl
  have inj (i : ℕ) (x) (hd : (d ^ i) x = 0) (hfx : f x = 0) : x = 0 := by
    induction i generalizing x with
    | zero => rw [pow_zero] at hd; exact hd
    | succ i ih =>
      rw [pow_succ] at hd
      exact socle x (ih (d x) hd (by rw [hf, hfx, map_zero])) hfx
  have hi : Injective f := (injective_iff_map_eq_zero f).mpr (fun x => inj n x (by rw [hn]; rfl))
  exact ⟨f.ofBijective (f.bijective_of_injective_of_dim hi (dim_eq d A hn h)), hf⟩

lemma related_of_kernel_char [CharZero k] {d : X.Hom X} {e : Y.Hom Y}
    (hx : X.Semisimple) (hy : Y.Semisimple)
    (hd : IsNilpotent d) (he : IsNilpotent e)
    (h : ∀ i, (kernel d i).char = (kernel e i).char) : Related d e := by
  have hp (i : ℕ) : (piece d i).Iso (piece e i) :=
    (((piece_isSubquotient d i).semisimple hx).iso_iff_char_eq
      ((piece_isSubquotient e i).semisimple hy)).mpr (by simp [piece_char, h])
  obtain ⟨n, hn⟩ := hd
  obtain ⟨m, hm⟩ := he
  exact (related_model d _ hx (n := n + m) (by rw [pow_add, hn, zero_mul]) hp).trans
    (related_model e _ hy (by rw [pow_add, hm, mul_zero]) (fun _ => .refl _)).symm

variable {l : Type} [Field l]

lemma map_shift (σ : k →+* l) (n : ℕ) :
    Related ((shift A n).map σ) (shift (fun i => (A i).map σ) n) := by
  let := σ.toAlgebra
  let B := fun i => (A i).map σ
  let e : ((model A n).map σ).Equiv (model B n) :=
    baseChangePiEquiv l (fun i : Index n => A i.1)
  have he (x : model A n) (i : Index n) :
      e ((model A n).toMap σ x) i = (A i.1).toMap σ (x i) :=
    congrFun (LinearBC.piEquiv_tmul l 1 x) i
  refine ⟨e, ?_⟩
  suffices e.toIntertwiningMap.comp ((shift A n).map σ) =
      (shift B n).comp e.toIntertwiningMap from fun x => DFunLike.congr_fun this x
  apply Hom.ext_map
  intro x
  change e (((shift A n).map σ) ((model A n).toMap σ x)) =
    shift B n (e ((model A n).toMap σ x))
  rw [Hom.map_toMap]
  funext ⟨i, j⟩
  rw [he]
  cases j using Fin.lastCases with
  | last => rw [shift_last, shift_last, map_zero]
  | cast => rw [shift_castSucc, shift_castSucc, he]

/-- Descent via semisimple pieces. -/
lemma descend (σ : l →+* k) (hx : X.Semisimple) (hn : IsNilpotent d)
    (h : ∀ i, ∃ P : FRep l G, (P.map σ).Iso (piece d i)) :
    ∃ (Y : FRep l G) (e : Y.Hom Y), Related (e.map σ) d := by
  obtain ⟨n, hn⟩ := hn
  choose P hP using h
  exact ⟨_, shift P n, (map_shift P σ n).trans
    (related_model d _ hx hn (fun i => (hP i).symm)).symm⟩

end OAI.NumberTheory.Langlands.FRep.Nilpotent
