module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Cx.One
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Bix.Tail

/-! # Bicomplex augmentations -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

namespace Bix

variable {A : Cx} {B : Bix}

/-- Augment by one column. -/
structure Augment (A : Cx) (B : Bix) where
  map : A.Hom (B.col 0)
  d (j : ℕ) (x : A.X j) : (B.d 0).f j (map.f j x) = 0

namespace Augment

variable (a : Augment A B)

def row (j) : (Cx.one (A.X j)).Hom (B.row j) :=
  Cx.augment (a.map.f j) (a.d j)

def total : A.Hom B.total where
  f j := (B.single (Nat.zero_add j)).comp (a.map.f j)
  comm j x := by simp [d_single, a.d, Cx.Hom.comm]

@[instance_reducible]
def concentrated (A : Cx) : Bix :=
  flip
    { col j := Cx.one (A.X j)
      d j := Cx.oneMap (A.d j)
      d_d j i x := by cases i; exact A.d_d ..; rfl }

def hom : (concentrated A).Hom B :=
  Hom.flip (A := (concentrated A).flip) (B := B.flip)
    { col := a.row
      comm j i x := by cases i; exact a.map.comm j x; simp [row] }

def id (A : Cx) : Augment A (concentrated A) where
  map := A.id
  d _ _ := rfl

lemma total_f (n) (x) : a.total.f n x = B.single (Nat.zero_add _) (a.map.f n x) := rfl

lemma id_bijective (A : Cx) (n) : Function.Bijective ((id A).total.f n) := by
  apply Function.bijective_iff_has_inverse.mpr
  refine ⟨(concentrated A).coord (Nat.zero_add _), fun x => coord_single_same .., ?_⟩
  intro x
  apply (concentrated A).ext
  intro i j e
  cases i with
  | zero =>
    obtain rfl : j = n := by omega
    exact coord_single_same ..
  | succ i => rfl

lemma hom_total :
    a.hom.total.comp (id A).total = a.total := by
  apply Cx.Hom.ext
  funext i
  ext x
  rw [Cx.Hom.comp_f, AddMonoidHom.comp_apply, total_f, Hom.total_single]
  rfl

lemma total_qi (h : ∀ j, (a.row j).QI) : a.total.QI := by
  rw [← a.hom_total]
  exact (a.hom.total_qi_row h).comp (Cx.Hom.qi_of_bijective _ (id_bijective A))

lemma naturality {A' : Cx} {B' : Bix} (a' : Augment A' B')
    (f : A.Hom A') (g : B.Hom B')
    (h : ∀ i x, (g.col 0).f i (a.map.f i x) = a'.map.f i (f.f i x))
    (i) (x) : g.total.f i (a.total.f i x) = a'.total.f i (f.f i x) := by
  rw [total_f, total_f, Hom.total_single, h]

end Augment

/-! ## Pairings -/

variable {A B C A' B' C' : Bix}

lemma Pair.total_comm (p : Pair A B C) (p' : Pair A' B' C')
    (f : A.Hom A') (g : B.Hom B') (h : C.Hom C')
    (hc : ∀ {i j k : ℕ} (e : i+j=k),
      (p.col e).Comm (p'.col e) (f.col i) (g.col j) (h.col k)) :
    p.total.Comm p'.total f.total g.total h.total := by
  intro i j k e x y
  induction x using Bix.induction with
  | add _ _ hx hy => simp [hx, hy]
  | single _ _ _ _ =>
    induction y using Bix.induction with
    | add _ _ hx hy => simp [hx, hy]
    | single _ _ _ _ =>
      rw [Hom.total_single, Hom.total_single,
        total_single _ _ _ _ rfl rfl, total_single _ _ _ _ rfl rfl,
        map_zsmul, Hom.total_single, hc _ rfl]

lemma Pair.total_aug {U V W : Cx} (p : Pair A B C) (q : U.Pair V W)
    (a : Augment U A) (b : Augment V B) (c : Augment W C)
    (hc : q.Comm (p.col (show 0+0=0 from rfl)) a.map b.map c.map) :
    q.Comm p.total a.total b.total c.total := by
  intro i j k e x y
  rw [a.total_f, b.total_f, c.total_f, hc e,
    total_single _ _ _ _ rfl e, Nat.mul_zero, sgn_zero, one_smul]

/-! ## Vanishing -/

lemma proj_injective_of {n : ℕ} (h : Subsingleton (A.tail.total.shift.H n)) :
    Function.Injective (A.proj.H n) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain ⟨y, rfl⟩ := (A.tail_ses.exact_middle n x).mp hx
  rw [Subsingleton.elim y 0, map_zero]

lemma proj_injective {n : ℕ}
    (h : ∀ i j, i+1+j=n → Subsingleton ((A.col (i+1)).H j)) :
    Function.Injective (A.proj.H n) := by
  induction n generalizing A with
  | zero => exact proj_injective_of inferInstance
  | succ n ih =>
    have ih' := ih (A := A.tail) (fun i j e => h (i+1) j (by omega))
    exact proj_injective_of ⟨fun _ _ =>
      (Cx.unshiftH_bijective _ n).1 (ih' ((h 0 n (by omega)).allEq _ _))⟩

lemma vanish {n : ℕ} (h : ∀ i j, i+j=n → Subsingleton ((A.col i).H j)) :
    Subsingleton (A.total.H n) :=
  ⟨fun _ _ => proj_injective (fun i => h (i+1)) ((h 0 n (by omega)).allEq _ _)⟩

/-! ## Termwise exactness -/

lemma total_bijective (f : A.Hom B)
    (h : ∀ i j, Function.Bijective ((f.col i).f j)) (n) :
    Function.Bijective (f.total.f n) :=
  Function.Bijective.piMap (fun k : ↥(Finset.antidiagonal n) => h k.val.1 k.val.2)

end Bix

lemma ShortExact.piMap {I : Type*} {A B C : I → Ab}
    {f : ∀ i, A i →+ B i} {g : ∀ i, B i →+ C i}
    (h : ∀ i, ShortExact (f i) (g i)) :
    ShortExact (AddMonoidHom.piMap f) (AddMonoidHom.piMap g) where
  inj := Function.Injective.piMap (fun i => (h i).inj)
  surj := Function.Surjective.piMap (fun i => (h i).surj)
  exact x := by
    constructor
    · intro hx
      choose y hy using fun i => ((h i).exact (x i)).mp (congrFun hx i)
      exact ⟨y, funext hy⟩
    · rintro ⟨y, rfl⟩
      exact funext fun i => (h i).exact.apply_apply_eq_zero (y i)

lemma Bix.total_ses {A B C : Bix} {f : A.Hom B} {g : B.Hom C}
    (h : ∀ i, Cx.SES (f.col i) (g.col i)) : Cx.SES f.total g.total :=
  fun n => ShortExact.piMap (fun k : ↥(Finset.antidiagonal n) => h k.val.1 k.val.2)

end OAI.AlgebraicGeometry.Langlands.EtaleTheory
