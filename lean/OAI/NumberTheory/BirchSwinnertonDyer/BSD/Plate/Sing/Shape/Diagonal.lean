module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Chain
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DGPair

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing

/-!
# Cubical diagonal

Serre's diagonal. We define its evaluation against arbitrary biadditive pairings; the
tensor-valued map is a special case. Recursion peels off one prism coordinate. We prove
that it is a natural chain map, coassociative.
-/

open scoped unitInterval
namespace Shape

variable {X Y Z : Type} {n : ℕ}
variable {S : Shape X} {T : Shape Y} {U : Shape Z}
variable {f : X → Y} {g : Y → Z}

variable {M N : Type} [AddCommGroup M] [AddCommGroup N]

abbrev Bi (S : Shape X) (M : Type) [AddCommGroup M] := S.ch →+ S.ch →+ M

namespace Serre

def step (p : Bi S M) : Bi S.path M :=
  biHom
    (fun a b => p (P a) (mapCh (.eval 1) b) +
      p (mapCh (.eval 0) (S.path.ch.odd a)) (P b))
    (by intros; simp; abel) (by intros; simp; abel)

def stepHom : Bi S M →+ Bi S.path M :=
  .mk' step (fun _ _ => by ext; simp [step]; abel)

def onCube {X : Type} {S : Shape X} : ∀ {n}, S.Cube n → Bi S M →+ M
  | 0, c => .mk' (fun p => p c.gen c.gen) (by simp)
  | _+1, c => (onCube c.curry).comp stepHom

theorem onCube_zero (c : S.Cube 0) (p : Bi S M) :
    onCube c p = p c.gen c.gen := by rw [onCube]; rfl

theorem onCube_prism (c : S.path.Cube n) (p : Bi S M) :
    onCube c.prism p = onCube c (step p) := by
  rw [onCube, Cube.curry_prism]; rfl

theorem onCube_natural (hf : S.Map T f) (l : M →+ N) (p : Bi S M) (q : Bi T N)
    (h : ∀ a b, l (p a b) = q (mapCh hf a) (mapCh hf b))
    (c : S.Cube n) : l (onCube c p) = onCube (c.map hf) q := by
  induction n generalizing X Y with
  | zero => rw [onCube_zero, onCube_zero, h, mapCh_gen]
  | succ n ih =>
    rw [← c.prism_curry, Cube.map_prism, onCube_prism, onCube_prism]
    apply ih
    intro a b
    simp [step, h, mapCh_P, mapCh_mapCh]

theorem onCube_degen (c : S.Cube n) (hc : Degen c) (p : Bi S M) :
    onCube c p = 0 := by
  induction n generalizing X with
  | zero => exact (not_degen_zero _ hc).elim
  | succ n ih =>
    obtain ⟨c,rfl⟩ : ∃ b, b.prism = c := ⟨c.curry, by simp⟩
    rw [onCube_prism]
    rcases c.degen_prism_iff.mp hc with h | ⟨c,rfl⟩
    · exact ih c h _
    · symm
      exact onCube_natural .constPath (0 : M →+ M) 0 (step p) (by simp [step]) c

end Serre

/-- `Δ x p`: the cubical diagonal of `x`, evaluated against the pairing `p`. -/
def Δ : S.ch →+ Bi S M →+ M :=
  chainLift fun _ => Serre.onCube

open Serre

theorem Δ_gen (c : S.Cube n) : Δ (M := M) c.gen = onCube c :=
  chainLift_gen _ _ fun h => DFunLike.ext _ _ (onCube_degen c h)

theorem Δ_point (c : S.Cube 0) (p : Bi S M) : Δ c.gen p = p c.gen c.gen := by
  rw [Δ_gen, onCube_zero]

theorem Δ_P (x : S.path.ch) (p : Bi S M) : Δ (P x) p = Δ x (step p) := by
  induction x using chain_ind <;> simp [P_gen, Δ_gen, onCube_prism, *]

theorem Δ_natural (hf : S.Map T f) (l : M →+ N) (p : Bi S M) (q : Bi T N)
    (h : ∀ a b, l (p a b) = q (mapCh hf a) (mapCh hf b))
    (x : S.ch) :
    l (Δ x p) = Δ (mapCh hf x) q := by
  induction x using chain_ind with
  | gen => rw [mapCh_gen, Δ_gen, Δ_gen, onCube_natural hf _ _ _ h]
  | _ => simp [*]

theorem map_Δ (l : M →+ N) (p : Bi S M) (q : Bi S N)
    (h : ∀ a b, l (p a b) = q a b) (x : S.ch) :
    l (Δ x p) = Δ x q := by
  simpa using Δ_natural .id l p q (by simpa using h) x

def Bi.pre (p : Bi T M) (u : S.ch →+ T.ch) : Bi S M :=
  biHom (fun a b => p (u a) (u b)) (by simp) (by simp)

theorem Δ_mapCh (hf : S.Map T f) (x : S.ch) (p : Bi T M) :
    Δ (mapCh hf x) p = Δ x (p.pre (mapCh hf).toAddMonoidHom) :=
  (Δ_natural hf (.id M) _ p (fun _ _ => rfl) x).symm

theorem Δ_mem (A : AddSubgroup M) {k} {x : S.ch} (hx : S.ch.Deg k x) (p : Bi S M)
    (h : ∀ i j a b, S.ch.Deg i a → S.ch.Deg j b → i+j = k → p a b ∈ A) :
    Δ x p ∈ A := by
  induction x,hx using chain_ind_deg with
  | zero => simp
  | neg _ _ ih => simpa using A.neg_mem ih
  | add _ _ _ _ ih jh => simpa using A.add_mem ih jh
  | gen n c e =>
    subst k
    clear x
    induction n generalizing X with
    | zero =>
      rw [Δ_point]
      exact h _ _ _ _ c.deg_gen c.deg_gen rfl
    | succ n ih =>
      rw [← c.prism_curry, ← P_gen, Δ_P]
      apply ih
      intro i j a b ha hb e
      rw [step, biHom_apply]
      apply A.add_mem
      · exact h _ _ _ _ (deg_P ha) ((mapCh _).deg₀ hb) (by omega)
      · exact h _ _ _ _ ((mapCh _).deg₀ (DG.deg_odd.mpr ha)) (deg_P hb) (by omega)

def Bi.diff (p : Bi S M) : Bi S M :=
  biHom (fun a b => p (S.ch.d a) b + p (S.ch.odd a) (S.ch.d b))
    (by intros; simp; abel) (by intros; simp; abel)

theorem Δ_d (x : S.ch) (p : Bi S M) :
    Δ (S.ch.d x) p = Δ x p.diff := by
  induction X,S,x using prism_ind with
  | gen => simp [Δ_point, Bi.diff]
  | prism X S z ih =>
    rw [d_P, map_sub, map_sub, AddMonoidHom.sub_apply, AddMonoidHom.sub_apply,
      Δ_mapCh, Δ_mapCh, Δ_P, ih, Δ_P, ← map_sub, ← map_sub]
    congr 1
    ext a b
    simp [step, Bi.diff, Bi.pre, d_P]
    abel
  | _ => simp [*]

theorem Δ_odd (x : S.ch) (p : Bi S M) :
    Δ (S.ch.odd x) p = Δ x (p.pre S.ch.odd) := by
  induction X,S,x using prism_ind with
  | gen => simp [Δ_point, Bi.pre]
  | prism X S z ih =>
    rw [odd_P, map_neg, AddMonoidHom.neg_apply, Δ_P, ih, Δ_P, ← map_neg]
    congr 1
    ext
    simp [step, Bi.pre]
    abel
  | _ => simp [*]

/-- Coassociativity, formulated universally against iterated pairings. Think of
`p x y` as first applying Δ to `x`, then evaluating `ps y` on the result, and
likewise `q x y` uses Δ on `y`. -/
theorem Δ_assoc (x : S.ch) (p q : Bi S M) (ps qs : S.ch → Bi S M)
    (hp : ∀ a b, p a b = Δ a (ps b))
    (hq : ∀ a b, q a b = Δ b (qs a))
    (h : ∀ a b c, ps c a b = qs a b c) :
    Δ x p = Δ x q := by
  induction X,S,x using prism_ind with
  | zero => simp
  | gen =>
    rw [Δ_point, Δ_point, hp, hq, Δ_point, Δ_point, h]
  | neg _ _ _ ih =>
    rw [map_neg, AddMonoidHom.neg_apply, AddMonoidHom.neg_apply, ih _ q ps qs hp hq h]
  | add _ _ _ _ ih jh =>
    rw [map_add, AddMonoidHom.add_apply, AddMonoidHom.add_apply,
      ih _ q ps qs hp hq h, jh _ q ps qs hp hq h]
  | prism X S z ih =>
    rw [Δ_P, Δ_P]
    let e (t) := mapCh (Map.eval (S := S) t)
    let o := S.path.ch.odd
    refine ih _ _
      (fun c => step (ps (e 1 c)) + ((ps (P c)).pre (e 0).toAddMonoidHom).pre o)
      (fun a => (qs (P a)).pre (e 1).toAddMonoidHom + step (qs (e 0 (o a))))
      ?_ ?_ ?_
    · intro a b
      rw [step, biHom_apply, hp, hp, Δ_P, Δ_mapCh, Δ_odd, map_add]
    · intro a b
      rw [step, biHom_apply, hq, hq, Δ_P, Δ_mapCh, map_add]
    · intro a b c
      simp only [AddMonoidHom.add_apply, step, Bi.pre, biHom_apply,
        DG.Hom.coe_toAddMonoidHom, h]
      exact add_assoc ..

/-- Diagonal evaluated against a DG pairing gives a chain map. -/
def diagLift {A : DG} (p : DG.Pair S.ch S.ch A) : S.ch.Hom A :=
  DG.Hom.mkZero (Δ.flip p.toAddMonoidHom)
    (by
      intro k x hx
      exact Δ_mem (A.slice k) hx p.toAddMonoidHom
        (fun _ _ _ _ ha hb e => (p.deg ha hb).cast e))
    (by
      intro x
      change A.d (Δ x p.toAddMonoidHom) = Δ (S.ch.d x) p.toAddMonoidHom
      rw [Δ_d]
      exact map_Δ _ _ _ p.d_apply _)

theorem diagLift_apply {A : DG} (p : DG.Pair S.ch S.ch A) (x) :
    diagLift p x = Δ x p.toAddMonoidHom := rfl

/-! Augmentation and counit. -/

def aug : S.ch →+ ℤ := chainLift fun n _ => if n = 0 then 1 else 0

@[simp] theorem aug_gen (c : S.Cube n) : aug c.gen = if n = 0 then 1 else 0 :=
  chainLift_gen _ _ (by cases n <;> simp)

@[simp] theorem aug_P (x : S.path.ch) : aug (P x) = 0 := by
  induction x using chain_ind <;> simp [P_gen, *]

@[simp] theorem aug_mapCh (hf : S.Map T f) (x) : aug (mapCh hf x) = aug x := by
  induction x using chain_ind <;> simp [*]

@[simp] theorem aug_odd (x : S.ch) : aug (S.ch.odd x) = aug x := by
  induction X,S,x using prism_ind <;> simp [*]

@[simp] theorem aug_d (x : S.ch) : aug (S.ch.d x) = 0 := by
  induction X,S,x using prism_ind <;> simp [d_P, *]

theorem aug_zero {x : S.ch} {i} (hx : S.ch.Deg i x) (hi : i ≠ 0) : aug x = 0 := by
  induction x,hx using chain_ind_deg with
  | gen n _ _ => rw [aug_gen, _root_.ite_eq_right (by omega)]
  | _ => simp [*]

theorem mapCh_const (c : T.Cube 0) (x : S.ch) :
    mapCh (c.constMap 0) x = aug x • c.gen := by
  induction x using chain_ind with
  | gen n b =>
    rw [mapCh_gen, aug_gen]
    cases n with
    | zero =>
      simp
      congr 1
      exact Cube.ext fun _ => congrArg c (Subsingleton.elim ..)
    | succ _ =>
      simp
      exact Cube.gen_zero _ (.const _)
  | _ => simp [add_smul, *]

theorem Δ_aug_left (x : S.ch) (p : Bi S M) (l : S.ch →+ M)
    (h : ∀ a b, p a b = aug a • l b) : Δ x p = l x := by
  induction X,S,x using prism_ind with
  | zero => simp
  | gen => simp [Δ_point, h]
  | prism _ _ _ ih =>
    rw [Δ_P]
    exact ih _ (l.comp P) (by simp [step, h])
  | neg _ _ _ ih => simp [ih p l h]
  | add _ _ _ _ ih jh => simp [ih p l h, jh p l h]

theorem Δ_aug_right (x : S.ch) (p : Bi S M) (l : S.ch →+ M)
    (h : ∀ a b, p a b = aug b • l a) : Δ x p = l x := by
  induction X,S,x using prism_ind with
  | zero => simp
  | gen => simp [Δ_point, h]
  | prism _ _ _ ih =>
    rw [Δ_P]
    exact ih _ (l.comp P) (by simp [step, h])
  | neg _ _ _ ih => simp [ih p l h]
  | add _ _ _ _ ih jh => simp [ih p l h, jh p l h]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Shape
