module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR.Cut
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.FCx.FPage
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.FCx.FKunneth

/-! # Packaging dR as a filtered complex -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR

open CategoryTheory

variable {K : Type} [Field K] {I J L : Band} {i : ℕ}
  (X : Over (spec K))

def downT (l : J ≤ I) (X : Over (spec K)) (i) :=
  (lowerChain l X).term i

lemma downT_id (x : (chain I X).term i) : downT (le_refl I) X i x = x :=
  congrArg (fun f => Cx.Hom.f f i x) (Raw.zip_id ..)

lemma downTT (l : J ≤ I) (m : L ≤ J) (x : (chain I X).term i) :
    downT m X i (downT l X i x) = downT (m.trans l) X i x :=
  congrArg (fun f => Cx.Hom.f f i x) (Raw.zip_comp l m _)

def flag (i) : FinFil K ((chain full X).term i) where
  F p := LinearMap.range (downT (full_tail p) X i)
  zero := LinearMap.range_eq_top.mpr fun x => ⟨x,downT_id X x⟩
  anti p q e := fun | _, ⟨x,rfl⟩ => ⟨_,downTT X (tail_le e) (full_tail p) x⟩
  bounded := ⟨i+1,le_bot_iff.mp (by
    rintro _ ⟨x,rfl⟩
    have z : x = 0 := run_zero X.hom (Nat.lt_succ_self i) x
    rw [z,map_zero]
    exact Submodule.zero_mem _)⟩

def total : FCx K where
  X := (chain full X).term
  flag := flag X
  d := (chain full X).d
  d_d := (chain full X).cx.d_d
  d_flag := by
    rintro i p _ ⟨x,rfl⟩
    exact ⟨(chain _ X).d i x, ((lowerChain (full_tail p) X).f.comm i x).symm⟩

def tailMap (p) : (chain (tail p) X).cx.Hom ((total X).fil p) where
  f i := (lowerChain (full_tail p) X).f.f i |>.codRestrict _ fun x => ⟨x,rfl⟩
  comm i x := Subtype.ext ((lowerChain (full_tail p) X).f.comm i x)

lemma tailMap_bij (p i) : Function.Bijective ((tailMap X p).f i) :=
  ⟨fun _ _ h => (zip_ses X.hom (cut_full p) i).inj (congrArg Subtype.val h),
   fun y => y.2.imp fun _ => Subtype.ext⟩

lemma flagH_iff (x : H full X i) (p) :
    x ∈ ((total X).flagH i).F p ↔ x ∈ Fil X i p := by
  refine ((total X).flagH_range ..).trans ?_
  have e (y) : ((total X).incl p).H i ((tailMap X p).H i y) =
      lower (full_tail p) X i y := by
    induction y using Cx.induction with
    | cls => rfl
  constructor
  · rintro ⟨y,rfl⟩
    obtain ⟨z,rfl⟩ := ((tailMap X p).qi_of_bijective (tailMap_bij X p) i).2 y
    exact ⟨z,(e z).symm⟩
  · rintro ⟨y,rfl⟩
    exact ⟨_,e y⟩

def totalPair : (total X).Pair (total X) (total X) where
  pair := (cupChain (self full) X).term
  d_pair := (cupChain (self full) X).p.d_cup
  flag := by
    rintro n i j e a b _ _ ⟨x,rfl⟩ ⟨y,rfl⟩
    exact ⟨(cupChain (tails le_rfl) X).term e x y, Raw.zip_pair
      (tails le_rfl) (self full) (full_tail a) (full_tail b) (full_tail _) X.hom e x y⟩

variable {X} {Y Z : Over (spec K)}

def pullChain (I) (f : Y ⟶ X) := mapChain I (.id K) f.left (w := Over.w f) (X:=X) (Y:=Y)

lemma pull_downT (l : J ≤ I) (f : Y ⟶ X) (x : (chain I X).term i) :
    (pullChain J f).term i (downT l X i x) = downT l Y i ((pullChain I f).term i x) :=
  congrArg (fun g => Cx.Hom.f g i x)
    (Raw.pull_zip l (.id K) f.left (v:=Y.hom) (Over.w f))

def move (f : Y ⟶ X) : (total X).Hom (total Y) where
  f := (pullChain full f).term
  comm := (pullChain full f).f.comm
  flag := by
    rintro i p _ ⟨x,rfl⟩
    exact ⟨_,(pull_downT (full_tail p) f x).symm⟩

lemma move_comp (f : Y ⟶ X) (g : Z ⟶ Y) : (move g).comp (move f) = move (g ≫ f) :=
  FCx.Hom.eq fun i x => congrArg (fun h => Cx.Hom.f h i x)
    (Raw.pull_comp full (.id K) (.id K) f.left g.left (v:=Y.hom) (w:=Z.hom)
      (Over.w f) (Over.w g))

lemma move_pair (f : Y ⟶ X) {i j n} (e : i+j=n) (x y) :
    (move f).f n ((totalPair X).pair e x y) =
      (totalPair Y).pair e ((move f).f i x) ((move f).f j y) :=
  Raw.pull_pair (self full) (.id K) f.left (v:=Y.hom) (Over.w f) e x y

def exterior (a : Z ⟶ X) (b : Z ⟶ Y) : (total X).Pair (total Y) (total Z) :=
  (totalPair Z).pre (move a) (move b)

lemma exterior_H (a : Z ⟶ X) (b : Z ⟶ Y) {i j n} (e : i+j=n)
    (x : H full X i) (y : H full Y j) :
    (exterior a b).H e x y = GAlg.cross (pullAlg a) (pullAlg b) e x y := by
  induction x using Cx.induction (total X).cx with
  | cls =>
    induction y using Cx.induction (total Y).cx with
    | cls => rfl

section
open scoped TensorProduct

variable {A B C A' B' C' : GMod K}

private def tr (e : ∀ i, A i ≃ₗ[K] A' i) (f : ∀ i, B i ≃ₗ[K] B' i) (n) :
    (∀ s : GMod.Split n, A s.i ⊗[K] B s.j) →ₗ[K] (∀ s : GMod.Split n, A' s.i ⊗[K] B' s.j) :=
  GMod.lift fun {i j} l =>
    ((GMod.tmul A' B' l).compl₂ (f j).toLinearMap) ∘ₗ (e i).toLinearMap

private lemma tr_tmul (e : ∀ i, A i ≃ₗ[K] A' i) (f : ∀ i, B i ≃ₗ[K] B' i)
    {i j n} (l : i+j=n) (x y) :
    tr e f n (GMod.tmul A B l x y) = GMod.tmul A' B' l (e i x) (f j y) :=
  GMod.lift_tmul _ l x y

private lemma tr_inv (e : ∀ i, A i ≃ₗ[K] A' i) (f : ∀ i, B i ≃ₗ[K] B' i) (n z) :
    tr (fun i => (e i).symm) (fun i => (f i).symm) n (tr e f n z) = z := by
  induction z using GMod.tensor_induction <;> simp [tr_tmul, *]

private lemma tr_k {p : A.Bilin B C} {q : A'.Bilin B' C'}
    (e : ∀ i, A i ≃ₗ[K] A' i) (f : ∀ i, B i ≃ₗ[K] B' i) (g : ∀ i, C i ≃ₗ[K] C' i)
    (hp : GMod.Kunneth p)
    (k : ∀ {n i j} (l : i+j=n) x y, g n (p l x y) = q l (e i x) (f j y)) :
    GMod.Kunneth q := by
  intro n
  let t := tr (fun i => (e i).symm) (fun i => (f i).symm) n
  have h : Function.Bijective t := ⟨(Function.LeftInverse.injective (tr_inv _ _ _)),
    fun z => ⟨_,tr_inv e f n z⟩⟩
  have eq : GMod.lift (n := n) (fun {_ _} l => q l) =
      (g n).toLinearMap ∘ₗ GMod.lift (fun {_ _} l => p l) ∘ₗ t := by
    apply LinearMap.ext
    intro z
    induction z using GMod.tensor_induction with
    | zero => simp
    | add _ _ h k => rw [map_add,map_add,h,k]
    | tmul => simp [t,tr_tmul,k]
  rw [eq]
  exact (g n).bijective.comp ((hp n).comp h)

end

private def recast (X : Over (spec K)) (i) : (total X).H i ≃ₗ[K] (alg X) i where
  toFun x := x
  invFun x := x
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma kunneth (a : Z ⟶ X) (b : Z ⟶ Y) (h : (exterior a b).desc.Good) :
    GMod.Kunneth (GAlg.cross (pullAlg a) (pullAlg b)) :=
  tr_k (recast X) (recast Y) (recast Z) ((exterior a b).kunneth h)
    (fun l x y => exterior_H a b l x y)

lemma filtered (a : Z ⟶ X) (b : Z ⟶ Y) (h : (exterior a b).desc.Good)
    {p n} (P : H full Z n → Prop) (zero : P 0) (add : ∀ x y, P x → P y → P (x+y))
    (pair : ∀ {i j} (l : i+j=n) {s t}, p ≤ s+t → ∀ x y,
      x ∈ Fil X i s → y ∈ Fil Y j t → P (GAlg.cross (pullAlg a) (pullAlg b) l x y))
    {x} (hx : x ∈ Fil Z n p) : P x :=
  (exterior a b).filtered h P zero add (by
    intro _ _ l _ _ hp x y hx hy
    erw [exterior_H]
    exact pair l hp x y ((flagH_iff ..).mp hx) ((flagH_iff ..).mp hy))
    ((flagH_iff ..).mpr hx)

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR
