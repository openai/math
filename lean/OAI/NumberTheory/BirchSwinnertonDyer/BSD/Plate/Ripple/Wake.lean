module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TruncPath.Adams.Weight
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.GraphTensor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Cord.Stable

/-! # A filtered Lie presentation -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Ripple

open Function Common TruncPath Cord
open scoped TensorProduct


open Adams (Fork)

/-- A filtered Lie object through level h, generated in weights one and two.
Only the properties needed by extraction are recorded (not even Jacobi). -/
structure Wake (G : Mesh) (h : ℕ) where
  L : Cord G
  W : ℕ → ∀ v, Submodule ℚ (L v)
  stable (i) : L.Stable (W i)
  anti : Antitone W
  low (v) : W 1 v = ⊤
  high (v) : W (h+1) v = ⊥
  bracket : ∀ v, L v →ₗ[ℚ] L v →ₗ[ℚ] L v
  pair : L.Pair L L bracket
  alt : ∀ v x, bracket v x x = 0
  respect : ∀ {v i j x y}, x ∈ W i v → y ∈ W j v → bracket v x y ∈ W (i+j) v
  gen : ∀ i, 3 ≤ i → ∀ v,
    W i v ≤ ⨆ t : Fork i, Submodule.map₂ (bracket v) (W t.i v) (W t.j v)

section Quot
variable {G : Mesh}

/-- A convenient opaque presentation. -/
structure Drop (X : Cord G) (s : ∀ v, Submodule ℚ (X v)) where
  obj : Cord G
  p : ∀ v, X v →ₗ[ℚ] obj v
  hom : X.Hom obj p
  onto : ∀ v, Surjective (p v)
  zero : ∀ v x, p v x = 0 ↔ x ∈ s v

opaque drop {X : Cord G} {s} (hs : X.Stable s) : Drop X s := {
  obj := X.quot _ hs
  p v := (s v).mkQ
  hom := hs.mkQ
  onto v := (s v).mkQ_surjective
  zero _ _ := Submodule.Quotient.mk_eq_zero _
}

variable {X X' Y Y' Z : Type} [AddCommGroup X] [Module ℚ X] [AddCommGroup X'] [Module ℚ X']
  [AddCommGroup Y] [Module ℚ Y] [AddCommGroup Y'] [Module ℚ Y'] [AddCommGroup Z] [Module ℚ Z]
  {p : X →ₗ[ℚ] X'} {q : Y →ₗ[ℚ] Y'}
  (hp : Surjective p) (hq : Surjective q)

def chooseBack (hp : Surjective p) : X' →ₗ[ℚ] X :=
  (p.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hp)).choose

lemma back_eq (x) : p (chooseBack hp x) = x :=
  DFunLike.congr_fun
    (p.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hp)).choose_spec x

def dropThrough (hp : Surjective p) (f : X →ₗ[ℚ] Z) : X' →ₗ[ℚ] Z :=
  f ∘ₗ chooseBack hp

lemma drop_apply (f : X →ₗ[ℚ] Z) (k : ∀ x, p x = 0 → f x = 0) (x) :
    dropThrough hp f (p x) = f x := by
  have a := k (chooseBack hp (p x) - x) (by rw [map_sub,back_eq,sub_self])
  rw [map_sub] at a
  exact sub_eq_zero.mp a

def dropThrough₂ (hp : Surjective p) (hq : Surjective q)
    (f : X →ₗ[ℚ] Y →ₗ[ℚ] Z) : X' →ₗ[ℚ] Y' →ₗ[ℚ] Z :=
  f.compl₁₂ (chooseBack hp) (chooseBack hq)

lemma drop_apply₂ (f : X →ₗ[ℚ] Y →ₗ[ℚ] Z)
    (k : ∀ x y, p x = 0 ∨ q y = 0 → f x y = 0) (x y) :
    dropThrough₂ hp hq f (p x) (q y) = f x y :=
  (drop_apply hq (f _) (fun _ hy => k _ _ (.inr hy)) y).trans
    (drop_apply hp (f.flip y) (fun _ hx => k _ _ (.inl hx)) x)

end Quot

namespace Wake
variable {G : Mesh} {h : ℕ}
variable (A B C : Wake G h) {i j n : ℕ} {v : G.V}

abbrev F (i) := A.L.sub _ (A.stable i)

abbrev deeper (i) (v) := (A.W (i+1) v).comap (A.W i v).subtype

def crest (i) : Drop (A.F i) (A.deeper i) :=
  drop ((A.stable (i+1)).comap (A.stable i).subtype)

def Gr (i) := (A.crest i).obj

def gr (i) (v) : A.W i v →ₗ[ℚ] A.Gr i v := (A.crest i).p v

lemma hom_gr (i) : (A.F i).Hom (A.Gr i) (A.gr i) := (A.crest i).hom

lemma onto (i v) : Surjective (A.gr i v) := (A.crest i).onto v

lemma gr_zero (x) : A.gr i v x = 0 ↔ x.val ∈ A.W (i+1) v := (A.crest i).zero v x


section Bracket
variable (e : i+j=n)

def cup (e : i+j=n) (v) : A.W i v →ₗ[ℚ] A.W j v →ₗ[ℚ] A.W n v :=
  .mk₂ ℚ (fun x y => ⟨A.bracket v x.val y.val,e ▸ A.respect x.property y.property⟩)
    (fun _ _ _ => Subtype.ext (by simp))
    (fun _ _ _ => Subtype.ext (by simp))
    (fun _ _ _ => Subtype.ext (map_add _ _ _))
    (fun _ _ _ => Subtype.ext (map_smul _ _ _))

lemma pair_cup : (A.F i).Pair (A.F j) (A.F n) (A.cup e) :=
  (A.stable n).subtype.pair_of_injective (fun _ => Subtype.val_injective)
    (A.pair.compl₁₂ (A.stable i).subtype (A.stable j).subtype)

def join (e : i+j=n) (v) : A.Gr i v →ₗ[ℚ] A.Gr j v →ₗ[ℚ] A.Gr n v :=
  dropThrough₂ (A.onto i v) (A.onto j v) ((A.cup e v).compr₂ (A.gr n v))

lemma join_gr (x y) :
    A.join e v (A.gr i v x) (A.gr j v y) = A.gr n v (A.cup e v x y) := by
  apply drop_apply₂
  rintro x y eq
  change A.gr n v _ = 0
  rw [A.gr_zero]
  rw [A.gr_zero, A.gr_zero] at eq
  rcases eq with hx|hy
  · exact (show i+1+j = n+1 by omega) ▸ A.respect hx y.property
  · exact (show i+(j+1) = n+1 by omega) ▸ A.respect x.property hy

lemma pair_join : (A.Gr i).Pair (A.Gr j) (A.Gr n) (A.join e) :=
  (A.hom_gr i).pair_of_surjective (A.onto i) <|
    (A.hom_gr j).pair_of_surjective₂ (A.onto j) <|
      ((A.pair_cup e).compr₂ (A.hom_gr n)).congr_apply (fun _ x y => (A.join_gr e x y).symm)

lemma join_self (e : i+i=n) (x : A.Gr i v) : A.join e v x x = 0 := by
  obtain ⟨x,rfl⟩ := A.onto _ _ x
  rw [join_gr, show A.cup e v x x = 0 from Subtype.ext (A.alt ..),map_zero]


end Bracket

lemma full (hn : 3 ≤ n) (S : Submodule ℚ (A.Gr n v))
    (step : ∀ t : Fork n, ∀ x y, A.join t.total v x y ∈ S)
    (x) : x ∈ S := by
  let U := S.comap (A.gr n v)
  have all : A.W n v ≤ U.map (A.W n v).subtype := by
    refine (A.gen n hn v).trans (iSup_le fun t => Submodule.map₂_le.mpr ?_)
    intro x hx y hy
    refine ⟨A.cup t.total v ⟨x,hx⟩ ⟨y,hy⟩, ?_,rfl⟩
    change A.gr n v (A.cup t.total v _ _) ∈ S
    rw [← join_gr]
    exact step _ _ _
  obtain ⟨⟨x,hx⟩,rfl⟩ := A.onto _ _ x
  obtain ⟨y,hy,rfl⟩ := all hx
  exact hy

/-- Space of filtered linear maps between fibers. -/
def moves (v) : Submodule ℚ (A.L v →ₗ[ℚ] B.L v) where
  carrier := {f | ∀ i, ∀ x ∈ A.W i v, f x ∈ B.W i v}
  zero_mem' _ _ _ := zero_mem _
  add_mem' hf hg i x h := add_mem (hf i x h) (hg i x h)
  smul_mem' c _ hf i x h := Submodule.smul_mem _ c (hf i x h)

def stay (v) : A.moves A v := ⟨LinearMap.id,fun _ _ => id⟩

variable {A B C}

lemma preserve (f : A.moves B v) {x} (hx : x ∈ A.W i v) : f.val x ∈ B.W i v :=
  f.property _ _ hx

def nextMove (f : A.moves B v) (g : B.moves C v) : A.moves C v :=
  ⟨g.val ∘ₗ f.val,fun _ _ hx => preserve g (preserve f hx)⟩

def part (i) : A.moves B v →ₗ[ℚ] A.W i v →ₗ[ℚ] B.W i v where
  toFun f := f.val.restrict (f.property i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def grade (i) : A.moves B v →ₗ[ℚ] A.Gr i v →ₗ[ℚ] B.Gr i v where
  toFun f := dropThrough (A.onto i v) (B.gr i v ∘ₗ part i f)
  map_add' f g := LinearMap.ext fun x =>
    map_add (B.gr i v) (part i f (chooseBack (A.onto i v) x)) (part i g (chooseBack (A.onto i v) x))
  map_smul' c f := LinearMap.ext fun x => map_smul (B.gr i v) c (part i f (chooseBack (A.onto i v) x))

lemma grade_gr (i) (f : A.moves B v) (x) :
    grade i f (A.gr i v x) = B.gr i v (part i f x) :=
  drop_apply (A.onto i v) (B.gr i v ∘ₗ part i f)
    (fun y h => (B.gr_zero (part i f y)).mpr (preserve f ((A.gr_zero y).mp h))) x

lemma grade_stay (x) : grade i (A.stay v) x = x := by
  obtain ⟨y,rfl⟩ := A.onto _ _ x
  exact grade_gr i _ _

lemma grade_next (i) (f : A.moves B v) (g : B.moves C v) (x) :
    grade i (nextMove f g) x = grade i g (grade i f x) := by
  obtain ⟨y,rfl⟩ := A.onto _ _ x
  rw [grade_gr, grade_gr, grade_gr]
  rfl

lemma hom_grade {f : ∀ v, A.moves B v} (hf : A.L.Hom B.L (fun v => (f v).val)) (i) :
    (A.Gr i).Hom (B.Gr i) (fun v => grade i (f v)) := by
  have part_hom : (A.F i).Hom (B.F i) (fun v => part i (f v)) :=
    (B.stable i).subtype.of_injective (fun _ => Subtype.val_injective)
      (hf.comp (A.stable i).subtype)
  exact (A.hom_gr i).of_surjective (A.onto i)
    (((B.hom_gr i).comp part_hom).congr_apply fun v x => (grade_gr _ _ _).symm)

def OnBrackets (f : A.moves B v) : Prop :=
  ∀ ⦃i j n⦄ (e : i+j=n) (x y),
    grade n f (A.join e v x y) = B.join e v (grade i f x) (grade j f y)


lemma onBrackets_of_exact {f : A.moves B v}
    (hf : ∀ x y, f.val (A.bracket v x y) = B.bracket v (f.val x) (f.val y)) :
    OnBrackets f := by
  intro i j n e x y
  obtain ⟨x,rfl⟩ := A.onto _ _ x
  obtain ⟨y,rfl⟩ := A.onto _ _ y
  rw [join_gr, grade_gr, grade_gr, grade_gr, join_gr]
  exact congrArg _ (Subtype.ext (hf ..))

lemma OnBrackets.nextMove {f : A.moves B v} {g : B.moves C v}
    (hf : OnBrackets f) (hg : OnBrackets g) : OnBrackets (nextMove f g) := by
  intro i j n e x y
  rw [grade_next,hf,hg,grade_next,grade_next]

lemma gr_trivial (A : Wake G h) (hi : h < i) (x : A.Gr i v) : x = 0 := by
  obtain ⟨x,rfl⟩ := A.onto _ _ x
  rw [gr_zero]
  have m := A.anti hi v x.property
  rw [high,Submodule.mem_bot] at m
  exact m.symm ▸ zero_mem _

end Wake


variable {G : Mesh} {h : ℕ} {H : Cord G} {I J : Type}

/-- A filtered Lie object with the handle and peripheral letters marked.
Package a peripheral letter as a map from the tensor square of the handle.
In the application it factors through the determinant. -/
structure Profile (h : ℕ) (H : Cord G) (I : Type) extends Wake G h where
  handle : ∀ v, H v →ₗ[ℚ] toWake.Gr 1 v
  hom_handle : H.Hom (toWake.Gr 1) handle
  onto_handle : ∀ v, Surjective (handle v)
  hook : I → ∀ v, H.tensor H v →ₗ[ℚ] toWake.Gr 2 v
  hom_hook : ∀ s, (H.tensor H).Hom (toWake.Gr 2) (hook s)
  span : ∀ v, ⊤ ≤ ⨆ s, LinearMap.range (hook s v)
  null : ∀ s v x y, toWake.join (show 2+2=4 from rfl) v (hook s v x) (hook s v y) = 0

namespace Profile
open Wake
variable (P : Profile h H I) (Q : Profile h H J) {v : G.V}

abbrev steps := P.moves Q.toWake

def hooks : Option I → ∀ v, H.tensor H v →ₗ[ℚ] P.Gr 2 v
  | some s => P.hook s
  | none => 0

/-- Signature on the associated graded: action on letters and brackets. -/
structure Sign (c : ℚ) (p : I → Option J) (f : P.steps Q v) : Prop where
  brackets : OnBrackets f
  one : ∀ x, grade 1 f (P.handle v x) = c • Q.handle v x
  two : ∀ s x, grade 2 f (P.hook s v x) = Q.hooks (p s) v x


lemma sign_stay (v) : P.Sign P 1 some (P.stay v) where
  brackets := onBrackets_of_exact (fun _ _ => rfl)
  one x := by rw [one_smul, grade_stay]
  two _ _ := grade_stay _

lemma pre {R : Profile h H I} {c p} {f : P.steps R v} {g : R.steps Q v}
    (hf : P.Sign R 1 some f) (hg : R.Sign Q c p g) :
    P.Sign Q c p (nextMove f g) where
  brackets := hf.brackets.nextMove hg.brackets
  one x := by rw [grade_next, hf.one, one_smul, hg.one]
  two s x := by rw [grade_next, hf.two]; exact hg.two _ _

end Profile

/-- A reductivity witness: select cords including H, closed under tensor,
finite sums and quotients, and every quotient of a selected cord splits. -/
structure Clarity (H : Cord G) where
  select : Cord G → Prop
  base : select H
  tensor : ∀ {X Y}, select X → select Y → select (X.tensor Y)
  pi : ∀ {I : Type} [Finite I] {X : I → Cord G}, (∀ i, select (X i)) → select (Cord.pi X)
  quotient : ∀ {X Y : Cord G} {f}, select X → X.Hom Y f → (∀ v, Surjective (f v)) →
    select Y ∧ ∃ g, Y.Hom X g ∧ ∀ v y, f v (g v y) = y

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Ripple
