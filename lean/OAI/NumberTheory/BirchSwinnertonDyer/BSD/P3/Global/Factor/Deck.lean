module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Global.Chain
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.MatrixUniversal
import Mathlib.Algebra.Homology.ShortComplex.Ab


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory CategoryTheory.Limits

namespace BSD.P3.Global

open SharedCat
attribute [local instance] Abelian.hasFiniteBiproducts

namespace Factor

universe r
variable {I : Type} {R : Type r} [Ring R]

/-- Additive system of matrix-shaped replies covariant at the target end. -/
structure Deck (R : Type r) [Ring R] where
  (M : Mat R → Type r)
  [add : ∀ α, AddCommGroup (M α)]
  act {α β : Mat R} : Matrix β α R → M α →+ M β
  one {α} (x : M α) : act 1 x = x
  mul {α β γ : Mat R} (a : Matrix β α R) (b : Matrix γ β R) (x : M α) :
    act (b * a) x = act b (act a x)
  plus {α β : Mat R} (a b : Matrix β α R) (x : M α) :
    act (a+b) x = act a x + act b x

attribute [instance] Deck.add

/-- Subquotient data; the bottom group need not lie in the top one. -/
structure Page (D : Deck R) where
  Hi (α : Mat R) : AddSubgroup (D.M α)
  Lo (α : Mat R) : AddSubgroup (D.M α)

namespace Page
variable {D : Deck R} {P Q : Page D}
instance : LE (Page D) where
  le P Q := (∀ α, P.Hi α ≤ Q.Hi α) ∧ ∀ α, P.Lo α ≤ Q.Lo α

abbrev space (P : Page D) (α : Mat R) : AddCommGrpCat.{max 1 r} :=
  AddCommGrpCat.of (ULift.{1} (P.Hi α ⧸ (P.Lo α).comap (P.Hi α).subtype))

variable {α β : Mat R}

def q (P : Page D) (x : D.M α) (hx : x ∈ P.Hi α) : P.space α :=
  ⟨QuotientAddGroup.mk' _ ⟨x,hx⟩⟩

lemma q_surj (x : P.space α) : ∃ y, ∃ hy, P.q y hy = x := by
  obtain ⟨y,hy⟩ := QuotientAddGroup.mk'_surjective _ x.down
  exact ⟨y,y.2,ULift.ext _ _ hy⟩

lemma q_eq {x y : D.M α} (hx hy) : P.q x hx = P.q y hy ↔ x-y ∈ P.Lo α :=
  ULift.ext_iff.trans QuotientAddGroup.eq_iff_sub_mem

lemma q_zero {x : D.M α} (hx) : P.q x hx = 0 ↔ x ∈ P.Lo α :=
  (P.q_eq hx (P.Hi α).zero_mem).trans (by rw [sub_zero])

lemma q_add (x y : D.M α) (hx hy) : P.q (x+y) (add_mem hx hy) = P.q x hx + P.q y hy := rfl

lemma q_congr {x y : D.M α} (hx hy) (e : x=y) : P.q x hx = P.q y hy := by cases e; rfl

def subst (f : D.M α →+ D.M β) (h : P.Hi α ≤ (Q.Hi β).comap f)
    (l : P.Lo α ≤ (Q.Lo β).comap f) : P.space α ⟶ Q.space β :=
  AddCommGrpCat.ofHom <| AddEquiv.ulift.symm.toAddMonoidHom.comp <|
    (QuotientAddGroup.map ((P.Lo α).comap (P.Hi α).subtype) _
      ((f.comp (P.Hi α).subtype).codRestrict _
      (fun x : P.Hi α ↦ h x.2)) (fun _ hx ↦ l hx)).comp AddEquiv.ulift.toAddMonoidHom

lemma subst_q (f : D.M α →+ D.M β) (h l) (x : D.M α) (hx) :
    subst (Q := Q) f h l (P.q x hx) = Q.q (f x) (h hx) := rfl

structure Safe (P : Page D) (σ : Supports I R) (s : Set I) : Prop where
  hi {α β : Mat R} {a : Matrix β α R} (ha : Supp σ s a) :
    P.Hi α ≤ (P.Hi β).comap (D.act a)
  lo {α β : Mat R} {a : Matrix β α R} (ha : Supp σ s a) :
    P.Lo α ≤ (P.Lo β).comap (D.act a)

variable {σ : Supports I R} {s t : Set I}

namespace Safe

variable (g : P.Safe σ s)

abbrev extM (σ : Supports I R) (s : Set I) := Mat.prolong (σ.R s).subtype

lemma supported {X Y : Mat (σ.R s)} (f : X ⟶ Y) :
    Supp σ s ((extM σ s).map f).mat := fun i j ↦ (f.mat i j).2

abbrev on {X Y : Mat (σ.R s)} (f : X ⟶ Y) :=
  subst (P := P) (Q := P)
    (D.act ((extM σ s).map f).mat)
    (g.hi (supported f)) (g.lo (supported f))

@[instance_reducible]
def func : Mat (σ.R s) ⥤ AddCommGrpCat.{max 1 r} where
  obj X := P.space ((extM σ s).obj X)
  map f := g.on f
  map_id X := by
    apply ConcreteCategory.hom_ext
    rintro x
    obtain ⟨x,hx,rfl⟩ := q_surj x
    rw [on, subst_q, ConcreteCategory.id_apply]
    apply q_congr
    rw [CategoryTheory.Functor.map_id]
    exact D.one _
  map_comp f k := by
    apply ConcreteCategory.hom_ext
    intro x
    obtain ⟨x,hx,rfl⟩ := q_surj x
    rw [ConcreteCategory.comp_apply,on,on,on,subst_q,subst_q,subst_q]
    apply q_congr
    rw [CategoryTheory.Functor.map_comp]
    exact D.mul ..

instance : g.func.Additive where
  map_add {_ _ f k} := by
    apply ConcreteCategory.hom_ext
    intro x
    obtain ⟨x,hx,rfl⟩ := q_surj x
    change g.on (f+k) (P.q x hx) = g.on f (P.q x hx) + g.on k (P.q x hx)
    rw [on,on,on,subst_q,subst_q,subst_q,← q_add]
    apply q_congr
    rw [CategoryTheory.Functor.map_add]
    exact D.plus ..

abbrev coeff : σ.Mod s := RObj.ofFunctor g.func
abbrev emb := (RObj.evalOfIso g.func).inv

variable {v : Set I}
abbrev proj {s v : Set I} (i : v ⊆ s) := Mat.prolong (σ.incl i)
abbrev low (i : v ⊆ s) := proj i ⋙ g.func
abbrev η (i : v ⊆ s) : g.low i ⟶ (σ.res g.coeff i).eval :=
  CategoryTheory.Functor.whiskerLeft _ g.emb

lemma η_unit (i : v ⊆ s) :
    (g.η i).app (Mat.unit _) = (σ.res g.coeff i).evalUnit.inv :=
  RObj.evalOfIso_inv_unit g.func

variable (j : Q.Safe σ t) (L : P ≤ Q) (i : v ⊆ s) (i' : v ⊆ t)

def pass (L : P ≤ Q) (i : v ⊆ s) (i' : v ⊆ t) : g.low i ⟶ j.low i' where
  app _ := subst (AddMonoidHom.id _) (L.1 _) (L.2 _)
  naturality X Y f := by
    apply ConcreteCategory.hom_ext
    intro x
    obtain ⟨x,hx,rfl⟩ := q_surj x
    -- both sides definitionally the same on representatives.
    rfl

def travel (L : P ≤ Q) (i : v ⊆ s) (i' : v ⊆ t) :
    σ.res g.coeff i ⟶ σ.res j.coeff i' :=
  RObj.ofFunctorMap (g.pass j L i i')

lemma η_natural :
    g.η i ≫ RObj.evalMap (g.travel j L i i') =
    g.pass j L i i' ≫ j.η i' := by
  apply (Mat.generator _).ext
  rw [NatTrans.comp_app,NatTrans.comp_app,η_unit,η_unit]
  exact RObj.evalUnit_inv_naturality _

abbrev send (x : D.M α) (hx : x ∈ P.Hi α) :=
  (g.emb.app (Mat.of α)) (P.q x hx)

lemma send_surj (α : Mat R) (w : g.coeff.eval.obj (Mat.of α)) :
    ∃ x : D.M α, ∃ hx, g.send x hx = w := by
  obtain ⟨v,rfl⟩ := (ConcreteCategory.bijective_of_isIso (g.emb.app (Mat.of α))).2 w
  obtain ⟨x,hx,rfl⟩ := q_surj (P := P) (α := α) v
  exact ⟨_,hx,rfl⟩

lemma send_eq {x y : D.M α} (hx hy) :
    g.send x hx = g.send y hy ↔ x-y ∈ P.Lo α :=
  (ConcreteCategory.bijective_of_isIso (g.emb.app (Mat.of α))).1.eq_iff.trans (q_eq _ _)

lemma send_zero {x : D.M α} (hx) (e : x ∈ P.Lo α) : g.send x hx = 0 := by
  rw [send,(q_zero hx).mpr e]
  exact (g.emb.app _).hom.map_zero

lemma travel_send (X : Mat (σ.R v)) (x : D.M (Mat.of X)) (hx) :
    ((RObj.evalMap (g.travel j L i i')).app X) (g.send x hx) =
      j.send x (L.1 _ hx) :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (g.η_natural j L i i') X) (P.q _ hx)

lemma eval_send {X Y : Mat (σ.R s)} (f : X ⟶ Y) (x : D.M (Mat.of X)) (hx) :
    (g.coeff.eval.map f) (g.send x hx) =
    g.send (D.act ((extM σ s).map f).mat x) (g.hi (supported f) hx) :=
  ConcreteCategory.congr_hom (g.emb.naturality f).symm (P.q x hx)

end Safe

end Page

section

open HomologicalComplex

variable {K L : CochainComplex AddCommGrpCat ℤ} {k : ℤ}

def Represents (K : CochainComplex AddCommGrpCat ℤ) (k : ℤ)
    (x : K.X k) (z : K.homology k) : Prop :=
  K.homologyι k z = K.pOpcycles k x

lemma Represents.exists (x : K.X k) (e : K.d k (k+1) x = 0) : ∃ z, Represents K k x z := by
  let S := ShortComplex.mk _ _ (K.homologyι_comp_fromOpcycles k (k+1))
  apply (S.ab_exact_iff.mp (S.exact_of_f_is_kernel
    (K.homologyIsKernel k _ (by simp)))) (K.pOpcycles k x)
  exact (ConcreteCategory.congr_hom (K.p_fromOpcycles k (k+1)) x).trans e

lemma Represents.zero {x : K.X k} (h : Represents K k x 0) :
    ∃ y, K.d (k-1) k y = x := by
  let S := ShortComplex.mk _ _ (K.d_pOpcycles (k-1) k)
  exact S.ab_exact_iff.mp (S.exact_of_g_is_cokernel
    (K.opcyclesIsCokernel _ k (by simp))) x (h.symm.trans (K.homologyι k).hom.map_zero)

lemma Represents.unique {x z z'} (h : Represents K k x z) (h' : Represents K k x z') :
    z = z' :=
  ((AddCommGrpCat.mono_iff_injective (K.homologyι k)).mp inferInstance) (h.trans h'.symm)

lemma Represents.map {x z} (h : Represents K k x z) (f : K ⟶ L) :
    Represents L k (f.f k x) (homologyMap f k z) := by
  exact (ConcreteCategory.congr_hom (homologyι_naturality f k) z).trans <|
    (congrArg (fun w ↦ opcyclesMap f k w) h).trans <|
    ConcreteCategory.congr_hom (p_opcyclesMap f k) x

lemma Represents.move {x z} (h : Represents K k x z) (f : K ⟶ L)
    {y} (e : f.f k x = y) : Represents L k y (homologyMap f k z) :=
  e ▸ h.map f

end

variable {σ : Supports I R}

/-- A cycle at one block. -/
structure PathCycle (D : Deck R) (S : Series σ) (k : ℤ) (b : Block I) where
  page : Page D
  safe : page.Safe σ b.s
  x : D.M (S.col b k)
  mem : x ∈ page.Hi _
  diff : D.act (S.md b k (k+1)) x ∈ page.Lo _

namespace PathCycle

variable {D : Deck R} {S : Series σ} {k : ℤ} {b c : Block I}

/-- Relating cycles at consecutive blocks. -/
structure Step (X : PathCycle D S k b) (Y : PathCycle D S k c)
    (a : Block I) (h : Disjoint b.s c.s) where
  page : Page D
  safe : page.Safe σ (b.s ∪ a.s ∪ c.s)
  f : X.page ≤ page
  g : page ≤ Y.page
  pq {p q : Matrix (Mat.unit R) (Mat.unit R) R} (hp : Supp σ (b.s ∪ a.s) p) (hq : Supp σ (a.s ∪ c.s) q)
    {w : D.M (Mat.unit R)} (hw : w ∈ X.page.Hi _) : D.act p (D.act q w) ∈ Y.page.Lo _
  transfer : D.act ((S.hop b c h).mat k) X.x = Y.x

abbrev moduleOf (X : PathCycle D S k b) := X.safe.coeff
abbrev data (X : PathCycle D S k b) := X.safe.send X.x X.mem

open Page.Safe

lemma closed (X : PathCycle D S k b) :
    ((S.eval b).obj X.moduleOf).d k (k+1) X.data = 0 :=
  (X.safe.eval_send ((S.K b).d k (k+1)) X.x X.mem).trans <|
    X.safe.send_zero _ X.diff

lemma lift (X : PathCycle D S k b)
    (hz : Represents ((S.eval b).obj X.moduleOf) k X.data 0) :
    ∃ y, y ∈ X.page.Hi _ ∧ X.x - D.act (S.md b (k-1) k) y ∈ X.page.Lo _ := by
  obtain ⟨w,e⟩ := hz.zero
  obtain ⟨y,hy,rfl⟩ := X.safe.send_surj (S.col b (k-1)) w
  exact ⟨_,hy,(X.safe.send_eq X.mem _).mp
    (e.symm.trans (X.safe.eval_send ((S.K b).d (k-1) k) y hy))⟩

namespace Step

variable {X : PathCycle D S k b} {Y : PathCycle D S k c}
variable {a : Block I} {h : Disjoint b.s c.s}

def link (L : Step X Y a h) : σ.Link b a c X.moduleOf Y.moduleOf where
  N := L.safe.coeff
  f := X.safe.travel L.safe L.f Set.Subset.rfl
    (Set.subset_union_left.trans Set.subset_union_left)
  g := L.safe.travel Y.safe L.g Set.subset_union_right Set.Subset.rfl
  pq p q := by
    apply ConcreteCategory.hom_ext
    intro w
    obtain ⟨w,hw,rfl⟩ := Page.q_surj w
    let u := (Mat.scalar (p : R)).mat
    let v := (Mat.scalar (q : R)).mat
    have hu : Supp σ (b.s ∪ a.s) u := fun _ _ ↦ p.2
    have hv : Supp σ (a.s ∪ c.s) v := fun _ _ ↦ q.2
    have hu' := hu.mono (Set.subset_union_left (t := c.s))
    have hv' := hv.mono (Set.union_subset_union_left _
        (Set.subset_union_right (s := b.s)))
    exact (Page.q_zero (L.g.1 _ (L.safe.hi hu'
      (L.safe.hi hv' (L.f.1 _ hw))))).mpr (L.pq hu hv hw)

lemma match_repr (L : Step X Y a h) {z}
    (r : Represents ((S.eval b).obj X.moduleOf) k X.data z) :
    Represents ((S.eval c).obj Y.moduleOf) k Y.data (S.linkH L.link h k z) := by
  let i := Set.union_subset_union_left c.s (Set.subset_union_left (s:=b.s) (t:=a.s))
  let T := S.transfer b c h (σ.res L.safe.coeff i)
  have h₁ : ((S.eval b).map L.link.f).f k X.data = L.safe.send X.x (L.f.1 _ X.mem) :=
    X.safe.travel_send L.safe L.f Set.Subset.rfl
      (Set.subset_union_left.trans Set.subset_union_left) ((S.K b).X k) X.x X.mem
  have r₁ := r.move ((S.eval b).map L.link.f) h₁
  have hy : Y.x ∈ L.page.Hi _ := by
    rw [← L.transfer]
    exact L.safe.hi ((S.hop_supp b c h k).mono i) (L.f.1 _ X.mem)
  have h₂ : T.f k (L.safe.send X.x (L.f.1 _ X.mem)) = L.safe.send Y.x hy := by
    refine (L.safe.eval_send ((proj i).map ((S.trans b c h).f k)) X.x
      (L.f.1 _ X.mem)).trans ?_
    apply (send_eq ..).mpr
    change D.act ((S.hop b c h).mat k) X.x - Y.x ∈ L.page.Lo _
    rw [L.transfer,sub_self]
    exact zero_mem _
  have r₂ := r₁.move T h₂
  have h₃ : ((S.eval c).map L.link.g).f k (L.safe.send Y.x hy) = Y.data :=
    L.safe.travel_send Y.safe L.g Set.subset_union_right Set.Subset.rfl
      ((S.K c).X k) Y.x hy
  have r₃ := r₂.move ((S.eval c).map L.link.g) h₃
  exact r₃

end Step

/-- Path condition as an obstruction lifting principle. -/
lemma finish {n} {p : PathShape I n} (van : S.Vanishes k p)
    (X : ∀ i, PathCycle D S k (p.v i))
    (L : ∀ i : Fin n, Step (X i.castSucc) (X i.succ) (p.a i) (p.vv_succ i)) :
    let Z := X (Fin.last n)
    ∃ y, y ∈ Z.page.Hi _ ∧
      Z.x - D.act (S.md (p.v (Fin.last n)) (k-1) k) y ∈ Z.page.Lo _ := by
  choose z r using fun i => Represents.exists
    (K := (S.eval (p.v i)).obj (X i).moduleOf) (k := k) (X i).data (X i).closed
  have e := van (fun i => (X i).moduleOf) (fun i => (L i).link) z
    (fun i => ((L i).match_repr (r _)).unique (r _))
  exact (X _).lift (e ▸ r (Fin.last _))

end PathCycle
end Factor

end BSD.P3.Global

end OAI.NumberTheory.BirchSwinnertonDyer
