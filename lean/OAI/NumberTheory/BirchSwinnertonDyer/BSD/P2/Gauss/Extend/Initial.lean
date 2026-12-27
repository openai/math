module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Gauss.Law
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Gauss.Extend.Term
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Mul
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Rank

/-!
# Initial gauge by the rank test
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Gauss.Extend

open _root_.CategoryTheory CategoryTheory Limits MonoidalCategory SharedCat Format
open scoped Classical

universe u v

-- Uniform blocks of assumptions in this proof.

variable {d : Type} {C : Type u} [Category.{v} C] [Abelian C] [Linear ℚ C]
    [Length C] [MonoidalCategory C] [SymmetricCategory C] [TensorExact C]
    [Length.Multiplicative C]
variable {p : SVal d} {I J : Type} {F : Format (Point d) I} {G : Format (Point d) J}
  {Y Z U V : C} {s t : Finset (Point d)}
  {x y z : Term d C} {a b c r : ℝ}

/-! ## Producing an array from a scalar array and an identity -/

section

inductive Produced (p : SVal d) (F : Format (Point d) I) (A : I → (Y ⟶ Z)) (a b : ℝ) : Prop
  | mk {n m : Type} [Fintype n] [Fintype m] {X : C}
    (L : n → (Y ⟶ X)) (R : m → (X ⟶ Z))
    (S : I × n × m → ℚ)
    (len : len X ≤ a) (cost : p (F.prod (ends n m)) S ≤ b)
    (eq : ∀ i, A i = ∑ z, S (i,z) • (L z.1 ≫ R z.2))

variable {A : I → (Y ⟶ Z)} {B : J → (U ⟶ V)}

private lemma selector {u : Point d} {P : Type*} {f : I → P} (h : F.Local u f) :
    ∃ g : I → I, F.Local u g ∧ ∀ i, f (g i) = f i :=
  ⟨fun i => (show ∃ j, f j = f i from ⟨i,rfl⟩).choose, by
     intro i j e; simp only [h e],
   fun i => (show ∃ j, f j = f i from ⟨i,rfl⟩).choose_spec⟩

lemma Produced.gets
    {C : Type u} [Category.{v} C] [Abelian C] [Linear ℚ C] [Length C] [MonoidalCategory C]
    [SymmetricCategory C] [TensorExact C] [Length.Multiplicative C] {p : SVal d} {I J : Type}
    {F : Format (Point d) I} {G : Format (Point d) J} {Y Z U V : C} {a b : ℝ} {A : I → (Y ⟶ Z)}
    {B : J → (U ⟶ V)}
    (hp : Scalar p) [Fintype I]
    (h : Produced p F A a b) (k : Gets F A G B) :
    Produced p G B a b := by
  obtain @⟨n,m,_,_,X,L,R,S,hx,hS,eq⟩ := h
  obtain ⟨K,f,g,hK,hf,hg,hB⟩ := k
  have := G.finite
  let := Fintype.ofFinite J
  obtain ⟨l,hl,hfl⟩ := selector hf
  obtain ⟨r,hr,hgr⟩ := selector hg
  let n' := (J × I) × n
  let m' := (J × I) × m
  let F' := F.prod (ends n m)
  let G' := G.prod (ends n' m')
  let pair (j : J) (z : I × n × m) : n' × m' :=
    ((l (j,z.1),z.2.1),(r (j,z.1),z.2.2))
  let K' (w : (J × n' × m') × (I × n × m)) :=
    K (w.1.1,w.2.1) * if pair w.1.1 w.2 = w.1.2 then 1 else 0
  have pi : (G'.prod F').Morph (G.prod F) (fun w => (w.1.1,w.2.1)) :=
    fun e => ⟨e.1.1,e.2.1⟩
  have sep : (G'.prod F').Sep K' := by
    apply (hK.comp _ pi).mul
    refine Sep.eq_test (G:=ends n' m') _ _ ?_ (fun e => e.1.2)
    intro x i j e
    constructor
    · rintro rfl; exact Prod.ext (hl (pi e)) (e.2.2.1 rfl)
    · rintro rfl; exact Prod.ext (hr (pi e)) (e.2.2.2 rfl)
  refine .mk (n:=n') (m:=m')
    (fun z => f z.1 ≫ L z.2) (fun z => R z.2 ≫ g z.1)
    _ hx ((hp.restrict F' G' S K' sep).trans hS) ?_
  intro j
  simp only [Finset.sum_smul]
  rw [Finset.sum_comm,hB]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [eq, Preadditive.sum_comp, Preadditive.comp_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl (fun z _ => ?_)
  rw [Fintype.sum_eq_single (pair j (i,z))]
  · simp [K',pair,hfl,hgr,mul_smul]
  · intro w hw; simp [K',Ne.symm hw]

inductive Can (p : SVal d) : Term d C → ℝ → ℝ → Prop
  | intro {I : Type} {F : Format (Point d) I} {Y Z : C} {A : I → (Y ⟶ Z)} {a b : ℝ}
    (h : Produced p F A a b) : Can p (term F A) a b

namespace Can

lemma out (hp : Scalar p) (h : Can p (term F A) a b) : Produced p F A a b := by
  generalize e : term F A = x at h
  cases h with
  | @intro J G _ _ _ _ _ h =>
    have := G.finite
    let := Fintype.ofFinite J
    exact h.gets hp (gets_of_eq e.symm)

lemma mono
    {C : Type u} [Category.{v} C] [Abelian C] [Linear ℚ C] [Length C] [MonoidalCategory C]
    [SymmetricCategory C] [TensorExact C] [Length.Multiplicative C] {p : SVal d} {x : Term d C}
    {a b c r : ℝ}
    (h : Can p x a b) (ha : a ≤ c) (hb : b ≤ r) : Can p x c r := by
  obtain ⟨⟨L,R,S,hx,hS,f⟩⟩ := h
  exact .intro (.mk L R S (hx.trans ha) (hS.trans hb) f)

lemma nonneg
    {C : Type u} [Category.{v} C] [Abelian C] [Linear ℚ C] [Length C] [MonoidalCategory C]
    [SymmetricCategory C] [TensorExact C] [Length.Multiplicative C] {p : SVal d} {x : Term d C}
    {a b : ℝ}
    (hp : Scalar p) (h : Can p x a b) : 0 ≤ a ∧ 0 ≤ b := by
  obtain ⟨⟨_,_,_,hx,hS,_⟩⟩ := h
  exact ⟨(len_nonneg _).trans hx,(hp.nonneg ..).trans hS⟩

lemma yields (hp : Scalar p) (e : Yields x y) (h : Can p x a b) : Can p y a b := by
  induction e with
  | gets k => exact .intro ((h.out hp).gets hp k)
  | refl => exact h
  | trans _ _ f g => exact g (f h)

lemma finite
    {C : Type u} [Category.{v} C] [Abelian C] [Linear ℚ C] [Length C] [MonoidalCategory C]
    [SymmetricCategory C] [TensorExact C] [Length.Multiplicative C]
    (p : SVal d) (x : Term d C) : ∃ a b, Can p x a b := by
  induction x with
  | @term I F Y Z A =>
    have := F.finite
    let := Fintype.ofFinite I
    refine ⟨_,_,.intro (.mk (fun _ : Unit => 𝟙 _) A
      (fun z => if z.1 = z.2.2 then 1 else 0) le_rfl le_rfl ?_)⟩
    simp [Fintype.sum_prod_type]

lemma price_lower (hp : Scalar p) (safe : ∀ X : C, Safe p X)
    (h : Can p x a b) (k : Price p x c) : c ≤ a*b := by
  have ha := (h.nonneg hp).1
  obtain @⟨I,F,t,Y,Z,g⟩ := k
  have := F.finite
  let := Fintype.ofFinite I
  obtain @⟨n,m,_,_,X,L,R,S,hx,hS,f⟩ := h.out hp
  rw [mul_comm a]
  let T : Test d := { I,F,n,m,s:=S,t }
  exact (safe X T g ⟨L,R,f⟩).trans
    (mul_le_mul hS hx (len_nonneg X) ((hp.nonneg ..).trans hS))

lemma prescribed
    {C : Type u} [Category.{v} C] [Abelian C] [Linear ℚ C] [Length C] [MonoidalCategory C]
    [SymmetricCategory C] [TensorExact C] [Length.Multiplicative C] {p : SVal d} {I : Type}
    {Y Z : C}
    (hp : Scalar p) (F : Format (Point d) I) (t : I → ℚ) (g : Y ⟶ Z) :
    Can p (term F (fun i => t i • g)) (rk g) (p F t) := by
  refine .intro (.mk (fun _ : Unit => factorThruImage g)
    (fun _ : Unit => image.ι g) (fun z => t z.1)
    (rk_eq_len_image g).ge (hp.comp_le t Prod.fst (fun e => e.1)) ?_)
  simp

lemma price_upper (hp : Scalar p) (k : Price p x c) :
    ∃ a b, Can p x a b ∧ c = a*b := by
  cases k; exact ⟨_,_,prescribed hp _ _ _,mul_comm ..⟩

lemma mul (hp : Scalar p) (h : Can p x a b) (k : Can p y c r) :
    Can p (x*y) (a*c) (b*r) := by
  obtain ⟨ha,hb⟩ := h.nonneg hp
  obtain @⟨I,F,_,_,A,_,_,@⟨n,m,_,_,X,L,R,S,hx,hS,f⟩⟩ := h
  obtain @⟨J,G,_,_,B,_,_,@⟨n',m',_,_,X',L',R',S',hx',hS',f'⟩⟩ := k
  rw [term_mul]
  refine .intro (.mk (n:=n × n') (m:=m × m')
    (fun z => L z.1 ⊗ₘ L' z.2)
    (fun z => R z.1 ⊗ₘ R' z.2)
    (fun z => S (z.1.1,z.2.1.1,z.2.2.1) * S' (z.1.2,z.2.1.2,z.2.2.2)) ?_ ?_ ?_)
  · rw [len_tensor_obj]
    exact mul_le_mul hx hx' (len_nonneg _) ha
  · apply le_trans _ (mul_le_mul hS hS' (hp.nonneg ..) hb)
    rw [← hp.mul]
    refine hp.comp_le (F:=(F.prod G).prod (ends (n×n') (m×m'))) (fun ij => S ij.1 * S' ij.2) (fun z =>
      ((z.1.1,z.2.1.1,z.2.2.1),(z.1.2,z.2.1.2,z.2.2.2))) ?_
    intro x i j
    simp [ends,Prod.ext_iff]
    aesop
  · intro i
    rw [prodArr, f, f', sum_tensor]
    simp_rw [tensor_sum]
    rw [← Fintype.sum_prod_type']
    apply Fintype.sum_equiv (Equiv.prodProdProdComm ..)
    intro
    rw [q_tensor,tensor_q,mul_smul,tensorHom_comp_tensorHom]
    rfl

private lemma scatter
    {C : Type u} [Category.{v} C] [Abelian C] [Linear ℚ C] [Length C] [MonoidalCategory C]
    [SymmetricCategory C] [TensorExact C] [Length.Multiplicative C] {p : SVal d} {I : Type}
    {F : Format (Point d) I} {Y Z : C}
    (hp : Scalar p) [Fintype I]
    {n m N M : Type} [Fintype n] [Fintype m] [Fintype N] [Fintype M]
    (S : I × n × m → ℚ) (l : n → N) (r : m → M) :
    ∃ T, p (F.prod (ends N M)) T ≤ p (F.prod (ends n m)) S ∧
      ∀ (i : I) (W : N × M → (Y ⟶ Z)),
        ∑ z, T (i,z) • W z = ∑ z, S (i,z) • W (l z.1,r z.2) := by
  let f (z : I × n × m) := (z.1,l z.2.1,r z.2.2)
  refine ⟨_,hp.restrict _ _ S (fun w => if w.1 = f w.2 then 1 else 0) ?_,?_⟩
  · refine Sep.eq_test (G:=F.prod (ends N M)) _ _ (fun e => e.1) ?_
    exact fun e => ⟨e.2.1, fun h => congrArg l (e.2.2.1 h), fun h => congrArg r (e.2.2.2 h)⟩
  · intro i W
    simp only [Finset.sum_smul]
    rw [Finset.sum_comm,Fintype.sum_prod_type,Fintype.sum_eq_single i]
    · refine Finset.sum_congr rfl (fun z _ => ?_)
      rw [Fintype.sum_eq_single (l z.1,r z.2)]
      · simp [f]
      · intro x h; simp [f,h]
    · intro j h; simp [f,Ne.symm h]

lemma add (hp : Scalar p) (hs : OK s) (hb : Allows p s r) (pos : 0 ≤ r)
    (e : SumHere s x y z) (h : Can p x a b) (k : Can p y c b) :
    Can p z (a+c) (r*b) := by
  obtain @⟨I,F,hF,Y,Z,A,B⟩ := e
  have := F.finite
  let := Fintype.ofFinite I
  obtain @⟨n,m,_,_,X,L,R,S,hx,hS,f⟩ := h.out hp
  obtain @⟨n',m',_,_,X',L',R',S',hx',hS',f'⟩ := k.out hp
  obtain ⟨T,kT,g⟩ := scatter (F:=F) (Y:=Y) (Z:=Z) (N:=n ⊕ n') (M:=m ⊕ m')
    hp S Sum.inl Sum.inl
  obtain ⟨T',kT',g'⟩ := scatter (F:=F) (Y:=Y) (Z:=Z) (N:=n ⊕ n') (M:=m ⊕ m')
    hp S' Sum.inr Sum.inr
  refine .intro (.mk
    (Sum.elim (fun i => L i ≫ biprod.inl) (fun i => L' i ≫ biprod.inr))
    (Sum.elim (fun i => biprod.fst ≫ R i) (fun i => biprod.snd ≫ R' i))
    (T+T') ?_ ?_ ?_)
  · rw [len_biprod]; exact add_le_add hx hx'
  · exact (hb _ (hF.prod ((leg_on hs.1 _).prod (leg_on hs.2 _))) _ _).trans
      (mul_le_mul_of_nonneg_left (max_le (kT.trans hS) (kT'.trans hS')) pos)
  · intro
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
    rw [g,g',f,f']; simp

end Can

end

/-! ## Initial gauge by factorization -/

/-- Gauge axioms except the quasitriangle inequality. -/
structure Core (p : SVal d) (q : Term d C → ℝ) : Prop where
  nonneg (x : _) : 0 ≤ q x
  yields {x y : _} (h : Yields x y) : q y ≤ q x
  price {x : _} {a : _} (h : Price p x a) : q x = a
  mul (x y : _) : q (x*y) ≤ q x * q y

def Quasi (q : Term d C → ℝ) (s : Finset (Point d)) (k : ℝ) : Prop :=
  ∀ ⦃x y z⦄, SumHere s x y z → q z ≤ k * max (q x) (q y)

def letters (n : ℕ) (z : Fin n × Fin n) : ℚ := if z.1 = z.2 then 1 else 0

def wire (n : ℕ) : Term d C :=
  term (ends (Fin n) (Fin n)) (fun i => letters n i • 𝟙 (𝟙_ C))

/-- Padding by copies: endpoint identity matrices. -/
inductive Pad : Term d C → ℝ → Prop
  | one : Pad 1 1
  | copies {n : ℕ} (hn : 0 < n) : Pad (wire n) n
  | mul {u v : Term d C} {a b : ℝ} (h : Pad u a) (k : Pad v b) : Pad (u*v) (a*b)

namespace Pad

lemma here
    {C : Type u} [Category.{v} C] [Abelian C] [Linear ℚ C] [Length C] [MonoidalCategory C]
    [SymmetricCategory C] [TensorExact C] [Length.Multiplicative C] {s : Finset (Point d)}
    {x : Term d C} {a : ℝ}
    (h : Pad x a) (hs : OK s) : Here s x := by
  induction h with
  | one => exact .one
  | copies => exact .mk ((leg_on hs.1 _).prod (leg_on hs.2 _)) _
  | mul _ _ h k => exact h.mul k

lemma pos
    {C : Type u} [Category.{v} C] [Abelian C] [Linear ℚ C] [Length C] [MonoidalCategory C]
    [SymmetricCategory C] [TensorExact C] [Length.Multiplicative C] {x : Term d C} {a : ℝ}
    (h : Pad x a) : 0 < a := by induction h <;> positivity

lemma diag (hp : Scalar p) (n) :
    p (ends (Fin n) (Fin n)) (letters n) = n :=
  (hp.diag _).trans (by simp)

lemma price
    {C : Type u} [Category.{v} C] [Abelian C] [Linear ℚ C] [Length C] [MonoidalCategory C]
    [SymmetricCategory C] [TensorExact C] [Length.Multiplicative C] {p : SVal d} {x : Term d C}
    {a : ℝ}
    (hp : Scalar p) (h : Pad x a) : Price p x a := by
  induction h with
  | one => exact .one hp
  | copies => rw [← diag hp]; exact Price.unit ..
  | mul _ _ h k => exact h.mul hp k

lemma can (hp : Scalar p) (h : Pad x a) : Can p x 1 a := by
  induction h with
  | one =>
    simpa [hp.one,Length.Multiplicative.len_unit] using!
      Can.prescribed hp (leg e Unit) (fun _ => 1) (𝟙 (𝟙_ C))
  | @copies n _ =>
    simpa [wire,diag hp,Length.Multiplicative.len_unit] using
      Can.prescribed hp (ends ..) (letters n) (𝟙 (𝟙_ C))
  | mul _ _ h k => simpa using h.mul hp k

lemma repeat_wire (hp : Scalar p) (n) : Can p (wire n : Term d C) n 1 := by
  let F : Format (Point d) _ := ends (Fin n) (Fin n)
  unfold wire
  let f (_ : Fin n) := 𝟙_ C
  have w : Can p (term (leg e Unit) (fun _ => 𝟙 (⨁ f))) n 1 := by
    simpa [hp.one,len_biproduct,f,Length.Multiplicative.len_unit]
      using Can.prescribed hp (leg e Unit) (fun _ => 1) (𝟙 (⨁ f))
  refine w.yields hp (.gets ?_)
  have h := Gets.morph_arrow (F:=leg e Unit) (G:=F) (Y':=𝟙_ C) (Z':=𝟙_ C) (fun _ => 𝟙 (⨁ f)) (fun _ => ())
    (fun _ _ => rfl)
    (fun z => biproduct.ι f z.1) (fun z => biproduct.π f z.2)
    (by intro i j h; dsimp; rw [h.1 rfl])
    (by intro i j h; dsimp; rw [h.2 rfl])
  convert h using 1
  ext ⟨i,j⟩
  by_cases e : i = j
  · subst j; simp [letters,f]
  · simp [letters,e]

end Pad

def Bids (p : SVal d) (x : Term d C) : Set ℝ :=
  {c | ∃ u r a b, Pad u r ∧ Can p (x*u) a b ∧ 0 < a ∧ a*b = c*r}

def cost (p : SVal d) (x : Term d C) := sInf (Bids p x)

lemma bid_of_can
    {C : Type u} [Category.{v} C] [Abelian C] [Linear ℚ C] [Length C] [MonoidalCategory C]
    [SymmetricCategory C] [TensorExact C] [Length.Multiplicative C] {p : SVal d} {x : Term d C}
    {a b : ℝ}
    (h : Can p x a b) (ha : 0 < a) :
    a*b ∈ Bids p x :=
  ⟨1,1,a,b,.one,by simpa,ha,by rw [mul_one]⟩

lemma bids_nonempty (_hp : Scalar p) (x : Term d C) : (Bids p x).Nonempty := by
  obtain ⟨a,b,h⟩ := Can.finite p x
  exact ⟨_,bid_of_can (h.mono (le_max_right 1 a) le_rfl) (by positivity)⟩

lemma bid_nonneg (hp : Scalar p) (h : a ∈ Bids p x) : 0 ≤ a := by
  obtain ⟨u,r,A,B,pad,k,hA,e⟩ := h
  rw [← mul_nonneg_iff_of_pos_right pad.pos, ← e]
  exact mul_nonneg hA.le (k.nonneg hp).2

lemma bids_bdd (hp : Scalar p) : BddBelow (Bids p x) :=
  ⟨0,fun _ => bid_nonneg hp⟩

lemma cost_le (hp : Scalar p) (h : a ∈ Bids p x) : cost p x ≤ a :=
  csInf_le (bids_bdd hp) h

lemma cost_le_of_can (hp : Scalar p) (h : Can p x a b) : cost p x ≤ a*b := by
  have sub : Set.Ioi a ⊆ {a' | cost p x ≤ a'*b} :=
    fun _ he => cost_le hp (bid_of_can (h.mono (le_of_lt he) le_rfl)
      (lt_of_le_of_lt (h.nonneg hp).1 he))
  exact closure_minimal sub (isClosed_le (by fun_prop) (by fun_prop)) (show a ∈ _ by simp)

lemma transfer (hp : Scalar p) (g : ℝ × ℝ → ℝ) (hg : Continuous g)
    (h : ∀ a ∈ Bids p x, ∀ b ∈ Bids p y, c ≤ g (a,b)) :
    c ≤ g (cost p x,cost p y) := by
  have sub : (Bids p x ×ˢ Bids p y) ⊆ {z | c ≤ g z} := fun _ hz => h _ hz.1 _ hz.2
  have cl (x : Term d C) : cost p x ∈ closure (Bids p x) :=
    csInf_mem_closure (bids_nonempty hp _) (bids_bdd hp)
  exact closure_minimal sub (isClosed_le continuous_const hg)
    (show (cost p x, cost p y) ∈ _ by rw [closure_prod_eq]; exact ⟨cl x,cl y⟩)

theorem cost_core (hp : Scalar p) (safe : ∀ X : C, Safe p X) :
    Core p (cost p : Term d C → ℝ) where
  nonneg x := le_csInf (bids_nonempty hp x) (fun _ => bid_nonneg hp)
  yields {x y} h := by
    apply le_csInf (bids_nonempty hp x)
    rintro c ⟨u,r,a,b,pad,k,ha,e⟩
    exact cost_le hp ⟨u,r,a,b,pad,k.yields hp (h.mul_right u),ha,e⟩
  price {x a} h := by
    apply le_antisymm
    · obtain ⟨_,_,k,rfl⟩ := Can.price_upper hp h
      exact cost_le_of_can hp k
    · apply le_csInf (bids_nonempty hp x)
      rintro c ⟨u,r,l,b,pad,k,_,e⟩
      rw [← mul_le_mul_iff_left₀ pad.pos, ← e]
      exact k.price_lower hp safe (h.mul hp (pad.price hp))
  mul x y := by
    apply transfer hp (fun z => z.1*z.2) (by fun_prop)
    rintro c ⟨u,r,a,b,pad,k,ha,e⟩ c' ⟨u',r',a',b',pad',k',ha',e'⟩
    refine cost_le hp ⟨_,_,_,b*b',pad.mul pad', ?_, mul_pos ha ha', ?_⟩
    · rw [mul_mul_mul_comm]; exact k.mul hp k'
    · change (a*a')*(b*b') = (c*c')*(r*r')
      rw [mul_mul_mul_comm,e,e',mul_mul_mul_comm]

private lemma balance (hp : Scalar p) {u : Term d C} {w L : ℝ}
    (pad : Pad u w) (k : Can p (x*u) a b)
    (ha : 0 < a) (e : a*b = c*w) (hle : c ≤ r) (hL : a ≤ L) :
    ∃ u w, Pad u w ∧ Can p (x*u) (2*L) (r*w/L) := by
  have pos := ha.trans_le hL
  let n := ⌈L/a⌉₊
  have diag : Pad (wire n : Term d C) n := .copies (by unfold n; positivity)
  refine ⟨_,_,pad.mul diag,?_⟩
  rw [← mul_assoc]
  refine (k.mul hp (Pad.repeat_wire hp n)).mono ?_ ?_
  · have ce : (n:ℝ)-1 < L/a :=
      sub_lt_iff_lt_add.mpr (Nat.ceil_lt_add_one (by positivity))
    rw [lt_div_iff₀ ha] at ce
    linarith only [ce,hL]
  · rw [mul_one, le_div_iff₀ pos]
    calc
      _ ≤ b * (n*a) := mul_le_mul_of_nonneg_left
        ((div_le_iff₀ ha).mp (Nat.le_ceil _)) (k.nonneg hp).2
      _ = c * (w*n) := by rw [← mul_assoc c, ← e]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hle (mul_nonneg pad.pos.le diag.pos.le)

private lemma clear (hp : Scalar p) {u v : Term d C} {L : ℝ}
    (h : Can p (x*u) c (r*a/L)) (k : Pad v b) :
    Can p (x*(u*v)) c (r*(a*b)/L) := by
  simpa only [mul_one, div_mul_eq_mul_div, mul_assoc] using h.mul hp (k.can hp)

private lemma merge {k : ℝ} (hp : Scalar p) (hs : OK s) (hb : Allows p s k) (pos : 0 ≤ k)
    (h : SumHere s x y z) {u v : Term d C} {w w' L b' c' : ℝ}
    (pu : Pad u w) (i : Can p (x*u) a b) (ha : 0 < a) (e : a*b = c*w) (hle : c ≤ r)
    (pv : Pad v w') (j : Can p (y*v) L b') (e' : L*b' = c'*w') (hle' : c' ≤ r)
    (le : a ≤ L) :
    cost p z ≤ 3*k*r := by
  have hL := ha.trans_le le
  obtain ⟨u,w,pu,i⟩ := balance hp pu i ha e hle le
  have hj : Can p (y*v) L (r*w'/L) := by
    refine j.mono le_rfl ((le_div_iff₀ hL).mpr ?_)
    rw [mul_comm, e']
    exact mul_le_mul_of_nonneg_right hle' pv.pos.le
  have pad := pu.mul pv
  have hj' := clear hp hj pu
  rw [mul_comm v, mul_comm w'] at hj'
  refine cost_le hp ⟨_,_,_,_,pad,
    Can.add hp hs hb pos (h.mul_right (pad.here hs)) (clear hp i pv) hj', by positivity, ?_⟩
  field_simp
  ring

private lemma SumHere.swap
    {C : Type u} [Category.{v} C] [Abelian C] [Linear ℚ C] [Length C] [MonoidalCategory C]
    [SymmetricCategory C] [TensorExact C] [Length.Multiplicative C] {s : Finset (Point d)}
    {x y z : Term d C}
    (h : SumHere s x y z) : SumHere s y x z := by
  obtain ⟨k,A,B⟩ := h
  rw [add_comm]; exact .mk k B A

theorem cost_quasi (hp : Scalar p) (hs : OK s) {k : ℝ} (hb : Allows p s k) (pos : 0 ≤ k) :
    Quasi (cost p : Term d C → ℝ) s (3*k) := by
  intro x y z h
  apply transfer hp (fun z => 3*k * max z.1 z.2) (by fun_prop)
  rintro c ⟨u,w,a,b,pu,i,ha,e⟩ c' ⟨v,w',a',b',pv,j,ha',e'⟩
  rcases le_total a a' with le|le
  · exact merge hp hs hb pos h pu i ha e (le_max_left ..) pv j e' (le_max_right ..) le
  · exact merge hp hs hb pos h.swap pv j ha' e' (le_max_right ..) pu i e (le_max_left ..) le

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Gauss.Extend
