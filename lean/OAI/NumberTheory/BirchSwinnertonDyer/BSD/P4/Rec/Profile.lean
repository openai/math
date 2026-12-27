module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rec.Layers
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Raise

/-! # Arithmetic lane estimates -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits
open Category Preadditive

namespace BSD.P4.Rec

open Depth _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

variable {C : Type*} [Category C] [Preadditive C] [RankCat C] [IntegralCat C]
  {T : TameSys C} {r : Regime}
variable {I J : Type} {u : I → ℝ} {v : J → ℝ}


/-- Through the arithmetic construction we live in weak depth but
prove estimates including common denominators. The constant `a`
is a uniform lower delay bound (lo). Here budgets and upper delays
can always be taken constant through families. -/
def ChargeAt (u : I → ℝ) (a : ℝ) {X Y : I → RCat T r}
    (f : ∀ i, X i ⟶ Y i) : Prop :=
  ∃ l : Label, a ≤ l.a ∧ SRWt T r u (fun _ => l) (fun i => (f i).mat)

def EasyAt (u : I → ℝ) (X : I → RCat T r) : Prop :=
  RTame T.integral u (fun i => (X i).seq)

variable {X Y Z : I → RCat T r} {a b c : ℝ} {f g : ∀ i, X i ⟶ Y i}

lemma ChargeAt.source : ChargeAt u a f → EasyAt u X
  | ⟨_, _, h⟩ => h.isource

lemma ChargeAt.target : ChargeAt u a f → EasyAt u Y
  | ⟨_, _, h⟩ => h.itarget

lemma ChargeAt.potent (i : I) : ChargeAt u a f → (f i).Potent
  | ⟨_, _, h⟩ => h.potent i

lemma EasyAt.rtame (h : EasyAt u X) :
    RTame T.integral u (fun i => (X i).seq) := h

lemma EasyAt.integral (h : EasyAt u X) (i : I) : (X i).Integral :=
  h.rtame.int i


namespace ChargeAt

lemma weaken (h : ChargeAt u a f) (e : b ≤ a) : ChargeAt u b f :=
  let ⟨_, lo, h⟩ := h
  ⟨_, e.trans lo, h⟩

lemma congr (h : ChargeAt u a f) (e : ∀ i, f i = g i) : ChargeAt u a g :=
  (funext e : f = g) ▸ h

variable [T.Law]

lemma reindex (h : ChargeAt u a f) (s : J → I) (e : Poly v (fun j => u (s j))) :
    ChargeAt v a (fun j => f (s j)) :=
  let ⟨_, lo, h⟩ := h
  ⟨_, lo, (h.reindex s).mono e⟩

variable [T.RankComplete]

lemma zero (hx : EasyAt u X) (hy : EasyAt u Y) :
    ChargeAt u a (fun i => (0 : X i ⟶ Y i)) :=
  ⟨.single a 1 one_pos, le_rfl, SRWt.zero hx hy⟩

lemma id (hx : EasyAt u X) :
    ChargeAt u 0 (fun i => 𝟙 (X i)) :=
  ⟨.basic, le_rfl, SRWt.id hx⟩

lemma neg (h : ChargeAt u a f) : ChargeAt u a (fun i => -f i) :=
  let ⟨_, lo, h⟩ := h
  ⟨_, lo, h.neg⟩

lemma add (h : ChargeAt u a f) (k : ChargeAt u a g) :
    ChargeAt u a (fun i => f i + g i) :=
  let ⟨_, l, h⟩ := h
  let ⟨_, m, k⟩ := k
  ⟨_, le_min l m, h.add_sup k⟩

lemma sub (h : ChargeAt u a f) (k : ChargeAt u a g) :
    ChargeAt u a (fun i => f i - g i) := by
  simpa only [sub_eq_add_neg] using h.add k.neg

lemma sum {P : Type*} {q : P → ∀ i, X i ⟶ Y i}
    (hx : EasyAt u X) (hy : EasyAt u Y) (h : ∀ j, ChargeAt u a (q j))
    (s : Finset P) :
    ChargeAt u a (fun i => ∑ j ∈ s, q j i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero hx hy
  | insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (h j).add ih

variable [T.integral.RankComplete] {k : ∀ i, Y i ⟶ Z i}

lemma comp (h : ChargeAt u a f) (p : ChargeAt u b k) :
    ChargeAt u (a+b) (fun i => f i ≫ k i) :=
  let ⟨_, l, h⟩ := h
  let ⟨_, m, p⟩ := p
  ⟨_, add_le_add l m, h.comp p (.const ..) (.const ..)⟩

lemma then0 (h : ChargeAt u a f) (p : ChargeAt u 0 k) :
    ChargeAt u a (fun i => f i ≫ k i) := by simpa only [add_zero] using h.comp p

lemma start0 (h : ChargeAt u 0 f) (p : ChargeAt u a k) :
    ChargeAt u a (fun i => f i ≫ k i) := by simpa only [zero_add] using h.comp p

end ChargeAt

section
variable [T.Law]

lemma EasyAt.reindex (h : EasyAt u X) (s : J → I) (e : Poly v (fun j => u (s j))) :
    EasyAt v (fun j => X (s j)) :=
  (h.rtame.reindex s).mono e

lemma EasyAt.glue (p : I → Prop)
    (h : EasyAt (fun i : {i // p i} => u i) (fun i => X i))
    (k : EasyAt (fun i : {i // ¬p i} => u i) (fun i => X i)) :
    EasyAt u X :=
  RTame.glue p h k

lemma ChargeAt.glue (p : I → Prop)
    (h : ChargeAt (fun i : {i // p i} => u i) a (fun i => f i))
    (k : ChargeAt (fun i : {i // ¬p i} => u i) a (fun i => f i)) :
    ChargeAt u a f :=
  let ⟨l, hl, h⟩ := h
  let ⟨m, hm, k⟩ := k
  ⟨l⊔m, le_min hl hm, SRWt.glue p
    (h.weaken fun _ => le_sup_left)
    (k.weaken fun _ => le_sup_right)⟩

lemma ChargeAt.const {A B : RCat T r} {d : A ⟶ B} (u : I → ℝ) (h : d.Potent) :
    ∃ lo, ChargeAt u lo (fun _ => d) :=
  let ⟨l, h⟩ := MatSystem.Hom.potent_iff.mp h
  ⟨_, l, le_rfl, h.const u⟩

end

abbrev intParam : ℤ → ℝ := (↑)
abbrev Easy := EasyAt (T := T) (r := r) intParam
abbrev ChargedLo := ChargeAt (T := T) (r := r) intParam


lemma poly_plus (m : ℤ) : Poly intParam (fun i => intParam (i+m)) := by
  simpa only [intParam, Int.cast_add] using (Poly.refl intParam).add (.const _ (m:ℝ))

lemma poly_minus (m : ℤ) : Poly intParam (fun i => intParam (i-m)) :=
  poly_plus (-m)

lemma poly_rest (b : Rest) : Poly intParam (fun i => intParam (b.idx i)) := by
  cases b
  · exact poly_minus 1
  · exact .refl _

variable {A B : ℤ → RCat T r} {z : ∀ i, A i ⟶ B i}
section
variable [T.Law]

lemma ChargeAt.plus (h : ChargedLo a z) (m : ℤ) :
    ChargedLo a (fun i => z (i+m)) :=
  h.reindex _ (poly_plus m)

lemma EasyAt.plus (h : Easy A) (m : ℤ) :
    Easy (fun i => A (i+m)) :=
  h.reindex _ (poly_plus m)

lemma ChargeAt.minus (h : ChargedLo a z) (m : ℤ) :
    ChargedLo a (fun i => z (i-m)) :=
  h.reindex _ (poly_minus m)

lemma EasyAt.minus (h : Easy A) (m : ℤ) :
    Easy (fun i => A (i-m)) :=
  h.reindex _ (poly_minus m)

lemma ChargeAt.rest (h : ChargedLo a z) (m : Rest) :
    ChargedLo a (fun i => z (m.idx i)) :=
  h.reindex _ (poly_rest m)

lemma EasyAt.rest (h : Easy A) (m : Rest) :
    Easy (fun i => A (m.idx i)) :=
  h.reindex _ (poly_rest m)

end
end BSD.P4.Rec

end OAI.NumberTheory.BirchSwinnertonDyer
