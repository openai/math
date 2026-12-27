module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Compress.ReflTier
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Tag
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Flow

/-!
The hardware cost of key-value consistency, using **one tag**.

We first assume a full table of records (each key and value carried by bit wires
from the input pins), as many records as the tag capacity.
Guess a receipt array (address, key, value). Demand it be strictly sorted
on (key,address), and neighbors with equal keys have equal values.
Use the tag to check receipts against records in the original array and enforce
that receipt addresses give a permutation. Thus a unique extension if records
consistent, none otherwise.

Then derive a more general rule which simultaneously does ROM lookup.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Reflex.KV

open Function Compress.Source
open scoped Classical
variable {α β : Type} [View α] [View β] {c g w : ℕ}

lemma mono {d} {x : α → ℚ} (h : Tagged g w c x) (hd : c ≤ d) : Tagged g w d x := by
  obtain ⟨y,e,h⟩ := h
  exact ⟨y,e.mono hd,h⟩

/-- Push then contract. -/
lemma push [Fintype α] [DecidableEq β]
    {x : α → ℚ} (h : Easy c x) {out : α → β} (o : Wired out)
    {t : α → TagTape g w} (wt : Wired t) :
    Tagged g w c (fun b ↦ ∑ a, if out a = b ∧ (t a).Valid then x a else 0) := by
  refine ⟨_,h.map (o.pair wt), fun b ↦ ?_⟩
  simp only [Prod.mk.injEq]
  simp_rw [Finset.ite_sum_zero]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Fintype.sum_eq_single (t a)]
  · split_ifs with q <;> simp_all
  · intro _ ne
    simp [Ne.symm ne]

lemma map [Fintype α] [DecidableEq β]
    {x : α → ℚ} (h : Tagged g w c x) {out : α → β} (o : Wired out) :
    Tagged g w c (fun b ↦ ∑ a, if out a = b then x a else 0) := by
  obtain ⟨y,e,h⟩ := h
  convert push e (o.comp Wired.id.fst) Wired.id.snd using 1
  funext b
  simp only [Fintype.sum_prod_type,h, Finset.ite_sum_zero, ite_and]

lemma sum [Fintype α] [Fintype β]
    {x : α × β → ℚ} (h : Tagged g w c x) :
    Tagged g w c (fun a ↦ ∑ b, x (a,b)) := by
  convert map h Wired.id.fst using 1
  funext a
  conv_rhs => rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp

variable {I K V : Type}

def Agree (x : I → K × V) : Prop := ∀ i j, (x i).1 = (x j).1 → (x i).2 = (x j).2

namespace Sorter

abbrev D (d : ℕ) := Fin (2^d)
abbrev Receipt (g k v : ℕ) := D g × D k × D v

variable {k v : ℕ}

def rel (r s : Receipt g k v) : Bool :=
  decide (r.2.1 < s.2.1) ||
    (decide (r.2.1 = s.2.1) && decide (r.1 < s.1) && decide (r.2.2 = s.2.2))

lemma trans {r s t : Receipt g k v} (h : rel r s) (h' : rel s t) : rel r t := by
  simp [rel] at *
  rcases h with a | ⟨⟨b,c⟩,d⟩ <;> rcases h' with a' | ⟨⟨b',c'⟩,d'⟩
  · exact .inl (a.trans a')
  · exact .inl (by rw [← b']; exact a)
  · exact .inl (by rw [b]; exact a')
  · exact .inr ⟨⟨b.trans b',c.trans c'⟩, d.trans d'⟩

abbrev Bill (g k v : ℕ) := D g → Receipt g k v

def edge (x : Bill g k v) (i : D g) : Bool :=
  if h : i.val + 1 < 2^g then rel (x i) (x ⟨_,h⟩) else true

lemma chain (x : Bill g k v) (e : edge x = fun _ ↦ true)
    {i j : D g} (h : i < j) : rel (x i) (x j) := by

  suffices ∀ n : ℕ, i.val < n → ∀ l : n < 2^g, rel (x i) (x ⟨n,l⟩) from this j.val h j.isLt
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => intro l; simpa [edge,l] using congrFun e i
  | succ n _ ih =>
    intro l
    refine trans (ih (by omega)) ?_
    simpa [edge,l] using congrFun e ⟨n,by omega⟩

abbrev Table (g k v : ℕ) := D g → D k × D v

variable (f : Table g k v) (enc : D k × D v → BitVec w)

def tag (x : Bill g k v) : TagTape g w :=
  (fun i ↦ (x i).1, fun i ↦ enc (f i), fun i ↦ enc (x i).2)

abbrev key (i : D g) := (f i).1.val

def proper : Bill g k v := fun i ↦
  let j := StableSort.sorted (key f) i
  (j,f j)

lemma uniq (inj : Injective enc) (x : Bill g k v) :
    (tag f enc x).Valid ∧ edge x = (fun _ ↦ true) ↔ Agree f ∧ x = proper f := by
  constructor
  · rintro ⟨⟨b,v⟩,e⟩
    let a i := (x i).1
    have g i : f (a i) = (x i).2 := inj (v i).symm
    constructor
    · intro p q
      obtain ⟨i,rfl⟩ : ∃ i, a i = p := b.2 _
      obtain ⟨j,rfl⟩ : ∃ i, a i = q := b.2 _
      rw [g,g]
      rcases lt_trichotomy i j with h | rfl | h

      · intro h'
        exact (by simpa [rel,h'] using chain x e h : _ ∧ _).2
      · simp
      · intro h'
        symm
        exact (by simpa [rel,h'] using chain x e h : _ ∧ _).2
    · have ha := (StableSort.unique (key f) a).mp (by
        intro i j h
        simp only [comp_apply, StableSort.code, key,g]
        have r := chain x e h
        simp [rel] at r
        rcases r with l | ⟨⟨eq,l⟩,_⟩
        · calc
            _ < _ + _ := Nat.add_lt_add_left (a i).2 _
            _ ≤ _ := by rw [← Nat.succ_mul]; exact (Nat.mul_le_mul_right _ l).trans (Nat.le_add_right ..)
        · rw [eq]; exact Nat.add_lt_add_left l _)
      funext i
      simp only [proper, ← ha,g,a]
  · rintro ⟨h,rfl⟩
    let s := StableSort.sorted (key f)
    refine ⟨⟨s.bijective, fun _ ↦ rfl⟩, ?_⟩
    have aux {i j} (l : i < j) : rel (proper f i) (proper f j) := by
      simp [rel, proper]
      have g := ((StableSort.unique (key f) s).mpr rfl) l
      have m : (f (s i)).1 ≤ (f (s j)).1 := StableSort.mono (key f) l.le
      rcases m.eq_or_lt with m|m
      · simp only [comp_apply,StableSort.code,key,m,Nat.add_lt_add_iff_left] at g
        exact .inr ⟨⟨m,g⟩,h _ _ m⟩
      · exact .inl m
    funext i
    unfold edge
    split
    · exact aux (Nat.lt_succ_self _)
    · rfl

lemma bin {d} (f : Bool → Bool → Bool) {u v : α → Bool} (l : Reads c id u) (r : Reads d id v) :
    Reads (c+d+1) id (fun a ↦ f (u a) (v a)) :=
  (l.pair r).trans (Honors.binary (fun x ↦ f x.1 x.2) _).reads

lemma ltFin {x y : α → D k} (l : Wired x) (r : Wired y) :
    Reads (0+64*(k+1)) id (fun a ↦ decide (x a < y a)) :=
  (Reads.wired id ((Wired.finVal.comp l).pair (Wired.finVal.comp r))).trans
    (Honors.nat_lt (fun a ↦ (x a).2) (fun a ↦ (y a).2)).reads

lemma eqFin {x y : α → D k} (l : Wired x) (r : Wired y) :
    Reads (0 + 2*k) id (fun a ↦ decide (x a = y a)) :=
  (Reads.wired id (l.pair r)).trans (Honors.eq ((Box.fin k).thin.fits _)).reads

lemma run : Runs (Fintype.card (D g) * (128*(g+k+v+2))) (@edge g k v) :=
  Reads.pi_const (fun i ↦ by
    unfold edge
    split
    next h =>
      have r := (Wired.id (α := Bill g k v)).app i
      have s := (Wired.id (α := Bill g k v)).app ⟨_,h⟩
      exact (bin Bool.or (ltFin r.snd.fst s.snd.fst)
        (bin Bool.and (bin Bool.and (eqFin r.snd.fst s.snd.fst) (ltFin r.fst s.fst))
          (eqFin r.snd.snd s.snd.snd))).mono (by omega)
    · exact (Reads.const _ _).mono (by omega))

lemma easy :
    Easy (2^g * (256*(g+k+v+2))) (fun x : Bill g k v ↦ if edge x = (fun _ ↦ true) then 1 else 0) := by
  have h := ((Box.fin g).prod ((Box.fin k).prod (Box.fin v))).fun_type (D g)
  exact ((h.easy.graph run).pull (Wired.id.pair (.const (fun _ ↦ true))) Wired.id.fst
    (fun _ ↦ rfl)).mono (by rw [← mul_add]; exact Nat.mul_le_mul (by simp [D]) (by omega))

lemma full [Fintype α]
    (wf : k+v ≤ w) {f : α → Table g k v} (o : Wired f)
    {x : α → ℚ} (hx : Easy c x) :
    Tagged g w (c+2^g * (256*(g+k+v+2))) (fun a ↦ if Agree (f a) then x a else 0) := by
  obtain ⟨enc,e,inj⟩ := (((Box.fin k).prod (Box.fin v)).mono wf).thin.pack
  have ht : Wired (fun p : α × Bill g k v ↦ tag (f p.1) enc p.2) :=
    .pair (.pi fun i ↦ (Wired.id.snd.app i).fst)
      (.pair (.pi fun i ↦ e.comp ((o.comp Wired.id.fst).app i))
        (.pi fun i ↦ e.comp (Wired.id.snd.app i).snd))
  convert push (hx.tensor easy) Wired.id.fst ht using 1
  funext a
  rw [Fintype.sum_prod_type,Fintype.sum_eq_single a]
  · simp only [true_and,mul_ite,mul_one,mul_zero, ← ite_and,uniq _ _ inj]
    by_cases b : Agree (f a) <;> simp [b]
  · intro _ ne; simp [ne]

end Sorter

lemma pack {k} (h : Thin k α) : ∃ e : α → Sorter.D k, Wired e ∧ Injective e := by
  obtain ⟨_,e,i⟩ := h.pack
  exact ⟨_, Wired.bvFin.comp e, fun _ _ t ↦ i (BitVec.eq_of_toNat_eq (congrArg Fin.val t))⟩

lemma basic [View K] [View V] [Fintype α] [Fintype I] [Nonempty I]
    {k v} (tk : Thin k K) (tv : Thin v V) (wf : k+v ≤ w) (size : Fintype.card I ≤ 2^g)
    {f : α → I → K × V} (o : Wired f)
    {x : α → ℚ} (hx : Easy c x) :
    Tagged g w (c+2^g * (256*(g+k+v+2))) (fun a ↦ if Agree (f a) then x a else 0) := by
  obtain ⟨ek,ke,ki⟩ := pack tk
  obtain ⟨ev,ve,vi⟩ := pack tv
  obtain ⟨t,s⟩ : ∃ t : Sorter.D g → I, Surjective t :=
    ⟨_,invFun_surjective ((Fin.castLE_injective size).comp (Fintype.equivFin I).injective)⟩
  convert Sorter.full wf (.pi fun i ↦ (ke.comp (o.app (t i)).fst).pair
    (ve.comp (o.app (t i)).snd)) hx using 1
  simp only [Agree,ki.eq_iff,vi.eq_iff]
  simp [s.forall]

abbrev Answer := Bool × Bool

def sign (a : Answer) : ℚ := if a.1 then if a.2 then -1 else 1 else 0

lemma easy_sign : Easy 3 sign :=
  (((Box.bool.prod Box.bool).easy.mulSign Wired.id.snd).filter_eq Wired.id.fst (.const true))

def answer (x : ℚ) : Answer := (decide (x ≠ 0), decide (x ≠ 1))

lemma sign_answer {x} (d : Dig x) : sign (answer x) = x := by
  rcases d with rfl|rfl|rfl <;> decide +kernel

variable {U J : Type}

def extend (k0 : K) (v0 : V) (u0 : U) (f : I → K × V) (t : U → Answer) (q : J → U)
    (guess : J → Answer) :
    I ⊕ U ⊕ J → (Bool × K × U) × (V × Answer)
  | .inl i => ((false,(f i).1,u0),(f i).2,default)
  | .inr (.inl u) => ((true,k0,u),v0,t u)
  | .inr (.inr j) => ((true,k0,q j),v0,guess j)

lemma extend_ok (k0 : K) (v0 : V) (u0 : U) (f : I → K × V) (t : U → Answer) (q : J → U)
    (guess : J → Answer) :
    Agree (extend k0 v0 u0 f t q guess) ↔ Agree f ∧ guess = t ∘ q := by
  constructor
  · intro h
    constructor
    · intro i j e
      simpa [extend] using h (.inl i) (.inl j) (by simp [extend,e])
    · funext j; simpa [extend] using h (.inr (.inr j)) (.inr (.inl (q j))) rfl

  · rintro ⟨h,rfl⟩ (i|i|i) (j|j|j) <;> simp [extend]
    · exact h _ _
    all_goals exact fun e ↦ congrArg _ e

lemma rule [View K] [View V] [View U] [Fintype α] [Fintype I] [Fintype J] [Fintype U]
    (k0 : K) (v0 : V) (u0 : U)
    {k v d} (tk : Thin k K) (tv : Thin v V) (tu : Thin d U)
    (wf : k+v+d+3 ≤ w) (size : Fintype.card I + Fintype.card U + Fintype.card J ≤ 2^g)
    {f : α → I → K × V} (o : Wired f)
    {t : α → U → Answer} {q : α → J → U} (table : Wired t) (query : Wired q)
    {x : α → ℚ} (hx : Easy c x) :
    Tagged g w (c+2^g * (512*(g+w+2)))
      (fun a ↦ if Agree (f a) then x a * ∏ j, sign (t a (q a j)) else 0) := by
  have wire : Wired (fun a : α × (J → Answer) ↦
      extend k0 v0 u0 (f a.1) (t a.1) (q a.1) a.2) := by
    refine .pi ?_
    rintro (i|u|j)
    · have e := (o.comp (Wired.id (α := α × (J → Answer))).fst).app i
      exact .pair (.pair (.const _) (.pair e.fst (.const _))) (.pair e.snd (.const _))
    · exact .pair (.const _) (.pair (.const _) ((table.comp Wired.id.fst).app u))
    · exact .pair (.pair (.const _) (.pair (.const _) ((query.comp Wired.id.fst).app j)))
        (.pair (.const _) (Wired.id.snd.app j))

  have : Nonempty U := ⟨u0⟩
  have h := sum (basic (Thin.bool.prod (tk.prod tu)) (tv.prod (Thin.bool.prod Thin.bool))
    (w := w) (by omega) (g := g) (by simpa [← add_assoc]) wire
    (hx.tensor (Easy.pi (fun _ : J ↦ easy_sign))))
  convert mono h ?_ using 1
  · funext a
    by_cases b : Agree (f a) <;> simp [extend_ok,b]
  · simp only [Finset.sum_const,Finset.card_univ,add_assoc]
    exact Nat.add_le_add_left (calc
      _ ≤ 2 ^ g * 3 + _ := Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) _
      _ ≤ _ := by rw [← mul_add]; exact Nat.mul_le_mul_left _ (by omega)) _

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Reflex.KV
