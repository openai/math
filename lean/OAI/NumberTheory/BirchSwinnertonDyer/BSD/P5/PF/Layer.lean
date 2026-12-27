module

public import OAI.NumberTheory.BirchSwinnertonDyer.NProd
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.PF.Step

/-!
# Freeze/comparison principle

A list of projections, always with the same root. `Desk.launch`
lifts the list globally at the cost of one large pole increase.
`Desk.observe` restricts this lift to any fresh root slot, and
compares it with a model action using slot operations identical or
very close. This will be used on the original slot and on each small
cell separately.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open scoped ENNReal

namespace BSD.P5.PF
open SharedCat P2

attribute [local instance] Abelian.hasFiniteBiproducts
-- keep uniform ambient instance hypotheses

structure Panel (I J : Type) where
  i : I
  j : J → I
  ne : ∀ x, j x ≠ i

variable {I J : Type}
abbrev Panel.pair (v : Panel I J) (x : J) : Pair I :=
  ⟨v.j x,v.i,v.ne x⟩

variable [Fintype I] [LinearOrder I]
variable {C : Type*} [Category* C] [Abelian C] [LengthInf C]
variable [HasColimitsOfShape (Cut ℝ) C] [HasExactColimitsOfShape (Cut ℝ) C]
variable {X : Sh I (Tw I) C} {c : ℝ}
variable {A B : C} {d e : Tw I}
variable {v : Panel I J} {s t : J → Plan} {g : J → Bill}

def RunsList (v : Panel I J) (s : J → Plan) (a : B ⟶ Alcove X d) :
    List J → (B ⟶ Alcove X d) → Prop
  | [], b => a = b
  | x::l, b => ∃ y, RunsList v s a l y ∧ Runs (v.pair x) (s x) y b

namespace RunsList
variable {a b : B ⟶ Alcove X d} {l : List J}

lemma raise (h : RunsList v s a l b) (j : d ≤ e) :
    RunsList v s (a ≫ up X j) l (b ≫ up X j) := by
  induction l generalizing b with
  | nil => obtain rfl : a = b := h; exact Eq.refl _
  | cons _ _ ih =>
    obtain ⟨_,k,r⟩ := h
    exact ⟨_,ih k,r.raise j⟩

lemma mark (h : RunsList v s a l b) (p : Cut (Tw I)) :
    RunsList v s (a ≫ atCut X p _) l (b ≫ atCut X p _) := by
  induction l generalizing b with
  | nil => obtain rfl : a = b := h; exact Eq.refl _
  | cons _ _ ih =>
    obtain ⟨_,k,r⟩ := h
    exact ⟨_,ih k,r.mark p⟩

lemma scene (read : A ⟶ Alcove X d) (a : B ⟶ A) (f : J → End A)
    (h : ∀ x, Runs (v.pair x) (s x) read (f x ≫ read)) :
    RunsList v s (a ≫ read) l (a ≫ (l.map f).prod ≫ read) := by
  induction l with
  | nil => simp [RunsList]
  | cons x l ih =>
    refine ⟨_,ih,?_⟩
    simpa only [Category.assoc,List.map_cons,List.prod_cons,End.mul_def] using
      (h x).comp (a ≫ (l.map f).prod)

end RunsList

namespace Desk
variable (h : Desk X c)
include h

lemma lift_list (a : B ⟶ Alcove X d) (n : d.Null)
    (f : ∀ x, Funded (s x) (g x) (d.width (v.j x))) (l : List J)
    (j : d ≤ e)
    (eq : e = d + Twist.unary v.i ((l.map fun x => (g x).fee).sum : Cut Pole).val) :
    ∃ b, RunsList v s (a ≫ up X j) l b := by
  induction l generalizing e with
  | nil => exact ⟨_,Eq.refl _⟩
  | cons x l ih =>
    let u : Cut (Tw I) := unaryCut v.i ((l.map fun x => (g x).fee).sum)
    let w := d + u.val
    have t : e = w + Twist.unary v.i (g x).fee.val := by
      simp [eq,w,u]; abel
    have k : w ≤ e := t ▸ le_add_of_nonneg_right (unaryCut v.i (g x).fee).property
    obtain ⟨y,p⟩ := ih (e:=w) (le_add_of_nonneg_right u.property) rfl
    have yy := h.lift (v.pair x) y k t (by simpa [w,u,Twist.Null])
      (s := s x) (by
        change Funded _ _ (w.width (v.j x))
        simpa [w,u,v.ne x] using f x)
    obtain ⟨b,r⟩ := yy
    exact ⟨b,_,by simpa only [Category.assoc,up_up] using p.raise k,r⟩


lemma compare_list {K : Cut Pole} {u L : ℝ}
    {a b b' : B ⟶ Alcove (Post X v.i K) d} {l : List J}
    (n : d.Null) (f : ∀ x, Funded (s x) (g x) (d.width (v.j x)))
    (fresh : ∀ x, (g x).Fresh K) (w : ∀ x, Plan.Near K (s x) (t x) u)
    (cap : ∀ x, (v.pair x).factor K c d * (8*u) ≤ L)
    (p : RunsList v s a l b) (q : RunsList v t a l b') :
    erk (b-b') ≤ ENNReal.ofReal (l.length * L) := by
  induction l generalizing b b' with
  | nil =>
    obtain rfl : a = b := p
    obtain rfl : a = b' := q
    simp
  | cons x l ih =>
    obtain ⟨_,p,r⟩ := p
    obtain ⟨_,q,r'⟩ := q
    have : 0 ≤ L := le_trans (mul_nonneg ((v.pair x).factor_nn K _ h.nn)
      (mul_nonneg (by norm_num) (w x).pad.nn)) (cap x)
    refine (h.compare (v.pair x) n (f x) (fresh x) (w x) r r').trans ?_
    rw [List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul,
        ENNReal.ofReal_add (by positivity) this]
    exact add_le_add (ih p q) (ENNReal.ofReal_le_ofReal (cap x))

end Desk

variable [Fintype J]

def total (g : J → Bill) : Cut Pole := ∑ x, (g x).fee


/-- A lift at a rectangle, read in some coordinates `A`. -/
structure Lift (v : Panel I J) (s : J → Plan) (g : J → Bill)
    (read : A ⟶ Alcove X e)
    (a b : B ⟶ A) : Prop where
  clean : e.Null
  funded (x) : Funded (s x) (g x) (e.width (v.j x))
  runs : RunsList v s (a ≫ read) Finset.univ.toList (b ≫ read)

namespace Desk
variable (h : Desk X c)
include h

theorem launch (v : Panel I J)
    (read : A ⟶ Alcove X e) [IsIso read] (a : B ⟶ A) (w : B ⟶ Alcove X d)
    (n : d.Null)
    (f : ∀ x, Funded (s x) (g x) (d.width (v.j x)))
    (j : d ≤ e)
    (eq : e = d + Twist.unary v.i (total g).val)
    (tr : a ≫ read = w ≫ up X j) :
    ∃ b, Lift v s g read a b := by
  obtain ⟨b,p⟩ := h.lift_list w n f Finset.univ.toList j (by simpa [total] using eq)
  refine ⟨b ≫ inv read, ⟨by simpa [eq,Twist.Null],
    fun x => by simpa [eq,v.ne x] using f x, ?_⟩⟩
  rwa [tr,Category.assoc,IsIso.inv_hom_id,Category.comp_id]

theorem observe {K : Cut Pole} {u L : ℝ} {read : A ⟶ Alcove X e} {a b : B ⟶ A}
    (hf : Lift v s g read a b)
    (fresh : ∀ x, (g x).Fresh K) (w : ∀ x, Plan.Near K (s x) (t x) u)
    (cap : ∀ x, (v.pair x).factor K c e * (8*u) ≤ L)
    {D} (p : A ⟶ D)
    (watch : D ⟶ Alcove (Post X v.i K) e) (m : Mono watch)
    (tr : p ≫ watch = read ≫ atCut X (unaryCut v.i K) _)
    (q : J → End D)
    (act : ∀ x, Runs (v.pair x) (t x) watch (q x ≫ watch)) :
    erk (b ≫ p - a ≫ p ≫ nprod Finset.univ q) ≤ ENNReal.ofReal (Fintype.card J * L) := by
  have k : RunsList v s ((a ≫ p) ≫ watch) Finset.univ.toList ((b ≫ p) ≫ watch) := by
    simpa only [Category.assoc,tr] using hf.runs.mark (unaryCut v.i K)
  rw [← erk_comp_mono _ watch, Preadditive.sub_comp]
  simpa only [nprod,Finset.length_toList, Finset.card_univ, Category.assoc] using
    h.compare_list hf.clean hf.funded fresh w cap k (.scene _ _ _ act)
end Desk

/-- Read a slot by starting at a narrower rectangle, increasing to
the final lift twist, evaluating at the slot there. The reader
is an isomorphism if the width matches slot mass, and projects
along the slot-decreased rectangle. -/
def spectator (i : I) (K : Cut Pole) (r : A ⟶ Alcove X d) (j : d ≤ e) :
    A ⟶ Alcove (Post X i K) e :=
  r ≫ spread X (unaryCut i K) j

lemma Desk.spectator_iso (h : Desk X c) (i : I) {K G : Cut Pole}
    (fresh : apart K.val G.val)
    (n : d.Null) (w : d.width i = mass K.val)
    (r : A ⟶ Alcove X d) [IsIso r]
    (j : d ≤ e) (eq : d = e - (unaryCut i G).val) :
    IsIso (spectator i K r j) := by
  have : IsIso (atCut X (unaryCut i K) d) :=
    h.evalIso d _ i (by simpa [Twist.Null]) (by simp [w])
  have : IsIso (up (QSlot X [unaryCut i K]) j) := h.post_iso i fresh d e j eq
  rw [spectator, spread, up_atCut]
  infer_instance

lemma stage {r : A ⟶ Alcove X d} {i} {K : Cut Pole} {v : Pair I} {s : Plan} {q : End A}
    (h : Runs v s (r ≫ atCut X (unaryCut i K) _) (q ≫ r ≫ atCut X (unaryCut i K) _))
    (j : d ≤ e) : Runs v s (spectator i K r j) (q ≫ spectator i K r j) := by
  simpa only [spectator, spread, up_atCut, Category.assoc] using h.raise j

lemma project {I : Type} [Fintype I] [LinearOrder I]
    {C : Type*} [Category* C] [Abelian C] [LengthInf C]
    [HasColimitsOfShape (Cut ℝ) C] [HasExactColimitsOfShape (Cut ℝ) C]
    {X : Sh I (Tw I) C} {A B : C} {d e : Tw I}
    (i : I) (K : Cut Pole) (j : d ≤ e)
    (r : A ⟶ Alcove X d) (read : B ⟶ Alcove X e)
    (p : B ⟶ A) (inc : A ⟶ B)
    (tr : inc ≫ read = r ≫ up X j)
    (k : From (e - (unaryCut i K).val) ((𝟙 _ - p ≫ inc) ≫ read)) :
    p ≫ spectator i K r j = read ≫ atCut X (unaryCut i K) _ := by
  obtain ⟨_,f,hf⟩ := k
  have eq := congrArg (· ≫ atCut X (unaryCut i K) _) hf
  rw [Category.assoc,cut_eval_zero _ (sub_add_cancel ..).le, comp_zero, Preadditive.sub_comp,
      Category.id_comp, Preadditive.sub_comp, eq_comm, sub_eq_zero,
      Category.assoc p,Category.assoc p, tr,Category.assoc] at eq
  exact eq.symm
end BSD.P5.PF

end OAI.NumberTheory.BirchSwinnertonDyer
