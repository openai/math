import OAI.Geometry.Skein.Lee.BraidRelation

/-!
Commutation of distant generators and the braid relation move a paired set of strands past cups,
caps and crossings.
-/

namespace OAI.Geometry.Skein.Lee.Diagram

noncomputable section

open Tangle Tangle.Boundary Complexes Complexes.Matching
open scoped Matrix Classical
variable {n : ℕ}

variable {m k : ℕ}

def shiftedSetoid (m n : ℕ) : Setoid (DiagramComplex m n) where
  r x y := ∃ h, ShiftEquivalent x y h (-3*h)
  iseqv :=
    { refl x := ⟨0, (ShiftEquivalent.refl x).cast rfl (mul_zero _).symm⟩
      symm := by rintro _ _ ⟨h,u⟩; exact ⟨-h, u.inverse.cast rfl (mul_neg ..).symm⟩
      trans := by rintro _ _ _ ⟨h,u⟩ ⟨k,v⟩; exact ⟨k+h,(u.comp v).cast rfl (mul_add ..).symm⟩ }

abbrev DiagramClass (m n) := Quotient (shiftedSetoid m n)

namespace DiagramClass
open Complexes.ChainComplex

def comp (x : DiagramClass m n) (y : DiagramClass n k) : DiagramClass m k :=
 Quotient.map₂ (fun a b => a◇b)
    (by rintro _ _ ⟨h, u⟩ _ _ ⟨k, v⟩;exact ⟨h+k, (u.tensor v).cast rfl (mul_add ..).symm⟩) x y
infixr:72 " ≫ₓ " => comp

def ofComplex (x : DiagramComplex m n) : DiagramClass m n := Quotient.mk _ x

lemma eq_iff {x y : DiagramComplex m n} :
    ofComplex x = ofComplex y ↔ ∃h, ShiftEquivalent x y h (-3*h) :=
  Quotient.eq

lemma of {x y : DiagramComplex m n} (u : ShiftEquivalent x y 0 0) : ofComplex x = ofComplex y :=
 eq_iff.mpr ⟨0, u.cast rfl (mul_zero _).symm⟩

@[simp] lemma assoc {d : ℕ} (u : DiagramClass m n) (v : DiagramClass n k) (w : DiagramClass k d) :
   (u ≫ₓ v) ≫ₓ w = u ≫ₓ v ≫ₓ w :=
   Quotient.inductionOn₃ u v w (fun _ _ _ => of (ShiftEquivalent.assoc ..))

def identity (n : ℕ) := ofComplex (identityComplex (boundary n))

@[simp] lemma comp_identity (u : DiagramClass m n) : u ≫ₓ identity n = u :=
   Quotient.inductionOn u (fun _ => of (ShiftEquivalent.right_unit _))

@[simp] lemma identity_comp (u : DiagramClass m n) : identity m ≫ₓ u = u :=
   Quotient.inductionOn u (fun _ => of (ShiftEquivalent.left_unit _))

variable {a : ℕ}

abbrev crossing (i : Position n) (h : Bool) := ofComplex (Diagram.crossing i h)

abbrev cup (i : Position n) := ofComplex (Cup i)

abbrev cap (i : Position n) := ofComplex (Cap i)

open Position

lemma cancel_crossings (i : Position n) (h : Bool) :
    DiagramClass.crossing i h ≫ₓ DiagramClass.crossing i (!h) = identity (n+2) :=
  eq_iff.mpr ⟨1, (Diagram.cancel_crossings i h).cast rfl (mul_one _).symm⟩

lemma braid_relation {i j : Position n} (p : Near i j) (h : Bool) :
    DiagramClass.crossing i h ≫ₓ DiagramClass.crossing j h ≫ₓ DiagramClass.crossing i h =
      DiagramClass.crossing j h ≫ₓ DiagramClass.crossing i h ≫ₓ DiagramClass.crossing j h := by
  rw [←assoc (DiagramClass.crossing j h) (DiagramClass.crossing i h)]
  exact of (CrossingSlide.slide_equiv (CrossingSlide.braid_relation p _ _))

lemma commute_crossings {i j : Position (n+2)} {k l : Position n} (p : Apart i j k l) (h v : Bool) :
    DiagramClass.crossing i h ≫ₓ DiagramClass.crossing j v =
      DiagramClass.crossing j v ≫ₓ DiagramClass.crossing i h :=
   of (CrossingSlide.slide_equiv (CrossingSlide.distant_crossing p h v))

lemma cup_curl (i : Position n) (e : Bool) : cup i ≫ₓ DiagramClass.crossing i e = cup i :=
   eq_iff.mpr ⟨_, Diagram.cup_curl i e⟩

lemma cap_curl (i : Position n) (e : Bool) : cap i = DiagramClass.crossing i e ≫ₓ cap i :=
  (eq_iff.mpr ⟨_, Diagram.cap_curl i e⟩).symm

lemma cup_slide {i j : Position n} (h : Near i j) (e : Bool) :
    cup i ≫ₓ DiagramClass.crossing j e ≫ₓ DiagramClass.crossing i e = cup j :=
   eq_iff.mpr ⟨1, (cup_braid_slide h e).cast rfl (mul_one _).symm⟩

lemma cap_slide {i j : Position n} (h : Near i j) (e : Bool) :
    cap i = DiagramClass.crossing j e ≫ₓ DiagramClass.crossing i e ≫ₓ cap j :=
   (assoc (DiagramClass.crossing j e) (DiagramClass.crossing i e) (cap j)).symm.trans
     (eq_iff.mpr ⟨1, (cap_braid_slide h.symm e).cast rfl (mul_one _).symm⟩) |>.symm

lemma commute_cup {i j : Position (n+2)} {k l : Position n} (p : Apart i j k l) (e : Bool) :
    cup i ≫ₓ DiagramClass.crossing j e = DiagramClass.crossing l e ≫ₓ cup i :=
   (of (CrossingSlide.slide_equiv (CrossingSlide.cup (apart_symm p) e))).symm

lemma commute_cap {i j : Position (n+2)} {k l : Position n} (p : Apart i j k l) (e : Bool) :
    cap i ≫ₓ DiagramClass.crossing l e = DiagramClass.crossing j e ≫ₓ cap i :=
   (of (CrossingSlide.slide_equiv (CrossingSlide.cap (apart_symm p) e))).symm

end DiagramClass

end

end OAI.Geometry.Skein.Lee.Diagram

namespace OAI.Geometry.Skein.Lee.Diagram

noncomputable section

/-- Increasing depth permutation. -/
abbrev Permutation (m : ℕ) := Equiv.Perm (Fin m)

namespace Permutation
open Position
variable {m n : ℕ} {i j : Position n}

def swap (i : Position n) := Equiv.swap (top i) (bot i)

def swapAt (p : Permutation (n+2)) (i : Position n) : Permutation (n+2) := (swap i).trans p

def sortingWeight (p : Permutation n) := ∑ i : Fin n, (n-i.val)*(p i).val

def IsDescent (p : Permutation (n+2)) (i : Position n) := p (bot i) < p (top i)

@[simp] lemma swapAt_apply (p : Permutation (n+2)) i k : p.swapAt i k = p (swap i k) := rfl

@[simp] lemma swap_top (i : Position n) : swap i (top i) = bot i := Equiv.swap_apply_left ..

@[simp] lemma swap_bot (i : Position n) : swap i (bot i) = top i := Equiv.swap_apply_right ..

lemma swap_other (i : Position n) {k} (h : k ≠ top i) (d : k ≠ bot i) : swap i k = k :=
 Equiv.swap_apply_of_ne_of_ne h d

@[simp] lemma swap_skipPair (i : Position n) k : swap i (skipPair i k) = skipPair i k :=
  swap_other _ (not_top _ _) (not_bot _ _)

@[simp] lemma invert (p : Permutation (n+2)) i : (p.swapAt i).swapAt i = p := by ext1; simp [swap]

lemma gap_sum (i : Position n) (f : Fin (n+2)→ℕ) :
    ∑ j, f j = f (top i)+f (bot i)+∑ j : Fin n, f (skipPair i j) := by
  rw [← Equiv.sum_comp (insertPairEquiv i), Fintype.sum_sum_type]
  simp [insertPairEquiv, add_comm]; rfl

lemma sortingWeight_lt (p : Permutation (n+2)) (h : p.IsDescent i) :
    sortingWeight (p.swapAt i) < sortingWeight p := by
  unfold sortingWeight
  rw [gap_sum i, gap_sum i (fun j => (_ * (p j).val))]
  simp only [swapAt_apply, swap_top, swap_bot, swap_skipPair]
  have v : n+2-(top i).val = n+2-(bot i).val+1 :=
    by simp only [top,bot];omega
  rw [v, add_mul, add_mul]
  have t : (p (bot i)).val < (p (top i)).val := h
  omega

lemma strictMono_of_no_descent (p : Permutation (n+2)) (h : ∀i,¬p.IsDescent i) : StrictMono p := by
  have : ∀ (a b : Fin (n+2)), a.val+1 = b.val → p a < p b := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩ e
    simp only at e; subst b
    let i : Position n := ⟨a, by omega⟩
    specialize h i
    unfold IsDescent at h
    exact lt_of_le_of_ne (le_of_not_gt h) (p.injective.ne (top_ne_bot i))
  exact Fin.strictMono_iff_lt_succ.mpr (fun j => this _ _ rfl)

lemma eq_one_of_no_descent (p : Permutation n) (h : StrictMono p) : p = 1 :=
 by
   ext1 i
   exact le_antisymm
     (by
      obtain ⟨x, rfl⟩ := p.surjective i

      have s : StrictMono p.symm := fun a b t => h.lt_iff_lt.mp (by simpa using t)
      simpa using s.id_le (p (p x))) (h.id_le i)

variable (p : Permutation (n+2))

lemma disj_bot {l : Position n} (v : i.val+1 < l.val) (h : p.IsDescent i) :
    (p.swapAt l).IsDescent i := by
  unfold IsDescent
  rw [swapAt_apply,swapAt_apply,swap_other l (k:=bot i),swap_other l] <;> first|exact h | exact Fin.ne_of_val_ne (by simp only [bot,top];omega)

lemma disj_top {l : Position n} (v : i.val+1 < l.val) (h : p.IsDescent l) :
    (p.swapAt i).IsDescent l := by
  unfold IsDescent
  rw [swapAt_apply,swapAt_apply,swap_other i (k:=bot l),swap_other i] <;> first|exact h | exact Fin.ne_of_val_ne (by simp only [bot,top];omega)

lemma loc_dip (d : i.val+1 = j.val) (h : p.IsDescent i) (k : p.IsDescent j) :
   (p.swapAt i).IsDescent j ∧ ((p.swapAt i).swapAt j).IsDescent i ∧
   (p.swapAt j).IsDescent i ∧ ((p.swapAt j).swapAt i).IsDescent j ∧
   ((p.swapAt i).swapAt j).swapAt i = ((p.swapAt j).swapAt i).swapAt j := by
   unfold IsDescent
   obtain ⟨r, v, s, t, f⟩ := adjacent_aux d
   have g:swap i (bot j)=bot j:=by simp [←t]
   have b:swap j (top i)=top i:=by simp [←s]
   have bj:swap j (bot i)=bot j:=by simp [←v]
   have ai:swap i (top j)=top i:=by simp [v]
   simp only [swapAt_apply, swap_top, swap_bot, g, b, bj, ai]
   refine ⟨lt_trans k (v ▸ h), v.symm ▸ k, lt_trans k (v ▸ h), v ▸ h, ?_⟩
   ext1 z
   obtain rfl|rfl|⟨a,rfl⟩:=cover i z
   · simp [b, bj, g]
   · simp [b, bj, g, v]
   by_cases e : a = r
   · simp [e, t, g, ai, b]
   have :swap j (skipPair i a)=skipPair i a:=by rw [f _ e,swap_skipPair]
   simp [this]

lemma commute (v : i.val+1 < j.val) : (p.swapAt i).swapAt j = (p.swapAt j).swapAt i := by
   have a : swap j (bot i) = bot i ∧ swap j (top i) = top i ∧
          swap i (bot j) = bot j ∧ swap i (top j) = top j :=
    ⟨swap_other _ ?_ ?_, swap_other _ ?_ ?_, swap_other _ ?_ ?_, swap_other _ ?_ ?_⟩
   ext1 z
   by_cases e : z = top i ∨ z = bot i ∨ z = top j ∨ z = bot j
   · rcases e with (rfl|rfl|rfl|rfl) <;>simp [a]
   push Not at e
   simp [swap_other _ e.1 e.2.1, swap_other _ e.2.2.1 e.2.2.2]
   all_goals exact Fin.ne_of_val_ne (by simp only [bot, top];omega)

lemma far {n} {i j : Position (n+2)}
   (d : i.val+1 < j.val) : ∃ k l : Position n, Apart i j k l :=
   ⟨⟨i.val, by omega⟩, ⟨j.val-2, by omega⟩, Or.inl ⟨by simp;omega, rfl, by simp;omega⟩⟩

lemma disj {n} {i j : Position n} :
    i ≠ j → ¬Near i j → 2 ≤ n :=
  fun h _=> by have :=mt Fin.ext h; unfold Near at *; omega

lemma far_cross (d : i.val+1 < j.val) :
   DiagramClass.crossing i false ≫ₓ DiagramClass.crossing j false =
     DiagramClass.crossing j false ≫ₓ DiagramClass.crossing i false := by
   obtain ⟨n, rfl⟩ : ∃ k, n = k+2 := ⟨n-2, by omega⟩
   obtain ⟨_, _, h⟩ := far d
   exact DiagramClass.commute_crossings h _ _

end Permutation

end

end OAI.Geometry.Skein.Lee.Diagram

namespace OAI.Geometry.Skein.Lee.Diagram.Permutation

noncomputable section

open Position DiagramClass
open scoped Classical
variable {n : ℕ}

def sortingBraid (p : Permutation (n+2)) : DiagramClass (n+2) (n+2) :=
  if h : ∃i, p.IsDescent i then
    DiagramClass.crossing h.choose false ≫ₓ sortingBraid (p.swapAt h.choose)
  else identity _
termination_by p.sortingWeight
decreasing_by exact p.sortingWeight_lt h.choose_spec

def braid : {m : ℕ} → Permutation m → DiagramClass m m
| 0,_ => identity _
| 1,_ => identity _
| _+2,p => sortingBraid p

lemma braid_one {n} : braid (1 : Permutation n) = identity _ := by
  rcases n with _|_|n
  · rfl
  · rfl
  rw [braid, sortingBraid, dite_eq_right]
  rintro ⟨i, q⟩
  have e : (bot i).val < (top i).val := q
  simp [top, bot] at e

lemma one_or_two_le {n} (p : Permutation n) :
   p = 1 ∨ 2 ≤ n := by
   rcases n with _|_|n
   · exact .inl (by ext1; exact Fin.elim0 ‹_›)
   · exact .inl (by ext1; apply Fin.ext;omega)
   omega

variable {i j : Position n}

private lemma braid_descent_independent (p : Permutation (n+2)) (q : p.IsDescent i)
    (r : p.IsDescent j)
   (z : i.val ≤ j.val)
   (h : ∀d : Permutation (n+2), d.sortingWeight < p.sortingWeight → ∀ k, d.IsDescent k →
     braid d = DiagramClass.crossing k false ≫ₓ braid (d.swapAt k)) :
   DiagramClass.crossing i false ≫ₓ braid (p.swapAt i) = DiagramClass.crossing j false ≫ₓ braid
     (p.swapAt j) := by
  by_cases e : i.val = j.val
  · cases Fin.ext e; rfl
  have q' := p.sortingWeight_lt q; have r' := p.sortingWeight_lt r
  by_cases g : i.val+1 = j.val
  · obtain ⟨a, b, c, d, t⟩ := p.loc_dip g q r
    rw [h _ q' _ a, h _ ((sortingWeight_lt _ a).trans q') _ b, t,
        h _ r' _ c, h _ ((sortingWeight_lt _ c).trans r') _ d]
    have v := congrArg (fun y => y ≫ₓ (p.swapAt j |>.swapAt i |>.swapAt j).braid)
         (braid_relation (Or.inl g) false)
    simpa using v
  have v : i.val+1<j.val:=by omega
  rw [h _ q' _ (p.disj_top v r), h _ r' _ (p.disj_bot v q),
     p.commute v, ←assoc, far_cross v, assoc]

lemma braid_descent (p : Permutation (n+2)) :
    ∀i, p.IsDescent i→p.braid = DiagramClass.crossing i false ≫ₓ (p.swapAt i).braid := by
  refine (measure sortingWeight).wf.induction
       (C := fun d => ∀i, d.IsDescent i→d.braid = DiagramClass.crossing i false ≫ₓ (d.swapAt i).braid) p ?_
  intro d f i q
  have g : ∃j, d.IsDescent j := ⟨_, q⟩
  rw [braid, sortingBraid, dite_eq_left g]
  obtain e|e := le_total g.choose.val i.val
  · exact braid_descent_independent d g.choose_spec q e f
  exact (braid_descent_independent d q g.choose_spec e f).symm

def increasing (p : Permutation (n+2)) (i : Position n) := decide (p (top i) < p (bot i))

lemma slide (p : Permutation (n+2)) i :
    DiagramClass.crossing i (p.increasing i) ≫ₓ braid (p.swapAt i) = braid p := by
  unfold increasing
  by_cases d : p (top i) < p (bot i)
  · rw [decide_eq_true d, braid_descent _ i (by unfold IsDescent; simpa),
        invert, ←assoc, show DiagramClass.crossing i false = DiagramClass.crossing i (!true) from rfl, DiagramClass.cancel_crossings, identity_comp]
  rw [decide_eq_false d, ←braid_descent _ i
     (lt_of_le_of_ne (le_of_not_gt d) (p.injective.ne (Ne.symm (top_ne_bot _))))]

end

end OAI.Geometry.Skein.Lee.Diagram.Permutation

namespace OAI.Geometry.Skein.Lee.Diagram.Permutation

noncomputable section

open Position DiagramClass
variable {n : ℕ}

def ExtendsAcrossPair (i k : Position n) (v : Permutation n) (w : Permutation (n+2)) :=
   ∀ z, w (skipPair i z) = skipPair k (v z)

variable {i j k : Position n} {p : Permutation (n+2)} {v : Permutation n}

lemma ExtendsAcrossPair.pair (h : ExtendsAcrossPair i k v p) {x}
    (hx : x = top i ∨ x = bot i) :
    p x = top k ∨ p x = bot k := by
  obtain a|a|⟨r,a⟩:=cover k (p x)
  · exact .inl a
  · exact .inr a
  obtain ⟨m, rfl⟩ := v.surjective r
  have := p.injective (a.trans (h m).symm)
  rcases hx with rfl|rfl
  exacts [False.elim (not_top i m this.symm), False.elim (not_bot i m this.symm)]

lemma ExtendsAcrossPair.end_ (h : ExtendsAcrossPair i k v 1) :
    i = k ∧ v = 1 := by
  have e : i = k := by
    have : i.val = k.val := by
       have l := h.pair (.inl rfl)
       have r := h.pair (.inr rfl)
       simp [Fin.ext_iff, top, bot] at l r
       omega
    exact Fin.ext this
  subst k
  exact ⟨rfl, by ext1 z; exact Position.injective i ((h z).symm)⟩

lemma ExtendsAcrossPair.flip (h : ExtendsAcrossPair i k v p) :
    ExtendsAcrossPair i k v (p.swapAt i) := by intro z ; simp [h z]

lemma ExtendsAcrossPair.next_ (h : ExtendsAcrossPair i k v p) (g : Near i j) (d : p.IsDescent j) :
   (p.swapAt j).IsDescent i ∧ ExtendsAcrossPair j k v ((p.swapAt j).swapAt i) := by
   have l := h.pair (.inl rfl)
   have r := h.pair (.inr rfl)
   simp only [Fin.ext_iff, show (top k).val = k.val from rfl, show (bot k).val =
       k.val+1 from rfl] at l r
   rcases g with g|g
   · obtain ⟨x, a, b, c, e⟩ := adjacent_aux g
     have q : (p (bot j)).val < (p (bot i)).val := a ▸ d
     have s : p (top i) ≠ p (bot j) :=
       p.injective.ne (Fin.ne_of_val_ne (by simp only [top, bot];omega))
     have w := mt Fin.ext s
     constructor
     · unfold IsDescent
       rw [swapAt_apply, swapAt_apply, ←a, swap_top, ←b, swap_skipPair, b]
       show (p _).val < (p _).val
       omega
     intro z
     by_cases f : z = x
     · rw [f, swapAt_apply, swapAt_apply, b, swap_top, ←a, swap_top, ←c, h x]
     rw [swapAt_apply, swapAt_apply, ←e _ f, swap_skipPair, e _ f, swap_skipPair, ←e _ f, h z]
   obtain ⟨x, a, b, c, e⟩ := adjacent_aux g
   have q : (p (top i)).val < (p (top j)).val := a ▸ d
   have s : p (bot i) ≠ p (top j) :=
      p.injective.ne (Fin.ne_of_val_ne (by simp only [top, bot];omega))
   have w := mt Fin.ext s
   constructor
   · unfold IsDescent
     rw [swapAt_apply, swapAt_apply, a, swap_bot, ←c, swap_skipPair, c]
     show (p _).val < (p _).val
     omega
   intro z
   by_cases f : z = x
   · rw [f, swapAt_apply, swapAt_apply, c, swap_bot, a, swap_bot, ←b, h x]
   rw [swapAt_apply, swapAt_apply, e _ f, swap_skipPair, ←e _ f, swap_skipPair, e _ f, h z]

lemma lt_of_skipPair_lt {x y : Fin n} : skipPair i x < skipPair i y → x < y := by
  simp only [skipPair, Fin.lt_def]
  split_ifs<;>omega

lemma ExtendsAcrossPair.remote {i j k : Position (n+2)} {v p} (h : ExtendsAcrossPair i k v p)
   {l r : Position n}
   (e : Apart i j l r) (t : p.IsDescent j) :
   v.IsDescent r ∧ ExtendsAcrossPair i k (v.swapAt r) (p.swapAt j) := by
  unfold IsDescent at *
  have a := tops (apart_symm e)
  have b := bots (apart_symm e)
  rw [a, b, h _, h _] at t
  refine ⟨lt_of_skipPair_lt t, fun z => ?_⟩
  obtain rfl|rfl|⟨w,rfl⟩:=cover r z
  · rw [swapAt_apply, swapAt_apply, swap_top, ←a, swap_top, b, h _]
  · rw [swapAt_apply, swapAt_apply, swap_bot, ←b, swap_bot, a, h _]
  rw [swapAt_apply, swapAt_apply, swap_skipPair, skipPair_comm e, swap_skipPair, ←skipPair_comm e,
      h _]

private abbrev SlidesPair (i k : Position n) (v : Permutation n) (p : Permutation (n+2)) :=
   DiagramClass.cup i ≫ₓ p.braid = v.braid ≫ₓ DiagramClass.cup k ∧ cap i ≫ₓ v.braid =
     p.braid ≫ₓ cap k

private lemma move_far {i j k : Position (n+2)} {p v}
   (h : ExtendsAcrossPair i k v p)
   {l r : Position n} (e : Apart i j l r) (d : p.IsDescent j)
   (b : ∀ {v}, ExtendsAcrossPair i k v (p.swapAt j) → SlidesPair i k v (p.swapAt j)) :
   SlidesPair i k v p := by
  obtain ⟨a, g⟩ := h.remote e d
  obtain ⟨O, L⟩ := b g
  unfold SlidesPair
  rw [braid_descent _ _ d, braid_descent _ _ a]
  constructor
  · rw [←assoc, commute_cup e, assoc, O, assoc]
  rw [←assoc, commute_cap e, assoc, L, assoc]

lemma around (p : Permutation (n+2)) : ∀ v i k, ExtendsAcrossPair i k v p →
    DiagramClass.cup i ≫ₓ p.braid = v.braid ≫ₓ DiagramClass.cup k ∧
    cap i ≫ₓ v.braid = p.braid ≫ₓ cap k := by
  refine (measure sortingWeight).wf.induction (C := fun d => ∀ v i k, ExtendsAcrossPair i k v d →
      SlidesPair i k v d) p ?_
  clear p
  intro p f v i k h
  by_cases s : ∀ j, ¬p.IsDescent j
  · have l := eq_one_of_no_descent p (strictMono_of_no_descent p s)
    subst p
    obtain ⟨rfl, rfl⟩ := h.end_
    simp [SlidesPair, braid_one]
  push Not at s
  obtain ⟨j, d⟩ := s
  have w := p.sortingWeight_lt d
  by_cases e : i = j
  · subst j
    obtain ⟨L, W⟩ := f _ w _ _ _ h.flip
    unfold SlidesPair
    rw [p.braid_descent _ d]
    constructor
    · rw [←assoc, DiagramClass.cup_curl, L]
    rw [assoc, ←W, ←assoc, ←DiagramClass.cap_curl i false]
  by_cases g : Near i j
  · obtain ⟨d', o⟩ := h.next_ g d
    obtain ⟨U, T⟩ := f _ ((sortingWeight_lt _ d').trans w) _ _ _ o
    unfold SlidesPair
    rw [braid_descent _ _ d, braid_descent _ _ d']
    have l := congrArg (fun y => y ≫ₓ ((p.swapAt j).swapAt i).braid)
       (cup_slide g false)
    simp only [assoc] at l
    exact ⟨l.trans U, by rw [cap_slide g false];simp [T]⟩
  obtain ⟨n, rfl⟩ : ∃ k, n = k+2 := ⟨n-2, by have := disj e g;omega⟩
  obtain ⟨l, r, o⟩ : ∃ l r : Position n, Apart i j l r := by
    have s := mt Fin.ext e
    unfold Near at g
    by_cases t : i.val+1 < j.val
    exact far t
    obtain ⟨_, _, u⟩ := far (i := j) (j := i) (by omega)
    exact ⟨_, _, apart_symm u⟩
  exact move_far h o d (by intros; apply f _ w;assumption)

end

end OAI.Geometry.Skein.Lee.Diagram.Permutation

namespace OAI.Geometry.Skein.Lee.Diagram

noncomputable section

open Tangle Tangle.Boundary Complexes Complexes.Matching
open scoped Matrix Classical
variable {n : ℕ}
open Complexes.ChainComplex

namespace Permutation
open Position DiagramClass

variable {i k : Position n}

lemma across (p : Permutation (n+2)) (v : Permutation n) (i k : Position n)
  (h : ExtendsAcrossPair i k v p) (d : Bool) :
        DiagramClass.crossing i d ≫ₓ p.braid = p.braid ≫ₓ DiagramClass.crossing k d := by
  induction p using (measure sortingWeight).wf.induction generalizing i k v with
  | h p ih =>

  by_cases w : ∃ j, p.IsDescent j
  swap
  · rw [not_exists] at w
    obtain rfl := eq_one_of_no_descent _ (strictMono_of_no_descent p w)
    rw [braid_one, h.end_.1]; simp
  obtain ⟨j, t⟩ := w
  have u := p.sortingWeight_lt t
  by_cases r : i = j
  · subst i
    have a :
        DiagramClass.crossing j d ≫ₓ DiagramClass.crossing j false =
          DiagramClass.crossing j false ≫ₓ DiagramClass.crossing j d := by
      cases d
      · rfl
      exact (DiagramClass.cancel_crossings _ true).trans
        (DiagramClass.cancel_crossings _ false).symm
    rw [p.braid_descent _ t, ←assoc, a, assoc, ih _ u _ _ _ h.flip, assoc]
  by_cases e : Near i j
  · obtain ⟨q, h⟩ := h.next_ e t
    have a :
        DiagramClass.crossing i d ≫ₓ (DiagramClass.crossing j false ≫ₓ DiagramClass.crossing i
            false) = DiagramClass.crossing j false ≫ₓ DiagramClass.crossing i false ≫ₓ
          DiagramClass.crossing j d := by
      rw [←assoc _ (DiagramClass.crossing i false) (DiagramClass.crossing j d)];exact of (CrossingSlide.slide_equiv (CrossingSlide.braid_relation e _ _))
    rw [braid_descent p _ t, braid_descent _ _ q, ←assoc (DiagramClass.crossing j false), ←assoc, a]
    simp only [assoc, ih _ ((sortingWeight_lt _ q).trans u) _ _ _ h]
  obtain ⟨m, rfl⟩ : ∃m, n = m+2 := ⟨n-2, by have := disj r e;omega⟩
  obtain ⟨l, l', t'⟩ : ∃ l l', Apart i j l l' := by
    have s := mt Fin.ext r
    unfold Near at e
    by_cases t : i.val+1 < j.val
    · exact far t
    obtain ⟨_, _, u⟩ := far (i := j) (j := i) (by omega)
    exact ⟨_, _, apart_symm u⟩
  rw [braid_descent _ _ t, ←assoc, commute_crossings t' d false, assoc,
      ih _ u _ _ _ (h.remote t' t).2, assoc]

end Permutation

end

end OAI.Geometry.Skein.Lee.Diagram
