module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Atelier.Run
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Plan.Planner

/-!
# Keeping cables short; splitting a cable
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy

namespace Atelier

open Kaleid Kaleid.Air Film Plan Filter
open Real (log exp)
set_option autoImplicit false
variable {O : Type} [CommRing O] {P : Params O}

variable {j : Job P} {X : Type} {g : ℝ}

lemma add_exp_le (h : 100 ≤ g) : exp g + exp g ≤ exp (2*g) := by
  rw [two_mul, Real.exp_add]
  have e : 2 ≤ exp g := by linarith [Real.add_one_le_exp g]
  nlinarith

lemma afford (h : 100 ≤ g) : exp (-(2*g)) + exp (-(2*g)) ≤ exp (-g) := by
  have e : 2 ≤ exp g := by linarith [Real.add_one_le_exp g]
  calc
    _ ≤ exp g * exp (-(2*g)) := by nlinarith [Real.exp_pos (-(2*g))]
    _ = _ := by rw [← Real.exp_add]; ring_nf

def faces : Multiset (Chart × Bool) :=
  [(Chart.ab,true),(Chart.ab,false),(Chart.ac,true),(Chart.ac,false),(Chart.bc,true),(Chart.bc,false)]

lemma in_faces (i b) : (i,b) ∈ faces := by cases i <;> cases b <;> simp [faces]


lemma walls (pg : GoodSize j g) {x : Pic P X} (hx : P.box.Bound x (exp g)) :
    ∃ l : Multiset (Request P X),
      (l.map (Side.fee j.M)).sum ≤ exp (-g)*j.cone.arch ∧
      (∀ s ∈ l, |s.cut.r| ≤ exp (5*(2*g)) ∧ s.x = x) ∧
      ∀ t : Theatre j X, (∀ s ∈ l, Pass t s) →
        ∀ i, Box t.tube i (-exp (5*(2*g))) (exp (5*(2*g))) (t.ev x) := by
  have h := pg.large
  let q := exp (5*(2*g))
  have qp : 0 < q := Real.exp_pos _
  have w := hx.mono (Real.exp_le_exp.mpr (show g ≤ 2*g by linarith))
  let cut : Chart × Bool → Cut
    | (i,true) => ⟨i,.minus,-q⟩
    | (i,false) => ⟨i,.plus,q⟩
  let f : Chart × Bool → Request P X := fun p => ⟨cut p,_,x,w.floor⟩
  refine ⟨faces.map f, ?_, ?_, fun t ht i => ⟨
    ht (f (i,true)) (Multiset.mem_map.mpr ⟨_,in_faces i true,rfl⟩),
    ht (f (i,false)) (Multiset.mem_map.mpr ⟨_,in_faces i false,rfl⟩)⟩⟩
  · have e : 100 ≤ 2*g := by linarith
    rw [Multiset.map_map]
    refine (Multiset.sum_le_card_nsmul _ (exp (-(2*g))*j.cone.arch/2) ?_).trans ?_

    · intro _ m
      obtain ⟨p,_,rfl⟩ := Multiset.mem_map.mp m
      exact excess j.big e (c := cut p) (by rcases p with ⟨_,_|_⟩ <;> simp [cut,q])
        (log_clip e (P.box.card_le_factor.trans (pg.up (by linarith)).amp))
    · rw [Multiset.card_map,show faces.card = 6 from rfl,nsmul_eq_mul]
      push_cast
      rw [show -g = -(2*g)+g by ring,Real.exp_add]
      have a := mul_le_mul_of_nonneg_right (show 3 ≤ exp g by linarith [Real.add_one_le_exp g])
        (mul_pos (Real.exp_pos (-(2*g))) j.cone.arch_pos).le
      linarith
  · intro _ m
    obtain ⟨⟨i,_|_⟩,_,rfl⟩ := Multiset.mem_map.mp m <;>
      exact ⟨by simp [f,cut,abs_of_pos qp]; exact le_rfl,rfl⟩

variable {S : State j X} {x : Pic P X}

lemma clip (p : GoodSize j g) (hx : P.box.Bound x (exp g)) (q : ∀ t, S.sees t → x ∈ t.quiet) :
    ∃ T, Run S T (exp (-g)) (10*g) ∧ Cable T (exp (10*g)) x := by
  have h := p.large
  rw [show 10*g = 5*(2*g) by ring]
  obtain ⟨l,c,b,k⟩ := walls p hx
  let T : State j X := ⟨S.keys,fun t => S.sees t ∧ ∀ s ∈ l, Pass t s⟩
  have y : Cable T (exp (5*(2*g))) x :=
    ⟨by positivity, hx.mono (Real.exp_le_exp.mpr (by linarith)),
      fun _ m => q _ m.1,fun _ m => k _ m.2⟩
  exact ⟨T,⟨⟨le_rfl,fun _ m => m.1⟩,fun _ e n => (n e).elim,
    l, by simpa [T, add_comm] using c,
    fun _ a b => ⟨a,b⟩,fun _ m => ⟨(b _ m).1, by rw [(b _ m).2]; exact y⟩⟩,y⟩


def Cleaved (i : Chart) (a g : ℝ) (x : Pic P X) (S : State j X) :=
  ∃ y : Bool → Pic P X, (∀ b, Cable S (exp g) (y b)) ∧
    ∀ t, S.sees t → Cleave t.tube i a (t.ev x) (fun b => t.ev (y b))

lemma Cleaved.grow {T : State j X} {i a} (h : Cleaved i a g x S) (l : S ≤ T) :
    Cleaved i a g x T := by
  obtain ⟨y,f,c⟩ := h
  exact ⟨y, fun b => (f b).grow l, fun t m => c t (l.2 t m)⟩

/-- Two colors of pad. -/
def hueOf (k : Key) : Bool := decide (k.2 % 2 = 1)

lemma palette_key (l : Finset Key) (n) (u : Bool) :
    ∃ r, (n,r) ∉ l ∧ hueOf (n,r) = u := by
  let m := l.sup Prod.snd
  have b r (h : (n,r) ∈ l) : r ≤ m := Finset.le_sup (f := Prod.snd) h
  cases u
  · exact ⟨2*m+2, fun h => by specialize b _ h; omega, by simp [hueOf]⟩
  · exact ⟨2*m+1, fun h => by specialize b _ h; omega, by simp [hueOf]⟩

def Colored (u : Bool) (S : State j X) (x : Pic P X) :=
  ∃ k ∈ S.keys, hueOf k = u ∧ 0 < k.1 ∧ x = pad k

lemma dyed (p : GoodSize j g) (hx : Cable S (exp g) x) (c : Cut)
    (lo : exp (-g) ≤ c.dir.sign*c.r) (hi : |c.r| ≤ exp g) (u) :
    ∃ T, Run S T (exp (-g)) (200*g) ∧ ∃ y : Bool → Pic P X,
      (∀ b, Cable T (exp (200*g)) (y b)) ∧ Colored u T (y (!keep c)) ∧
      ∀ t, T.sees t → Cleave t.tube c.chart c.r (t.ev x) (fun b => t.ev (y b)) := by
  have h := p.large
  let n := ⌈exp (8*g)⌉₊
  obtain ⟨r,fresh,dye⟩ := palette_key S.keys n u
  let k : Key := (n,r)
  let y : Pic P X := pad k
  have hy : P.box.Bound y n := pad_bound _
  have w : P.box.Bound y (exp (10*g)) :=
    hy.mono ((le_add_of_nonneg_left (by positivity)).trans (width_split h))
  let a : Request P X := ⟨c.rev,n,y,hy⟩
  let b : Request P X := ⟨c,⌊exp g⌋₊ + n,x-y,
    by rw [Nat.cast_add]; exact hx.bound.floor.sub hy⟩

  obtain ⟨l,F,K,V⟩ := walls (p.up (by linarith)) w
  rw [show 5*(2*(10*g)) = 100*g by ring] at K V
  let T : State j X := ⟨insert k S.keys, fun t =>
    S.sees t ∧ Palm t.tube c.chart c.r (!keep c) (t.ev y) ∧
    Palm t.tube c.chart c.r (keep c) (t.ev (x-y)) ∧
    ∀ s ∈ l, Pass t s⟩
  have grows : S ≤ T := ⟨Finset.subset_insert ..,fun _ m => m.1⟩
  have ready : Cable T (exp (100*g)) y :=
    ⟨by positivity, w.mono (Real.exp_le_exp.mpr (by linarith)),fun t m =>
      t.bisect (hx.quiet _ m.1) m.2.1 (by simpa using m.2.2.1),fun t m => V t m.2.2.2⟩
  have l₀ : exp (100*g) ≤ exp (200*g) := Real.exp_le_exp.mpr (by linarith)
  have l₁ : exp g ≤ exp (100*g) := Real.exp_le_exp.mpr (by linarith)
  have y' := ready.more l₀
  have z' : Cable T (exp (200*g)) (x-y) :=
    (((hx.grow grows).more l₁).sub ready).more (by
      rw [show 200*g = 2*(100*g) by ring]; exact add_exp_le (by linarith))
  have r' := hi.trans (l₁.trans l₀)
  refine ⟨T,⟨grows,?_,a ::ₘ b ::ₘ l, ?_, ?_, ?_⟩, ?_⟩
  · intro j u v
    rw [((Finset.mem_insert.mp u).resolve_right v)]
    exact y'

  · simp only [Multiset.map_cons,Multiset.sum_cons,T,credit,Finset.sum_insert (show k ∉ S.keys from fresh)]
    change ((c.edge j.M).rev.mass * points P.box n +
      ((c.edge j.M).mass * points P.box (⌊exp g⌋₊+n) + _)) + _ ≤
        (points P.box n + _) + _
    rw [Edge.rev_mass]
    have h₁ := excess j.big h lo (log_split (n := n) (Nat.le_ceil _) (P.box.card_le_factor.trans p.amp))
    have h₂ := (Real.exp_le_exp.mpr (show -(10*g) ≤ -(2*g) by linarith))
    have h₃ := mul_le_mul_of_nonneg_right
      ((add_le_add h₂ h₂).trans (afford h)) j.cone.arch_pos.le
    unfold Job.cone at *
    linarith
  · exact fun t m p => ⟨m, by rw [← keep_rev]; exact p a (by simp),p b (by simp),
      fun _ e => p _ (by simp [e])⟩
  · simp only [Multiset.mem_cons,forall_eq_or_imp]
    exact ⟨⟨r',y'⟩,⟨r',z'⟩,fun _ m => ⟨(K _ m).1.trans l₀,by rw [(K _ m).2]; exact y'⟩⟩
  · refine ⟨fun b => if b = keep c then x-y else y, ?_, ?_, ?_⟩
    · intro; dsimp; split <;> assumption
    · exact ⟨k,Finset.mem_insert_self ..,dye,show 0 < n by unfold n; positivity,
        by simp [y]⟩
    exact fun t m => ⟨by cases keep c <;> simp,fun b => by
      by_cases e : b = keep c
      · simpa [e] using m.2.2.1
      · have : b = !keep c := by revert e; cases b <;> cases keep c <;> simp
        simpa [this] using m.2.1⟩


lemma reef (p : GoodSize j g) (hx : Cable S (exp g) x) (c : Cut)
    (lo : exp (-g) ≤ c.dir.sign*c.r) (hi : |c.r| ≤ exp g) :
    ∃ T, Run S T (exp (-g)) (200*g) ∧ Cleaved c.chart c.r (200*g) x T := by
  obtain ⟨T,v,y,h,-,w⟩ := dyed p hx c lo hi false
  exact ⟨T,v,y,h,w⟩

lemma fixed (hx : Cable S (exp g) x) {i a b}
    (h : ∀ t, S.sees t → Palm t.tube i a b (t.ev x)) :
    ∃ y : Bool → Pic P X, (∀ c, Cable S (exp g) (y c)) ∧ y b = x ∧ y (!b) = 0 ∧
      ∀ t, S.sees t → Cleave t.tube i a (t.ev x) (fun c => t.ev (y c)) :=
  ⟨fun c => if c = b then x else 0,
    fun _ => by dsimp; split; exact hx; exact .zero (by positivity),
    by simp, by simp,fun t m => ⟨by cases b <;> simp, fun _ => by
      dsimp; split
      · subst_vars; exact h t m
      · rw [map_zero]; exact .zero⟩⟩

lemma cleave (h : GoodSize j g) (hx : Cable S (exp g) x) (i a)
    (lo : j.μ/2 ≤ |a|) :
    ∃ T, Run S T (exp (-g)) (200*g) ∧ Cleaved i a (200*g) x T := by
  rcases le_total |a| (exp g) with hi|hi
  · rcases le_abs.mp (h.fine.trans lo) with p|p
    · exact reef h hx ⟨i,.plus,a⟩ (by simpa) hi
    · exact reef h hx ⟨i,.minus,a⟩ (by simpa) hi
  obtain ⟨b,p⟩ : ∃ b, ∀ t, S.sees t → Palm t.tube i a b (t.ev x) := by
    rcases le_abs.mp hi with k|k

    · exact ⟨false,fun t m => (hx.clip t m i).2.below k⟩
    · exact ⟨true,fun t m => (hx.clip t m i).1.above (by linarith)⟩
  obtain ⟨y,k,-,-,v⟩ := fixed hx p
  exact ⟨_,.nil (by positivity),y, fun c =>
    (k c).more (Real.exp_le_exp.mpr (by linarith [h.large])),v⟩

end Atelier

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
