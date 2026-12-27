module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bose.Free

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bose

open MvPolynomial hiding vars rename
open scoped Classical

variable {P Q K R S Λ Γ I J : Type} [Field K]

/-!
Convenient calculus: availability of taps even with further taps,
and a max-weight homogeneous degeneration.
-/

open Flat
section

variable [Finite Λ] (p : TF P K) (t : ℝ) (ρ : R → Pair P)
variable (A : Factor P K Λ) {s s' : Bose P R K Λ}

lemma val_mono (h : s ⊆ s') : val p t ρ A s ≤ val p t ρ A s' :=
  price_mono_impl p t ρ A h

lemma val_congr (h : ∀ a, a ∈ s ↔ a ∈ s') : val p t ρ A s = val p t ρ A s' :=
  le_antisymm (val_mono _ _ _ _ <| fun _ => (h _).mp)
    (val_mono _ _ _ _ <| fun _ => (h _).mpr)

/-- Availability of a tap -/
def Has (s : Bose P R K Λ) (z : Signal R K Λ) (a : Pair P) : Prop :=
  ∀ ⦃u⦄, s ⊆ u → val p t ρ A ((z,a)::u) = val p t ρ A u

namespace Has
variable {p t ρ A}
variable {z w : Signal R K Λ} {a : Pair P}

lemma mono (h : Has p t ρ A s z a) (g : s ⊆ s') : Has p t ρ A s' z a :=
  fun _ e => h (fun _ h => e (g h))

lemma mem (h : (z,a) ∈ s) : Has p t ρ A s z a :=
  fun _ g => val_dup p t ρ A (g h)

lemma eq (h : Has p t ρ A s z a) :
    val p t ρ A ((z,a)::s) = val p t ρ A s := h (by exact fun _ h => h)

lemma append (h : ∀ a ∈ s', Has p t ρ A s a.1 a.2) :
    val p t ρ A (s' ++ s) = val p t ρ A s := by
  induction s' with
  | nil => rfl
  | cons a s' ih =>
    exact (h a (by simp) (u := s' ++ s) (List.subset_append_right s' _)).trans
      (ih fun _ g => h _ (List.mem_cons_of_mem _ g))

lemma bound (h : ∀ a ∈ s', Has p t ρ A s a.1 a.2) :
    val p t ρ A s' ≤ val p t ρ A s :=
  (val_mono _ _ _ _ (List.subset_append_left _ _)).trans_eq (append h)

lemma via (h : Has p t ρ A s' z a)
    (g : ∀ a ∈ s', Has p t ρ A s a.1 a.2) : Has p t ρ A s z a := by
  intro u hu
  refine le_antisymm ((val_mono p t ρ A
    (List.cons_subset_cons _ (List.subset_append_right s' _))).trans_eq ?_) (le_cons ..)
  exact (h (List.subset_append_left _ _)).trans (append (fun _ ha => (g _ ha).mono hu))

lemma row (r : R) : Has p t ρ A s (Signal.X r) (ρ r) :=
  fun _ _ => price_row_impl ..

lemma held {v : Λ → K} (h : A.Holds a.1 v) (hz : ∀ l, p.logVal (v l) ≤ ↑(-a.2/t)) :
    Has p t ρ A s (Signal.C v) a := fun _ _ => price_held_impl _ _ _ _ h hz

lemma zero : Has p t ρ A s 0 a := by
  rw [←Signal.C.map_zero]
  exact held (fun _ _ _ => rfl) (by simp)
lemma neg (h : Has p t ρ A s z a) : Has p t ρ A s (-z) a :=
  via (s' := [(z,a)]) (fun _ g => price_neg_impl _ _ _ _ (g (by simp))) (by simpa)

lemma lower {x : P} {c d : ℝ} (ht : 0 < t) (h : Has p t ρ A s z (x,d)) (hc : c ≤ d) :
    Has p t ρ A s z (x,c) :=
  via (s' := [(z,x,d)]) (fun _ g => price_lower_impl _ _ _ _ ht (g (by simp)) hc) (by simpa)

lemma add (h : Has p t ρ A s z a) (g : Has p t ρ A s w a) :
    Has p t ρ A s (z+w) a := by
  apply via (s' := [(z,a),(w,a)])
  · exact fun _ e => price_add_impl _ _ _ _ (e (by simp)) (e (by simp))
  · rintro x hx
    simp at hx; rcases hx with rfl|rfl <;> assumption

lemma sub (h : Has p t ρ A s z a) (g : Has p t ρ A s w a) :
    Has p t ρ A s (z-w) a := by simpa [sub_eq_add_neg] using h.add g.neg

def group (p : TF P K) (t : ℝ) (ρ : R → Pair P) (A : Factor P K Λ) (s : Bose P R K Λ) (a : Pair P) :
    AddSubgroup (Signal R K Λ) where
  carrier := {z | Has p t ρ A s z a}
  add_mem' := add
  neg_mem' := neg
  zero_mem' := zero

lemma sum {d : Finset I} {v : I → Signal R K Λ}
    (h : ∀ i ∈ d, Has p t ρ A s (v i) a) : Has p t ρ A s (∑ i ∈ d, v i) a :=
  (group p t ρ A s a).sum_mem h

end Has

variable [PseudoMetricSpace P] {p}

lemma val_interp (hp : p.Realizes) {u : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1)
    {ρ₁ ρ₂ ρ₃ : R → Pair P} {a b c : Bose P R K Λ}
    (hs : Zip3 (Tap.Interp u) a b c)
    (hr : ∀ r, Pair.Interp u (ρ₁ r) (ρ₂ r) (ρ₃ r)) :
    val p t ρ₃ A c ≤ ↑(1-u)*val p t ρ₁ A a + u*val p t ρ₂ A b :=
  ((Factor.Interp.refl _ A).mul
    (fac_interp_impl _ hs (fun _ _ => hr _))).price_le hp hu

variable {t ρ A}

lemma Has.interp (hp : p.Realizes) {u : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1)
    {a b c : Pair P} (hi : Pair.Interp u a b c)
    {z} (ha : Has p t ρ A s z a) (hb : Has p t ρ A s z b) :
    Has p t ρ A s z c := by
  intro d e
  have h := val_interp t A hp hu (a := (z,a)::d) (b := (z,b)::d) (c := (z,c)::d)
    (.cons ⟨rfl,rfl,hi⟩ (.of_refl (fun _ _ => .refl ..))) (fun r => .refl _ (ρ r))
  rw [ha e, hb e] at h
  refine le_antisymm (h.trans ?_) (le_cons ..)
  rw [← EReal.right_distrib_of_nonneg,←EReal.coe_add,sub_add_cancel,EReal.coe_one,one_mul]
  · exact EReal.coe_nonneg.mpr (sub_nonneg.mpr hu.2)
  · exact EReal.coe_nonneg.mpr hu.1

end

def wt (d : R → ℤ) (m : R →₀ ℕ) : ℤ := m.sum fun r k => d r * k

lemma wt_add (d : R → ℤ) (m n) : wt d (m+n) = wt d m + wt d n := by
  unfold wt
  exact Finsupp.sum_add_index' (by simp) (by simp [mul_add])

/-- Max weight at most x; retain weight x. -/
structure High (d : R → ℤ) (x : ℤ) (a b : Signal R K Λ) : Prop where
  vanish (l : Λ) (m) (h : x < wt d m) : AddMonoidAlgebra.coeff (a l) m = 0
  eq (l : Λ) (m) : AddMonoidAlgebra.coeff (b l) m = if wt d m = x then AddMonoidAlgebra.coeff (a l) m else 0

namespace High

variable {d : R → ℤ} {x y : ℤ} {a b a' b' : Signal R K Λ}

lemma zero : High d x (0 : Signal R K Λ) 0 where
  vanish := by simp
  eq := by simp

lemma neg (h : High d x a b) : High d x (-a) (-b) where
  vanish l m hm := by simp [h.vanish l m hm]
  eq l m := by by_cases e : wt d m = x <;> simp [h.eq,e]

lemma add (h : High d x a b) (g : High d x a' b') :
    High d x (a+a') (b+b') where
  vanish l m hm := by simp [h.vanish l m hm,g.vanish l m hm]
  eq l m := by by_cases e : wt d m = x <;> simp [h.eq,g.eq,e]

lemma mul (h : High d x a b) (g : High d y a' b') :
    High d (x+y) (a*a') (b*b') where
  vanish l m e := by
    rw [Pi.mul_apply,coeff_mul]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [← Finset.mem_antidiagonal.mp hi,wt_add] at e
    by_cases h' : x < wt d i.1
    · rw [h.vanish _ _ h',zero_mul]
    · rw [g.vanish _ _ (by omega),mul_zero]
  eq l m := by
    simp only [Pi.mul_apply,coeff_mul]
    split
    · rename_i e
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [← Finset.mem_antidiagonal.mp hi,wt_add] at e
      rw [h.eq,g.eq]
      rcases lt_trichotomy x (wt d i.1) with h'|h'|h'
      · simp [h.vanish _ _ h']
      · simp [h'.symm, show wt d i.2 = y by omega]
      · simp [g.vanish l i.2 (by omega)]
    · rename_i e
      refine Finset.sum_eq_zero fun i hi => ?_
      rw [← Finset.mem_antidiagonal.mp hi,wt_add] at e
      rw [h.eq,g.eq]
      split_ifs <;> first | omega | simp
lemma self (h : ∀ l m, AddMonoidAlgebra.coeff (a l) m ≠ 0 → wt d m = x) :
    High d x a a where
  vanish l m hm := by by_contra e; exact hm.ne' (h _ _ e)
  eq l m := by split; rfl; exact not_ne_iff.mp (mt (h _ _) ‹_›)

lemma vars_zero (h : ∀ r ∈ a.vars, d r = 0) :
    High d 0 a a := by
  refine self (fun l m hm => Finset.sum_eq_zero ?_)
  intro r hr
  have g := h r ⟨l,(mem_vars_iff_mem_support _).mpr ⟨m,mem_support_iff.mpr hm,hr⟩⟩
  simp [g]

lemma one : High d 0 (1 : Signal R K Λ) 1 :=
  vars_zero (by simp [Signal.vars])

lemma X (r : R) : High d (d r) (Signal.X r : Signal R K Λ) (Signal.X r) := by
  refine self (fun l m hm => ?_)
  simp [coeff_X] at hm
  subst m
  simp [wt]

lemma drop (h : High d x a b) (e : x < y) : High d y a 0 where
  vanish l m hm := h.vanish _ _ (e.trans hm)
  eq l m := by
    simp only [Pi.zero_apply, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    split
    · rw [h.vanish _ _ (by omega)]
    · rfl

lemma pow (h : High d x a b) (n : ℕ) : High d (n*x) (a^n) (b^n) := by
  induction n with
  | zero => simpa using (one (d := d) (K := K) (Λ := Λ))
  | succ n ih => simpa [pow_succ,add_mul] using ih.mul h

end High

def FacePair (d : R → ℤ) (a b : Tap P R K Λ) : Prop :=
  a.2 = b.2 ∧ ∃ x, High d x a.1 b.1

abbrev Face (d : R → ℤ) := List.Forall₂ (FacePair d (P:=P) (K:=K) (Λ:=Λ))

variable {d : R → ℤ} {s s' : Bose P R K Λ}

lemma pf_face (t : ℝ) (h : Face d s s') :
    ∃ (I : Type) (L : Layout P I) (a b : Λ → I → MvPolynomial R K) (x : I → ℤ),
      pf t s = Factor.of L a ∧ pf t s' = Factor.of L b ∧ L.fmt.ASep x ∧
      ∀ i, High d (x i) (a · i) (b · i) := by
  induction h with
  | nil =>
    rw [pf_nil,Factor.one_def]
    exact ⟨_,_,_,_,fun _ => 0,rfl,rfl,(fun _ _ _ => rfl),fun _ => High.one⟩
  | cons ha _ ih =>
    obtain ⟨e,y,hy⟩ := ha
    obtain ⟨I,L,a,b,x,f,g,hx,h⟩ := ih
    rw [pf_cons,pf_cons,f,g,tap,tap,e,Factor.of_mul,Factor.of_mul]
    refine ⟨_,_,_,_,fun i : ℕ × I => i.1*y+x i.2,rfl,rfl,Format.ASep.add ?_ hx.snd,
      fun i => (hy.pow i.1).mul (h i.2)⟩
    exact Format.Local.asep (fun _ _ h => congrArg (fun n : ℕ => (n:ℤ)*y) (h.1 rfl))

lemma val_face [Finite Λ] (p : TF P K) (t : ℝ) (ρ : R → Pair P) (A : Factor P K Λ)
    (h : Face d s s') :
    val p t ρ A s' ≤ val p t ρ A s := by
  obtain ⟨I,L,a,b,x,f,g,hx,h⟩ := pf_face t h
  cases A with | of J M c =>
  rw [val,val,fac_pf,fac_pf,f,g,pack_of,pack_of,Factor.of_mul,Factor.of_mul,
      Factor.price_of,Factor.price_of]
  let y := fun i : J × I × (R →₀ ℕ) => wt d i.2.2 + -x i.2.1
  have hw : (rows t ρ).fmt.ASep (wt d) := Format.degrees_asep _ _ (wt_add d)
  have hn : L.fmt.ASep (fun i => -x i) := by intro u i j; rw [←neg_add,←neg_add,hx]
  refine le_trans ?_ (p.price_face _ _ y 0 (hw.snd.add hn.fst).snd ?_)
  · apply le_of_eq; congr 1
    funext i
    simp [Set.indicator,y,←sub_eq_add_neg,sub_eq_zero,(h _).eq]
    split <;> simp [*]
  · intro i hi
    by_contra! e
    have : x i.2.1 < wt d i.2.2 := by simpa [y,←sub_eq_add_neg] using e
    simp [(h _).vanish _ _ this] at hi

lemma Face.of_map {f g : I → Tap P R K Λ} {l : List I}
    (h : ∀ i ∈ l, FacePair d (f i) (g i)) : Face d (l.map f) (l.map g) := by
  induction l with
  | nil => exact .nil
  | cons i l ih =>
    exact .cons (h i (by simp)) (ih fun _ hi => h _ (List.mem_cons_of_mem _ hi))

lemma Face.self (h : ∀ a ∈ s, FacePair d a a) : Face d s s := by
  simpa using (Face.of_map (f := id) (g := id) h)

lemma Face.zero (h : ∀ r ∈ vars s, d r = 0) : Face d s s :=
  Face.self (fun a ha => ⟨rfl,0,High.vars_zero (fun _ hr => h _ ⟨a,ha,hr⟩)⟩)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bose
