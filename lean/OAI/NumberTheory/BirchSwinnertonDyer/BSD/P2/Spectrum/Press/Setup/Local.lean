module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Spectrum.Press.System

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Spectrum

namespace Press

open Gauss
open scoped Classical

universe u v
variable {Op : Type v} [Ring Op] [Algebra ℚ Op]
variable {M : Arena Op} {d Tag : Type} [Fintype d]

namespace Setup
variable {C : Setup Op d Tag} {S : System M Tag} {p : ℝ}
variable {f : M.A}

/-!
# Rules at one leg

Right expansion with operator coefficients. Even if the operator
coefficients do not commute, we may insert such an expansion at the
right of a product; this suffices for closure under multiplication.
Also the power rule.
-/

def Local (C : Setup Op d Tag) (k : C.K) (r : Op) : Prop :=
  C.pos (some k) = e ∨ r ∈ Set.range (algebraMap ℚ Op)

/-- Right combination of available words (on this leg) of bonus at
least b. -/
def Span (C : Setup Op d Tag) (S : System M Tag) (k : C.K) (f : M.A) (b : ℝ) : Prop :=
  ∃ (J : Slot) (w : J → C.Word S k) (r : J → Op),
    (∀ j, b ≤ (w j).bonus) ∧ (∀ j, C.Local k (r j)) ∧
    M.ι f = ∑ j, M.ι (w j).val * .single 0 (r j)

variable {g : M.A} {b c : ℝ} {k : C.K} {t : Tag}

theorem Local.mul {r s : Op} (hr : C.Local k r) (hs : C.Local k s) :
    C.Local k (r * s) := by
  by_cases h : C.pos (some k) = e
  · exact Or.inl h
  obtain ⟨q,rfl⟩ := hr.resolve_left h
  obtain ⟨q',rfl⟩ := hs.resolve_left h
  exact Or.inr ⟨_, map_mul _ q q'⟩

theorem Can.span (h : C.Can S k f b) : C.Span S k f b := by
  refine ⟨slot Unit, fun _ => ⟨f,b,h⟩, fun _ => 1, fun _ => le_rfl,
    fun _ => Or.inr ⟨1,map_one _⟩, ?_⟩
  rw [Fintype.sum_unique]
  exact (mul_one _).symm

theorem tap (h : (f,t) ∈ S) : C.Span S (C.leg t) f (C.bonus t) :=
  (Can.atom h rfl).span

theorem Span.lower (h : C.Span S k f b) (hc : c ≤ b) : C.Span S k f c := by
  obtain ⟨J,w,r,h,rest⟩ := h
  exact ⟨J,w,r,fun j => hc.trans (h j),rest⟩

theorem Span.extend {S' : System M Tag} (h : C.Span S k f b) (hs : S ⊆ S') :
    C.Span S' k f b := by
  obtain ⟨J,w,r,h,hl,eq⟩ := h
  exact ⟨J,fun j => ⟨_,_, (w j).can.mono (fun _ _ h _ => hs h)⟩,r,h,hl,eq⟩

theorem Span.zero : C.Span S k 0 b :=
  ⟨slot Empty, Empty.elim, Empty.elim, fun j => j.elim, fun j => j.elim, by rw [map_zero, Fintype.sum_empty]⟩

theorem Span.add (hf : C.Span S k f b) (hg : C.Span S k g b) : C.Span S k (f+g) b := by
  obtain ⟨I,w,r,hb,h,eq⟩ := hf
  obtain ⟨J,w',r',hb',h',eq'⟩ := hg
  refine ⟨slot (I ⊕ J), Sum.elim w w', Sum.elim r r', ?_, ?_, ?_⟩
  · rintro (i|j); exact hb i; exact hb' j
  · rintro (i|j); exact h i; exact h' j
  · rw [map_add, eq, eq', Fintype.sum_sum_type]
    rfl

theorem Span.mul (hf : C.Span S k f b) (hg : C.Span S k g c) :
    C.Span S k (f*g) (b+c) := by
  rw [add_comm]
  obtain ⟨I,w,r,hb,h,eq⟩ := hf
  obtain ⟨J,w',r',hc,h',eq'⟩ := hg
  refine ⟨slot (J × I), fun z => ⟨_,_,(w' z.1).can.mul (w z.2).can⟩,
    fun z => r z.2 * r' z.1, fun z => add_le_add (hc _) (hb _),
    fun z => (h _).mul (h' _), ?_⟩
  rw [map_mul, eq', Finset.mul_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl ?_
  intro j _
  rw [← mul_assoc, ← map_mul, mul_comm f, map_mul, eq, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl ?_
  intro i _
  simp only [map_mul, mul_assoc, AddMonoidAlgebra.single_mul_single, add_zero]

theorem Span.pow (hf : C.Span S k f b) (n : ℕ) : C.Span S k (f^n) (b*n) := by
  induction n with
  | zero => simp; exact Can.one.span
  | succ n ih => rw [pow_succ, Nat.cast_succ, mul_add, mul_one]; exact ih.mul hf

theorem Span.smul (hf : C.Span S k f b) (q : ℚ) : C.Span S k (q • f) b := by
  have hc : C.Span S k (algebraMap ℚ M.A q) 0 := by
    refine ⟨slot Unit, fun _ => ⟨1,0,.one⟩, fun _ => algebraMap ℚ Op q, fun _ => le_rfl,
      fun _ => Or.inr ⟨q,rfl⟩, ?_⟩
    simp only [Fintype.sum_unique, map_one, one_mul, AlgHom.commutes]
    rfl
  rw [Algebra.smul_def, ← zero_add b]
  exact hc.mul hf

theorem Span.neg (hf : C.Span S k f b) : C.Span S k (-f) b := by
  simpa using hf.smul (-1)

theorem Span.sub (hf : C.Span S k f b) (hg : C.Span S k g b) : C.Span S k (f-g) b := by
  rw [sub_eq_add_neg]; exact hf.add hg.neg

private theorem cap_leg (h : C.Cap S p)
    {S' : System M Tag} {D : ℝ}
    (hsub : ∀ ⦃f t⦄, (f,t) ∈ S' → C.leg t ≠ k → (f,t) ∈ S)
    (hs : ∀ x : C.Word S' k, C.Span S k x.val (x.bonus - D)) :
    C.Cap S' (p + D / C.T) := by
  let r : ∀ l, l ≠ some k → C.Menu S' l → C.Menu S l
    | none, _ => id
    | some a, e => fun (w : C.Word _ _) =>
        ⟨_,_, w.can.mono (fun _ _ hw he => hsub hw
          (fun hk => e (congrArg some (he.symm.trans hk))))⟩
  refine Game.cap_expand (g := C.game S') h (some k) .right _ r ?_
  intro x
  change C.Word S' k at x
  obtain ⟨J,w,v,hb,hv,eq⟩ := hs x
  refine ⟨J,w,v,hv,?_⟩
  intro a b ha hb' hm
  let g := ∏ l ∈ Finset.univ.erase k, (wordsOf a l).val
  let z := ∑ l ∈ Finset.univ.erase k, (wordsOf a l).bonus
  have ha' : wordsOf a k = x := ha
  have hbk j : wordsOf (b j) k = w j := hb' j
  have hr j : row (b j) = row a := hm j none (by simp)
  have he j l (hl : l ≠ k) :
      wordsOf (b j) l = r (some l) (by simpa) (wordsOf a l) := hm _ _ (by simpa)
  have hk := Finset.mem_univ k
  constructor
  · change M.coeff (row a) (wordsOf a).val = ∑ j, M.coeff (row (b j)) (wordsOf (b j)).val * v j
    rw [Words.val, ← Finset.prod_erase_mul _ _ hk, ha', Arena.coeff,
      map_mul, eq, Finset.mul_sum, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    refine Finset.sum_congr rfl ?_
    intro j _
    have hh : (wordsOf (b j)).val = g * (w j).val := by
      rw [Words.val, ← Finset.prod_erase_mul _ _ hk, hbk]
      congr 1
      exact Finset.prod_congr rfl (fun l hl => by rw [he j l (Finset.mem_erase.mp hl).1])
    rw [← mul_assoc, ← map_mul, AddMonoidAlgebra.coeff_mul_single_zero, hh, hr]
    rfl
  · intro j
    have hh : (wordsOf (b j)).bonus = z + (w j).bonus := by
      rw [Words.bonus, ← Finset.sum_erase_add _ _ hk, hbk]
      congr 1
      exact Finset.sum_congr rfl (fun l hl => by rw [he j l (Finset.mem_erase.mp hl).1])
    change C.score (row a) (wordsOf a).bonus ≤ C.score (row (b j)) (wordsOf (b j)).bonus + _
    rw [hh, hr, Words.bonus, ← Finset.sum_erase_add _ _ hk, ha', score, score, ← add_div]
    apply div_le_div_of_nonneg_right _ C.T_pos.le
    dsimp only [z]
    linarith only [hb j]

theorem cap_add_one (h : C.Cap S p) {D : ℝ}
    (hs : ∀ n : ℕ, C.Span S (C.leg t) (f^n) (C.bonus t * n - D)) :
    C.Cap (insert (f,t) S) (p + D / C.T) := by
  refine cap_leg (k := C.leg t) h ?_ ?_
  · intro g t' hg hn
    rcases Finset.mem_insert.mp hg with e | h
    · obtain ⟨_,rfl⟩ := Prod.mk.inj e; contradiction
    exact h
  intro x
  have split {g c} (hx : C.Can (insert (f,t) S) (C.leg t) g c) :
      ∃ n : ℕ, ∃ w : C.Word S (C.leg t),
        g = f^n * w.val ∧ c = C.bonus t * n + w.bonus := by
    induction hx with
    | one => exact ⟨0,⟨_,_,.one⟩,by simp⟩
    | atom m e =>
      rcases Finset.mem_insert.mp m with eq | m
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
        exact ⟨1,⟨_,_,.one⟩,by simp⟩
      exact ⟨0,⟨_,_,.atom m e⟩,by simp⟩
    | mul _ _ ih jh =>
      obtain ⟨n,w,rfl,rfl⟩ := ih
      obtain ⟨m,v,rfl,rfl⟩ := jh
      exact ⟨n+m,⟨_,_,w.can.mul v.can⟩,by rw [pow_add]; dsimp; ac_rfl,by dsimp; push_cast; ring⟩
  obtain ⟨n,w,hv,hb⟩ := split x.can
  rw [hv,hb,add_sub_right_comm]
  exact (hs n).mul w.can.span

theorem cap_insert (h : C.Cap S p)
    (hs : C.Span S (C.leg t) f (C.bonus t)) :
    C.Cap (insert (f,t) S) p := by
  simpa only [zero_div, add_zero] using
    (cap_add_one h (D := 0) (f := f) (t := t) (fun n => by rw [sub_zero]; exact hs.pow n))

theorem cap_union {S' : System M Tag} (h : C.Cap S p)
    (hs : ∀ ⦃f t⦄, (f,t) ∈ S' → C.Span S (C.leg t) f (C.bonus t)) :
    C.Cap (S ∪ S') p := by
  induction S' using Finset.induction with
  | empty => rwa [Finset.union_empty]
  | @insert tap T _ ih =>
    obtain ⟨f,t⟩ := tap
    rw [Finset.union_insert]
    exact cap_insert (ih (fun _ _ h => hs (Finset.mem_insert_of_mem h)))
      ((hs (Finset.mem_insert_self ..)).extend Finset.subset_union_left)

theorem cap_power (h : C.Cap S p)
    (n : ℕ) (hn : 0 < n)
    (hf : C.Span S (C.leg t) f b) (hb : b ≤ C.bonus t)
    (hp : C.Span S (C.leg t) (f ^ n) (C.bonus t * n)) :
    C.Cap (insert (f,t) S) (p + (C.bonus t - b) * (n-1) / C.T) := by
  apply cap_add_one h
  intro m
  let r := m % n
  let q := m / n
  rw [← show r + n*q = m from Nat.mod_add_div _ _, pow_add, pow_mul]
  apply ((hf.pow r).mul (hp.pow q)).lower
  have hr : (r : ℝ) ≤ n-1 := by rw [le_sub_iff_add_le]; exact_mod_cast Nat.mod_lt m hn
  rw [Nat.cast_add, Nat.cast_mul]
  linarith only [mul_le_mul_of_nonneg_left hr (sub_nonneg.mpr hb)]

end Setup
end Press
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Spectrum
