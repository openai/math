module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.TameSys
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Basic

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory BSD.Bound
open Filter Topology

universe v u₀

namespace BSD.Depth


/-- At each size bound one common positive denominator with controlled
log is available; `c i d` is typically "d clears f i". -/
def Clearance {I : Type*} (u : I → ℝ) (c : I → ℕ → Prop) : Prop :=
  ∃ p : Growth, ∀ x, 0 ≤ x → ∃ d : ℕ, 0 < d ∧ ell d ≤ p x ∧ ∀ i, |u i| ≤ x → c i d

namespace Clearance

variable {I J : Type*} {u v : I → ℝ} {a b c : I → ℕ → Prop}

theorem at_index (h : Clearance u c) (i : I) : ∃ d, 0 < d ∧ c i d :=
  let ⟨_,hp⟩ := h
  let ⟨d,hd,_,hc⟩ := hp _ (abs_nonneg (u i))
  ⟨d,hd,hc i le_rfl⟩

theorem const {d} (hd : 0 < d) (h : ∀ i, c i d) : Clearance u c :=
  ⟨.const (ell d), fun _ _ => ⟨d,hd,le_abs_self _,fun i _ => h i⟩⟩

theorem reindex (h : Clearance u c) (e : J → I) :
    Clearance (fun j => u (e j)) (fun j => c (e j)) :=
  let ⟨p,hp⟩ := h
  ⟨p, fun x hx => let ⟨d,hd,he,hc⟩ := hp x hx; ⟨d,hd,he,fun i => hc (e i)⟩⟩

theorem mono (h : Clearance u c) (hv : Poly v u) : Clearance v c :=
  let ⟨p,hp⟩ := h
  let ⟨q,hq⟩ := hv
  ⟨p.comp q, fun x _ =>
    let ⟨d,hd,he,hc⟩ := hp _ (q.nonneg x)
    ⟨d,hd,he,fun i hi => hc i ((hq i).trans (q.mono hi))⟩⟩

theorem imp (h : Clearance u a) (e : ∀ i d, 0 < d → a i d → c i d) : Clearance u c :=
  let ⟨p,hp⟩ := h
  ⟨p, fun x hx =>
    let ⟨d,hd,he,hc⟩ := hp x hx
    ⟨d,hd,he,fun i hi => e i d hd (hc i hi)⟩⟩

theorem mul (h : Clearance u a) (k : Clearance u b)
    (e : ∀ i d d', a i d → b i d' → c i (d*d')) :
    Clearance u c := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨q,hq⟩ := k
  refine ⟨p+q, fun x hx => ?_⟩
  obtain ⟨d,hd,he,ha⟩ := hp x hx
  obtain ⟨d',hd',he',hb⟩ := hq x hx
  refine ⟨_,mul_pos hd hd',?_,fun i hi => e i _ _ (ha i hi) (hb i hi)⟩
  rw [Nat.cast_mul]; exact (ell_mul ..).trans (add_le_add he he')

theorem sigma {J : I → Type*} {b : ∀ i, J i → ℕ → Prop}
    (h : Clearance (fun p : Σ i, J i => u p.1) (fun p => b p.1 p.2)) :
    Clearance u (fun i d => ∀ j, b i j d) :=
  let ⟨p,hp⟩ := h
  ⟨p, fun x hx =>
    let ⟨d,hd,he,hc⟩ := hp x hx
    ⟨d,hd,he,fun i hi j => hc ⟨i,j⟩ hi⟩⟩

theorem guard (r : I → Prop)
    (h : Clearance (fun i : {i // r i} => u i) (fun i => c i)) :
    Clearance u (fun i d => r i → c i d) :=
  let ⟨p,hp⟩ := h
  ⟨p, fun x hx =>
    let ⟨d,hd,he,hc⟩ := hp x hx
    ⟨d,hd,he,fun i hi hr => hc ⟨i,hr⟩ hi⟩⟩

theorem glue (p : I → Prop) (dvd : ∀ i d e, d ∣ e → c i d → c i e)
    (hp : Clearance (fun i : {i // p i} => u i) (fun i => c i))
    (hn : Clearance (fun i : {i // ¬p i} => u i) (fun i => c i)) :
    Clearance u c := by
  refine (guard _ hp).mul (guard _ hn) fun i _ _ h k => ?_
  by_cases hi : p i
  · exact dvd _ _ _ (dvd_mul_right ..) (h hi)
  · exact dvd _ _ _ (dvd_mul_left ..) (k hi)

private theorem ell_pow' (x : ℝ) (n : ℕ) : ell (x^n) ≤ n * ell x + ell 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    refine (ell_mul ..).trans ?_
    push_cast
    linarith

/-- Raise denominator to variable polynomially bounded power,
allowing further multiples. -/
theorem power (h : Clearance u a) {n : I → ℕ} (hn : Poly u fun i => n i)
    (step : ∀ i d e, d ^ n i ∣ e → a i d → c i e) :
    Clearance u c := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨q,hq⟩ := hn
  refine ⟨(q + .const 1) * p + .const (ell 1), fun x hx => ?_⟩
  obtain ⟨d,hd,he,ha⟩ := hp x hx
  refine ⟨d ^ ⌈q x⌉₊, pow_pos hd _, ?_, fun i hi => step i d _ ?_ (ha i hi)⟩
  · rw [Nat.cast_pow]
    apply (ell_pow' ..).trans
    apply add_le_add _ (le_abs_self _)
    apply mul_le_mul _ he (ell_nonneg _) (Growth.nonneg ..)
    exact (Nat.ceil_lt_add_one (q.nonneg x)).le.trans (add_le_add le_rfl (le_abs_self _))
  · apply pow_dvd_pow
    have : (n i:ℝ) ≤ q x := (le_abs_self _).trans ((hq i).trans (q.mono hi))
    exact_mod_cast this.trans (Nat.le_ceil _)

end Clearance

/-- Predicate of integrality (inside e.g. a rational category).
Objects are integral if the identity is. We do not require
integrality of the objects as a condition for an integral arrow. -/
class IntegralCat (C : Type u₀) [Category.{v} C] [Preadditive C] where
  subgroup (X Y : C) : AddSubgroup (X ⟶ Y)
  comp_mem {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z} :
    f ∈ subgroup X Y → g ∈ subgroup Y Z → f ≫ g ∈ subgroup X Z

variable {C : Type u₀} [Category.{v} C] [Preadditive C] [IntegralCat C]
variable {X Y Z : C}

def IntMap (f : X ⟶ Y) : Prop := f ∈ IntegralCat.subgroup X Y
abbrev IntObj (X : C) : Prop := IntMap (𝟙 X)

namespace IntMap

variable {f g : X ⟶ Y}

theorem zero : IntMap (0 : X ⟶ Y) := (IntegralCat.subgroup X Y).zero_mem
theorem add (h : IntMap f) (k : IntMap g) : IntMap (f+g) := (IntegralCat.subgroup X Y).add_mem h k
theorem neg (h : IntMap f) : IntMap (-f) := (IntegralCat.subgroup X Y).neg_mem h
theorem sub (h : IntMap f) (k : IntMap g) : IntMap (f-g) := (IntegralCat.subgroup X Y).sub_mem h k
theorem comp (h : IntMap f) {g : Y ⟶ Z} (k : IntMap g) : IntMap (f ≫ g) :=
  IntegralCat.comp_mem h k
theorem nsmul (h : IntMap f) (n : ℕ) : IntMap (n • f) :=
  (IntegralCat.subgroup X Y).nsmul_mem h n
theorem zsmul (h : IntMap f) (n : ℤ) : IntMap (n • f) :=
  (IntegralCat.subgroup X Y).zsmul_mem h n

theorem nsmul_of_dvd {d e : ℕ} (h : IntMap (d • f)) (he : d ∣ e) : IntMap (e • f) := by
  obtain ⟨k,rfl⟩ := he
  rw [mul_comm, mul_smul]
  exact h.nsmul _

theorem mul_comp {d e : ℕ} (h : IntMap (d • f)) {g : Y ⟶ Z} (k : IntMap (e • g)) :
    IntMap ((d*e) • (f ≫ g)) := by
  rw [mul_smul, ← Linear.comp_smul, ← Linear.smul_comp]
  exact h.comp k

theorem sum {I : Type*} {s : Finset I} {f : I → (X ⟶ Y)} (h : ∀ i ∈ s, IntMap (f i)) :
    IntMap (∑ i ∈ s, f i) := (IntegralCat.subgroup X Y).sum_mem h

theorem chain_pos {n : ℕ} (hn : 0 < n) {X : Fin (n+1) → C}
    {f : ∀ i, X (src i) ⟶ X (tgt i)} (h : ∀ i, IntMap (f i)) :
    IntMap (BSD.chain f) := by
  induction n with
  | zero => cases hn
  | succ n ih =>
    rw [chain_cons]
    cases n with
    | zero => rw [chain_nil, Category.comp_id]; exact h _
    | succ n => exact (h _).comp (ih (by omega) (fun i => h (tgt i)))

end IntMap
end BSD.Depth

namespace BSD.TameSys

open Depth

variable {C : Type u₀} [Category.{v} C]

def inter (T S : TameSys C) : TameSys C where
  GoodObj u X := T.GoodObj u X ∧ S.GoodObj u X
  GoodMap u _ _ f := T.GoodMap u f ∧ S.GoodMap u f

variable [Preadditive C]

instance (T S : TameSys C) [T.Law] [S.Law] : (T.inter S).Law where
  obj_reindex h e := ⟨h.1.reindex e, h.2.reindex e⟩
  obj_mono h hu := ⟨h.1.mono hu, h.2.mono hu⟩
  obj_empty := ⟨.empty, .empty⟩
  obj_glue p h k := ⟨.glue p h.1 k.1, .glue p h.2 k.2⟩
  reindex h e := ⟨h.1.reindex e, h.2.reindex e⟩
  mono h hu := ⟨h.1.mono hu, h.2.mono hu⟩
  glue p h k := ⟨.glue p h.1 k.1, .glue p h.2 k.2⟩
  zero := ⟨.zero, .zero⟩
  id h := ⟨.id h.1, .id h.2⟩
  neg h := ⟨h.1.neg, h.2.neg⟩
  add h k := ⟨h.1.add k.1, h.2.add k.2⟩
  comp h k := ⟨h.1.comp k.1, h.2.comp k.2⟩
  sum hc h := ⟨.sum hc h.1, .sum hc h.2⟩
  chain_pos hn hp h := ⟨.chain_pos hn hp h.1, .chain_pos hn hp h.2⟩

variable [IntegralCat C]

variable (C) in
/-- Integrality only. -/
def onlyInt : TameSys C where
  GoodObj _ X := ∀ i, IntObj (X i)
  GoodMap _ _ _ f := ∀ i, IntMap (f i)

variable (C) in
/-- Through-budget denominator only. -/
def onlyClear : TameSys C where
  GoodObj _ X := ∀ i, IntObj (X i)
  GoodMap u _ _ f := Clearance u (fun i d => IntMap (d • f i))

instance : (onlyInt C).Law where
  obj_reindex h e := fun i => h (e i)
  obj_mono h _ := h
  obj_empty := fun i => isEmptyElim i
  obj_glue p h k := fun i => by
    by_cases hi : p i
    · exact h ⟨i,hi⟩
    · exact k ⟨i,hi⟩
  reindex h e := fun i => h (e i)
  mono h _ := h
  glue p h k := fun i => by
    by_cases hi : p i
    · exact h ⟨i,hi⟩
    · exact k ⟨i,hi⟩
  zero := fun _ => .zero
  id h := h
  neg h := fun i => (h i).neg
  add h k := fun i => (h i).add (k i)
  comp h k := fun i => (h i).comp (k i)
  sum _ h := fun i => .sum fun j _ => h ⟨i,j⟩
  chain_pos _ hp h := fun i => .chain_pos (hp i) fun j => h ⟨i,j⟩

instance : (onlyClear C).Law where
  obj_reindex h e := fun i => h (e i)
  obj_mono h _ := h
  obj_empty := fun i => isEmptyElim i
  obj_glue p h k := fun i => by
    by_cases hi : p i
    · exact h ⟨i,hi⟩
    · exact k ⟨i,hi⟩
  reindex h e := Clearance.reindex h e
  mono h hu := Clearance.mono h hu
  glue p h k := Clearance.glue p (fun _ _ _ he hd => IntMap.nsmul_of_dvd hd he) h k
  zero := Clearance.const Nat.one_pos (by intro i; rw [one_smul]; exact .zero)
  id h := Clearance.const Nat.one_pos (by intro i; rw [one_smul]; exact h i)
  neg h := Clearance.imp h fun _ _ _ hi => by rw [smul_neg]; exact hi.neg
  add h k := Clearance.mul h k fun _ _ _ hi ki => by
    rw [smul_add]
    exact (hi.nsmul_of_dvd (dvd_mul_right ..)).add (ki.nsmul_of_dvd (dvd_mul_left ..))
  comp h k := Clearance.mul h k fun _ _ _ hi ki => hi.mul_comp ki
  sum {I u X Y J _ f} _ h :=
    (Clearance.sigma (b := fun i j d => IntMap (d • f i j)) h).imp fun _ _ _ hi => by
      rw [Finset.smul_sum]
      exact .sum fun j _ => hi j
  chain_pos {I u n X f} hn hp h :=
    (Clearance.sigma (b := fun i j d => IntMap (d • f i j)) h).power hn fun i d _ hd hi => by
      apply IntMap.nsmul_of_dvd _ hd
      have e := chain_smul (X:=X i) (f i) (fun _ => d)
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at e
      rw [← e]
      exact IntMap.chain_pos (hp i) hi

/-- Intersect a tameness system with integrality. -/
abbrev integral (T : TameSys C) := T.inter (onlyInt C)

abbrev strong (T : TameSys C) := T.inter (onlyClear C)

variable {T : TameSys C} {I : Type} {u : I → ℝ} {X Y : I → C} {f : ∀ i, X i ⟶ Y i}

theorem integral_obj :
    T.integral.GoodObj u X ↔ T.GoodObj u X ∧ ∀ i, IntObj (X i) := Iff.rfl

theorem integral_map :
    T.integral.GoodMap u f ↔ T.GoodMap u f ∧ ∀ i, IntMap (f i) := Iff.rfl

theorem strong_obj :
    T.strong.GoodObj u X ↔ T.GoodObj u X ∧ ∀ i, IntObj (X i) := Iff.rfl

theorem strong_map :
    T.strong.GoodMap u f ↔ T.GoodMap u f ∧ Clearance u (fun i d => IntMap (d • f i)) :=
  Iff.rfl

theorem GoodMap.strong (h : T.integral.GoodMap u f) : T.strong.GoodMap u f :=
  ⟨h.1, Clearance.const Nat.one_pos (by intro i; rw [one_smul]; exact h.2 i)⟩

end BSD.TameSys

end OAI.NumberTheory.BirchSwinnertonDyer
