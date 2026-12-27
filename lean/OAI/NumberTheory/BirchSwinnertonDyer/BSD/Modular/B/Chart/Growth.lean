module
public import Mathlib.Data.Set.Card
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.B.Chart
public import Mathlib.Algebra.Order.Group.PiLex
public import Mathlib.Algebra.Order.Monoid.Prod

/-!
# Support growth via stamps

A low-weight annihilator on a W-nilpotent module produces a low-weight missing
"stamp". Here stamp means weight and lattice location. A stamp is present if
some word there detects an element x invisible at all later stamps.
Translates of a missing stamp are missing. Each present stamp costs at most the
size of the socle (use a set-theoretic test injective within each coset of the
socle). Telescoping lattice-point counts bounds the size of the module.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.B

open Nat (Primes)

namespace Chart

variable {R : Type*} [CommRing R] {W : Weight R} (C : Chart W)

abbrev Key := ℤ ×ₗ Lex (C.Dir → ℤ)

def key (a : C.Word) : C.Key := toLex (C.pri a, toLex (C.loc a))

lemma key_mul (a b : C.Word) : C.key (C.mul a b) = C.key a + C.key b := by
  simp only [key, pri_mul, loc_mul]
  rfl

abbrev Stamp := ℕ × C.Key

def stamp (a : C.Word) : C.Stamp := (C.wt a, C.key a)

lemma stamp_mul (a b : C.Word) : C.stamp (C.mul a b) = C.stamp a + C.stamp b := by
  simp only [stamp, wt_mul, key_mul]; rfl

def box (m n : ℕ) : Set C.Stamp := {k | k ∈ Set.range C.stamp ∧ k.1 ∈ Set.Ico m n}

lemma count (hs : C.Sound) (m n : ℕ) : (C.box m n).Finite ∧
    Nat.card (C.box m n) ≤ (n-m) * (21*n)^C.dim := by
  choose w hw using fun k : C.box m n => k.property.1
  have h (k) : m ≤ C.wt (w k) ∧ C.wt (w k) < n := by
    simpa only [← hw k, stamp, Set.mem_Ico] using k.property.2
  let f : C.box m n → Fin (n-m) × (C.Dir → Fin (21*n)) :=
    fun k => (⟨C.wt (w k)-m, by have := h k; omega⟩, fun i =>
      ⟨(C.loc (w k) i + 10*n).toNat, by have := h k; have := abs_le.mp (C.bound (w k) i); omega⟩)
  have hf : Function.Injective f := by
    intro k l e
    have h1 := h k; have h2 := h l
    have wt : C.wt (w k) = C.wt (w l) := by
      have := Fin.ext_iff.mp (congrArg Prod.fst e)
      simp only [f] at this
      omega
    have loc : C.loc (w k) = C.loc (w l) := by
      funext i
      have := Fin.ext_iff.mp (congrFun (congrArg Prod.snd e) i)
      simp only [f] at this
      have := abs_le.mp (C.bound (w k) i); have := abs_le.mp (C.bound (w l) i)
      omega
    apply Subtype.ext
    rw [← hw k, ← hw l, stamp, stamp, wt, key, key, (hs _ _ wt loc).1, loc]
  refine ⟨Finite.of_injective _ hf, (Nat.card_le_card_of_injective _ hf).trans ?_⟩
  simp [dim, Nat.card_fun]

variable [LinearOrder C.Dir]

lemma extrema (hs : C.Sound) (n : ℕ) (P : C.Word → Prop) (h : ∃ a, C.wt a = n ∧ P a) :
    (∃ a, C.wt a = n ∧ P a ∧ ∀ b, C.wt b = n → P b → C.key b ≤ C.key a) ∧
    (∃ a, C.wt a = n ∧ P a ∧ ∀ b, C.wt b = n → P b → C.key a ≤ C.key b) := by
  let S := C.key '' {a | C.wt a = n ∧ P a}
  have hS : S.Finite := by
    apply ((C.count hs n (n+1)).1.image Prod.snd).subset
    rintro _ ⟨a, ⟨e,-⟩, rfl⟩
    exact ⟨C.stamp a, ⟨⟨a,rfl⟩, by simp [stamp,e]⟩, rfl⟩
  have hne : S.Nonempty := Set.Nonempty.image _ h
  constructor
  · obtain ⟨_,⟨a,⟨e,p⟩,rfl⟩,m⟩ := hS.exists_maximal hne
    exact ⟨a,e,p,fun b e p => le_total _ _ |>.elim id (m ⟨b,⟨e,p⟩,rfl⟩)⟩
  · obtain ⟨_,⟨a,⟨e,p⟩,rfl⟩,m⟩ := hS.exists_minimal hne
    exact ⟨a,e,p,fun b e p => le_total _ _ |>.elim id (m ⟨b,⟨e,p⟩,rfl⟩)⟩

def tail (a : C.Word) : Ideal R :=
  C.span (C.wt a) (fun b => C.key a < C.key b)

lemma tail_same (hs : C.Sound) {a b : C.Word} (h : C.stamp a = C.stamp b) :
    C.tail a = C.tail b ∧ C.val a - C.val b ∈ C.tail a := by
  obtain ⟨e,k⟩ := Prod.mk.inj h
  refine ⟨by simp [tail,e,k], ?_⟩
  have l : C.loc a = C.loc b := toLex.injective (congrArg (Prod.snd ∘ ofLex) k)
  have le : C.later (C.wt a) (C.pri a) ≤ C.tail a :=
    C.span_mono fun _ _ e => Prod.Lex.left _ _ e
  exact le (hs _ _ e l).2

lemma initial (hs : C.Sound) (hf : C.Full)
    {n : ℕ} {f : R} (h : f ∈ W n) (hne : f ∉ W (n + 1)) :
    ∃ a, C.wt a = n ∧ f ∉ C.tail a ∧
      ∃ u : R, f - u * C.val a ∈ C.tail a := by
  let Q (a) := f ∈ C.span n (fun b => C.key a ≤ C.key b)
  have step (P : C.Word → Prop) (hp : f ∈ C.span n P) :
      ∃ a, C.wt a = n ∧ P a ∧ Q a := by
    have h0 : ∃ a, C.wt a = n ∧ P a := by
      by_contra! h0
      exact hne (C.span_le le_rfl (fun a e p => (h0 a e p).elim) hp)
    obtain ⟨a,e,p,m⟩ := (C.extrema hs n P h0).2
    exact ⟨a,e,p,C.span_mono m hp⟩
  obtain ⟨a,e,p,m⟩ := (C.extrema hs n Q (by simpa using step (fun _ => True) (hf n h))).1
  subst n
  refine ⟨a,rfl,fun h => ?_,?_⟩
  · obtain ⟨b,e,p,q⟩ := step _ h
    exact p.not_ge (m b e q)
  have hf' : f ∈ C.tail a ⊔ R ∙ C.val a := by
    refine C.span_le ((show _ ≤ C.tail a from C.le_span).trans le_sup_left) ?_ p
    intro b e q
    rcases q.lt_or_eq with lt|eq
    · exact Submodule.mem_sup_left (C.mem_span e lt)
    · have he : C.stamp a = C.stamp b := Prod.ext e.symm eq
      rw [← sub_sub_self (C.val a) (C.val b)]
      exact sub_mem (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
        (Submodule.mem_sup_left (C.tail_same hs he).2)
  obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp hf'
  obtain ⟨u,rfl⟩ := Submodule.mem_span_singleton.mp hy
  exact ⟨u, by simpa [smul_eq_mul]⟩

variable (L : Type*) [AddCommGroup L] [Module R L]

def Flash (a : C.Word) (x : L) : Prop :=
  x ∈ kernelOf L (C.tail a) ∧ C.val a • x ≠ 0

def present (n : ℕ) : Set C.Stamp :=
  C.stamp '' {a | C.wt a < n ∧ ∃ x, C.Flash L a x}

lemma present_subset (n : ℕ) : C.present L n ⊆ C.box 0 n := by
  rintro _ ⟨a,⟨h,-⟩,rfl⟩
  exact ⟨⟨a,rfl⟩, Nat.zero_le _, h⟩

variable {L}

lemma flash_same (hs : C.Sound) {x : L} {a b : C.Word}
    (h : C.stamp a = C.stamp b) (hx : C.Flash L a x) : C.Flash L b x := by
  obtain ⟨e,p⟩ := C.tail_same hs h
  have hz := mem_kernelOf L |>.mp hx.1 _ p
  rw [sub_smul, sub_eq_zero] at hz
  exact ⟨e ▸ hx.1, hz ▸ hx.2⟩

lemma flash_div {x : L} {a b : C.Word}
    (h : C.Flash L (C.mul a b) x) : C.Flash L a (C.val b • x) := by
  refine ⟨fun r hr => ?_, by rw [← mul_smul, ← C.val_mul]; exact h.2⟩
  rw [← mul_smul, mul_comm]
  refine mem_kernelOf L |>.mp h.1 _ (C.mul_span ?_ (C.mem b) hr ?_)
  · rw [add_comm (C.wt b), ← C.wt_mul]
    exact C.le_span
  · intro c e q
    rw [mul_comm, ← C.val_mul]
    apply C.mem_span
    · rw [wt_mul,wt_mul,e]
    · rw [key_mul,key_mul]
      exact add_lt_add_left q _

lemma transition (P : ℕ → Prop) (h0 : ¬P 0) {N : ℕ} (hN : P N) :
    ∃ n < N, ¬P n ∧ P (n+1) := by
  induction N with
  | zero => exact (h0 hN).elim
  | succ n ih =>
    by_cases h : P n
    · exact (ih h).imp fun i hi => ⟨by omega, hi.2⟩
    · exact ⟨n,by omega,h,hN⟩

lemma missing (hs : C.Sound) (hf : C.Full) (wu : ∀ r, r ∈ W 1 ∨ IsUnit r)
    {N : ℕ} {f : R} (hne : f ∉ W N) (hann : ∀ x : L, f • x = 0) :
    ∃ a, C.wt a < N ∧ ∀ x, ¬C.Flash L a x := by
  obtain ⟨n,hn,h,h'⟩ := transition (fun n => f ∉ W n) (by simp) hne
  obtain ⟨a,rfl,nt,u,p⟩ := C.initial hs hf (not_not.mp h) h'
  rcases wu u with hw|hu
  · exfalso
    apply nt
    rw [← sub_add_cancel f (u*C.val a)]
    refine add_mem p (C.le_span ?_)
    rw [mul_comm]
    exact W.mul (C.mem a) hw
  · refine ⟨a,hn,fun x hx => hx.2 (hu.smul_eq_zero.mp ?_)⟩
    have := mem_kernelOf L |>.mp hx.1 _ p
    rwa [sub_smul, hann, mul_smul, zero_sub, neg_eq_zero] at this

lemma flash_socle {x : L} {a : C.Word} (h : C.Flash L a x) :
    C.val a • x ∈ kernelOf L (W 1) := by
  intro r hr
  rw [← mul_smul, mul_comm]
  exact h.1 _ (C.le_span (W.mul (C.mem a) hr))

lemma exists_flash (hs : C.Sound) (hf : C.Full) {x : L} (hx : x ≠ 0) {N : ℕ}
    (h : x ∈ kernelOf L (W N)) : ∃ a, C.wt a < N ∧ C.Flash L a x := by
  let I : Ideal R := LinearMap.ker (LinearMap.toSpanSingleton R L x)
  have h0 : ¬W 0 ≤ I := by
    intro e
    have : (1 : R) • x = 0 := e (W.mem_zero _)
    exact hx (by simpa)
  obtain ⟨n,hn,p,q⟩ := transition (fun n => W n ≤ I) h0 (N := N) (fun r => h r)
  have h' : ∃ a, C.wt a = n ∧ C.val a ∉ I := by
    by_contra! hh
    exact p ((hf n).trans (C.span_le q fun a e _ => hh a e))
  obtain ⟨a,rfl,ha,m⟩ := (C.extrema hs n _ h').1
  have le : C.tail a ≤ I :=
    C.span_le q fun b e lt => by_contra fun he => lt.not_ge (m b e he)
  exact ⟨a,hn,fun _ hr => le hr,ha⟩

lemma test (S : AddSubgroup L) :
    ∃ t : L → S, ∀ x y, x-y ∈ S → t x = t y → x = y := by
  let f (A : Set L) := Classical.epsilon (· ∈ A)
  let g (x) := {z | x-z ∈ S}
  refine ⟨fun x => ⟨x - f (g x), Classical.epsilon_spec (p := (· ∈ g x))
    ⟨x, show x-x ∈ S by simp⟩⟩, ?_⟩
  intro x y h e
  have he : g x = g y := by
    ext z
    change x-z ∈ S ↔ y-z ∈ S
    rw [← sub_add_sub_cancel x y z]
    exact S.add_mem_cancel_left h
  replace e : x - f (g x) = y - f (g y) := congrArg Subtype.val e
  simpa [he] using e

lemma card_le (hs : C.Sound) (hf : C.Full) {N : ℕ} [Finite L]
    (h : ∀ x, x ∈ kernelOf L (W N)) :
    Nat.card L ≤ Nat.card (kernelOf L (W 1)) ^ (C.present L N).ncard := by
  choose w hw using fun k : C.present L N => (C.present_subset L N k.property).1
  have : Finite (C.present L N) := (C.count hs 0 N).1.subset (C.present_subset L N)
  obtain ⟨t,ht⟩ := test (kernelOf L (W 1))
  rw [← Nat.card_coe_set_eq, ← Nat.card_fun]
  refine Nat.card_le_card_of_injective (fun x k => t (C.val (w k) • x)) ?_
  intro x y e
  by_contra ne
  obtain ⟨a,ha,p⟩ := C.exists_flash hs hf (sub_ne_zero.mpr ne) (h _)
  let k : C.present L N := ⟨_,a,⟨ha,_,p⟩,rfl⟩
  have p' : C.Flash L (w k) (x-y) := C.flash_same hs (a := a) (hw k).symm p
  apply p'.2
  rw [smul_sub, sub_eq_zero]
  exact ht _ _ (by rw [← smul_sub]; exact C.flash_socle p') (congrFun e k)

lemma telescope (hs : C.Sound) {a : C.Word} (ha : ∀ x, ¬C.Flash L a x) (N : ℕ) :
    (C.present L N).ncard ≤ C.wt a * (21*N)^C.dim := by
  let m := N - C.wt a
  let T := (C.stamp a + ·) '' C.box 0 m
  have st : T ⊆ C.box 0 N := by
    rintro _ ⟨_,⟨⟨b,rfl⟩,_,hb⟩,rfl⟩
    change C.wt b < m at hb
    exact ⟨⟨_,C.stamp_mul a b⟩, Nat.zero_le _, show C.wt a + C.wt b < N by omega⟩
  have d : Disjoint T (C.present L N) := by
    rw [Set.disjoint_left]
    rintro _ ⟨_,⟨⟨b,rfl⟩,-⟩,rfl⟩ ⟨c,⟨-,x,p⟩,e⟩
    simp only at e
    rw [← stamp_mul] at e
    exact ha _ (C.flash_div (C.flash_same hs e p))
  have sp := C.present_subset L N
  have fin := (C.count hs 0 N).1
  have h : (C.box 0 m).ncard + (C.present L N).ncard ≤ (C.box 0 N).ncard := by
    rw [← Set.ncard_image_of_injective _ (add_right_injective (C.stamp a)),
      ← Set.ncard_union_eq d (fin.subset st) (fin.subset sp)]
    exact Set.ncard_le_ncard (Set.union_subset st sp) fin
  have sub : C.box 0 N ⊆ C.box 0 m ∪ C.box m N := by
    rintro k ⟨p,l,u⟩
    exact (lt_or_ge k.1 m).elim (fun t => .inl ⟨p,l,t⟩) (fun t => .inr ⟨p,t,u⟩)
  have le := Set.ncard_le_ncard sub ((C.count hs _ _).1.union (C.count hs _ _).1)
  have e := Nat.add_le_add_iff_left.mp ((h.trans le).trans (Set.ncard_union_le ..))
  rw [← Nat.card_coe_set_eq (C.box m N)] at e
  exact (e.trans (C.count hs m N).2).trans (Nat.mul_le_mul_right _ (by omega))

end Chart

lemma Chart.growth {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L] [Finite L]
    {W : Weight R} (C : Chart W) (hs : C.Sound) (hf : C.Full)
    (wu : ∀ r, r ∈ W 1 ∨ IsUnit r) {M N : ℕ}
    (h : ∀ x, x ∈ kernelOf L (W N))
    {f : R} (hne : f ∉ W M) (hann : ∀ x : L, f • x = 0) :
    Nat.card L ≤ Nat.card (kernelOf L (W 1)) ^ (M * (21*N)^C.dim) := by
  obtain ⟨_,⟨e⟩⟩ := Finite.exists_equiv_fin C.Dir
  let := LinearOrder.lift' _ e.injective
  obtain ⟨a,ha,p⟩ := C.missing hs hf wu hne hann
  exact (C.card_le hs hf h).trans (Nat.pow_le_pow_right Nat.card_pos
    ((C.telescope hs p N).trans (Nat.mul_le_mul_right _ ha.le)))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.B
