module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ResidualImage.Tests
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Tactic.Positivity

/-!
# Growing words of curves inside Γ
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.ResidualImage

open Module Function

variable {F V : Type} [Field F] [AddCommGroup V] [Module F V]

section

variable [Finite F] [FiniteDimensional F V]

/-- A proxy for the special-fiber point group. -/
def outerGroup (Γ : Subgroup (GLV F V)) (d : ℕ) : Subgroup (GLV F V) := by
  have : Finite (GLV F V) := finite_GL
  have one := subset_hull d (Γ : Set (GLV F V)) Γ.one_mem
  let S : Submonoid (GLV F V) :=
    { carrier := hull d (Γ : Set (GLV F V))
      one_mem' := one
      mul_mem' := fun {x y} hx hy f hf he =>
        hx _ (hf.right y) fun z hz => hy _ (hf.left z) fun w hw =>
          he _ (Γ.mul_mem hz hw) }
  refine ⟨S,fun {x} hx => ?_⟩
  rw [show x⁻¹ = x^(orderOf x - 1) by
    rw [inv_eq_of_mul_eq_one_left (show x^(orderOf x - 1) * x = 1 by
      rw [← pow_succ, Nat.sub_add_cancel (orderOf_pos _), pow_orderOf_eq_one])]]
  exact S.pow_mem hx _


lemma le_outerGroup {Γ : Subgroup (GLV F V)} {d : ℕ} : Γ ≤ outerGroup Γ d := subset_hull d _

/-- Bounded index and anti-concentration on the outer group. -/
structure Window (Γ : Subgroup (GLV F V)) (d C : ℕ) : Prop where
  size : Nat.card (outerGroup Γ d) ≤ C * Nat.card Γ
  rare {f : GLV F V → F} : Low d f → (∃ g ∈ outerGroup Γ d, f g ≠ 0) →
    Nat.card F * {g : outerGroup Γ d | f g = 0}.ncard ≤ C * Nat.card (outerGroup Γ d)

variable {Γ : Subgroup (GLV F V)} {d C : ℕ} (h : Window Γ d C)

include h

lemma Window.transfer (P : GLV F V → Prop)
    (he : Nat.card F * {g : outerGroup Γ d | P g}.ncard ≤ C * Nat.card (outerGroup Γ d)) :
    Nat.card F * {g : Γ | P g}.ncard ≤ C^2 * Nat.card Γ := by
  have : Finite (GLV F V) := finite_GL
  rw [sq, mul_assoc]
  refine le_trans (Nat.mul_le_mul_left _ ?_)
    (he.trans (Nat.mul_le_mul_left _ h.size))
  exact Set.ncard_le_ncard_of_injOn (Subgroup.inclusion le_outerGroup)
    (fun _ h => h) (Subgroup.inclusion_injective le_outerGroup).injOn

lemma Window.zeros {f : GLV F V → F} (hf : Low d f) (hne : ∃ g ∈ Γ, f g ≠ 0) :
    Nat.card F * {g : Γ | f g = 0}.ncard ≤ C^2 * Nat.card Γ := by
  obtain ⟨g,hg,hfg⟩ := hne
  exact h.transfer (fun g => f g = 0) (h.rare hf ⟨g,le_outerGroup hg,hfg⟩)

end

structure Word (Γ : Subgroup (GLV F V)) (r k : ℕ) where
  X : Type
  [fin : Finite X]
  w : X → GLV F V
  one : 1 ∈ Set.range w
  mem : ∀ x, w x ∈ Γ
  bound {f : GLV F V → F} {d : ℕ} : Low d f → (∃ x, f (w x) ≠ 0) →
    Nat.card F * {x | f (w x) = 0}.ncard ≤ k * r * d * Nat.card X
  grid (d : ℕ) : ∃ s, Set.range w ⊆ hull d s ∧ s.ncard ≤ (r * d + 1) ^ k

attribute [instance] Word.fin

variable {Γ : Subgroup (GLV F V)} {r k l : ℕ}

namespace Word

instance (a : Word Γ r k) : Nonempty a.X := by obtain ⟨x,_⟩ := a.one; exact ⟨x⟩

def unit (Γ : Subgroup (GLV F V)) (r : ℕ) : Word Γ r 0 where
  X := Unit
  w _ := 1
  one := ⟨(),rfl⟩
  mem _ := Γ.one_mem
  bound := by
    rintro f d _ ⟨_,h⟩
    simp [h]
  grid d := ⟨{1}, by rintro _ ⟨_,rfl⟩; exact subset_hull _ _ rfl, by simp⟩

variable [Finite (GLV F V)]

def prod (a : Word Γ r k) (b : Word Γ r l) : Word Γ r (k+l) where
  X := a.X × b.X
  w x := a.w x.1 * b.w x.2
  one := by
    obtain ⟨x,hx⟩ := a.one; obtain ⟨y,hy⟩ := b.one
    exact ⟨(x,y),by simp [hx,hy]⟩
  mem x := Γ.mul_mem (a.mem _) (b.mem _)
  grid d := by
    obtain ⟨s,hs,cs⟩ := a.grid d
    obtain ⟨t,ht,ct⟩ := b.grid d
    refine ⟨(fun p ↦ p.1 * p.2) '' (s ×ˢ t), ?_, ?_⟩
    · rintro _ ⟨⟨x,y⟩,rfl⟩ f hf h
      exact hs ⟨x,rfl⟩ _ (hf.right (b.w y)) fun i hi ↦
        ht ⟨y,rfl⟩ _ (hf.left i) fun j hj ↦ h _ ⟨(i,j),⟨hi,hj⟩,rfl⟩
    · apply (Set.ncard_image_le ..).trans
      rw [Set.ncard_prod, pow_add]
      exact mul_le_mul' cs ct
  bound := by
    rintro f d hf ⟨⟨x₀,y₀⟩,hne⟩
    let t := {x | f (a.w x * b.w y₀) = 0}
    have fib (x : a.X) :
        {p ∈ {p : a.X × b.X | f (a.w p.1 * b.w p.2) = 0} | p.1 = x}.ncard ≤
          {y | f (a.w x * b.w y) = 0}.ncard := by
      apply Set.ncard_le_ncard_of_injOn Prod.snd
      · rintro p ⟨hp,rfl⟩
        exact hp
      · exact fun _ h _ h' ↦ Prod.ext (h.2.trans h'.2.symm)
    refine le_trans (two_tier Prod.fst t (l*r*d*Nat.card b.X) (Nat.card F * Nat.card b.X) ?_ ?_) ?_
    · intro x h
      apply (Nat.mul_le_mul_left _ (fib x)).trans
      exact b.bound (f := fun g ↦ f (a.w x * g)) (hf.left (a.w x)) ⟨y₀,h⟩
    · exact fun x _ ↦ Nat.mul_le_mul_left _ ((fib x).trans (Set.ncard_le_card _))
    rw [← mul_assoc t.ncard, mul_comm t.ncard, Nat.card_prod]
    apply (add_le_add le_rfl (mul_le_mul' (a.bound (hf.right (b.w y₀)) ⟨x₀,hne⟩) le_rfl)).trans
    exact le_of_eq (by ring)

lemma subset_prod (a : Word Γ r k) (b : Word Γ r l) :
    Set.range a.w ⊆ Set.range (a.prod b).w := by
  obtain ⟨y,hy⟩ := b.one
  rintro _ ⟨x,rfl⟩
  exact ⟨(x,y),by change a.w x * b.w y = _; rw [hy, mul_one]⟩

omit [Finite (GLV F V)] in
lemma irreducible (a : Word Γ r k) {f g : GLV F V → F} {d e : ℕ}
    (hf : Low d f) (hg : Low e g) (hlt : k * r * (d+e) < Nat.card F)
    (hne : ∃ x, f (a.w x) ≠ 0) (hor : ∀ x ∈ Set.range a.w, f x = 0 ∨ g x = 0) :
    ∀ x ∈ Set.range a.w, g x = 0 := by
  rintro _ ⟨x,rfl⟩
  by_contra h
  have sub : Set.univ ⊆ {x | f (a.w x) = 0} ∪ {x | g (a.w x) = 0} :=
    fun x _ ↦ hor _ ⟨x,rfl⟩
  apply (Nat.mul_lt_mul_of_pos_right hlt (Nat.card_pos (α := a.X))).not_ge
  rw [mul_add, add_mul]
  refine le_trans ?_ (add_le_add (a.bound hf hne) (a.bound hg ⟨x,h⟩))
  rw [← mul_add]
  exact Nat.mul_le_mul_left _ (by
    rw [← Set.ncard_univ]
    exact (Set.ncard_le_ncard sub).trans (Set.ncard_union_le _ _))

lemma transfer (a : Word Γ r k) {f : GLV F V → F} {d B : ℕ} (hd : d ≤ B)
    (hgen : (Γ : Set _) ⊆ hull B (Set.range a.w))
    (hf : Low d f) (hne : ∃ g ∈ Γ, f g ≠ 0) :
    Nat.card F * {g : Γ | f g = 0}.ncard ≤ k * r * d * Nat.card Γ := by
  let W (x : a.X) : Γ := ⟨a.w x, a.mem x⟩
  let s := {g : Γ | f g = 0}
  let opt (p : Γ × a.X) := p.1 * (W p.2)⁻¹
  have count (g : Γ) :
      Nat.card F * {p ∈ s ×ˢ Set.univ | opt p = g}.ncard ≤ k * r * d * Nat.card a.X := by
    have hw : ∃ x, f ((g : GLV F V) * a.w x) ≠ 0 := by
      obtain ⟨h,hh,hne⟩ := hne
      by_contra! hn
      have hs := hgen (Γ.mul_mem (Γ.inv_mem g.property) hh) _ ((hf.left g).mono hd)
        (by rintro _ ⟨x,rfl⟩; exact hn x)
      exact hne (by simpa using hs)
    refine le_trans ?_ (a.bound (hf.left g) hw)
    apply Nat.mul_le_mul_left
    have heq {p} (h : opt p = g) : g * W p.2 = p.1 := by rw [← h]; exact inv_mul_cancel_right ..
    apply Set.ncard_le_ncard_of_injOn Prod.snd
    · intro p hp
      change (g * W p.2) ∈ s
      rw [heq hp.2]
      exact hp.1.1
    · intro p hp q hq h
      exact Prod.ext (by rw [← heq hp.2, ← heq hq.2, h]) h
  have H := two_tier opt ∅ _ _ (fun g _ ↦ count g) (fun g _ ↦ count g)
  rw [Set.ncard_prod, Set.ncard_univ, Set.ncard_empty, zero_mul, add_zero,
      ← mul_assoc, ← mul_assoc, mul_comm (Nat.card Γ)] at H
  exact Nat.le_of_mul_le_mul_right H Nat.card_pos

end Word

def Generated (Γ : Subgroup (GLV F V)) (r : ℕ) : Prop :=
  Γ ≤ Subgroup.closure {g | ∃ b : Word Γ r 1, g ∈ Set.range b.w}

variable [Finite (GLV F V)] {B : ℕ}

lemma Word.dense (a : Word Γ r k) (hg : Generated Γ r)
    (hm : ∀ b : Word Γ r 1, Set.range (a.prod b).w ⊆ hull B (Set.range a.w)) :
    (Γ : Set _) ⊆ hull B (Set.range a.w) := by
  let S := hull B (Set.range a.w)
  intro g h
  suffices ∀ x ∈ S, x * g ∈ S by simpa [S] using this 1 (subset_hull _ _ a.one)
  have hc := hg h
  clear h
  induction hc using Subgroup.closure_induction with
  | one => simp
  | mul _ _ _ _ ih jh =>
      intro x hx
      rw [← mul_assoc]
      exact jh _ (ih _ hx)
  | inv g _ ih =>
      let f (x : S) : S := ⟨x.1 * g, ih _ x.property⟩
      have hi : Injective f :=
        fun _ _ he ↦ Subtype.ext (mul_right_cancel (congrArg Subtype.val he))
      rintro x hx
      obtain ⟨y,hy⟩ := Finite.surjective_of_injective hi ⟨x,hx⟩
      have : y.1 * g = x := congrArg Subtype.val hy
      rw [← this, mul_inv_cancel_right]
      exact y.property
  | mem g h =>
      obtain ⟨b,y,rfl⟩ := h
      intro x hx f hf hz
      apply hx _ (hf.right (b.w y))
      rintro _ ⟨t,rfl⟩
      exact hm b ⟨(t,y),rfl⟩ f hf hz

variable [Finite F] {s m : ℕ}

def Word.Large (B s : ℕ) (a : Word Γ r k) : Prop :=
  s ^ k ≤ hilb (k*s*B) (Set.range a.w)

lemma Word.Large.grow {a : Word Γ r k} (h : a.Large B s) (b : Word Γ r 1)
    (hq : (k+1) * r * ((k+1)*s*B) < Nat.card F)
    (hlt : ¬ Set.range (a.prod b).w ⊆ hull B (Set.range a.w)) :
    (a.prod b).Large B s := by
  let c := a.prod b
  obtain ⟨_,⟨x,rfl⟩,hx⟩ := Set.not_subset.mp hlt
  simp only [hull, _root_.Set.mem_ofPred_eq] at hx
  push Not at hx
  obtain ⟨f,hf,hz,hne⟩ := hx
  suffices ∀ i ≤ s, i*s^k ≤ hilb ((i+k*s)*B) (Set.range c.w) from by
    unfold Large
    rw [pow_succ', add_mul, one_mul, add_comm (k*s)]
    exact this s le_rfl
  intro i hi
  induction i with
  | zero => simp
  | succ i ih =>
      rw [add_mul, one_mul, add_comm, add_right_comm i, add_mul, one_mul]
      refine le_trans (add_le_add (le_trans h (hilb_mono ?_ (Set.Subset.refl _))) (ih (by omega)))
        (hilb_grow hf (a.subset_prod b) hz ?_)
      · gcongr; omega
      intro g hg
      refine c.irreducible hf hg ?_ ⟨x,hne⟩
      apply lt_of_le_of_lt _ hq
      rw [add_comm B, ← Nat.succ_mul]
      gcongr
      rw [add_mul, one_mul]
      omega

lemma exists_dense (hg : Generated Γ r)
    (hq : (m+1)*r*((m+1)*s*B) < Nat.card F)
    (hm : Nat.card (GLV F V) < s^(m+1)) :
    ∃ k ≤ m, ∃ a : Word Γ r k, a.Large B s ∧ (Γ : Set _) ⊆ hull B (Set.range a.w) := by
  classical
  let P k := ∃ a : Word Γ r k, a.Large B s
  have hp : P 0 := by
    refine ⟨Word.unit _ _,?_⟩
    unfold Word.Large
    rw [pow_zero]
    exact one_le_hilb (Set.range_nonempty _)
  let k := Nat.findGreatest P (m+1)
  have pk : P k := Nat.findGreatest_spec (Nat.zero_le _) hp
  have hk : k ≤ m := by
    suffices k ≠ m+1 from Nat.le_of_lt_succ (lt_of_le_of_ne (Nat.findGreatest_le ..) this)
    intro he
    rw [he] at pk
    obtain ⟨a,h⟩ := pk
    exact hm.not_ge <| le_trans h ((hilb_le _ _).trans (Set.ncard_le_card _))
  obtain ⟨a,h⟩ := pk
  refine ⟨k,hk,a,h,a.dense hg ?_⟩
  intro b
  by_contra he
  exact Nat.findGreatest_is_greatest (Nat.lt_succ_self k) (by omega)
    ⟨_,h.grow b (lt_of_le_of_lt (by gcongr) hq) he⟩

lemma scales (m r B : ℕ) :
    ∃ Q A : ℕ, 0 < A ∧ ∀ q : ℕ, Q < q →
      ∃ s, (m+1)*r*((m+1)*s*B) < q ∧ q^m < s^(m+1) ∧ q ≤ A * s := by
  let L := (m+1)*r*((m+1)*B)+1
  have hL : 0 < L := Nat.succ_pos _
  let A := L*2
  refine ⟨A^(m+1)+L,A,by unfold A; positivity, ?_⟩
  intro q h
  let s := q / L
  have hs : 0 < s := Nat.div_pos (by omega) hL
  have hq : 0 < q := by omega
  have hle : q ≤ A*s := by
    refine (Nat.lt_mul_div_succ q hL).le.trans ?_
    unfold A
    rw [mul_assoc]
    exact Nat.mul_le_mul_left _ (by omega)
  refine ⟨s,?_,?_,hle⟩
  · calc
      _ = s * ((m+1)*r*((m+1)*B)) := by ring
      _ < s * L := Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _) hs
      _ ≤ q := Nat.div_mul_le_self _ _
  · apply lt_of_mul_lt_mul_left' (a := A^(m+1))
    rw [← mul_pow]
    calc
      _ < q * q^m := Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
      _ ≤ (A*s)^(m+1) := by rw [← pow_succ']; gcongr

/-- The two consequences of generation by bounded-degree curves: control
the size of a bounded-degree closure and get density bounds on proper
hypersurface sections. -/
theorem words_bound (m r d : ℕ) :
    ∃ B C : ℕ, d ≤ B ∧
    ∀ {F V : Type} [Field F] [Finite F]
      [AddCommGroup V] [Module F V] [FiniteDimensional F V]
      {Γ : Subgroup (GLV F V)},
    C < Nat.card F → finrank F V ^ 2 ≤ m → Generated Γ r →
      Window Γ B C := by
  let H := r*(m+1)+1
  have hH : 0 < H := Nat.succ_pos _
  let b := H^m + d + 1
  have hb : 0 < b := Nat.succ_pos _
  let B := (m+1)*b
  have hd : d ≤ B := by unfold B; rw [Nat.succ_mul]; omega
  obtain ⟨Q,A,hA,hscale⟩ := scales m r B
  let C := Q + (b+1)^m * A^m + m*r*B
  refine ⟨B,C,hd,?_⟩
  intro F V _ _ _ _ _ Γ hF hm hg
  have : Finite (GLV F V) := finite_GL
  obtain ⟨s,hq,hs,hle⟩ := hscale (Nat.card F) (by omega)
  have hgl : Nat.card (GLV F V) < s^(m+1) :=
    lt_of_le_of_lt (card_GL_le.trans (Nat.pow_le_pow_right Nat.card_pos hm)) hs
  obtain ⟨k,hk,a,ha,h⟩ := exists_dense hg hq hgl
  have hsize : s^k ≤ Nat.card Γ := by
    have sub : Set.range a.w ⊆ (Γ : Set _) := Set.range_subset_iff.mpr a.mem
    apply le_trans ha ((hilb_le _ _).trans ((Set.ncard_le_ncard sub).trans _))
    rw [← Nat.card_coe_set_eq]
    exact le_rfl
  let X := outerGroup Γ B
  have sub : Γ ≤ X := subset_hull _ _
  constructor
  · change Nat.card ↑(hull B (Γ : Set (GLV F V))) ≤ _
    rw [Nat.card_coe_set_eq]
    obtain ⟨t,ht,htc⟩ := a.grid B
    have hb' : r * B + 1 ≤ H * b := by
      unfold B H
      rw [Nat.succ_mul (r * _), mul_assoc]
      omega
    have htc' : t.ncard < b^(k+1) := calc
      _ ≤ (H*b)^k := htc.trans (by gcongr)
      _ ≤ H^m * b^k := by rw [mul_pow]; gcongr
      _ < _ := by
        rw [pow_succ']
        exact Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
    have hr := hilb_le_hull (show (k+1)*b ≤ B by unfold B; gcongr)
      ((hull_subset h).trans (hull_subset ht))
    apply (ncard_le_of_hilb b k ((hr.trans (hilb_le _ _)).trans_lt htc')).trans
    calc
      _ ≤ (b+1)^m * (A*s)^k := by gcongr
      _ ≤ (b+1)^m * A^m * Nat.card Γ := by rw [mul_pow, ← mul_assoc]; gcongr
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  · intro f hf hne
    let a' : Word X r k := { a with mem := fun x => sub (a.mem x) }
    exact (a'.transfer le_rfl (hull_subset h) hf hne).trans
      (Nat.mul_le_mul_right _ ((show k*r*B ≤ m*r*B by gcongr).trans (by omega)))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.ResidualImage
