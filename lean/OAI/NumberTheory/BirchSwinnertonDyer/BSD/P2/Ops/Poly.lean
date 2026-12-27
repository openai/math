module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Cells
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Spectrum.Mesh

/-!
# Polynomial calculations

Auxiliary Laurent algebra. Then frequency, degree and linear
budget API for mesh polynomials, with support box in real units.
We use real upper bounds for degree to ease amortized estimates.

Finally we package finite-dictionary availability reasoning.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops

section

open Spectrum

def dyadic : Set ℕ := Set.range (fun i : ℕ => 2^i)

/-- Named generators with given values in R. -/
structure Dictionary (G : Type) (R : Type*) where
  gen : G → R
  basic : Set G

variable {d G : Type} {R : Type*} [CommRing R] [Algebra ℚ R]

variable {f : Filtration d R} {m : ℕ}

namespace Dictionary
variable (D : Dictionary G R)

open Multiplicative

def evalOf (z : Multiplicative (Addr d) →* R) : Poly d G →ₐ[ℚ] R :=
  AddMonoidAlgebra.lift _ _ _ {
    toFun x := z (ofAdd x.toAdd.1) * x.toAdd.2.prod (fun g k => D.gen g ^ k)
    map_one' := by simp
    map_mul' x y := by
      classical
      simp only [toAdd_mul, Prod.fst_add, Prod.snd_add, ofAdd_add,map_mul]
      rw [Finsupp.prod_add_index (by simp) (by simp [pow_add]),mul_mul_mul_comm]
  }

lemma evalOf_single (z : Multiplicative (Addr d) →* R) (x q) :
    D.evalOf z (.single x q) = q • (z (ofAdd x.1) * x.2.prod (fun g k => D.gen g ^ k)) :=
  AddMonoidAlgebra.lift_single _ _ _

lemma map_evalOf (z : Multiplicative (Addr d) →* R)
    {R' : Type*} [CommRing R'] [Algebra ℚ R'] (u : R →ₐ[ℚ] R')
    (D' : Dictionary G R') (z' : Multiplicative (Addr d) →* R')
    (hg : ∀ g, u (D.gen g) = D'.gen g) (hz : ∀ a, u (z a) = z' a)
    (p : Poly d G) :
    u (D.evalOf z p) = D'.evalOf z' p := by
  induction p using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add,map_add,map_add,hx,hy]
  | single => simp [evalOf_single,hg,hz,Finsupp.prod]

variable (s : Step f m)

def eval : Poly d G →ₐ[ℚ] R := D.evalOf s.zHom

lemma eval_single (x q) :
    D.eval s (.single x q) = q • (s.z x.1 * x.2.prod (fun g k => D.gen g ^ k)) :=
  D.evalOf_single s.zHom x q

@[simp] lemma eval_z (a) : D.eval s (.z a) = s.z a := by simp [Poly.z,eval_single]
@[simp] lemma eval_X (g) : D.eval s (.X g) = D.gen g := by
  simp [Poly.X,eval_single,Finsupp.prod_single_index]

abbrev cert (s : Step f m) := Poly.cert (D.eval s) D.basic

end Dictionary
end

open Classical Spectrum AddMonoidAlgebra

variable {d : Type} {R S : Type*}
section
variable [Semiring R]

lemma laurent_sum (L : Laurent d R) :
    ∑ a ∈ L.coeff.support, single a (L.coeff a) = L := L.sum_coeff_single

def reAddr (f : Addr d →+ Addr d) : Laurent d R →+* Laurent d R :=
  mapDomainRingHom R f

lemma reAddr_single (f : Addr d →+ Addr d) (a) (r : R) :
    reAddr f (single a r) = single (f a) r := by simp [reAddr]

lemma reAddr_id (L : Laurent d R) : reAddr (AddMonoidHom.id _) L = L := by
  conv_lhs => rw [← laurent_sum L, map_sum]
  simp only [reAddr_single, AddMonoidHom.id_apply, laurent_sum]

lemma reAddr_coeff [DecidableEq (Addr d)] (L : Laurent d R) (f : Addr d →+ Addr d) (a) :
    (reAddr f L).coeff a = ∑ b ∈ L.coeff.support with f b = a, L.coeff b := by
  conv_lhs => rw [← laurent_sum L]
  simp [coeff_sum,reAddr_single,Finsupp.single_apply,Finset.sum_filter]

variable [Semiring S]

def through (f : R →+* S) : Laurent d R →+* Laurent d S := mapRingHom _ f

lemma through_single (f : R →+* S) (a : Addr d) (r : R) :
    through f (single a r) = single a (f r) := by simp [through]

lemma through_coeff (f : R →+* S) (L : Laurent d R) (a) :
    (through f L).coeff a = f (L.coeff a) := rfl


/-- To verify an additively closed predicate on a product
coefficient, check on products of support coefficients. -/
lemma coeff_mul_test {M : Type*} [Add M] (L K : AddMonoidAlgebra R M)
    (a : M) {p : R → Prop} (hz : p 0)
    (hadd : ∀ x y, p x → p y → p (x+y))
    (h : ∀ i ∈ L.coeff.support, ∀ j ∈ K.coeff.support, i+j=a →
      p (L.coeff i * K.coeff j)) :
    p ((L * K).coeff a) := by
  rw [coeff_mul]
  refine Finset.sum_induction _ p hadd hz (fun i hi => Finset.sum_induction _ p hadd hz ?_)
  intro j hj
  dsimp only
  split
  next e => exact h i hi j hj e
  next => exact hz

end

section
variable [CommSemiring R] [CommSemiring S]

def aug : Laurent d R →+* R := (lift _ _ _ 1).toRingHom

@[simp] lemma aug_single (a : Addr d) (r : R) : aug (single a r) = r := by simp [aug]

lemma aug_sum (L : Laurent d R) :
    aug L = ∑ a ∈ L.coeff.support, L.coeff a := by
  conv_lhs => rw [← laurent_sum L]
  simp

lemma aug_through (f : R →+* S) (L : Laurent d R) :
    aug (through f L) = f (aug L) := by
  rw [← laurent_sum L]
  simp only [map_sum,through_single,aug_single]

lemma reAddr_constant {L : Laurent d R} {f : Addr d →+ Addr d}
    (h : ∀ a ∈ L.coeff.support, f a = 0) :
    reAddr f L = singleZeroRingHom (aug L) := by
  rw [aug_sum,map_sum]
  conv_lhs => rw [← laurent_sum L,map_sum]
  refine Finset.sum_congr rfl (fun a ha => ?_)
  rw [reAddr_single, h a ha]; rfl
end


variable {G : Type}
namespace Dictionary

variable (D : Dictionary G R)

def Profile (N : ℕ) (B : Box d) (c : ℝ) (l : ℕ) (p : Poly d G) : Prop :=
  ∀ a ∈ p.coeff.support, pointBox (loc N a.1) ≤ B ∧
    ((Finsupp.degree a.2 : ℕ) : ℝ) ≤ c ∧ Poly.linDegree D.basic a.2 ≤ l

variable {D} {M : ℕ} {B C : Box d} {c c' : ℝ} {l l' : ℕ} {p q : Poly d G}

namespace Profile

lemma mono (h : D.Profile M B c l p) (hb : B ≤ C) (hc : c ≤ c') (hl : l ≤ l') :
    D.Profile M C c' l' p :=
  fun a ha => let ⟨h₁,h₂,h₃⟩ := h a ha; ⟨h₁.trans hb,h₂.trans hc,h₃.trans hl⟩

lemma zero : D.Profile M B c l 0 := by simp [Profile]

lemma add (h : D.Profile M B c l p) (h' : D.Profile M B c l q) : D.Profile M B c l (p+q) := by
  intro a ha
  rw [coeff_add] at ha
  rcases Finset.mem_union.mp (Finsupp.support_add ha) with ha|ha
  · exact h a ha
  · exact h' a ha

lemma neg (h : D.Profile M B c l p) : D.Profile M B c l (-p) := by simpa [Profile] using h

lemma sub (h : D.Profile M B c l p) (h' : D.Profile M B c l q) : D.Profile M B c l (p-q) := by
  rw [sub_eq_add_neg]; exact h.add h'.neg


lemma sum {ι : Type*} {s : Finset ι} {p : ι → Poly d G}
    (h : ∀ i ∈ s, D.Profile M B c l (p i)) : D.Profile M B c l (∑ i ∈ s, p i) :=
  Finset.sum_induction _ _ (fun _ _ => add) zero h

lemma mul (h : D.Profile M B c l p) (h' : D.Profile M C c' l' q) :
    D.Profile M (B+C) (c+c') (l+l') (p*q) := by
  intro a ha
  obtain ⟨x,hx,y,hy,rfl⟩ := Finset.mem_add.mp (support_coeff_mul_subset _ _ ha)
  obtain ⟨h₁,h₂,h₃⟩ := h x hx
  obtain ⟨g₁,g₂,g₃⟩ := h' y hy
  rw [Prod.fst_add,Prod.snd_add,loc_add,← pointBox_add_pointBox,map_add,map_add,Nat.cast_add]
  exact ⟨add_le_add h₁ g₁,add_le_add h₂ g₂,add_le_add h₃ g₃⟩

lemma z (a : Addr d) : D.Profile M (pointBox (loc M a)) 0 0 (.z a) := by
  simp [Profile,Poly.z]

lemma X (g : G) (h : l = 0 → g ∈ D.basic) :
    D.Profile (d:=d) M 0 1 l (.X g) := by
  simp [Profile,Poly.X,Poly.linDegree,Finsupp.weight_single]
  split
  · exact Nat.zero_le _
  · exact Nat.one_le_iff_ne_zero.mpr (mt h (by assumption))

lemma one : D.Profile (d:=d) M 0 0 0 1 := by
  change D.Profile (d:=d) M 0 0 0 (.z 0)
  simpa [Poly.z] using z (D:=D) (M:=M) (0 : Addr d)


lemma smul (h : D.Profile M B c l p) (r : ℚ) : D.Profile M B c l (r • p) := by
  intro a ha
  rw [coeff_smul] at ha
  exact h a (Finsupp.support_smul ha)

lemma degree (h : D.Profile M B c l p) {n : ℕ} (hc : c ≤ n) : p.DegreeLE n :=
  fun a ha => by exact_mod_cast (h a ha).2.1.trans hc

lemma linear (h : D.Profile M B c l p) : p.LinearLE D.basic l :=
  fun a ha => (h a ha).2.2

lemma support (h : D.Profile M B c l p) (hM : 0 < M) {n} (hb : B ≤ window M n) :
    p.SupportLE n :=
  fun a ha => (loc_le_window hM).mp ((h a ha).1.trans hb)

lemma shift (h : D.Profile M B c l p) (hM : 0 < M)
    {k : ℕ} {δ} (hδ : 0 ≤ δ) (hb : B ≤ k • (C + Box.ball δ)) :
    p.ShiftLE (M*k) C δ := by
  intro a ha i
  have ht := (h a ha).1.trans hb

  have hp : 0 < (M:ℝ) := by exact_mod_cast hM
  simp only [Nat.cast_mul,mul_assoc]
  rw [mul_comm (M:ℝ), ← le_div_iff₀ hp, mul_comm (M:ℝ), ← div_le_iff₀ hp]
  simpa [Box.lo,Box.hi,loc,NonemptyInterval.le_def, Box.ball, neg_le_self hδ,
    NonemptyInterval.fst_nsmul, NonemptyInterval.snd_nsmul,sub_eq_add_neg,mul_add] using ht i

lemma shift_one (h : D.Profile M B c l p) (hM : 0 < M)
    {δ} (hδ : 0 ≤ δ) (hb : B ≤ C + Box.ball δ) :
    p.ShiftLE M C δ := by
  simpa using h.shift (k:=1) hM hδ (C:=C) (by simpa)

end Profile

end Dictionary

namespace Dictionary

variable (D : Dictionary G R)

/-- A value occurs, basic if linear budget is zero. -/
def Carries (x : R) (l : ℕ) : Prop :=
  ∃ g, D.gen g = x ∧ (l = 0 → g ∈ D.basic)

lemma Carries.mono {D : Dictionary G R} {x : R} {l t} (h : D.Carries x l) (hle : l ≤ t) :
    D.Carries x t :=
  let ⟨g,hg,hb⟩ := h
  ⟨g,hg,fun ht => hb (Nat.eq_zero_of_le_zero (hle.trans_eq ht))⟩

def letter (d : Type) (x : R) (l : ℕ) : Poly d G :=
  if h : D.Carries x l then .X h.choose else 0

lemma letter_profile (x : R) (l N) : D.Profile N 0 1 l (D.letter d x l) := by
  unfold letter
  split
  next h => exact Profile.X _ h.choose_spec.2
  next => exact Profile.zero

lemma Carries.eval_letter [CommRing R] [Algebra ℚ R] {f : Filtration d R}
    {D : Dictionary G R} {x : R} {l} (h : D.Carries x l) {N} (s : Step f N) :
    D.eval s (D.letter d x l) = x := by
  rw [letter,_root_.dite_eq_left h,eval_X,h.choose_spec.1]

end Dictionary

variable [CommRing R] [Algebra ℚ R]

/-- Property offered on a budget: we can fix a request for ≤ `b` basic and
≤ `l` extra generators, supported in radius `r/N`, that will imply
`p` for any dictionary carrying them (extra ones may be carried
at linear cost 1). -/
def Offer (f : Filtration d R) (N b l r : ℕ)
    (p : ∀ G : Type, Dictionary G R → Prop) : Prop :=
  ∃ s t : Finset R, s.card ≤ b ∧ t.card ≤ l ∧
    (∀ x ∈ s, f.Has x (window N r)) ∧
    (∀ x ∈ t, f.Has x (window N r)) ∧
    ∀ G (D : Dictionary G R),
      (∀ x ∈ s, D.Carries x 0) → (∀ x ∈ t, D.Carries x 1) → p G D

namespace Offer
variable {f : Filtration d R}
  {N b l r b' l' r' : ℕ}
  {p q : ∀ G : Type, Dictionary G R → Prop}

/-- Loosen the budget. -/
lemma mono (h : Offer f N b l r p) (hb : b ≤ b') (hl : l ≤ l') (hr : r ≤ r') :
    Offer f N b' l' r' p :=
  let ⟨_,_,cb,cl,h₁,h₂,hp⟩ := h
  ⟨_,_,cb.trans hb,cl.trans hl,
    fun x hx => (h₁ x hx).mono (window_mono hr),
    fun x hx => (h₂ x hx).mono (window_mono hr), hp⟩

lemma mp (h : Offer f N b l r p) (g : ∀ G D, p G D → q G D) :
    Offer f N b l r q :=
  let ⟨s,t,cb,cl,h₁,h₂,hp⟩ := h
  ⟨s,t,cb,cl,h₁,h₂,fun G D h h' => g G D (hp G D h h')⟩

lemma pure (g : ∀ G D, p G D) : Offer f N b l r p :=
  ⟨∅,∅,by simp,by simp,by simp,by simp,fun G D _ _ => g G D⟩

lemma and (h : Offer f N b l r p) (h' : Offer f N b' l' r q) :
    Offer f N (b+b') (l+l') r (fun G D => p G D ∧ q G D) := by
  obtain ⟨s,t,cb,cl,h₁,h₂,hp⟩ := h
  obtain ⟨s',t',cb',cl',h₁',h₂',hq⟩ := h'
  refine ⟨_,_,(Finset.card_union_le _ _).trans (Nat.add_le_add cb cb'),
    (Finset.card_union_le _ _).trans (Nat.add_le_add cl cl'),?_,?_,?_⟩
  · exact fun x hx => (Finset.mem_union.mp hx).elim (h₁ x) (h₁' x)
  · exact fun x hx => (Finset.mem_union.mp hx).elim (h₂ x) (h₂' x)
  · intro G D hs ht
    exact ⟨hp G D (fun x hx => hs x (Finset.mem_union_left _ hx))
        (fun x hx => ht x (Finset.mem_union_left _ hx)),
      hq G D (fun x hx => hs x (Finset.mem_union_right _ hx))
        (fun x hx => ht x (Finset.mem_union_right _ hx))⟩

lemma and_max (h : Offer f N b l r p) (h' : Offer f N b' l' r' q) :
    Offer f N (b+b') (l+l') (max r r') (fun G D => p G D ∧ q G D) :=
  (h.mono le_rfl le_rfl (le_max_left ..)).and (h'.mono le_rfl le_rfl (le_max_right ..))

lemma basic {x} (hx : f.Has x (window N r)) :
    Offer f N 1 0 r (fun _ D => D.Carries x 0) :=
  ⟨{x},∅,by simp,by simp,by simpa,by simp,fun _ _ h _ => h x (by simp)⟩

lemma extra {x} (hx : f.Has x (window N r)) :
    Offer f N 0 1 r (fun _ D => D.Carries x 1) :=
  ⟨∅,{x},by simp,by simp,by simp,by simpa,fun _ _ _ h => h x (by simp)⟩

section
variable {ι : Type*} {s : Finset ι}
  {P : ι → ∀ G : Type, Dictionary G R → Prop}
  {B L : ι → ℕ}

lemma sum (h : ∀ i ∈ s, Offer f N (B i) (L i) r (P i)) :
    Offer f N (∑ i ∈ s, B i) (∑ i ∈ s, L i) r (fun G D => ∀ i ∈ s, P i G D) := by
  induction s using Finset.induction_on with
  | empty => exact pure (by simp)
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    refine ((h i (Finset.mem_insert_self ..)).and
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))).mp ?_
    intro G D hd j hj
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact hd.1
    · exact hd.2 j hj

lemma total [Fintype ι] (h : ∀ i, Offer f N (B i) (L i) r (P i)) :
    Offer f N (∑ i, B i) (∑ i, L i) r (fun G D => ∀ i, P i G D) :=
  (sum fun i _ => h i).mp fun _ _ hs i => hs i (Finset.mem_univ _)

lemma card (h : ∀ i ∈ s, Offer f N b l r (P i)) :
    Offer f N (s.card * b) (s.card * l) r (fun G D => ∀ i ∈ s, P i G D) := by
  simpa using sum h

lemma count [Fintype ι] (h : ∀ i, Offer f N b l r (P i)) :
    Offer f N (Fintype.card ι * b) (Fintype.card ι * l) r (fun G D => ∀ i, P i G D) := by
  simpa using total h

end

/-- Loosen filtration for requested generators. -/
lemma change_filtration (h : Offer f N b l r p)
    {f' : Filtration d R}
    (g : ∀ x, f.Has x (window N r) → f'.Has x (window N r')) :
    Offer f' N b l r' p :=
  let ⟨s,t,cb,cl,h₁,h₂,hp⟩ := h
  ⟨s,t,cb,cl,fun _ hx => g _ (h₁ _ hx),fun _ hx => g _ (h₂ _ hx),hp⟩

/-- Obtain a finite dictionary within budget. -/
lemma realize (h : Offer f N b l r p) :
    ∃ (G : Type) (_ : Finite G) (D : Dictionary G R),
      Nat.card G ≤ b+l ∧ Nat.card D.basic ≤ b ∧
      (∀ g, f.Has (D.gen g) (window N r)) ∧ p G D := by
  obtain ⟨s,t,cb,cl,h₁,h₂,hp⟩ := h
  obtain ⟨n,⟨e⟩⟩ := Finite.exists_equiv_fin ↥(s ∪ t : Finset R)
  let D : Dictionary (Fin n) R := ⟨fun i => (e.symm i).val, {i | (e.symm i).val ∈ s}⟩
  refine ⟨_,inferInstance,D,?_,?_,?_,hp _ D ?_ ?_⟩
  · rw [← Nat.card_congr e]
    simpa only [Nat.card_eq_fintype_card,Fintype.card_coe] using
      (Finset.card_union_le _ _).trans (Nat.add_le_add cb cl)
  · calc
      _ ≤ Nat.card ↥s := Nat.card_le_card_of_injective
        (fun i : D.basic => ⟨(e.symm i).val,i.property⟩)
        (fun _ _ h => Subtype.ext (e.symm.injective (Subtype.ext
          (congrArg (fun i : ↥s => i.val) h))))
      _ ≤ b := by simpa
  · intro g
    exact (Finset.mem_union.mp (e.symm g).property).elim (h₁ _) (h₂ _)
  · intro x hx
    exact ⟨e ⟨x,Finset.mem_union_left _ hx⟩,by simp [D],by simp [D,hx]⟩
  · intro x hx
    exact ⟨e ⟨x,Finset.mem_union_right _ hx⟩,by simp [D],by simp⟩

end Offer
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops
