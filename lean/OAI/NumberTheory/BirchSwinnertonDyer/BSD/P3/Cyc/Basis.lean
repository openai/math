module

public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.Order.Filter.AtTopBot.CountablyGenerated

/-!
# Inverse limits of quotient rings

This file is elementary infrastructure. We do not install topologies.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Cyc
open Filter

/-- A basis of ideals of a ring, closed upwards. -/
structure Basis (T : Type*) [CommRing T] where
  has : Ideal T → Prop
  mono : ∀ {I J}, has I → I ≤ J → has J
  top : has ⊤
  inf : ∀ {I J}, has I → has J → has (I ⊓ J)

namespace Basis

variable {T T' R S : Type*} [CommRing T] [CommRing T'] [CommRing R] [CommRing S]

structure Stage (b : Basis T) where
  ideal : Ideal T
  mem : b.has ideal

variable {b : Basis T} {b' : Basis T'}

instance : Preorder b.Stage := Preorder.lift Stage.ideal

instance : Inhabited b.Stage := ⟨⟨_,b.top⟩⟩

instance : IsCodirectedOrder b.Stage :=
  ⟨fun i j => ⟨⟨_,b.inf i.mem j.mem⟩, inf_le_left (a := i.ideal), inf_le_right (b := j.ideal)⟩⟩

namespace Stage

variable (i : b.Stage)

abbrev Q := T ⧸ i.ideal
abbrev q : T →+* i.Q := Ideal.Quotient.mk i.ideal

lemma zero_iff {a} : i.q a = 0 ↔ a ∈ i.ideal := Ideal.Quotient.eq_zero_iff_mem

lemma surj : Function.Surjective i.q := Ideal.Quotient.mk_surjective

variable {i j : b.Stage}

abbrev down (e : i ≤ j) : i.Q →+* j.Q := Ideal.Quotient.factor e

lemma down_q (e : i ≤ j) (a : T) : down e (i.q a) = j.q a :=
  Ideal.Quotient.factor_mk _ _

end Stage
open Stage

/-- Presentation of R as the completion for a basis of ideals. -/
structure Limit (b : Basis T) (R : Type*) [CommRing R] where
  incl : T →+* R
  π (i : b.Stage) : R →+* i.Q
  pi_incl (i) (a) : π i (incl a) = i.q a
  down_pi {i j} (e : i ≤ j) (x) : down e (π i x) = π j x
  ext {x y} : (∀ i, π i x = π i y) → x = y
  exists_pi (u : ∀ i, i.Q) : (∀ ⦃i j⦄ (e : i ≤ j), down e (u i) = u j) → ∃ x, ∀ i, π i x = u i

section
variable (b)

/-- Canonical construction. -/
def cone : Subring (∀ i : b.Stage, i.Q) where
  carrier := {u | ∀ ⦃i j⦄ (e : i ≤ j), down e (u i) = u j}
  zero_mem' := fun _ _ e => map_zero (down e)
  one_mem' := fun _ _ e => map_one (down e)
  add_mem' hx hy := fun _ _ e => by rw [Pi.add_apply,map_add,hx e,hy e]; rfl
  neg_mem' hx := fun _ _ e => by rw [Pi.neg_apply,map_neg,hx e]; rfl
  mul_mem' hx hy := fun _ _ e => by rw [Pi.mul_apply,map_mul,hx e,hy e]; rfl

@[no_expose] def Completion := (b.cone : Type _)

@[no_expose] instance : CommRing b.Completion := inferInstanceAs (CommRing b.cone)

@[no_expose] def canonical : Limit b b.Completion where
  incl := (RingHom.pi q).codRestrict b.cone (fun a _ _ e => down_q e a)
  π i := (Pi.evalRingHom _ i).comp b.cone.subtype
  pi_incl _ _ := rfl
  down_pi e x := x.property e
  ext h := Subtype.ext (funext h)
  exists_pi u hu := ⟨⟨u,hu⟩, fun _ => rfl⟩

end

def Continuous (b : Basis T) (b' : Basis T') (f : T →+* T') : Prop :=
  ∀ I, b'.has I → b.has (I.comap f)

def pull {f} (hf : Continuous b b' f) (i : b'.Stage) : b.Stage :=
  ⟨_, hf _ i.mem⟩

@[no_expose] def push {f} (hf : Continuous b b' f) (i : b'.Stage) :
    (pull hf i).Q →+* i.Q :=
  Ideal.quotientMap _ f le_rfl

lemma push_q {f} (hf : Continuous b b' f) (i) (a) :
    push hf i ((pull hf i).q a) = i.q (f a) :=
  Ideal.quotientMap_mk

namespace Limit
variable (L : b.Limit R) (K : b'.Limit S) {i j : b.Stage}

lemma approx (i : b.Stage) (x : R) : ∃ a, L.π i x = i.q a := by
  obtain ⟨a,ea⟩ := i.surj (L.π i x)
  exact ⟨_, ea.symm⟩

lemma surj (i : b.Stage) : Function.Surjective (L.π i) := by
  intro z
  obtain ⟨a,rfl⟩ := i.surj z
  exact ⟨_,L.pi_incl _ _⟩

lemma lower (e : i ≤ j) {x y} (h : L.π i x = L.π i y) : L.π j x = L.π j y := by
  simpa [L.down_pi] using congrArg (down e) h

lemma lower_q (e : i ≤ j) {x a} (h : L.π i x = i.q a) : L.π j x = j.q a := by
  rw [← L.down_pi e, h, down_q]

/-- Uniformly continuous between limits. -/
def Cont (g : R → S) : Prop :=
  ∀ j, ∃ i, ∀ ⦃x y⦄, L.π i x = L.π i y → K.π j (g x) = K.π j (g y)

lemma cont_id : L.Cont L (fun x => x) := fun j => ⟨j,fun _ _ h => h⟩

lemma Cont.comp {U V : Type*} [CommRing U] [CommRing V] {d : Basis U}
    {L : b.Limit R} {K : b'.Limit S} {N : d.Limit V} {f : R → S} {g : S → V}
    (hg : K.Cont N g) (hf : L.Cont K f) : L.Cont N (fun x => g (f x)) := by
  intro k
  obtain ⟨j,hj⟩ := hg k
  obtain ⟨i,hi⟩ := hf j
  exact ⟨i,fun _ _ h => hj (hi h)⟩

lemma unique {f g : R → S} (hf : L.Cont K f) (hg : L.Cont K g)
    (h : ∀ a, f (L.incl a) = g (L.incl a)) (x) : f x = g x := by
  refine K.ext fun j => ?_
  obtain ⟨i,hi⟩ := hf j
  obtain ⟨i',hi'⟩ := hg j
  obtain ⟨k,e,e'⟩ := exists_le_le i i'
  obtain ⟨a,ha⟩ := L.approx k x
  rw [← L.pi_incl] at ha
  rw [hi (L.lower e ha),hi' (L.lower e' ha),h]

private lemma exists_map {f} (hf : Continuous b b' f) :
    ∃ g : R →+* S, ∀ x j, K.π j (g x) = push hf j (L.π (pull hf j) x) := by
  have h (x) := K.exists_pi (fun j => push hf j (L.π (pull hf j) x)) (by
    intro i j e
    have le : pull hf i ≤ pull hf j := Ideal.comap_mono e
    obtain ⟨a,ha⟩ := L.approx (pull hf i) x
    rw [ha,L.lower_q le ha,push_q,push_q,down_q])
  choose g hg using h
  refine ⟨⟨⟨⟨g,?_⟩,?_⟩,?_,?_⟩,hg⟩ <;> intros <;> apply K.ext <;> simp [hg]

variable {f : T →+* T'}

@[no_expose] def map (hf : Continuous b b' f) := (exists_map L K hf).choose

lemma pi_map (hf : Continuous b b' f) (x j) :
    K.π j (L.map K hf x) = push hf j (L.π (pull hf j) x) :=
  (exists_map L K hf).choose_spec x j

lemma map_incl (hf : Continuous b b' f) (a) :
    L.map K hf (L.incl a) = K.incl (f a) := by
  apply K.ext; intro j; rw [pi_map,L.pi_incl,push_q,K.pi_incl]

lemma cont_map (hf : Continuous b b' f) : L.Cont K (L.map K hf) :=
  fun j => ⟨_,fun _ _ h => by rw [pi_map,pi_map,h]⟩

variable {α : Type*} {l : Filter α}

lemma limit [l.NeBot] (u : α → R)
    (h : ∀ i, ∃ z, ∀ᶠ t in l, L.π i (u t) = z) :
    ∃ x, ∀ i, ∀ᶠ t in l, L.π i (u t) = L.π i x := by
  choose z hz using h
  obtain ⟨x,hx⟩ := L.exists_pi z (by
    intro i j e
    obtain ⟨t,hi,hj⟩ := ((hz i).and (hz j)).exists
    rw [← hi,L.down_pi,hj])
  exact ⟨_,fun i => (hx i).symm ▸ hz i⟩

/-- Multiplication by x is an embedding. -/
def Embedded (x : R) : Prop := ∀ i, ∃ j, ∀ y, L.π j (x*y) = 0 → L.π i y = 0

lemma embedded_incl (a : T) (h : ∀ i : b.Stage, ∃ j : b.Stage,
    ∀ y : T, a*y ∈ j.ideal → y ∈ i.ideal) : L.Embedded (L.incl a) := by
  intro i
  obtain ⟨j,hj⟩ := h i
  refine ⟨j,fun y hy => ?_⟩
  obtain ⟨k,e,e'⟩ := exists_le_le i j
  obtain ⟨c,hc⟩ := L.approx k y
  rw [map_mul, L.pi_incl, L.lower_q e' hc, ← map_mul, zero_iff] at hy
  rw [L.lower_q e hc, zero_iff]
  exact hj c hy

lemma embedded_one : L.Embedded 1 :=
  fun i => ⟨i, by simp⟩

namespace Embedded
variable {L} {x y : R}

lemma mul (hx : L.Embedded x) (hy : L.Embedded y) : L.Embedded (x*y) := by
  intro i
  obtain ⟨j,hj⟩ := hy i
  obtain ⟨k,hk⟩ := hx j
  exact ⟨k,fun _ h => hj _ (hk _ (by rwa [← mul_assoc]))⟩

lemma pow (hx : L.Embedded x) (n : ℕ) : L.Embedded (x^n) := by
  induction n with
  | zero => rw [pow_zero]; exact L.embedded_one
  | succ n ih => rw [pow_succ]; exact ih.mul hx

lemma of_dvd (hx : L.Embedded x) (h : ∀ i, L.π i y ∣ L.π i x) : L.Embedded y := by
  intro i
  obtain ⟨j,hj⟩ := hx i
  exact ⟨j,fun z hz => hj z (by
    rw [map_mul] at hz ⊢
    exact zero_dvd_iff.mp (hz ▸ mul_dvd_mul_right (h j) _))⟩

lemma regular (hx : L.Embedded x) : IsRegular x := by
  refine isLeftRegular_iff_isRegular.mp fun y z h => sub_eq_zero.mp (L.ext fun i => ?_)
  obtain ⟨j,hj⟩ := hx i
  rw [map_zero]
  apply hj
  dsimp only at h
  rw [mul_sub, h, sub_self, map_zero]

lemma dvd (hx : L.Embedded x) (h : ∀ i, L.π i x ∣ L.π i y) : x ∣ y := by
  have hex (i) : ∃ z, L.π i y = L.π i (x*z) := by
    obtain ⟨w,hw⟩ := h i
    obtain ⟨z,rfl⟩ := L.surj i w
    exact ⟨z, by rwa [map_mul]⟩
  choose u hu using hex
  obtain ⟨z,hz⟩ := L.limit (l := atBot) u (by
    intro i
    obtain ⟨j,hj⟩ := hx i
    use L.π i (u j)
    filter_upwards [eventually_le_atBot j] with t ht
    rw [← sub_eq_zero, ← map_sub]
    apply hj
    rw [mul_sub,map_sub,← hu j,← L.lower ht (hu t),sub_self])
  refine ⟨z,L.ext fun i => ?_⟩
  obtain ⟨t,ht,e⟩ := ((eventually_le_atBot i).and (hz i)).exists
  rw [map_mul,← e,← map_mul]
  exact L.lower ht (hu t)

lemma adic (hx : L.Embedded x) (hn : ∀ i, IsNilpotent (L.π i x)) :
    IsAdicComplete (Ideal.span {x}) R := by
  refine { haus' := ?_, prec' := ?_ }
  · simp [SModEq.sub_mem, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    intro y hy
    refine L.ext fun i => ?_
    obtain ⟨n,en⟩ := hn i
    simpa [en] using map_dvd (L.π i) (hy n)
  · simp [SModEq.sub_mem, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    intro u hu
    obtain ⟨z,hz⟩ := L.limit (l := atTop) u (by
      intro i
      obtain ⟨n,en⟩ := hn i
      use L.π i (u n)
      filter_upwards [eventually_ge_atTop n] with t ht
      symm
      simpa [en,sub_eq_zero] using map_dvd (L.π i) (hu ht))
    refine ⟨z, fun n => (hx.pow n).dvd (fun i => ?_)⟩
    obtain ⟨t,ht,e⟩ := ((eventually_ge_atTop n).and (hz i)).exists
    rw [map_sub,← e,← map_sub]
    exact map_dvd _ (hu ht)

end Embedded

lemma lower_dvd (e : i ≤ j) {x y} (h : L.π i x ∣ L.π i y) : L.π j x ∣ L.π j y := by
  simpa [L.down_pi] using map_dvd (down e) h

def EmbeddedMod (a x : R) : Prop :=
  ∀ i, ∃ j, ∀ y, L.π j a ∣ L.π j (x*y) → L.π i a ∣ L.π i y

lemma EmbeddedMod.cancel {L : b.Limit R} {a x y : R} (hx : L.EmbeddedMod a x)
    (ha : L.Embedded a) (h : a ∣ x*y) : a ∣ y :=
  ha.dvd fun i => by
    obtain ⟨j,hj⟩ := hx i
    exact hj y (map_dvd _ h)

/-- Closure of a two-generated ideal, using countability. -/
lemma closed_pair {a x y : R} (ha : L.Embedded a) (hx : L.EmbeddedMod a x)
    {s : ℕ → b.Stage} (hs : Tendsto s atTop atBot)
    (h : ∀ i, L.π i y ∈ Ideal.span {L.π i a, L.π i x}) :
    y ∈ Ideal.span {a,x} := by
  choose t ht using (fun n => hx (s n))
  have loc (n) : ∃ u, ∀ i, (i = s n ∨ i = t n ∨ i = t (n-1)) →
      L.π i a ∣ L.π i (y-u*x) := by
    obtain ⟨j,e,f⟩ := exists_le_le (s n) (t n)
    obtain ⟨k,e',g⟩ := exists_le_le j (t (n-1))
    obtain ⟨v,z,hz⟩ := Ideal.mem_span_pair.mp (h k)
    obtain ⟨u,rfl⟩ := L.surj k z
    refine ⟨u,fun i hi => L.lower_dvd (i := k) ?_ ?_⟩
    · rcases hi with rfl|rfl|rfl
      · exact e'.trans e
      · exact e'.trans f
      · exact g
    rw [map_sub,map_mul,← hz,add_sub_cancel_right]
    exact dvd_mul_left ..
  choose u hu using loc
  have diff (n) : ∃ c : R, L.π (s n) (u (n+1) - u n) = L.π (s n) a * L.π (s n) c := by
    have hd := ht n (u (n+1) - u n) (by
      rw [mul_comm, sub_mul, ← sub_sub_sub_cancel_left _ _ y, map_sub]
      exact dvd_sub (hu n _ (by simp)) (hu (n+1) _ (by simp)))
    obtain ⟨b,hb⟩ := hd
    obtain ⟨c,rfl⟩ := L.surj _ b
    exact ⟨_,hb⟩
  choose c hc using diff
  let w (n) := u n - a * ∑ i ∈ Finset.range n, c i
  obtain ⟨z,hz⟩ := L.limit (l := atTop) w (by
    intro i
    obtain ⟨m,hm⟩ := eventually_atTop.mp (hs.eventually (eventually_le_atBot i))
    use L.π i (w m)
    filter_upwards [eventually_ge_atTop m] with n hn
    induction n, hn using Nat.le_induction with
    | base => rfl
    | succ n hn ih =>
      rw [← ih]
      apply L.lower (hm n hn)
      have h := hc n
      rw [map_sub,sub_eq_iff_eq_add] at h
      simp only [w,map_sub,Finset.sum_range_succ,map_mul,map_add,h]
      ring)
  have hd : a ∣ y - z*x := by
    apply ha.dvd
    intro i
    obtain ⟨n,en,e⟩ := ((hs.eventually (eventually_le_atBot i)).and (hz i)).exists
    rw [map_sub,map_mul,← e,← map_mul,← map_sub]
    unfold w
    rw [sub_mul,← sub_add, map_add]
    refine dvd_add (L.lower_dvd en (hu n _ (.inl rfl))) ?_
    rw [mul_assoc,map_mul]
    exact dvd_mul_right ..
  obtain ⟨w,hw⟩ := hd
  exact Ideal.mem_span_pair.mpr ⟨w,z,by rw [mul_comm,← hw,sub_add_cancel]⟩

end Limit
end Basis
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Cyc
