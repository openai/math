module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Renewal.Clay
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Parity.Quote
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.OriginAPI
import OAI.NumberTheory.BirchSwinnertonDyer.Fubini
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Close
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.PushPull
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Entropy
import OAI.NumberTheory.BirchSwinnertonDyer.LongExact
import OAI.NumberTheory.BirchSwinnertonDyer.HomologicalComplex.Sub


@[expose] public section
noncomputable section

/-!
## Price of a lattice change
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.Renewal

open _root_.CategoryTheory CategoryTheory Category Limits
open Probe SharedCat Parity Strict P3 Vol

variable {P : Probe.{0}} {p : ℕ} {x y : ℝ}
variable {R : ℤ → P.RAb} {U V W : ∀ n, Subobject (R n)}

local notation:max "F" => Frac.functor (some p)

local notation:max "♭" => CategoryTheory.Functor.map F

/-- Even-minus-odd generator difference. -/
def Delta (p : ℕ) (U V : ∀ n, Subobject (R n)) : ℝ → Prop :=
  Alt (fun n => value p (U n) - value p (V n))

namespace Delta

lemma refl (p : ℕ) (U : ∀ n, Subobject (R n)) : Delta p U U 0 :=
  Alt.zero.congr (fun _ => (sub_self _).symm)

lemma trans (h : Delta p U V x) (k : Delta p V W y) : Delta p U W (x+y) :=
  (Alt.add h k).congr (fun _ => sub_add_sub_cancel ..)

lemma symm (h : Delta p U V x) : Delta p V U (-x) :=
  (Alt.neg h).congr (fun _ => neg_sub ..)

lemma eq (h : Delta p U V x) : altSum p U V = x := by
  obtain ⟨_, _, e, o, rfl⟩ := h
  rw [altSum, e.tsum_eq, o.tsum_eq]

end Delta

/-- Rapid with polynomial bounds on lattice distance. -/
structure Near (p : ℕ) (U V : ∀ n, Subobject (R n)) : Prop where
  left : Rapid p U
  close : Adic.Close p (fun n : ℤ => (n:ℝ)) U V

namespace Near

lemma trans (h : Near p U V) (k : Near p V W) : Near p U W :=
  ⟨h.left, h.close.trans k.close⟩

lemma join (h : Near p U V) : Near p U (fun n => U n ⊔ V n) :=
  ⟨h.left, .of_le (fun _ => le_sup_left), .of_join (.refl ..) h.close.2⟩

variable [P.Saturated]

lemma right (h : Near p U V) : Rapid p V := by
  obtain ⟨b, -, c⟩ := h.close.big.choose_poly
  exact h.left.replace
    (fun n => have : IsIso (p • 𝟙 (R n)) := h.left.rational n 0
              adm_of_close (by infer_instance) (h.left.adm n) (c n).1 (c n).2)
    (fun n => span_le (c n).1 (h.left.span n))

lemma symm (h : Near p U V) : Near p V U := ⟨h.right, h.close.symm⟩

lemma join' (h : Near p U V) : Near p V (fun n => U n ⊔ V n) :=
  h.symm.trans h.join

private lemma sub (h : Near p U V) (e : ∀ n, U n ≤ V n) :
    ∃ x, Delta p U V x := by
  obtain ⟨b,m,c⟩ := h.close.big.choose_poly
  have t i := (h.left.compare_inclusion h.right e b m (fun n _ => (c n).2) i).2
  exact ⟨_, _, _, t 0, t 1, rfl⟩

lemma delta (h : Near p U V) : Delta p U V (altSum p U V) := by
  obtain ⟨_, a⟩ := h.join.sub (fun _ => le_sup_left)
  obtain ⟨_, b⟩ := h.join'.sub (fun _ => le_sup_right)
  exact (a.trans b.symm).eq.symm ▸ (a.trans b.symm)

/-- Price a single quotient, allowing a determinant-preserving twist in
the comparison. -/
lemma twist (h : Near p U V) (n) {φ : R n ⟶ R n} [IsIso φ]
    (det : logDet (♭ φ) = 0)
    {Z : P.RAb} {f : jar U n ⟶ jar V n} {g : jar V n ⟶ Z} (e : IsSES f g)
    (sq : f ≫ (V n).arrow = (U n).arrow ≫ φ) :
    Z.entropy ≠ ⊤ ∧ Z.entropy.toReal = value p (U n) - value p (V n) := by
  have := e.mono
  have := h.left.span n
  have := h.right.span n
  have s := congrArg ♭ sq
  rw [Functor.map_comp, Functor.map_comp] at s
  have : IsIso (♭ f ≫ ♭ (V n).arrow) := s.symm ▸ inferInstance
  have := IsIso.of_isIso_comp_right (♭ f) (♭ (V n).arrow)
  have c : Comparable (♭ f) := ⟨h.left.adm n, h.right.adm n, inferInstance⟩
  have t : cokernel f ≅ Z := (cokernelIsCokernel _).coconePointUniqueUpToIso e.isCokernel
  rw [← RAb.entropy_iso t]
  have u := congrArg logDet s
  rw [c.left.rational.logDet_comp, c.left.rational.logDet_comp, det, add_zero] at u
  have v := index_map c
  rw [RAb.entropy_eq_zero.mpr (isZero_kernel_of_mono _), ENNReal.toReal_zero, sub_zero] at v
  exact ⟨c.lengths.2.1, by rw [← v, value, value, index, ← u]; abel⟩

omit [P.Saturated] in
/-- The comparison is a power-isogeny if the inverse carries the
second lattice into a negative-power scaling of the first. -/
lemma twist_power {n} {φ : R n ⟶ R n} [IsIso φ] {f : jar U n ⟶ jar V n}
    (sq : f ≫ (V n).arrow = (U n).arrow ≫ φ)
    (a : ℕ) (back : Subobject.MapsTo (p^a • inv φ) (V n) (U n)) :
    PowerIso p f := by
  refine ⟨a,back.restrict,?_,?_⟩
  · rw [← cancel_mono (U n).arrow, assoc, back.restrict_arrow,
      ← assoc, sq]
    simp
  · rw [← cancel_mono (V n).arrow, assoc, sq, ← assoc, back.restrict_arrow]
    simp

omit [P.Saturated] in
lemma quenched {X Y Z : P.RAb} {f : X ⟶ Y} {g : Y ⟶ Z} (e : IsSES f g)
    (t : PowerIso p f) : Quenched p Z :=
  t.cok.of_epi ((cokernelIsCokernel _).coconePointUniqueUpToIso e.isCokernel).hom

lemma at_arrow (h : Near p U V) {n} {Z : P.RAb}
    {f : jar U n ⟶ jar V n} {g : jar V n ⟶ Z} (e : IsSES f g)
    (sq : f ≫ (V n).arrow = (U n).arrow) :
    Quenched p Z ∧ Z.entropy ≠ ⊤ ∧ Z.entropy.toReal = value p (U n) - value p (V n) := by
  obtain ⟨b,-,a⟩ := h.close.2.big.choose_poly
  specialize a n; rw [Adic.scale_nat] at a
  have := h.left.span n
  have det : logDet (♭ (𝟙 (R n))) = 0 := by
    rw [CategoryTheory.Functor.map_id]
    exact ((h.left.adm n).rational.iso (asIso (♭ (U n).arrow))).logDet_id
  have s := sq.trans (comp_id _).symm
  exact ⟨quenched e (twist_power s (b n) (by rw [IsIso.inv_id]; exact a)),
    h.twist n det e s⟩

omit [P.Saturated] in
lemma change {X Y : P.RAb} {T : Subobject Y} (u : X ⟶ Y) [Mono u]
    (t : imageSubobject u = T) : ∃ e : X ≅ (T : P.RAb), e.hom ≫ T.arrow = u := by
  rw [imageSubobject_mono] at t
  subst T; exact ⟨(Subobject.underlyingIso u).symm, by simp⟩

lemma at_emb (h : Near p U V) {n} {X Y Z : P.RAb}
    {f : X ⟶ Y} {g : Y ⟶ Z} (e : IsSES f g)
    (u : X ⟶ R n) (v : Y ⟶ R n) [Mono v] (sq : f ≫ v = u)
    (tu : imageSubobject u = U n) (tv : imageSubobject v = V n) :
    Quenched p Z ∧ Z.entropy ≠ ⊤ ∧ Z.entropy.toReal = value p (U n) - value p (V n) := by
  have := e.mono
  have : Mono u := sq ▸ inferInstance
  obtain ⟨a,r⟩ := change u tu
  obtain ⟨b,s⟩ := change v tv
  exact h.at_arrow (f := a.inv ≫ f ≫ b.hom) (g := b.inv ≫ g)
    (e.of_iso a b (.refl _) (by simp) (by simp)) (by simp [s,sq,← r])

end Near

lemma Delta.clay (d : Delta p U V x) {A : ℤ → P.RAb}
    (price : ∀ n, Quenched p (A n) ∧ (A n).entropy ≠ ⊤ ∧
      (A n).entropy.toReal = value p (U n) - value p (V n)) :
    Clay p A (-x) where
  kill n := (price n).1
  fin n := (price n).2.1
  alt := (neg_neg x).symm ▸ (Alt.congr d (fun n => (price n).2.2.symm))

end BSD.P4.Renewal

/-!
## Changing a complex of lattices
-/

namespace BSD.P4.Renewal

open _root_.CategoryTheory CategoryTheory Category Limits
open Probe SharedCat Parity Strict P3 Vol

variable {P : Probe.{0}} {p : ℕ} {x y : ℝ}

variable {A B C : CochainComplex P.RAb ℤ}

abbrev coho (A : CochainComplex P.RAb ℤ) : ℤ → P.RAb := (A.homology ·)

/-- Change of quenched cost across a comparison: parameter is
price of first minus price of second. -/
structure Slide (p : ℕ) (A B : CochainComplex P.RAb ℤ) (x : ℝ) : Prop where
  kill (n) : Quenched p (A.homology n) ↔ Quenched p (B.homology n)
  clay {z} : Clay p (coho A) z ↔ Clay p (coho B) (z-x)

lemma Slide.trans (a : Slide p A B x) (b : Slide p B C y) : Slide p A C (x+y) where
  kill n := (a.kill n).trans (b.kill n)
  clay := by intro; rw [a.clay,b.clay,sub_add_eq_sub_sub]

lemma Slide.symm (a : Slide p A B x) : Slide p B A (-x) where
  kill n := (a.kill n).symm
  clay := by intro; rw [a.clay,sub_neg_eq_add,add_sub_cancel_right]

open _root_.HomologicalComplex HomologicalComplex

private lemma via_ses {f : A ⟶ B} {g : B ⟶ C} (e : IsSES f g)
    (c : Clay p C.X (-x)) :
    Slide p A B x where
  kill n := power_quenched (c.coho.power e.les n)
  clay := by intro; rw [sub_eq_add_neg]; exact c.coho.les_iff e.les

section
variable {U V : ∀ n, Subobject (C.X n)}

private lemma sub (u : A ⟶ C) (r : ∀ n, imageSubobject (u.f n) = U n) :
    IsSub C U := by
  have t : U = (fun n => Subobject.push (u.f n) ⊤) := funext fun n => by
    rw [Subobject.push_top, r]
  exact t.symm ▸ IsSub.top.push u

variable [P.Saturated]

private lemma step (h : Near p U V) (k : IsSub C V)
    (u : A ⟶ C) [Mono u] (r : ∀ n, imageSubobject (u.f n) = U n)
    (le : ∀ n, U n ≤ V n) :
    Slide p A k.complex (altSum p U V) := by
  have fac n := Subobject.image_le_iff.mp ((r n).le.trans (le n))
  let f := k.lift u fac
  have s := IsSES.cokernel f
  refine via_ses s (h.delta.clay (fun n => ?_))
  exact h.at_emb (Y := V n) (f := f.f n) (g := (cokernel.π f).f n)
    (s.map (eval _ _ n)) (u.f n) (V n).arrow
    (Subobject.factorThru_arrow (h := fac n) ..) (r n) (by rw [imageSubobject_mono]; simp)

private lemma slide_aux (h : Near p U V)
    (u : A ⟶ C) (v : B ⟶ C) [Mono u] [Mono v]
    (a : ∀ n, imageSubobject (u.f n) = U n)
    (b : ∀ n, imageSubobject (v.f n) = V n) :
    Slide p A B (altSum p U V) := by
  have k := (sub u a).sup (sub v b)
  rw [(h.join.delta.trans h.join'.delta.symm).eq]
  exact (step h.join k u a (fun _ => le_sup_left)).trans
    (step h.join' k v b (fun _ => le_sup_right)).symm

end

variable {R : ℤ → P.RAb} {d : ∀ n, R n ⟶ R (n+1)} {U V : ∀ n, Subobject (R n)}

structure Fits (A : CochainComplex P.RAb ℤ) (d : ∀ n, R n ⟶ R (n+1))
    (U : ∀ n, Subobject (R n)) (u : ∀ n, A.X n ⟶ R n) : Prop where
  mono (n) : Mono (u n)
  range (n) : imageSubobject (u n) = U n
  comm (n) : u n ≫ d n = A.d n (n+1) ≫ u (n+1)

private lemma morph (sq : ∀ n, d n ≫ d (n+1) = 0)
    {u} (a : Fits A d U u) :
    ∃ v : A ⟶ CochainComplex.of R d sq, Mono v ∧
      ∀ n, imageSubobject (v.f n) = U n := by
  let v : A ⟶ CochainComplex.of R d sq :=
    { f := u
      comm' := by
        rintro n _ rfl
        change u n ≫ CochainComplex.of.d .. = _
        rw [CochainComplex.of_d]
        exact a.comm n }
  exact ⟨v,mono_of_mono_f v a.mono,a.range⟩

lemma Near.slide [P.Saturated] (h : Near p U V)
    (sq : ∀ n, d n ≫ d (n+1) = 0)
    {u v} (a : Fits A d U u) (b : Fits B d V v) :
    Slide p A B (altSum p U V) := by
  obtain ⟨f,_,x⟩ := morph sq a
  obtain ⟨g,_,y⟩ := morph sq b
  exact slide_aux (C := CochainComplex.of R d sq) h f g x y

end BSD.P4.Renewal

end OAI.NumberTheory.BirchSwinnertonDyer
