module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Adjunction
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Invertible

import OAI.NumberTheory.Langlands.AG.Finite

/-!
# Base change interfaces

`IntegralBC` includes closed immersions, finite morphisms and
integral radicial morphisms, with no coefficient hypotheses.
`ProperBC` for prime-power torsion, invertible at the probe in question.
-/

@[expose] public section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

open CategoryTheory Function Site NumberTheory.Langlands.AG Space

noncomputable def Sh.reviewAt {S : Site} {X Y : Spc}
    (A : Sh S X) (f : X ⟶ Y) {q} (p : S.Pt X) (e : p.map f = q) :
    (A.image f 0).pt q →+ A.pt p :=
  ((A.review f).pt p).comp ((A.image f 0).transport e.symm)

class IntegralBC : Prop where
  integral {X Y : Spc} [IsScheme Y] {f : X ⟶ Y} (h : IntegralMap f)
      (A : Sh etale X) : A.BC f
  higher {X Y : Spc} [IsScheme Y] {f : X ⟶ Y} (h : IntegralMap f)
      (A : Sh etale X) (i : ℕ) (q) :
      Subsingleton ((A.image f (i+1)).pt q)
  detect {X Y : Spc} [IsScheme Y] {f : X ⟶ Y} (h : IntegralMap f)
      (A : Sh etale X) {q} {x y : (A.image f 0).pt q} :
      (∀ p e, A.reviewAt f p e x = A.reviewAt f p e y) → x = y
  interpolate {X Y : Spc} [IsScheme Y] {f : X ⟶ Y} (h : IntegralMap f)
      (A : Sh etale X) {q} {ι : Type 1} [Finite ι]
      (p : ι → etale.Pt X) (inj : Injective p) (e : ∀ i, (p i).map f = q) :
      Surjective fun x => fun i => A.reviewAt f (p i) (e i) x

class ProperBC : Prop extends IntegralBC where
  fiber {X Y : Spc} [IsScheme Y] {f : X ⟶ Y} (h : Proper f)
      {ℓ n : ℕ} [Fact ℓ.Prime] {A : Sh etale X} (k : A.Killed (ℓ^n))
      (q : etale.Pt Y) (inv : (ℓ : q.F) ≠ 0) (i : ℕ) :
      Bijective (A.fiber f q i)

variable {X Y X' Y' : Spc} [IsScheme Y] [IsScheme Y']
variable {f : X ⟶ Y} {u : Y' ⟶ Y} {v : X' ⟶ X} {g : X' ⟶ Y'}

namespace IntegralBC

variable [IntegralBC] (h : IntegralMap f) (A : Sh etale X)
include h

lemma base (sq : IsPullback v g f u) (i) :
    (A.base f u v g sq.w i).Bijective :=
  A.base_of_bc _ _ _ _ sq (integral h _) (integral (h.base sq) _) _

lemma acyclic : (A.image f 0).AcyclicAdjoint f (A.review f) :=
  A.acyclic_review f (higher h A)

lemma supported (i) (q : etale.Pt Y) (hq : ¬ ∃ p, Pt.map p f = q) :
    Subsingleton ((A.image f i).pt q) :=
  match i with
  | 0 => ⟨fun _ _ => detect h A (fun p e => (hq ⟨p, e⟩).elim)⟩
  | _+1 => higher h A _ q

lemma review_surj : (A.review f).Surjective := by
  intro p x
  obtain ⟨y, hy⟩ := interpolate h A (q := p.map f) (fun _ : PUnit => p)
    (fun _ _ _ => rfl) (fun _ => rfl) (fun _ => x)
  exact ⟨y, congrFun hy ⟨⟩⟩

lemma review_unique (p : etale.Pt X)
    (hp : ∀ p', Pt.map p' f = p.map f → p' = p) :
    Bijective ((A.review f).pt p) := by
  refine ⟨fun _ _ e => detect h A ?_, review_surj h A p⟩
  intro p' e'
  obtain rfl := hp p' e'
  exact e

variable (inj : Injective fun p : etale.Pt X => p.map f)
include inj

lemma review : (A.review f).Bijective :=
  fun p => review_unique h A p (fun _ e => inj e)

omit h inj in
lemma review_closed (hf : ClosedImm f) (A : Sh etale X) :
    (A.review f).Bijective := by
  have := hf.mono
  apply review hf.finiteMap.integralMap
  rintro ⟨p, x⟩ ⟨p', x'⟩ e
  obtain ⟨rfl, he⟩ := Pt.mk.inj e
  obtain rfl : x = x' := (cancel_mono f).mp (eq_of_heq he)
  rfl

lemma acyclic_supported {B : Sh etale Y}
    (s : ∀ q, (¬ ∃ p, Pt.map p f = q) → Subsingleton (B.pt q)) :
    B.AcyclicAdjoint f (B.pull f).id := by
  refine ⟨fun q => ?_, higher h _⟩
  by_cases e : ∃ p, Pt.map p f = q
  · obtain ⟨p, rfl⟩ := e
    apply ((review h (B.pull f) inj p).of_comp_iff' _).mp
    exact congrArg (fun a => Bijective (a.pt p))
      (B.review_adjoint f (B.pull f).id) |>.mpr bijective_id
  · exact ⟨fun _ _ _ => (s q e).allEq _ _, fun _ =>
      ⟨0, (supported h _ _ q e).allEq _ _⟩⟩

lemma pullH {B : Sh etale Y}
    (s : ∀ q, (¬ ∃ p, Pt.map p f = q) → Subsingleton (B.pt q)) (i) :
    Bijective (B.pullH f i) := by
  have := (acyclic_supported h inj s).H i
  rwa [Sh.id_H] at this

end IntegralBC

namespace ProperBC

variable [ProperBC] (h : Proper f)
  {ℓ n : ℕ} [Fact ℓ.Prime] {A : Sh etale X} (k : A.Killed (ℓ^n))
include h k

lemma bc (inv : InvertibleOn Y ℓ) :
    A.BC f :=
  fun q => fiber h k q (inv q)

omit k in
lemma mod_prime {B : Sh etale X} (k' : B.Killed ℓ) (inv : InvertibleOn Y ℓ) :
    B.BC f :=
  bc h (n := 1) ((pow_one ℓ).symm ▸ k') inv

lemma base_pt (sq : IsPullback v g f u)
    (q : etale.Pt Y') (inv : (ℓ : q.F) ≠ 0) (i : ℕ) :
    Bijective ((A.base f u v g sq.w i).pt q) :=
  A.base_bijective _ _ _ _ sq q i (fiber h k (q.map u) inv i)
    (fiber (h.base sq) (k.pull v) q inv i)

lemma base (sq : IsPullback v g f u) (inv : InvertibleOn Y' ℓ) (i : ℕ) :
    (A.base f u v g sq.w i).Bijective :=
  fun q => base_pt h k sq q (inv q) i

end ProperBC

end OAI.AlgebraicGeometry.Langlands.EtaleTheory
