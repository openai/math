module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Mate
public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Quote
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.SiteTriangle
public import OAI.NumberTheory.Langlands.Shutter.Persist

/-!
# Local stencils and fair axes
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp
open ArithmeticIntersections
open Arith (Coherent)
open Audit
open Shutter Toric
variable {B : Base} [Coherent B.R] (A : B.R.Bundle) {F : LField}

namespace MDS

abbrev snap (v : FinPlace F) (l d) := (pt B v).canSpec.sp l d A

/-- Interpolation survives specialization. -/
def Clear (a : MDS A.gen) (v : FinPlace F) :=
  ∀ ⦃ι : Type⦄ [Fintype ι] (s : Stencil a.w ι),
    (∀ i, (s.pt i).Over F) → (Pairwise fun i j => Site.dist v (s.pt i) (s.pt j) = 1) →
    ∀ l d, Finset.univ.sup (fun i => snap A v l d (a.pkt (s.pt i) (s.d i))) = ⊤

/-- Price law for horizontal axis. -/
structure Fair (a : MDS A.gen) : Prop where
  rational (P x) : A.Rational (a.pkt P x)
  quoted {x} : x ∈ Set.Icc 0 a.w →
    Quote A (fun P => a.pkt P x) (fun P => P.height * (a.w-x))

structure HF (a : MDS A.gen) (v : FinPlace F) : Prop where
  clear : Clear A a v
  contact {P Q : Site} : P.Over F → Q.Over F → ∀ {x y}, x ≤ y →
    ∀ {l d}, d-l ≤ (y-x)*Site.contact v P Q →
      snap A v l d (a.pkt P x) ≤ snap A v l d (a.pkt Q y)

lemma rot_inj (ζ) : Function.Injective (Site.rotate ζ) :=
  (show Function.LeftInverse (Site.rotate ζ⁻¹) (Site.rotate ζ) from
    fun _ => by rw [←Site.rotate_mul]; simp [Site.rotate_one]).injective

variable {A}

/-- Rotate, as for torsion offsets. -/
def rot {C : Ac} [Abel C] [Measured C] [LengthComplete C] {X : C}
    (a : MDS X) (ζ) :=
  a.changeSite (rot_inj ζ)

variable {a : MDS A.gen} {v : FinPlace F} {ζ : DyadRoot}

lemma Fair.rot (h : Fair A a) (ζ) : Fair A (a.rot ζ) where
  rational _ _ := h.rational ..
  quoted {x} hx := by
    convert (h.quoted hx).reindex (Site.rotate ζ) using 1
    · rfl
    ext P
    cases P <;> rfl

lemma Clear.rot (h : Clear A a v) (k : DyadRoot.Over ζ F) :
    Clear A (a.rot ζ) v := by
  intro ι _ s o f
  exact h {s with pt := Site.rotate ζ ∘ s.pt, inj := (rot_inj _).comp s.inj}
    (fun i => (o i).rotate_over k)
    (fun {i j} n => (Site.dist_rotate v k (o i) (o j)).trans (f n))

lemma HF.rot (h : HF A a v) (k : DyadRoot.Over ζ F) :
    HF A (a.rot ζ) v where
  clear := h.clear.rot k
  contact o p _ _ e _ _ w := h.contact (o.rotate_over k) (p.rotate_over k) e
    (by rwa [Site.contact_rotate v k o p])

variable {A' : B.R.Bundle} {f : RankHom A.Cut A'.Cut}

lemma Fair.map (h : Fair A a) (k : Carries A A' f) : Fair A' (a.map f) where
  rational _ _ := k.rational (h.rational ..)
  quoted hx := k.quoted (h.quoted hx)

variable [∀ v : B.R.Place, v.canSpec.Good]

lemma Clear.map (h : Clear A a v) (k : Carries A A' f) : Clear A' (a.map f) v := by
  intro ι _ s o p l d
  obtain ⟨g,e⟩ := k.loc _ (pt B v).canSpec l d
  let j i := snap A v l d (a.pkt (s.pt i) (s.d i))
  suffices Finset.univ.sup (g ∘ j) = ⊤ from
    (Finset.sup_congr rfl (fun i _ => e (a.pkt (s.pt i) (s.d i)))).trans this
  rw [← map_finset_sup, show Finset.univ.sup j = ⊤ from h s o p l d, map_top]

lemma HF.map (h : HF A a v) (k : Carries A A' f) : HF A' (a.map f) v where
  clear := h.clear.map k
  contact o p _ _ e _ _ w := k.shift (h.contact o p e w)

lemma Clear.pair {P Q : Site} (h : Clear A a v) (o : P.Over F) (p : Q.Over F)
    (n : P ≠ Q) (far : Site.dist v P Q = 1) (x l d) :
    (a.flip n x).Persists ((pt B v).canSpec.spMono l d A) := by
  have k := h (a.pair n x) (fun b => by cases b; exact o; exact p) (by
    rintro (_|_) (_|_) n' <;> try contradiction
    exact far
    exact (Site.dist_comm ..).trans far) l d
  apply persists_of_sup
  change snap A v l d (a.pkt P x) ⊔ snap A v l d (a.pkt Q (a.w-x)) = ⊤
  simpa [MDS.pair,pkt_clip,sup_comm] using k

omit [∀ v : B.R.Place, v.canSpec.Good] in
lemma exists_far (v : FinPlace F) {P : Site} (h : P.Over F) :
    ∃ Q : Site, Q.Over F ∧ P ≠ Q ∧ Site.dist v P Q = 1 := by
  suffices ∃ Q : Site, Q.Over F ∧ Site.dist v P Q = 1 by
    obtain ⟨Q,k,e⟩ := this
    exact ⟨Q,k,fun he => by simp [he] at e,e⟩
  have top : Site.dist v .origin .infinity = 1 := by
    simp [Site.dist,Site.det',Site.num',Site.den']
  rcases le_max_iff.mp ((top.ge).trans (Site.dist_triangle v .origin h .infinity)) with g|g
  · exact ⟨_, Site.over_origin,(Site.dist_comm ..).trans ((Site.dist_le_one ..).antisymm g)⟩
  · exact ⟨_, Site.over_infinity,(Site.dist_le_one ..).antisymm g⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp.MDS
