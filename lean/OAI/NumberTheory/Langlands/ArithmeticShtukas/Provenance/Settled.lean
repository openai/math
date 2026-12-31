module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance.Projection
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance.Reads
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance.Plain
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Shift.Delivery

/-!
No ambiguity in the itinerary projection.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance
open LatticeModifications Supply Travel Emission _root_.CategoryTheory

section
variable {I : Type} {S : Theme I} {U : UFrame I}
variable {K : Ac.{0}} [Tensor K] {x : Years K S}

lemma trio_to_docket {β : TempoBand U} {A : S.Patch} {F : Face} {t u : Tempo U}
    (ht : β.time t) (hu : β.time u) (le : t ≤ u) : trio A t u F ≤ docket A β F := by
  rintro d m ⟨under,time,ok⟩
  refine ⟨⟨under,?_⟩,ok⟩
  intro a ha
  rcases time a ha with rfl|e|rfl
  · exact ht
  · rw [e]; exact β.mix ht hu le
  · exact hu

variable [Serre.Available.{0}] {D : Depot K} {A B : Roll S U} {g : Face} {i j : S.Pad U}

lemma Link.mono (r : A ≤ B) {f} (l : Link D x A g i j f) : Link D x B g i j f :=
  {l with src := r _ _ l.src, dst := r _ _ l.dst,
          through := let ⟨_,o,p⟩ := l.through; ⟨_,r _ _ o,p⟩}

lemma Via.mono (r : A ≤ B) {f} : Via D x A g i j f → Via D x B g i j f
  | ⟨_,_,_,p,t,a,b,e⟩ => ⟨_,_,_,p,t,a.mono r,b.mono r,e⟩

end

open Rush Filter Topology

variable {E : Type} [Field E] [NumberField E] {L : Ac.{0}} [Tensor L]
variable {g : FieldSetup E} {p : Nat.Primes} {l : g.Scope p} {y : ℕ → g.QuakeShape}
variable {I J : Type} {U : UFrame I}
variable {S : Script}

variable {R : Theme I} {x : Years L R} {V : UFrame J} {b : U.Branch (Rush.stage V)}

variable {q : Film l L S}
variable {d : q.Dials} {s : ℕ → ℕ} {F : Face}
variable {T : J → Terrain l y} {W : J → ℝ}
variable [Serre.Available.{0}] {D : Depot L}

variable {γ : TempoBand (Rush.stage V)}

variable {k : Shift x b (q.finalYears W)} {e : x.Buttons}
variable {i : R.Pad U} {A : R.Patch} {β : TempoBand U} {r : Face → ℝ}
variable [Theme.GrowLaw] [CableKit]
variable (dl : D.Law) (h : q.Finale β γ e d s A F T W k r) (hi : A.Fits β F F i)
include dl h hi

lemma Projects.eq_direct {f z}
    (t : Projects q D e d s F T W k i f z) : f = q.direct D F F T W k i := by
  have c := h.crossing h.sunrise.nonempty le_rfl
  have hr := h.ramp hi
  have le := h.le hi.in_time
  obtain ⟨m,o,y,a,v,rfl⟩ := t.path
  have p := c.delivers hr (h.active.pad le_rfl) le
  have b : k.Boarded (q.finalPatch T) i m := ⟨o.2.2,y.links⟩
  have u := Via.mono (trio_to_docket hr.time h.active.time le) v
  rw [u.eq_walk dl.toBasicLaw c.right,← p.eq dl b]
  rfl

omit [Theme.GrowLaw] [CableKit] dl h hi in
/-- The salary procedure here is unambiguous. -/
def Sharp (q : Film l L S) (D : Depot L) (e : x.Buttons) (d : q.Dials) (s : ℕ → ℕ)
    (F : Face) (T : J → Terrain l y) (W : J → ℝ)
    (k : Shift x b (q.finalYears W)) (i : R.Pad U) :=
  ∀ ⦃f f'⦄, Projects q D e d s F T W k i f 1 → Projects q D e d s F T W k i f' 1 → f = f'

theorem sharp : Sharp q D e d s F T W k i :=
  fun _ _ a b => (a.eq_direct dl h hi).trans (b.eq_direct dl h hi).symm

omit [Theme.GrowLaw] [CableKit] dl h hi in
theorem Reads.unique (s₀ : Sharp q D e d s F T W k i) {fee salary salary'}
    (a : Reads q D e d s F T W k i fee salary)
    (b : Reads q D e d s F T W k i fee salary') :
    salary = salary' := by
  obtain ⟨_,u,a⟩ := a.path
  obtain ⟨_,v,b⟩ := b.path
  cases s₀ u v
  exact funext fun X => (a X).unique (b X)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance
