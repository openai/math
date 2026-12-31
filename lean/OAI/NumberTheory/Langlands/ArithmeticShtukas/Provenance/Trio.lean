module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance.Docket

/-!
Desks timed only between two tempos (or their hybrid).
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance

open LatticeModifications Supply Travel Emission _root_.CategoryTheory

variable {I : Type} {S : Theme I} {U : UFrame I}

def Three (start stop t : Tempo U) :=
  t = start ∨ t = hybrid start stop ∨ t = stop

/-- Campaign docket with only three tempos. -/
def trio (A : S.Patch) (start stop : Tempo U) (F : Face) : Roll S U :=
  fun d m => d.Under F ∧ (∀ a ∈ d, Three start stop a.tempo) ∧ A.OK d m

variable {K : Ac.{0}} [Tensor K] {x : Years K S} {p : x.Buttons} {s : ℕ → ℕ}
variable {β : TempoBand U} {A : S.Patch} {F g : Face} {t u : Tempo U}

theorem validTrio (h : x.Sunrise β p s A F)
    (ht : β.time t) (hu : β.time u) (le : t ≤ u) :
    ValidRoll (trio A t u F) x p s F := by
  rintro d m ⟨under,time,ok⟩
  refine validDocket h ⟨⟨under,?_⟩,ok⟩
  intro a ha
  rcases time a ha with rfl|e|rfl
  · exact ht
  · rw [e]; exact β.mix ht hu le
  · exact hu

variable {i j : S.Pad U}

theorem Board.trio (h : Board (docket A β F) i)
    (hi : Three t u i.tempo) : Board (trio A t u F) i :=
  ⟨h.1.toUnder, by simpa [Stop.card] using hi, h.2⟩

variable [Serre.Available.{0}] {D : Depot K}

theorem Link.trio {f}
    (h : Link D x (docket A β F) g i j f)
    (hi : Three t u i.tempo) (hj : Three t u j.tempo) :
    Link D x (trio A t u F) g i j f :=
  { h with
    src := h.src.trio hi
    dst := h.dst.trio hj
    through := by
      obtain ⟨m,t,w⟩ := h.through
      refine ⟨m,⟨t.1.toUnder,?_,t.2⟩,w⟩
      intro a ha
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl|rfl
      · exact hi
      · exact hj }

theorem Via.trio {f}
    (h : Via D x (docket A β F) g i j f) :
    Via D x (trio A i.tempo j.tempo F) g i j f := by
  obtain ⟨k,a,b,pal,time,l,r,rfl⟩ := h
  exact ⟨k,a,b,pal,time,l.trio (.inl rfl) (.inr (.inl time)),
    r.trio (.inr (.inl time)) (.inr (.inr rfl)),rfl⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance
