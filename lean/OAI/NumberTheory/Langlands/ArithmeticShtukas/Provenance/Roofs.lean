module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance.Via
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Depot.BasicLaw

/-!
Same-face roofs: ages at desk faces, eligibility, speed criterion.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance

open LatticeModifications Supply Travel Emission _root_.CategoryTheory

variable {I : Type} {S : Theme I} {U : UFrame I}

open scoped Classical

variable {K : Ac.{0}} [Tensor K] {x : Years K S} {p : x.Buttons} {s : ℕ → ℕ}
variable {F G : Face} {L : Roll S U} {i j : S.Pad U}
variable (v : ValidRoll L x p s F)
include v

lemma Board.age (bi : Board L i) (ne : G.Nonempty) (sub : G ⊆ i.pal) :
    x.Age U p s {i.card} G i.data := by
  refine (v bi).2 ne ?_
  intro a ha
  obtain rfl := Finset.mem_singleton.mp ha
  exact sub

variable [Serre.Available.{0}] {D : Depot K} {f : (D.hub x G i).C ⟶ (D.hub x G j).C}

/-- Visible face age through a cross-desk pair. Hence both
augmentations through this desk use approved ages. -/
lemma Link.middle_age (h : Link D x L G i j f) {m} (w : L {i.card, j.card} m) :
    x.Age U p s {i.card, j.card} G m := by
  refine (v w).2 h.visible ?_
  intro a ha
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha
  rcases ha with (rfl | rfl)
  · exact h.inside
  · exact h.inside.trans h.sub

variable (l : D.BasicLaw)
include l

lemma Link.passport (h : Link D x L G i j f) :
    (D.hub x G i).Passport (D.hub x G j) (.id _) 1 f := by
  obtain ⟨m,w,a,b,_,e⟩ := h.through
  have c := (h.middle_age v w).grown
  have src := l.base.incl ⟨(h.src.age v h.visible h.inside).grown,c,a⟩
  have dst := l.base.incl ⟨(h.dst.age v h.visible (h.inside.trans h.sub)).grown,c,b⟩
  apply dst.cancel src.safe
  rw [e, one_mul]
  exact src

lemma Link.iso (h : Link D x L G i j f) (t : i.tempo = j.tempo) : IsIso f := by
  obtain ⟨m,w,a,_,iso,e⟩ := h.through
  have s' := h.src.age v h.visible h.inside
  have c := h.middle_age v w
  suffices IsIso (f ≫ D.incl U x G j.data m) from
    IsIso.of_isIso_comp_right f (D.incl U x G j.data m)
  rw [e]
  apply l.base.incl_iso ⟨s'.grown,c.grown,a⟩ s' c (by simp)
  refine ⟨i.card, by simp, ?_⟩
  simp [Stop.card, t]

lemma Via.passport (h : Via D x L G i j f) :
    (D.hub x G i).Passport (D.hub x G j) (.id _) 1 f := by
  obtain ⟨_,_,_,_,_,a,b,rfl⟩ := h
  have := (a.passport v l).comp (b.passport v l)
  rw [one_mul] at this
  exact this

lemma Via.iso (h : Via D x L G i j f) (t : i.tempo = j.tempo) : IsIso f := by
  obtain ⟨k,_,_,_,e,a,b,rfl⟩ := h
  have tk : k.tempo = j.tempo := by rw [e,t]; rfl
  have := a.iso v l (t.trans tk.symm)
  have := b.iso v l tk
  infer_instance

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance
