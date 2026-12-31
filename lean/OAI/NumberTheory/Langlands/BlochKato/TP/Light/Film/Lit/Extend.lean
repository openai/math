module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Light.GhostProof

/-!
# Light: tuple refinement yields pair contacts

P9 TP.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Light

namespace Film

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  {R : Rates K} {E : Point} {A : Type} [AddCommGroup A] [Module E.R A]
  {D : Type} [AddCommGroup D] {p : Film K E A D}
  {d : D} {a b : Pole K} {F G : Profile K} {r : ℝ}

namespace Lit
variable (l : p.Lit R)
include l

variable [R.Valid] (law : SealLaw R) {q : Pins K}
include law

lemma tooth_contact {e e' : Echo K} (g : e.Chamber R q.v) (g' : e'.Chamber R q.v) {i i'}
    (k : ¬(p.pool q d ≤ p.tooth q d e i ⊔ p.tooth q d e' i')) :
    ∃ n, Contact q.v (e.deep i n) (e'.deep i' n) := by
  have := l.clear
  obtain ⟨_,_,b⟩ := l.sheet q d
  rw [tooth,tooth,Sheet.cont (l.deep_anti g d i) (l.deep_anti g' d i')
      (fun n => b _ (g.gentle i n)) (fun n => b _ (g'.gentle i' n)),le_iInf_iff] at k
  obtain ⟨n,m⟩ := not_forall.mp k
  exact ⟨n,l.channel_contact law (g.gentle i n) (g'.gentle i' n) m⟩

variable {J J' : Type} [Finite J] [Finite J']
    {o : J → Echo K} {o' : J' → Echo K}

/-- If tuple h has nonzero restriction,
we get labels for the second window family, with all pair contacts
within it and across the families. -/
lemma extend (g : ∀ j, (o j).Chamber R q.v) (g' : ∀ j, (o' j).Chamber R q.v)
    (u' : ∀ j, MaxPlateau (o' j).P q.v q.x q.y) {h}
    (k : ¬(p.wAway q.v d ≤ p.block q.v q.a q.b d o h)) :
    ∃ h' : ∀ j, (o' j).I,
      (∀ i j, ∃ n, Contact q.v ((o' i).deep (h' i) n) ((o' j).deep (h' j) n)) ∧
      ∀ i j, ∃ n, Contact q.v ((o i).deep (h i) n) ((o' j).deep (h' j) n) := by
  rw [l.block_entry g] at k
  let T := entry (p.base q d) (fun j => p.tooth q d (o j)) h
  obtain ⟨x,hx,v⟩ : ∃ x ∈ p.pool q d, x ∉ T := by
    by_contra! e
    exact k (fun _ => e _)
  have t : T ≤ p.pool q d :=
    sup_le (l.base_le q d) (iSup_le fun j => l.tooth_le (g j) d _)
  have e j : Epic T (p.tooth q d (o' j)) := Epic.sup
    (Epic.of_le fun _ => base_le_tooth)
    (Epic.iSup (fun i => l.epic_tooth law (g' j) (g i) d (h i)))
  obtain ⟨h',m⟩ := (l.grid law g' u' d).refineTuple hx (base_entry h) t e v
  have a := le_entry (D := p.base q d) (X := fun j => p.tooth q d (o j)) h
  have b := le_entry (D := p.base q d) (X := fun j => p.tooth q d (o' j)) h'
  refine ⟨h',fun i j => l.tooth_contact (d := d) law (g' i) (g' j) (fun r => m ?_),
    fun i j => l.tooth_contact (d := d) law (g i) (g' j) (fun r => m ?_)⟩
  · exact Submodule.mem_sup_right (r.trans (sup_le (b i) (b j)) hx)
  · exact r.trans (sup_le_sup (a i) (b j)) hx

end Lit
end Film
end OAI.NumberTheory.Langlands.BlochKato.TP.Light
