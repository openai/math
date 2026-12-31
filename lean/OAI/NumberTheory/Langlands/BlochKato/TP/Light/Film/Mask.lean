module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Light.Pool
public import OAI.NumberTheory.Langlands.BlochKato.TP.Light.Sheet.Limit

/-!
# Light: one-window kernels and finite view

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


/-- Limiting channel of one tooth. -/
def tooth (p : Film K E A D) (q : Pins K) (d : D) (e : Echo K) (i : e.I) :=
  ⨅ n, p.channel q (e.deep i n) d

variable {c : Bool → Pole K} {q : Pins K} {e : Echo K}

omit [Stabilizers K] [SecondCountableTopology K] [HasContact K] in
lemma base_le_tooth {i} : p.base q d ≤ p.tooth q d e i :=
  le_iInf fun _ => base_le_channel

namespace Lit
variable (l : p.Lit R)
include l

lemma tooth_le (g : e.Chamber R q.v) (d i) : p.tooth q d e i ≤ p.pool q d :=
  iInf_le_of_le 0 (l.channel_le (g.gentle i 0) q d)

lemma tooth_start (g : e.Chamber R q.v) (d i) : p.tooth q d e i ≤ p.channel q (e.F i) d :=
  iInf_le_of_le 0 (l.channel_anti (g.comb.small i).gentle (g.gentle i 0) (g.start i) q d)

lemma move_tooth (g : e.Chamber R q.v) (s : Away q.v c) (d i) :
    p.tooth q (d + p.cut c) e i = p.tooth q d e i :=
  iInf_congr fun n => l.move_channel (g.gentle i n) s d

lemma deep_anti (g : e.Chamber R q.v) (d i) :
    Antitone (fun n => p.channel q (e.deep i n) d) :=
  fun _ _ t => l.channel_anti (g.gentle i _) (g.gentle i _) (g.mono i t) q d

variable [R.Valid]

lemma small_base (q d) : Peb (p.w d ⊓ p.base q d) := by
  have := l.clear
  rw [l.read_base]
  exact (l.small _).sup (l.small _)

lemma small_channel (f : Gentle F) (q d) : Peb (p.w d ⊓ p.channel q F d) := by
  have := l.clear
  obtain ⟨r,t⟩ := f.exists_rated R
  obtain ⟨c,s,w⟩ := l.high_room q d r
  rw [← l.move_channel f s d,← inf_eq_left.mpr (l.grow s.nonneg d), inf_assoc,
    l.read_channel t w]
  exact (l.small d).inf (l.peb_joint f _ _ _)

lemma small_tooth (g : e.Chamber R q.v) (d i) : Peb (p.w d ⊓ p.tooth q d e i) := by
  have := l.clear
  rw [tooth,inf_iInf]
  exact Peb.iInf fun n => l.small_channel (g.gentle i n) _ _

lemma sheet_here (w : p.Room q d) : ∃ s : Sheet E A, s.d = p.base q d ∧
    ∀ F, Gentle F → s.Good (p.channel q F d) := by
  refine ⟨⟨_,_,l.small d,l.small_base q d⟩,rfl,fun F f => ?_⟩
  exact ⟨base_le_channel, (l.channel_le f q d).trans (l.fill_base w).ge,
    l.small_channel f q d⟩

lemma sheet (q d) : ∃ s : Sheet E A, s.d = p.base q d ∧
    ∀ F, Gentle F → s.Good (p.channel q F d) := by
  obtain ⟨_,k,t⟩ := l.roomy q d
  obtain ⟨s,a,b⟩ := l.sheet_here t
  exact ⟨s,a.trans (l.move_base k d),fun _ f => l.move_channel f k d ▸ b _ f⟩

end Lit

section
omit [Stabilizers K] [SecondCountableTopology K] [HasContact K]
variable {J : Type} {o : J → Echo K}

/-- Finite level of the tuple. -/
def level (p : Film K E A D) (q : Pins K) (d : D) (o : J → Echo K)
    (h : ∀ j, (o j).I) (n : ℕ) :=
  p.base q d ⊔ ⨆ j, p.channel q ((o j).deep (h j) n) d

lemma block_level (h : ∀ j, (o j).I) :
    p.block q.v q.a q.b d o h = ⨅ n, p.level q d o h n := by
  refine iInf_congr fun n => le_antisymm
    (sup_le_sup le_rfl (iSup_mono fun _ => le_sup_left))
    (sup_le le_sup_left (iSup_le fun j =>
      sup_le ((le_iSup (fun k => p.zAway q.v ((o k).deep (h k) n) d) j).trans le_sup_right) le_sup_left))

end

lemma Lit.block_entry [R.Valid] (l : p.Lit R)
    {J : Type} [Finite J] {o : J → Echo K} (g : ∀ j, (o j).Chamber R q.v) (d h) :
    p.block q.v q.a q.b d o h =
      entry (p.base q d) (fun j => p.tooth q d (o j)) h := by
  have := l.clear
  obtain ⟨s,a,b⟩ := l.sheet q d
  rw [block_level]
  exact (Sheet.limit_sum (by rw [← a]; exact s.bot)
    (fun j => l.deep_anti (g j) d (h j))
    (fun j n => b _ ((g j).gentle _ _))).symm

end Film
end OAI.NumberTheory.Langlands.BlochKato.TP.Light
