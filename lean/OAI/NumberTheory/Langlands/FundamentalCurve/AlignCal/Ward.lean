module

public import OAI.NumberTheory.Langlands.FundamentalCurve.AlignCal.Mount
public import OAI.NumberTheory.Langlands.AbelLength
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
For transfer of quantitative invariants by PP synchronization.
A-grade comparison at fixed noise.

The two stages agree in rank on synchronized cuts on amplified
rooms. A Link brings together smaller objects mounted in these rooms;
for linked objects the synchronized mounted cuts are called "like".
This predicate respects a number of operations, including pushing
along arrows compatible with the mounting and a common passive map
(`Mount.Fits`).

Carries over to flags with `WardScore`. No ambient tensor structure
needed here, just an additive mounting functor.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.AlignCal

open scoped Ac


variable {N C D : Ac.{0}} [Abel C] [Abel D] [Measured C] [Measured D]

/-- PP synchronization for two amplifiers. -/
structure Ward (F : AF N C) (G : AF N D) where
  Sync (E : N) : Sb (F E) → Sb (G E) → Prop
  rank {E U V} : Sync E U V → (len C).sb U = (len D).sb V
  bot (E) : Sync E ⊥ ⊥
  inf {E U V U' V'} : Sync E U V → Sync E U' V' → Sync E (U ⊓ U') (V ⊓ V')
  sup {E U V U' V'} : Sync E U V → Sync E U' V' → Sync E (U ⊔ U') (V ⊔ V')
  push {E E' U V} (u : Mor E E') :
    Sync E U V → Sync E' ((F.map u).push U) ((G.map u).push V)

namespace Ward

variable {F : AF N C} {G : AF N D} (W : Ward F G)

structure Link (X : C) (Y : D) where
  tray : N
  enter : Mor X (F tray)
  exit : Mor Y (G tray)
  mono : enter.Monic
  mono' : exit.Monic
  sync : W.Sync tray enter.range exit.range

theorem le_iff {E} {U U' : Sb (F E)} {V V' : Sb (G E)}
    (h : W.Sync E U V) (h' : W.Sync E U' V') : U ≤ U' ↔ V ≤ V' := by
  have hi := W.inf h h'
  rw [← inf_eq_left, ← inf_eq_left (a := V) (b := V')]
  constructor
  · intro e
    apply (len_faithful D).sb_eq inf_le_left
    rw [← W.rank hi, e, W.rank h]
  · intro e
    apply (len_faithful C).sb_eq inf_le_left
    rw [W.rank hi, e, W.rank h]

theorem finite {I : Type} {E} {U : I → Sb (F E)} {V : I → Sb (G E)}
    (h : ∀ i, W.Sync E (U i) (V i)) (s : Finset I) :
    W.Sync E (s.sup U) (s.sup V) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using W.bot E
  | @insert i s _ ih => rw [Finset.sup_insert, Finset.sup_insert]; exact W.sup (h i) ih

namespace Link

variable {W}

variable {X X' : C} {Y Y' : D} {L : W.Link X Y} {L' : W.Link X' Y'}

def Like (L : W.Link X Y) (U : Sb X) (V : Sb Y) : Prop :=
  W.Sync _ (L.enter.push U) (L.exit.push V)

variable {U U' : Sb X} {V V' : Sb Y}

namespace Like

theorem bot (L : W.Link X Y) : L.Like ⊥ ⊥ := by simpa [Like] using W.bot L.tray

theorem top (L : W.Link X Y) : L.Like ⊤ ⊤ := by simpa [Like] using L.sync

theorem rank (h : L.Like U V) : (len C).sb U = (len D).sb V := by
  rw [← (len C).sb_push_monic L.mono, ← (len D).sb_push_monic L.mono']
  exact W.rank h

theorem le_iff (h : L.Like U V) (h' : L.Like U' V') : U ≤ U' ↔ V ≤ V' := by
  simpa only [L.mono.push_le_push, L.mono'.push_le_push] using W.le_iff h h'

theorem inf (h : L.Like U V) (h' : L.Like U' V') : L.Like (U ⊓ U') (V ⊓ V') := by
  rw [Like, L.mono.push_inf, L.mono'.push_inf]
  exact W.inf h h'

theorem sup (h : L.Like U V) (h' : L.Like U' V') : L.Like (U ⊔ U') (V ⊔ V') := by
  rw [Like, Mor.push_sup, Mor.push_sup]
  exact W.sup h h'

theorem push (h : L.Like U V) {f : Mor X X'} {g : Mor Y Y'}
    {u : Mor L.tray L'.tray} (hf : Mount.Fits F L.enter L'.enter f u)
    (hg : Mount.Fits G L.exit L'.exit g u) :
    L'.Like (f.push U) (g.push V) := by
  unfold Mount.Fits at *
  rw [Like, ← Mor.seq_push, ← Mor.seq_push, hf, hg, Mor.seq_push, Mor.seq_push]
  exact W.push u h

theorem finite {I : Type} {U : I → Sb X} {V : I → Sb Y}
    (h : ∀ i, L.Like (U i) (V i)) (s : Finset I) :
    L.Like (s.sup U) (s.sup V) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using Like.bot L
  | @insert i s _ ih => rw [Finset.sup_insert, Finset.sup_insert]; exact (h i).sup ih

end Like

theorem length (L : W.Link X Y) : len C X = len D Y := by
  simpa using (Like.top L).rank

/-- Land a synchronized value back in the target's own coordinates. -/
theorem bring {T : Sb (G L.tray)} (h : W.Sync _ (L.enter.push U) T) :
    ∃ V, L.Like U V ∧ L.exit.push V = T := by
  have e := (W.le_iff h L.sync).mp (L.enter.push_le_range _)
  have e' : L.exit.push (L.exit.pull T) = T := by
    rw [Mor.push_pull, inf_eq_left.mpr e]
  exact ⟨_, by rw [Like, e']; exact h, e'⟩

variable {I : Type} [Finite I] {X : I → C} {Y : I → D}

def family (L : ∀ i, W.Link (X i) (Y i)) : W.Link (bipro X) (bipro Y) where
  tray := bipro fun i => (L i).tray
  enter := Mount.heap F fun i => (L i).enter
  exit := Mount.heap G fun i => (L i).exit
  mono := Mount.monic_heap fun i => (L i).mono
  mono' := Mount.monic_heap fun i => (L i).mono'
  sync := by
    let := Fintype.ofFinite I
    rw [Mount.heap, Mount.heap, Mount.desc_range, Mount.desc_range]
    refine W.finite (fun i => ?_) _
    rw [Mor.range_seq, Mor.range_seq]
    exact W.push _ (L i).sync

theorem Like.incl {L : ∀ i, W.Link (X i) (Y i)}
    {i : I} {U : Sb (X i)} {V : Sb (Y i)}
    (h : (L i).Like U V) :
    (family L).Like ((bipro.incl X i).push U) ((bipro.incl Y i).push V) :=
  h.push (Mount.Fits.incl _ (fun i => (L i).enter) i)
    (Mount.Fits.incl _ (fun i => (L i).exit) i)

end Link
end Ward
end OAI.NumberTheory.Langlands.FundamentalCurve.AlignCal
