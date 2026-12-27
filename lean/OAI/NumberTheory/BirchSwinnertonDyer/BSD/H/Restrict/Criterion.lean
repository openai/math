module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.Monitor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.Twin
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.Body.Effects
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Primary.Specialist
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.RealTheater
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.Adjust
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.Move.Main

/-!
# The restriction criterion

This combines the microscope construction, the relay and the
arithmetic realization.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict
open P2 P2.Primary SharedCat _root_.Filter Filter

variable {Y : ℕ → Type} [∀ n, CompleteLattice (Y n)] [∀ n, MetricSpace (Y n)]
  [∀ n, LengthLattice (Y n)] [∀ n, CompleteSpace (Y n)]
variable {X : ℕ → Type} [∀ n, CompleteLattice (X n)] [∀ n, MetricSpace (X n)]
  [∀ n, LengthLattice (X n)] [∀ n, CompleteSpace (X n)]
  {F : ℕ → Level}
  {B : ∀ n, Body (Y n) (shares (F n))}
  {P : ∀ n, Body (X n) (shares (F n))}

private theorem length_unique {Z : Type} [CompleteLattice Z] [MetricSpace Z]
    (a b : LengthLattice Z) : a = b := by
  obtain ⟨sizeA,ha,ea⟩ := a
  obtain ⟨bs,hb,eb⟩ := b
  have : sizeA = bs := by
    funext x
    simpa [ha.bot,hb.bot] using (ea x ⊥).symm.trans (eb x ⊥)
  subst bs
  rfl

private theorem layout {Z : Type} [CompleteLattice Z] [MetricSpace Z]
    {a b : LengthLattice Z} {ι : Type} [Fintype ι] {I : Ink ι}
    {g : Layout I Z} {W : ℝ} :
    @Layout.Good _ _ _ g _ _ _ a W → @Layout.Good _ _ _ g _ _ _ b W := by
  rw [length_unique a b]
  exact id

theorem criterion
    (T : ∀ n, Twin (P n) (B n))
    {L : ∀ n, LocTests (X n)ᵒᵈ}
    (hp : ∀ n, (P n).Checked (L n))
    (hb : ∀ n, (B n).Acceptable)
    (hf : Tendsto F atTop atTop)
    (jump : ∀ n, FPlace (F n) → ℝ)
    (W : ℝ) :
    Criterion (X := fun n => (X n)ᵒᵈ) W
      (fun n => (P n).effects (jump n))
      (realizable L) := by
  intro ι _ _ _ I g s δ hd hm hg
  let u := Ultrafilter.of (atTop : Filter ℕ)
  have hu : (u : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have hm' (n) : size (⊤ : X n) = W := by
    have e := hm n
    change size (⊤ : (X n)ᵒᵈ) = W at e
    rw [size_dual] at e
    simpa using e

  -- Search and move
  obtain ⟨p,M,sharp,reaches⟩ := Move.microscope (X := X) (I := I) (g := g) (s := s) (jump := jump)
    T hd hm' (hg.mono fun _ hn => ⟨layout hn.1,hn.2⟩) hu

  -- Limits: base for primary and family of frames for secondary
  have hr := tendsto_const_nhds (f := (u : Filter ℕ)) (x := W)
  have rank := hr.congr (fun n => (hm' n).symm)
  obtain ⟨D⟩ := Microscope.base (h := fun n => (P n).cost) hu rank fun n => (P n).cost_top.le
  have hl : Microscope.IsLift (fun n => (T n).G) :=
    ⟨fun n _ _ => (T n).G_l2 _, fun n _ _ hf hg => (T n).G_add hf.l2 hg.l2,
      fun n _ hf => (T n).G_scale hf.l2⟩
  let Z z := Classical.choice (Microscope.Frame.make hu rank hl (sharp z))
  have reaches' := reaches (fun z => D.relay (Z z)) (fun z => D.sees (Z z))

  -- Realization
  obtain ⟨m⟩ := (Z 0).exists_monitor hb (hf.mono_left hu) (sharp 0).cost
  exact ⟨u,hu,_,_,_,_,_, D.transport (Z 0),
    ⟨Microscope.Frame.receives D (Z 0) (hf.mono_left hu) hp,
      _,_,m.provider,_,Microscope.Frame.realized m hp (hf.mono_left hu)⟩,
    reaches' 0⟩

private theorem change_length {Z : ℕ → Type}
    [∀ n, CompleteLattice (Z n)] [∀ n, MetricSpace (Z n)]
    [∀ n, CompleteSpace (Z n)] {a b : ∀ n, LengthLattice (Z n)}
    {V : ℕ → Type} {e : ∀ n, Effects (Z n)ᵒᵈ (V n)} {L : ∀ n, LocTests (Z n)} {W : ℝ} :
    @Criterion Z _ _ a _ W _ e (@realizable Z _ _ a _ L) →
    @Criterion Z _ _ b _ W _ e (@realizable Z _ _ b _ L) := by
  rw [show a = b from funext fun _ => length_unique ..]
  exact id

/-- With a given *primal* lattice for the primary. -/
theorem criterion_primal
    {Q : ∀ n, Body (X n)ᵒᵈ (shares (F n))}
    (T : ∀ n, Twin (Q n) (B n))
    {L : ∀ n, LocTests (X n)}
    (hp : ∀ n, (Q n).Checked (L n))
    (hb : ∀ n, (B n).Acceptable)
    (hf : Tendsto F atTop atTop)
    (jump : ∀ n, FPlace (F n) → ℝ)
    (W : ℝ) :
    Criterion (X := X) W
      (fun n => (Q n).effects (jump n))
      (realizable L) :=
  change_length (criterion T hp hb hf jump W)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict
