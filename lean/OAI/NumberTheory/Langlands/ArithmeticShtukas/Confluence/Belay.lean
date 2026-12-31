module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Day
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Confluence.Slip

/-! The replay extraction, respecting storage. -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Confluence


open scoped Ac
open Filter Topology Diagonal

variable {K : Ac.{0}} [Tensor K] {σ : SpoolData K} {S : Store.{0}}
  {s : Stage σ S} {t d : ℝ} {j : s.Day t} {R : S.Region} {X Y : K}

abbrev berth (s : Stage σ S) (R : S.Region) : s.D.S.Region := s.U.cls fun _ => R
abbrev Held (s : Stage σ S) (R : S.Region) {X Y : s.D.N} (f : s.D.W.Mat X Y) :=
  s.D.R.stored.Supports (berth s R) f

structure Spark (j : s.Day t) (R : S.Region) (X Y : K) where
  f : s.Ray X Y
  g : s.SunRay j.big X Y
  h : s.SunRay j.small X Y
  sun : j.Sun X Y f g h
  held_f : Held s R f
  held_g : Held s R g
  held_h : Held s R h

theorem held_move (m : s.I → S.Move) (into : ∀ i, S.act (m i) ⊤ ≤ R)
    {X Y : s.D.N} (f : s.D.W.Mat X Y) :
    Held s R (s.D.R.stored.move (s.U.cls m) f) := by
  apply (s.D.R.stored.supports_move ..).mono
  change (s.U.store _).act _ _ ≤ s.U.cls _
  rw [s.U.cls_top, s.U.store_act, s.U.cls_le]
  exact .of_forall into

variable [Serre.Available.{0}] [Brew] {r : s.Repeat}

/-- The second arrow-box across replay is a family of rays. -/
def Replays (r : s.Repeat) (f : s.Ray X Y) (g : s.I → s.Ray X Y) :=
  r.ex.mat f =
    s.U.bmat (fun _ => s.D) (s.spread (s.root X)) (s.spread (s.root Y)) g

theorem belay (laws : j.Laws d) (ex : j.Extracts r) (bank : S.Bank R)
    {f : s.Ray X Y} (held : Held s R f) :
    ∃ (a : s.Ray X X) (w : s.I → Spark j R X Y), a.IsIso ∧ Held s R a ∧
      Replays r (a ≫ₐ f) (fun i => (w i).f) := by
  obtain ⟨T, tiny, le, k⟩ := held.shrink
  obtain ⟨m, into, fixed⟩ := slip bank tiny le
  obtain ⟨b, u, hb, eq, hu⟩ := ex _ _ f
  choose v z hz using hu
  let w (i : s.I) : Spark j R X Y :=
    ⟨_, _, _, laws.move (m i) (hz i),
      held_move _ (fun _ => into i) _,
      held_move _ (fun _ => into i) _,
      held_move _ (fun _ => into i) _⟩
  refine ⟨_, w, ?_, held_move m into b, ?_⟩
  · exact (s.D.R.stored.moveIso _ hb.iso).hom_isIso
  · unfold Replays
    unfold Stage.Repeat.ex at eq ⊢
    rw [← k.fix fixed, ← Stored.move_seq, r.move m, eq]
    exact (s.U.bmat_move _ _ _ _ _).symm

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Confluence
