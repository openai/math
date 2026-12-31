module

public import OAI.NumberTheory.Langlands.BlochKato.Sheets.Jump

/-!
# Financing a program
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Sheets

open Section _root_.MeasureTheory _root_.Topology Filter
open Transverse
open scoped ENNReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {p : Nat.Primes}
  {m : Mesh} {E : Type} [CompleteLattice E] [Ranked E]
  {P Q : Part E}
  {F : Fam B.D} {R : Radar F} {M : F.Model}

open Tilt

private lemma path {I : Type} [LinearOrder I] [Finite I] (W : Set I → Prop)
    (start : W ∅) (step : ∀ r, W (Set.Ioi r) → W (Set.Ici r)) :
    W Set.univ := by
  suffices ∀ a, IsUpperSet a → W a from this _ isUpperSet_univ
  intro a
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    intro h
    rcases a.eq_empty_or_nonempty with rfl|ne
    · exact start
    obtain ⟨r,m,ll⟩ := Set.exists_min_image a id a.toFinite ne
    have l : ∀ {x}, x ∈ a → r ≤ x := fun {x} => ll x
    have e : a = Set.Ici r := Set.Subset.antisymm (fun _ k => l k) (fun _ k => h k m)
    subst a
    exact step _ (ih _ (Set.Ioi_ssubset_Ici_self) (isUpperSet_Ioi r))

namespace Script

structure Ticket (R : Radar F) (M : F.Model) (g : Glass F E)
    (b : Nib B) (H : Set (PhasePair G p)) (L : Script B p m P)
    (a : Set m.Index) (v : PanelFn G p m) (c : ℝ)
    (k : PhasePair G p → F) : Prop where
  top : M.val ≤ g.board (L.up a).d b
  soft : Soft R k
  rect (z) : F.rect p c c M.val ≤ k z
  le (z) : k z ≤ M.val
  mask (z) : k z ≤ (L.up a).mask g b z (v z)
  post (z) (s) (mem : s ∈ a) : k z ≤ (L.post s).mask g b z (v z)
  bill : ∀ᵐ z ∂legMeasure G p, z ∈ H →
    R.j p z M.val (k z) ≤ ENNReal.ofReal ((L.up a).charge z (v z))

namespace Prints
variable {H : Set (PhasePair G p)} {L : Script B p m P} {T}
  (v : L.Prints H T)

include v

lemma zero (z) (hz : z ∈ H) (x) :
    L.first.tab z x = L.first.charge z x := by
  unfold Stage.tab Stage.charge
  congr 1
  exact L.first.S.avg_congr fun i => by rw [Stage.depth,Stage.diff,v.init _ hz,
    zero_sub,map_neg,← sub_eq_add_neg]

lemma bill (z) (hz : z ∈ H) (x) :
    L.last.charge z x = (‖x‖^2 + T.twice z) / 2 := by
  rw [← v.twice z hz,Stage.charge,Stencil.center_sub (v.center _ hz)]
  rfl

variable {g : Glass F E} {b : Nib B} (w : Atlas R M p)
include w


lemma tickets (top : M.val ≤ g.board T.start b) (x : Panel G m p) :
    ∀ᶠ n in atTop, ∀ᶠ c in atTop, ∃ k, Ticket R M g b H L Set.univ (grow x n) c k := by
  refine path (fun a => ∀ᶠ n in atTop, ∀ᶠ c in atTop,
    ∃ k, Ticket R M g b H L a (grow x n) c k) ?_ ?_
  · have h : L.first.Valid H := v.valid _
    have mt : M.val ≤ g.board L.first.d b := by rw [v.start]; exact top
    filter_upwards [h.bent x] with n nn
    filter_upwards [eventually_ge_atTop 0,h.rect g b (grow x n)] with c cn rect
    exact ⟨fun z => M.val ⊓ L.first.mask g b z (grow x n z), {
      top := mt
      soft := (Soft.const _).inf (h.mask_soft g b _ w)
      rect z := le_inf (F.rect_le _ cn cn _) ((F.rect_mono _ _ _ mt).trans (rect z))
      le _ := inf_le_left
      mask _ := inf_le_right
      post _ _ mem := mem.elim
      bill := .of_forall fun z hz =>
        le_trans (le_of_eq ((R.j p z).inf ..)) <|
        ((R.j p z).mono_left mt).trans <|
        (h.cost (w.clear g z) hz (nn z) b).le.trans
          (ENNReal.ofReal_le_ofReal (v.zero z hz _).le)
    }⟩
  · intro r ih
    obtain ⟨d,h⟩ := v.door r
    have q : (L.post r).Valid H := v.valid _
    filter_upwards [ih,h.wall.bent x,q.bent x] with n ih wn nn
    filter_upwards [ih,q.rect g b (grow x n)] with c ih rect
    obtain ⟨k,a⟩ := ih
    have mt := a.top.trans (h.board_le g b)
    refine ⟨fun z => k z ⊓ (L.post r).mask g b z (grow x n z), {
      top := mt
      soft := a.soft.inf (q.mask_soft g b _ w)
      rect z := le_inf (a.rect z) ((F.rect_mono _ _ _ mt).trans (rect z))
      le z := inf_le_left.trans (a.le z)
      mask _ := inf_le_right
      post z s mem := ?_
      bill := ?_
    }⟩
    · rcases (show r ≤ s from mem).eq_or_lt with rfl|l
      · exact inf_le_right
      · exact inf_le_left.trans (a.post z s l)
    · filter_upwards [a.bill, eventually_all.mpr (fun i =>
        w.reach (add_le_add (h.enlarge i) (le_refl b)))] with z bill t hz
      exact h.next g b hz _ (w.clear g z) q (nn z) (wn z) t
        (a.le z) (a.mask z) (bill hz)

end Prints
end Script

end OAI.NumberTheory.Langlands.BlochKato.Sheets
