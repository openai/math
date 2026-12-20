module
public import OAI.NumberTheory.BSD.RADCOM.C11.Match.Choose
public import OAI.NumberTheory.BSD.RADCOM.MRP.Record.Selection
import OAI.NumberTheory.BSD.RADCOM.C11.Match.Pick
import OAI.NumberTheory.BSD.RADCOM.C11.Match.Boost
import OAI.NumberTheory.BSD.RADCOM.C11.Match.Payoff
import OAI.NumberTheory.BSD.RADCOM.C05.Geom.LinkedFlag
import OAI.NumberTheory.BSD.RADCOM.Cat.Linear.Tower

/-! Selection step of Match. -/

namespace OAI.NumberTheory.BSD.RADCOM.C11.Choose
open Sheet MRP C10 OAI.NumberTheory.HeckeWeil.AR

namespace Trial

variable {C N : Sheet} [C.Tensor] [C.Rectangle] [C.Length] [C.Complete]
  {J Λ : Type} [Fintype J] [Fintype Λ] [LinearOrder Λ] {r : ℕ}
  {B : Backdrop C} {Φ : N.Map C} [Φ.PP]
  {T : Trial Φ B J Λ r}
  {K γ η : ℝ} {n : ℕ} (w : T.Warm K γ η n)
include w

private theorem inc (l) : T.y.cut (T.E.inc l).im = (T.X.inc l).im := by
  obtain ⟨p,L⟩ := w.link
  rw [(p l).cut_im T.y (L.inc_on l), L.arr_inc]

private theorem host : (B.test J).Z * T.X.total = B.slots J * T.y.tgt := by
  obtain ⟨_,L⟩ := w.link; rw [L.tgt]; rfl

private theorem valid (h : T.arena.lane.total.rk = 1) : T.arena.Valid B := by
  have s := w.record.shows_at T.R
  obtain ⟨p,L⟩ := w.link
  unfold arena
  exact {
    active := T.a.active
    success := T.a.success
    src := L.src
    slice := s.valid
    host := s.host.trans (host w)
    obj := s.obj
    rk := h
    hi := by simp only [inc w]; exact s.hi
    lo := by simp only [inc w]; exact s.lo
    lane := fun l => by
      dsimp only
      rw [T.y.arr_comp (p l) T.y (L.pr_on l) (L.inc_on l), L.arr_inc, L.arr_pr]
      exact s.over l
  }

variable [C.Ab] [C.Biexact] (g : B.Good) (v : T.arena.Valid B)

include g in
private theorem local_prev :
    B.Local J T.y ((B.test J).prev T.X T.π T.R) :=
  .sum (fun _ => .sum (fun l => by rw [← inc w l]; exact g.local_hi ..))

variable [C.ProductLength] [RecordLaws]
include g v

private theorem local_G (t) : T.arena.Local B (T.G.atCut t) := by
  obtain ⟨U, -, e⟩ := w.level t
  rw [G, (RecordLaws.laws w.record).atCut, Display.gradeCut, e]
  exact v.local_push g (.sup (local_prev w g) (.external U))

omit g v in
private theorem b_level (t) :
    ∃ X : Λ → N.Cut, (∀ l, X l ≤ (T.E.part l).full) ∧
      (T.d.grade T.R (T.X.gradedFlag T.F)).atCut t =
        Finset.univ.sup fun l => T.arena.sub B l (X l) := by
  obtain ⟨p,L⟩ := w.link
  obtain ⟨U, -, e⟩ := w.level t
  refine ⟨T.E.gradeCut U, T.E.gradeCut_le_full U, ?_⟩
  have law := RecordLaws.laws w.record
  rw [law.atCut, Stack.atCut_gradedFlag, Stack.gradedCut, e, law.gradeCut_box]
  refine congrArg _ (funext fun l => ?_)
  dsimp only [Arena.sub, arena]
  rw [(p l).cut_map T.y _ (L.inc_on l), L.arr_inc, L.cut_gradeCut]
  rfl

omit v in
private theorem quality (h : T.arena.lane.total.rk = 1) :
    Quality B T.arena K γ η n T.G := by
  have v := valid w h
  refine ⟨v, w.width, local_G w g v, v.local_lane g, ?_⟩
  refine ⟨T.arena.lane.gradedFlag T.G,
    T.d.grade T.R (T.X.gradedFlag T.F), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have c := w.close
    change (T.d.Y T.R).total.rk = 1 at h
    rw [h, mul_one] at c
    exact c
  · exact T.arena.lane.via_gradedFlag.inCap w.width.bound
  · exact (RecordLaws.laws w.record).cap _ (T.X.via_gradedFlag.inCap w.cap)
  · intro t
    rw [Stack.atCut_gradedFlag]
    exact v.local_graded g (local_G w g v t)
  · intro t
    obtain ⟨X,-,e⟩ := b_level w t
    exact e.symm ▸ v.local_sum g _ (fun _ => v.local_sub g _ _)
  · intro D f hf
    refine ⟨fun t => ?_, fun t => ?_⟩
    · rw [Stack.atCut_gradedFlag]
      exact hf.graded v g (local_G w g v t)
    · obtain ⟨X,x,e⟩ := b_level w t
      exact (congrArg f e).trans (hf.sum_sub v g x)

end Trial

public theorem selection [RecordLaws] [RecordEstimate] [RecordSelection] :
    Selection where
  choose C N _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hg := by
    let := C.restrictLinear ℚ KB
    obtain ⟨K, γ, hK, hγ, d⟩ := draft C hp
    refine ⟨K, γ, hK, hγ, ?_⟩
    intro Φ _ _ _ _ _ _ B g η hη n₀
    obtain ⟨n,hn,J,Λ,f,j,m,l,o,r,hr,T,w⟩ := d Φ B g η hη n₀
    obtain ⟨T',w',rk,sp⟩ := w.normalize hg
    exact ⟨n,hn,J,Λ,f,j,m,l,r,hr,T'.arena,T'.G,Trial.quality w' g rk,sp⟩

end OAI.NumberTheory.BSD.RADCOM.C11.Choose
