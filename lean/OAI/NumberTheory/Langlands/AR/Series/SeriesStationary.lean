module

public import OAI.NumberTheory.Langlands.AR.Series.Nonpos.SeriesCap
public import OAI.NumberTheory.Langlands.AR.Replay
public import OAI.NumberTheory.Langlands.UFrame.ScaleMap
public import OAI.NumberTheory.Langlands.AbelRebase

/-!
# Transferring diagrams at a limit of arithmetic systems
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.AR.Series

open CategoryTheory.Langlands

variable {I J : Type} {n : I → ℝ} (s : Series n J)

def rowRep : SeqRep s.rows.cat (fun i => (s.R i).C) where
  rep X i := s.eval i X
  image := s.arrow
  image_id X := s.ext_eval (fun i => ((s.eval i).map_aid X).symm)
  image_seq _ _ _ _ _ := s.ext_eval (fun i => (s.eval i).map_seq _ _)
  image_sub _ _ _ _ := s.ext_eval (fun i => (s.eval i).map_sub _ _)
  natural _ _ _ h _ _ g := by
    have eq : g = s.arrow _ _ (fun i => (s.eval i).map g) :=
      s.ext_eval fun _ => rfl
    rw [eq]
    exact h ..

theorem eval_eq {X Y : s.rows.cat} {A : Mor X Y}
    {a : ∀ i, Mor (s.eval i X) (s.eval i Y)} (h : s.rowRep.Arrow A a) :
    (fun i => (s.eval i).map A) = a := by
  cases h
  rfl

variable {s} [Serre.Available.{0}] [s.U.CI] (h : s.Nonpos)

@[instance_reducible]
def Nonpos.replay : Replay h.ar s.R where
  rows := s.rowRep
  g := s.genPlan.seqRep
  l v := (s.locPlan v).seqRep
  gen := {
    obj := by intro _ _ hx; cases hx; exact .rep
    map := by intro _ _ _ _ _ _ hx; cases hx; exact .image _
  }
  win v := {
    seg _ _ := {
      obj := by intro _ _ hx; cases hx; exact .rep
      map := by intro _ _ _ _ _ _ hx; cases hx; exact .image _
    }
    ch := by intro _ _ hx _ _ _ _; cases hx; exact .image _
  }

end OAI.NumberTheory.Langlands.AR.Series

/-!
# Stationarity in an arithmetic limit
-/

namespace OAI.NumberTheory.Langlands.AR.Series.Nonpos

variable {I J : Type} {n : I → ℝ} {s : Series n J}
  [Serre.Available.{0}] [s.U.CI] (h : s.Nonpos)
  (c : ∀ i, (s.R i).Stationary)

def shift (v : I) (t : ℝ) :=
  s.U.scaleMap s.k s.pos (fun i => (c i).shift v t)
    (fun i => AF.scales_one_iff.mpr ⟨(c i).shift_exact _ _, (c i).len_shift _ _⟩)

def shiftIso (v : I) (t : ℝ) :
    AI ((s.win v).seq (Win.map (shift c v t).af)) ((s.win v).seq (Win.shift _ t)) :=
  ((h.replay.win v).post (shift c v t).thread).iso
    ((h.replay.win v).shift t) (fun i => (c i).iso v t)

def move (v : I) (X : s.rows.cat) (t : ℝ) {a b : ℝ} :
    Sb (s.win v X a b) → Sb (s.win v X (a+t) (b+t)) :=
  (shift c v t).af.rebase (((h.shiftIso c v t).app X).seg a b)

theorem move_w (v X t a b x) :
    h.move c v X t (s.w v X a b x) =
      s.w v X (a+t) (b+t) (fun i => ((c i).clock v (s.eval i X)).move t (x i)) := by
  simp_rw [Stationary.move_eq]
  exact ((s.locPlan v).sub_thread (s.locPlan v) (shift c v t).thread
    (shift c v t).scales.exact (s.win v X a b) (s.win v X (a+t) (b+t))
    (((h.replay.win v).post (shift c v t).thread).iso_arrow
      ((h.replay.win v).shift t) (fun i => (c i).iso v t)
      (s.rowRep.rep_obj X) a b)
    x).symm

@[instance_reducible]
def clock (v : I) (X : s.rows.cat) : Win.Clock (s.win v X) where
  move := h.move c v X
  mono _ _ _ := AF.rebase_mono ..
  len_move t _ _ U := ((shift c v t).scales.rebase_sb _ U).trans (one_mul _)
  move_push := by
    intro t a b a' b' ha hb U
    obtain ⟨x, rfl⟩ := s.w_surj v X a b U
    rw [← w_push_ch, move_w, move_w, ← w_push_ch]
    simp only [Win.Clock.move_push _ _ ha hb]
  move_pull := by
    intro t a b a' b' ha hb U
    obtain ⟨x, rfl⟩ := s.w_surj v X a' b' U
    rw [← w_pull_ch, move_w, move_w, ← w_pull_ch]
    simp only [Win.Clock.move_pull _ _ ha hb]
  move_zero := by
    intro a b U
    obtain ⟨x, rfl⟩ := s.w_surj v X a b U
    rw [move_w, ← w_push_ch]
    simp only [Win.Clock.move_zero]
  move_add := by
    intro t u a b U
    obtain ⟨x, rfl⟩ := s.w_surj v X a b U
    rw [move_w, move_w, move_w, ← w_push_ch]
    simp only [Win.Clock.move_add]
  advance := by
    intro t ht a b U
    obtain ⟨x, rfl⟩ := s.w_surj v X a b U
    rw [move_w, ← w_push_ch]
    exact RankLimit.mono _ (.of_forall fun _ => Win.Clock.advance _ _ ht _)

theorem move_sp (v X) (U : Sb (s.gen X)) (t a b) :
    h.move c v X t (s.sp v U a b) = s.sp v U (a+t) (b+t) := by
  obtain ⟨x, rfl⟩ := s.g_surj X U
  rw [sp_g, sp_g, move_w]
  simp only [Stationary.move_sp]

@[instance_reducible]
def stationary : h.ar.Stationary where
  clock := h.clock c
  move_sp v X := h.move_sp c v X
  shift v t := (shift c v t).af
  shift_exact v t := (shift c v t).scales.exact
  len_shift v t := (shift c v t).scales.len_eq
  iso := h.shiftIso c
  move_eq _ _ _ _ _ _ := rfl

theorem trace_clocks (X) : (h.trace X).Clocks c (h.stationary c) :=
  fun v t a b x => (h.move_w c v X t a b x).symm

end OAI.NumberTheory.Langlands.AR.Series.Nonpos
