module

public import OAI.NumberTheory.Langlands.AR.Series.SeriesAngle
import OAI.NumberTheory.Langlands.AF.AFProdSb

/-!
# The ultralimit arithmetic structure
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.AR.Series.Nonpos

open bip

variable {I J : Type} {n : I → ℝ} {s : Series n J} [Serre.Available.{0}] [s.U.CI]
  (h : s.Nonpos)

include h in
theorem d_bip (X Y : s.rows.cat) (U : Sb (s.gen X)) (V : Sb (s.gen Y)) :
    s.d (bip X Y) ((s.gen.bipIso X Y).inv.push (U.prod V)) = s.d X U + s.d Y V := by
  rw [← AF.prodSb_eq]
  apply le_antisymm
  · apply (h.d_push fst _).trans
    rw [AF.fst_push_prodSb, ← Mor.pull_bot, AF.pull_fst,
      ← AF.prodSb_inf, inf_bot_eq, inf_top_eq]
    exact add_le_add le_rfl ((h.le_push snd _).trans (by rw [AF.snd_push_prodSb]))
  · let A := (s.gen.map (inl : Mor X (bip X Y))).push U
    let B := (s.gen.map (inr : Mor Y (bip X Y))).push V
    have ang := h.angle _ A B ∅ 0 0
    rw [Finset.sum_empty, EReal.coe_zero, add_zero] at ang
    rw [AF.prodSb_eq_sup]
    exact (add_le_add (h.le_push inl U) (h.le_push inr V)).trans
      (ang.trans (add_le_of_nonpos_right (h.d_nonpos _)))

@[instance_reducible]
def cap : s.Cap where
  n_pos := by
    obtain ⟨i, _⟩ := (Filter.eventually_true (f := s.U.f)).exists
    exact (s.R i).n_pos
  win_law := s.win_law
  sp := s.sp
  sp_strict v _ := s.sp_strict v
  sp_natural v _ _ := s.sp_natural v
  d := s.d
  d_bdd X := ⟨0, fun U => by simpa using h.d_nonpos U⟩
  d_usc _ := s.usc
  d_bot := h.d_bot
  d_top_ne_bot X := by rw [h.d_top]; simp
  d_bip := h.d_bip
  d_iso := h.d_iso
  angle := h.angle

abbrev ar : AR n := h.cap.ar

theorem flat : h.ar.Flat where
  d_nonpos _ := h.d_nonpos
  d_top := h.d_top

@[instance_reducible]
def trace (X : s.rows.cat) :
    TraceRow s.U s.k s.R (fun i => s.eval i X) h.ar X where
  gen := s.g X
  win v := s.w v X
  surj_gen := s.g_surj X
  surj_win v := s.w_surj v X
  sp v x a b := (s.sp_g v x a b).symm
  win_push v _ _ _ _ _ _ := s.w_push_ch v X _ _ _ _
  win_pull v _ _ _ _ _ _ := s.w_pull_ch v X _ _ _ _
  bound _ _ ht := s.le_d ht _ fun _ => le_rfl
  attains := s.attains

theorem trace_arrow {X Y : s.rows.cat} (f : Mor X Y) :
    (h.trace X).Arrow (h.trace Y) (fun i => (s.eval i).map f) f where
  gen_push := s.g_push f
  gen_pull := s.g_pull f
  win_push v a b := s.w_push v a b f
  win_pull v a b := s.w_pull v a b f

end OAI.NumberTheory.Langlands.AR.Series.Nonpos
