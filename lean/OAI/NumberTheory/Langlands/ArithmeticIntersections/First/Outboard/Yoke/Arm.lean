module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Outboard.Yoke.Wick

/-! # Radices on saturated image slots -/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Outboard

open OrdFrame Mixed
open scoped Ac

namespace Yoke
variable {o : OrdFrame} {T : PlaceTower} {n : ℕ} (y : Yoke o T n)
local notation "K" => T.K n
variable {U V W : o.Width} {f g h : Piece (T.K n)} {i j : Ix}

/-- Radix between image bundles, possibly enlarging label.
Laws predicated on Rise and label inclusion. -/
def arm (f g : Piece K) (U W : o.Width) (i : Ix) :
    Mor (y.tail f U) (y.tail g W) :=
  Classical.epsilon fun t => t ≫ₐ y.inc g W = y.inc f U ≫ₐ y.rod U W i

lemma arm_inc (sub : f.f ≤ g.f) (r : Rise U.w W.w i) :
    y.arm f g U W i ≫ₐ y.inc g W = y.inc f U ≫ₐ y.rod U W i :=
  Classical.epsilon_spec <| (y.wick g W).lift _ ((y.reach_gen f r).le.trans (y.sub sub))

lemma ext_tail {X} {k l : Mor X (y.tail f U)}
    (e : k ≫ₐ y.inc f U = l ≫ₐ y.inc f U) :
    y.L.gen.map k = y.L.gen.map l := by
  apply (y.wick f U).snug.monic.cancel.mp
  rw [← AF.map_seq,← AF.map_seq,e]

lemma arm_comp (s : f.f ≤ g.f) (t : g.f ≤ h.f)
    (r : Rise U.w V.w i) (r' : Rise V.w W.w j) :
    y.L.gen.map (y.arm f g U V i ≫ₐ y.arm g h V W j) =
      y.L.gen.map (y.arm f h U W (i+j)) := by
  apply y.ext_tail
  rw [Mor.seq_assoc,y.arm_inc t r',← Mor.seq_assoc,y.arm_inc s r,Mor.seq_assoc,
    y.rod_comp r r', y.arm_inc (s.trans t) (r.add r')]

lemma arm_id (f : Piece K) (U : o.Width) :
    y.L.gen.map (y.arm f f U U 0) = aid _ := by
  rw [← AF.map_aid]
  apply y.ext_tail
  rw [y.arm_inc le_rfl (.zero le_rfl),y.rod_id,Mor.seq_aid,Mor.aid_seq]

lemma arm_res (sub : f.f ≤ g.f) (U : o.Width) :
    y.L.Snug (y.arm f g U U 0) := by
  apply AR.Snug.of_seq _ (y.wick g U).snug
  rw [y.arm_inc sub (.zero le_rfl), y.rod_id, Mor.seq_aid]
  exact (y.wick f U).snug

lemma arm_mono (sub : f.f ≤ g.f) (r : Rise U.w W.w i)
    (hu : f.f.mass ≤ U.w) (hw : f.f.mass ≤ W.w) :
    (y.L.gen.map (y.arm f g U W i)).Monic := by
  apply Mor.Monic.of_seq (g := y.L.gen.map (y.inc g W))
  rw [← AF.map_seq,y.arm_inc sub r]
  apply (len_faithful _).monic_iff.mpr
  change rk (y.L.gen.map _).range = y.L.spanLen _
  rw [y.reach_gen f r,y.tail_size hu]
  exact y.rank hw

lemma arm_iso (r : Rise U.w W.w i) (hu : f.f.mass ≤ U.w) (hw : f.f.mass ≤ W.w) :
    (y.L.gen.map (y.arm f f U W i)).IsIso :=
  AR.iso_span_monic ((y.tail_size hu).trans (y.tail_size hw).symm)
    (y.arm_mono le_rfl r hu hw)

variable (v : FinPlace (T.K n)) {a b : ℝ}

lemma arm_win (sub : f.f ≤ g.f) (r : Rise U.w W.w i)
    (hu : f.f.mass ≤ U.w) (hw : f.f.mass ≤ W.w)
    (off : i v.p = 0) (hab : a ≤ b) :
    ((y.L.winAt v a b).map (y.arm f g U W i)).Monic := by
  apply Mor.Monic.of_seq (g := (y.L.winAt v a b).map (y.inc g W))
  rw [← AF.map_seq,y.arm_inc sub r]
  apply (len_faithful _).monic_iff.mpr
  have k : rk (y.image f W v a b) = len _ (y.L.winAt v a b (y.tail f W)) := by
    rw [← y.image_range v hw hab]
    exact (len _).rk_monic ((y.wick f W).snug.win ..)
  have sz := y.L.span_eq_win ((y.tail_size hw).trans (y.tail_size hu).symm) v a b
  change rk ((y.L.winAt v a b).map _).range = _
  rw [y.reach_win v r hu off hab,k,sz]

lemma arm_win_iso (r : Rise U.w W.w i) (hu : f.f.mass ≤ U.w) (hw : f.f.mass ≤ W.w)
    (off : i v.p = 0) (hab : a ≤ b) :
    ((y.L.winAt v a b).map (y.arm f f U W i)).IsIso :=
  AR.iso_span_monic (y.L.span_eq_win ((y.tail_size hu).trans (y.tail_size hw).symm) v a b)
    (y.arm_win v le_rfl r hu hw off hab)

open Filter

/-- Asymptotic kernel on a leg. -/
lemma arm_loss (h : Hop U.w W.w i) (hw : f.f.mass ≤ W.w) :
    ∀ᶠ b in atTop,
      rk (((y.L.winAt v 0 b).map (y.arm f f U W i)).ker)
        = y.m.r K * f.f.moment * i v.p := by
  filter_upwards [y.damage v h hw] with b hb
  have r : Rise U.w W.w i := ⟨h.nn, by linarith [h.sub_degree]⟩
  let F := y.L.winAt v 0 b
  let inc := F.map (y.inc f U)
  have h' : rk (inc.range ⊓ (F.map (y.rod U W i)).ker) = y.m.r K * f.f.moment * i v.p := by
    unfold inc F
    rw [← (y.wick f U).snug.strict.sp_range,(y.wick f U).range]
    exact hb
  rw [← ((y.wick f W).snug.win v 0 b).ker_seq, ← AF.map_seq,y.arm_inc le_rfl r,
    AF.map_seq,Mor.ker_seq]
  rw [Sb.rk_eq, Length.sb_pull, ((y.wick f U).snug.win v 0 b).ker,
    Length.sb_bot,add_zero, inf_comm]
  exact h'

end Yoke
end OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Outboard
