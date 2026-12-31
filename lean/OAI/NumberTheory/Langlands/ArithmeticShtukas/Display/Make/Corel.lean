module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Display.Make.Prep
import Mathlib.Tactic.LinearCombination

/-!
# Replacing a formula with a small-slack one via KMinus

A formula is membership of the bottom output in a polynomial image, so we
can just change that image and pull. Then, via KPlus, prepare such formulas.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Display.Make

open scoped Ac
open Cloud Wires

open Filter bip

variable {B : Cloud} {D : DiskChart}

variable [B.Central] {P : Pod B D} {a : Band D}
variable {X Y Z : B.N} {d ε : ℝ}

namespace Form

variable (g : Form P X d)

private def step (p : Form P (bip g.V X) g.w) : Form P X d :=
  (p.pull (.neu inr)).strip g.width

private lemma spot_charge (z : D.Pt) :
    g.spot z = (B.W.up g.width X).pull
      (((B.W.eval g.w).map (@inr _ g.V X)).pull ((pt P z).co g.w g.charges).range) := by
  ext x
  rw [spot, val, Mor.mem_push, Mor.mem_pull, Mor.mem_pull, Mor.mem_range]
  have pair (u : El (B.W.eval g.w g.U)) :
      (pt P z).co g.w g.charges u =
        (B.W.eval g.w).map (@inr _ g.V X) (B.W.up g.width X x) ↔
      u ∈ g.joint (pt P z) ∧ g.out (pt P z) u = x := by
    have hpair (v) : (B.W.eval g.w).pair (X := g.V) (Y := X) 0 v =
        (B.W.eval g.w).map (@inr _ g.V X) v := by simp [AF.pair]
    erw [charges, Reading.co_pair, bottom_co, Mor.seq_apply,
      ← hpair, AF.pair_inj,
      Function.Injective.eq_iff (B.W.up_monic g.width X)]
    exact Iff.rfl
  exact (exists_congr pair).symm

lemma replace (km : KMinus P a) (e : 0 < ε) :
    ∃ f : Form P X d, Slack a f ε ∧
      ∀ᶠ z in a.g.f, dist (f.spot z) (g.spot z) ≤ ε := by
  obtain ⟨p,hp,k⟩ := km g.charges g.w g.pos ε e
  refine ⟨g.step p, fun z y => ?_, ?_⟩
  · dsimp only [step]
    simp only [bill_strip, bill_pull]
    linear_combination hp z y
  · filter_upwards [k] with z hz
    rw [g.spot_charge, spot, step, val_strip, val_pull, Reading.co_neu]
    exact ((B.W.up g.width X).dist_pull_le ..).trans
      ((((B.W.eval g.w).map (@inr _ g.V X)).dist_pull_le ..).trans hz)

end Form

section Down

variable {e : ℝ} (h : d ≤ e)
variable (proj : Mor (B.W.eval e Z) (B.W.eval e X))
variable (proj' : Mor (B.W.eval d Y) (B.W.eval d X))
variable (f : Mor (B.W.eval e Z) (B.W.eval d Y))

lemma Almost.descend (sq : f ≫ₐ proj' = proj ≫ₐ B.W.down h X)
    (p) (k : Almost proj p ε) :
    Almost proj' (f.push p) (2 * ε) := by
  let m := proj.push p
  constructor
  · rw [← Mor.seq_push, sq, Mor.seq_push]
    have dwn := (B.W.down h X).gap_push ⊤ m
    rw [Mor.push_top, (B.W.down_epic h X).range] at dwn
    exact dwn.trans (k.dom.trans (by linarith [(gap_nonneg _ _).trans k.dom]))
  let q := (tau d _).push p
  have le : q ≤ p ⊓ f.ker := by
    refine le_inf ?_ ?_
    · dsimp [q]
      rw [← p.range_incl, ← Mor.range_seq, ← tau_nat]
      exact Mor.range_seq_le _ _
    · refine (Mor.push_le_range ..).trans ?_
      rw [Mor.range_le_ker_iff, tau_nat, ← Mor.range_le_ker_iff, tau_ker,
        Depths.killed_iff.mp (B.W.killed_eval d Y)]
      exact le_top
  have full := rk_push_add (B.W.down h X) ⊤
  rw [Mor.push_top, (B.W.down_epic h X).range, Sb.rk_top, top_inf_eq,
    down_ker, ← tau_range, ← Mor.push_top, Sb.rk_top] at full
  have miss : rk ((tau d (B.W.eval e X)).push ⊤) - rk (proj.push q) ≤ ε := by
    dsimp [q]
    rw [← Mor.seq_push, tau_nat, Mor.seq_push]
    exact (delta ..).trans (((tau d _).gap_push ⊤ m).trans k.dom)
  linear_combination rk_push_add f p + k.total + rk_mono le + rk_push_le proj q +
    miss - full

end Down

section

variable {C : Ac} [Abel C] [Measured C] {A R : C}

lemma loss_push (f : Mor A R) (p q : Sb A) :
    rk p - gap p q ≤ rk (f.push p) + rk (q ⊓ f.ker) := by
  rw [gap, sub_sub_cancel]
  exact (rk_push_add f (p ⊓ q)).symm.le.trans
    (add_le_add (rk_mono (f.push_mono inf_le_left)) (rk_mono (inf_le_inf_right _ inf_le_right)))

lemma Hits.adjust {p q p' q' : D.Pt → Sb A} (h : Hits a p q ε)
    {b c : ℝ} (hp : ∀ z : a.End, p' z ≤ p z ∧ rk (p z) ≤ rk (p' z) + b)
    (hq : ∀ᶠ z in a.g.f, Dist.dist (q z) (q' z) ≤ c) :
    Hits a p' q' (ε + b + c) := by
  filter_upwards [h, hq, a.ae] with z hz hqz ha
  have hpz : p' z ≤ p z ∧ rk (p z) ≤ rk (p' z) + b := hp ⟨z,ha⟩
  constructor
  · have w : gap (q z) (q' z) ≤ c := (gap_le_rdist ..).trans hqz
    refine (gap_mono_left hpz.1 _).trans ((gap_triangle _ (q z) _).trans ?_)
    linear_combination hz.1 + w + rk_mono hpz.1 + hpz.2
  · intro y
    rw [dist_comm] at hqz
    linear_combination hz.2 y + (hp y).2 + (delta_dist ..).trans hqz

end

namespace Form

variable (g : Form P X d)

private def tip (Y : B.N) : Ink P (bip Y g.U) (bip Y X) :=
  (Ink.neu fst).pair ((Ink.neu snd).seq g.R)

private def drop (f : Form P (bip Y g.U) g.w) : Form P (bip Y X) d :=
  (f.post (g.tip Y)).short g.width

section
variable (Y : B.N) (z : D.Pt)

private def via : Mor (B.W.eval g.w (bip Y g.U)) (B.W.eval d (bip Y X)) :=
  (pt P z).co g.w (g.tip Y) ≫ₐ B.W.down g.width _

private lemma via_fst :
    g.via Y z ≫ₐ (B.W.eval d).map fst =
      (B.W.eval g.w).map fst ≫ₐ B.W.down g.width Y := by
  erw [via, Mor.seq_assoc, ← down_nat]
  apply Mor.ext
  intro u
  erw [Mor.seq_apply, Mor.seq_apply, Mor.seq_apply, tip,
    Reading.co_pair, AF.fst_pair, Reading.co_neu]
  rfl

private lemma via_snd :
    g.via Y z ≫ₐ (B.W.eval d).map snd =
      (B.W.eval g.w).map snd ≫ₐ g.out (pt P z) := by
  erw [via, Mor.seq_assoc, ← down_nat]
  apply Mor.ext
  intro u
  erw [Mor.seq_apply, Mor.seq_apply, tip, Reading.co_pair, AF.snd_pair,
    Reading.co_seq, Reading.co_neu, out, Mor.seq_apply, Mor.seq_apply, Mor.seq_apply]
  rfl

end

variable (f : Form P (bip Y g.U) g.w)

private lemma spot_drop (z : D.Pt) :
    (g.drop f).spot z = (g.via Y z).push (f.spot z) := by
  rw [drop, spot, val_short, val_post, via, Mor.seq_push]
  rfl

private lemma proj_drop (z : D.Pt) :
    (g.drop f).proj.spot z = (g.out (pt P z)).push (f.proj.spot z) := by
  erw [spot_proj, spot_proj, spot_drop, ← Mor.seq_push, via_snd, Mor.seq_push]

private lemma column_drop (h : Column a f ε) :
    Column a (g.drop f) (ε + 2*(2*ε)) := by
  refine Excess.column h.flat.gross ?_
  intro z
  rw [spot_drop]
  exact Almost.descend g.width _ _ _ (g.via_fst Y z) _ (h.almost z)

private lemma fiber_rank (z : D.Pt) :
    rk (g.spot z) + rk (g.M.kernel g.w z ⊓ (g.out (pt P z)).ker) =
      rk (g.M.kernel g.w z) :=
  rk_push_add (g.out (pt P z)) _

private lemma diff_fiber (h : Slack a g ε) (z y : a.End) :
    rk (g.M.kernel g.w y ⊓ (g.out (pt P y)).ker) ≤
      rk (g.M.kernel g.w z ⊓ (g.out (pt P z)).ker) + ε := by
  change (len B.C).sb (g.fiber (pt P y)) ≤ (len B.C).sb (g.fiber (pt P z)) + ε
  linear_combination h z y + g.len_fiber (pt P y) - g.len_fiber (pt P z)

private lemma drop_size (h : Slack a g ε) (z y : a.End)
    (hk : rk (g.M.kernel g.w z) ≤ rk (f.proj.spot y) + ε)
    (hi : gap (f.proj.spot y) (g.M.kernel g.w y) ≤ ε) :
    rk (g.spot z) ≤ rk ((g.drop f).proj.spot y) + 3 * ε := by
  rw [proj_drop]
  have l : rk (f.proj.spot y) - gap (f.proj.spot y) (g.M.kernel g.w y) ≤
      rk ((g.out (pt P y)).push (f.proj.spot y)) +
        rk (g.M.kernel g.w y ⊓ (g.out (pt P y)).ker) :=
    loss_push ..
  linear_combination g.fiber_rank z + g.diff_fiber h z y + hk + hi + l

lemma tall_of_slack (kp : KPlus P a) (e : 0 < ε) (h : Slack a g ε) :
    ∃ (Y : B.N) (f : Form P (bip Y X) d), Prepares a f g (5 * ε) := by
  obtain ⟨Y,f,c,k,i⟩ := kp g.M g.w g.pos ε e
  refine ⟨Y,g.drop f,(g.column_drop f c).weaken (by linarith),?_⟩
  filter_upwards [k, a.ae] with z hz ha
  constructor
  · rw [proj_drop]
    exact ((g.out (pt P z)).gap_push _ (g.M.kernel g.w z)).trans
      (hz.1.trans (by linarith))
  · intro y
    exact (g.drop_size f h ⟨z,ha⟩ y (hz.2 y) (i y)).trans (by linarith)

lemma tall (kp : KPlus P a) (km : KMinus P a) (e : 0 < ε) :
    ∃ (Y : B.N) (f : Form P (bip Y X) d), Prepares a f g ε := by
  have dlt : 0 < ε / 6 := by positivity
  obtain ⟨s,l,k⟩ := g.replace km dlt
  obtain ⟨Y,f,p⟩ := s.tall_of_slack kp dlt l
  refine ⟨Y,f,p.col.weaken (by linarith),?_⟩
  exact (p.hits.adjust (b := 0) (fun _ => ⟨le_rfl, by simp⟩) k).weaken (by linarith)

end Form
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Display.Make
