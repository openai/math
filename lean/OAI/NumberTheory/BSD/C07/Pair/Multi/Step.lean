module
public import OAI.NumberTheory.BSD.C07.Pair.Multi.Pack
import OAI.NumberTheory.RankCircuits.Cash

@[expose] public section
noncomputable section
open OAI.NumberTheory.HeckeWeil.AR Set MeasureTheory Filter
open scoped Topology
namespace OAI.NumberTheory.BSD.C07.Multi

variable {L : Type*} [RankLat L] {G : Type*}

section

variable (p : Coupling L G) (a : Age L)

/-- Single-pair cuts that must commute with the other-axes rectangle. -/
inductive Atom : L → Prop
  | pkt (g : G) (d : ℝ) : Atom (p.v.pkt g d)
  | gen (u : ℝ) (g : G) (b c : ℝ) : Atom (a.boxlet u ⊓ p.rect g b c)

/-- Admissible rectangle `S` on other axes leaving budget `t`. -/
structure Adm (r l e : ℝ) (Z : ℝ → L) (t : ℝ) (S : L) : Prop where
  bound : t ≤ e
  stable : p.Stable S
  pulls : PullsOn S (Atom p a)
  le {u q : ℝ} (hu : u ∈ Icc 0 r) (h : l * u + q ≤ t) :
    a.boxlet u ⊓ S ≤ Z q

/-- Setup for a step. -/
structure Step (ν r l e : ℝ) (Z : ℝ → L) : Prop where
  r_mem : r ∈ Icc 0 a.height
  pos : 0 < l
  slope : ν ≤ l
  vh : p.v.Comm p.h
  stable (u : ℝ) : p.Stable (a.boxlet u)
  good : p.DiagGood a ν
  tail : Tail p Z
  gen (q : ℝ) (x : L)
    (h : ∀ t S, Adm p a r l e Z t S →
      ∀ u ∈ Icc 0 r, l * u + q ≤ t → a.boxlet u ⊓ S ≤ x) : Z q ≤ x

end

variable {p : Coupling L G} {a : Age L} {ν r l e : ℝ} {Z : ℝ → L}

section Clip

/-- Age with available budget. -/
def cap (r l e : ℝ) : ℝ := min r (max (e/l) 0)

lemma cap_mem (hr : 0 ≤ r) : cap r l e ∈ Icc 0 r :=
  ⟨le_min hr (le_max_right ..), min_le_left ..⟩

lemma cap_spec (hl : 0 < l) :
    cap r l e ≤ 0 ∨ l * cap r l e ≤ e := by
  rcases le_total (e/l) 0 with h|h
  · exact Or.inl ((min_le_right ..).trans (max_le h le_rfl))
  · right
    rw [mul_comm, ← le_div_iff₀ hl]
    exact (min_le_right ..).trans (max_le le_rfl h)

lemma le_cap (hl : 0 < l) {u : ℝ} (hu : u ≤ r) (h : l * u ≤ e) :
    u ≤ cap r l e :=
  le_min hu (le_max_of_le_left ((le_div_iff₀ hl).mpr (by rwa [mul_comm])))

/-- Age-only tail with budget `t`. -/
def clip (a : Age L) (r l t q : ℝ) : L := a.boxlet (cap r l (t-q))

end Clip

namespace Trim

structure Allowed (w : Trim p) (e : ℝ) : Prop where
  main : e ≤ harm p.v.width p.h.width
  cases : w.d = 0 ∨ e ≤ harm p.v.width p.h.width / 4

lemma Allowed.radius {w : Trim p} (h : w.Allowed e) : e ≤ w.radius := by
  rcases h.cases with h0|h4
  · simpa [Trim.radius, h0] using h.main
  apply le_trans _ (min_half_le_harm w.pos p.h.pos)
  cash [harm_le_left p.v.pos p.h.pos, harm_le_right p.v.pos p.h.pos, p.h.pos, w.small, w.nonneg]

lemma Allowed.mono {w : Trim p} (h : w.Allowed e) {t : ℝ} (ht : t ≤ e) :
    w.Allowed t :=
  ⟨ht.trans h.main, h.cases.imp_right (fun hu => ht.trans hu)⟩

end Trim

namespace Step

variable (h : Step p a ν r l e Z)
include h

section Clip

lemma tail_clip (t : ℝ) : Tail p (clip a r l t) := by
  refine ⟨?_, fun _ => h.stable _⟩
  intro x y hxy
  apply a.mono
  unfold cap
  have := h.pos
  gcongr

lemma shell_clip (t : ℝ) :
    shell p (clip a r l t) = p.diag a r l t := by
  apply le_antisymm
  · refine shell_le fun g b hb c hc => ?_
    rcases cap_spec (r := r) (e := t - (b+c)) h.pos with h0|hle
    · rw [clip, a.boxlet_of_nonpos h0, inf_bot_eq]
      exact bot_le
    rw [inf_comm]
    exact p.rect_le_diag a g (cap_mem h.r_mem.1).1 (cap_mem h.r_mem.1).2 hb hc (by cash)
  · refine Coupling.diag_le fun g u _ hur b hb c hc he => ?_
    rw [inf_comm]
    apply le_trans _ (le_shell g hb hc)
    exact inf_le_inf le_rfl (a.mono (le_cap h.pos hur (by cash)))

lemma integral_clip (t R : ℝ) (ht : t ≤ R) :
    (∫ q in 0..R, len (clip a r l t q)) =
      (total L / a.height) * primitive l t r := by
  calc
    _ = ∫ q in 0..R, (total L / a.height) * cap r l (t-q) := by
      refine intervalIntegral.integral_congr fun q _ => ?_
      obtain ⟨h₀,h₁⟩ := cap_mem (l := l) (e := t-q) h.r_mem.1
      rw [clip, a.law_of_le h₀ (h₁.trans h.r_mem.2)]
      ring
    _ = _ := by
      simp only [intervalIntegral.integral_const_mul, cap]
      rw [integral_clipped t l r R h.pos h.r_mem.1 ht]
      rfl

/-- Single-pair case is sharp (input). -/
lemma sharp_clip (w : Trim p) {t : ℝ} (ht : w.Allowed t) :
    gap (p.diag a r l t) w.Y = w.score (clip a r l t) := by
  have hm : len (p.diag a r l t ⊓ w.Y) =
      total L * w.d * primitive l t r / (a.height * p.v.width * p.h.width) := by
    rcases ht.cases with h0|h4
    · simp [Trim.Y, h0]
    exact h.good.len_inf_vert h.r_mem.1 h.r_mem.2 h.slope h4 w.g w.nonneg w.small
  rw [gap_eq, hm, h.good.len_diag h.r_mem.1 h.r_mem.2 h.slope ht.main,
    Trim.score, h.integral_clip _ _ ht.radius, Trim.weight, Trim.scale]
  unfold harm
  rw [div_mul_eq_div_div, div_div_eq_mul_div]
  ring

end Clip

lemma clip_inf_le {t : ℝ} {S : L} (hS : Adm p a r l e Z t S) (q : ℝ) :
    clip a r l t q ⊓ S ≤ Z q := by
  rcases cap_spec (r := r) (e := t-q) h.pos with h0|hle
  · rw [clip, a.boxlet_of_nonpos h0, bot_inf_eq]
    exact bot_le
  exact hS.le (cap_mem h.r_mem.1) (by cash)

variable [Infinite G]

lemma rect_bound (g : G) (b c q : ℝ) {x : L}
    (hh : ∀ t S, Adm p a r l e Z t S →
      ∀ u ∈ Icc 0 r, l * u + q ≤ t → S ⊓ (a.boxlet u ⊓ p.rect g b c) ≤ x) :
    p.rect g b c ⊓ Z q ≤ x := by
  refine (p.pulls_rect h.vh g b c).apply fun y hy => h.gen q y ?_
  intro t S hS u hu hb
  apply hy _ ((h.stable u).inf hS.stable)
  rw [inf_comm, inf_comm _ S, inf_assoc]
  exact hh t S hS u hu hb

lemma shell_bound {x : L} (hh : ∀ t S, Adm p a r l e Z t S → S ⊓ p.diag a r l t ≤ x) :
    shell p Z ≤ x :=
  shell_le fun g b hb c hc =>
    h.rect_bound g b c _ fun t S hS u hu hq =>
      (inf_le_inf le_rfl (p.rect_le_diag a g hu.1 hu.2 hb hc (by cash : l*u+b+c ≤ t))).trans
        (hh t S hS)

lemma transport_pack (w : Trim p) {t : ℝ} {S : L} (hS : Adm p a r l e Z t S) (n : ℕ) :
    S ⊓ (w.pack (clip a r l t) n ⊔ w.Y) ≤ w.pack Z n ⊔ w.Y := by
  refine hS.pulls.apply fun y hy =>
    sup_le (w.pack_le ?_) (hy _ (.pkt w.g w.d) (inf_le_right.trans le_sup_right))
  intro g hg c hc
  rw [inf_comm]
  apply hy _ (.gen _ g _ c)
  apply le_trans _ le_sup_left
  apply le_trans _ (w.le_pack hg hc)
  exact le_inf (inf_le_right.trans inf_le_right)
    ((le_inf (inf_le_right.trans inf_le_left) inf_le_left).trans (h.clip_inf_le hS _))

lemma covered_gen (w : Trim p) (he : w.Allowed e) {t : ℝ} {S : L}
    (hS : Adm p a r l e Z t S) :
    Covered atTop (fun n => w.pack Z n ⊔ w.Y) (S ⊓ p.diag a r l t) := by
  have h0 := w.eq_iff h.vh h.good (h.tail_clip t)
  rw [h.shell_clip] at h0
  refine (h0.mp (h.sharp_clip w (he.mono hS.bound))).of_compare (.of_forall fun n => ?_)
  exact (gap_anti_right _ (h.transport_pack w hS n)).trans (gap_inf_left_le ..)

/-- Sharpness, by asymptotic coverage. -/
lemma sharp (w : Trim p) (he : w.Allowed e) :
    gap (shell p Z) w.Y = w.score Z := by
  apply (w.eq_iff h.vh h.good h.tail).mpr
  obtain ⟨x,hx⟩ := Covered.principal atTop (fun n => w.pack Z n ⊔ w.Y)
  exact (hx _).mpr (h.shell_bound fun _ _ hS => (hx _).mp (h.covered_gen w he hS))

/-- Triple distributivity in the drop rule. -/
lemma cross (he : e ≤ harm p.v.width p.h.width / 4)
    (g : G) {d : ℝ} (hd : d ∈ Icc 0 (p.v.width / 4))
    {U : L} (hU : p.Stable U) :
    (shell p Z ⊔ p.v.pkt g d) ⊓ (shell p Z ⊔ U) =
      shell p Z ⊔ (p.v.pkt g d ⊓ U) := by
  let w : Trim p := ⟨g, d, hd.1, hd.2⟩
  have he' : w.Allowed e := ⟨by cash [harm_pos p.v.pos p.h.pos], Or.inr he⟩
  exact (w.saturation h.vh h.good h.tail (h.sharp w he') hU).2

/-- Length and generation after meeting any jointly stable cut. -/
lemma law (he : e ≤ harm p.v.width p.h.width)
    {U : L} (hU : p.Stable U) :
    len (shell p Z ⊓ U) =
      (∫ q in 0..harm p.v.width p.h.width, len (Z q ⊓ U)) /
        harm p.v.width p.h.width ∧
      shell p Z ⊓ U = shell p (fun q => Z q ⊓ U) := by
  obtain ⟨g⟩ := (inferInstance : Nonempty G)
  let w : Trim p := ⟨g, 0, le_rfl, by cash [p.v.pos]⟩
  have he' : w.Allowed e := ⟨he, Or.inl rfl⟩
  have hg (x : L) : gap x w.Y = len x := by simp [gap_eq, Trim.Y, w]
  have hs := (w.saturation h.vh h.good h.tail (h.sharp w he') hU).1
  rw [hg] at hs
  constructor
  · rw [hs, Trim.score, Trim.weight, Trim.scale, Trim.radius,
      show w.d = 0 from rfl, sub_zero]
    rw [harm, div_div_eq_mul_div]
    ring
  · symm
    apply eq_of_len (shell_inf_le U)
    rw [hs, ← hg]
    exact w.lower h.vh h.good (h.tail.inf hU)

/-- Grid containment on the first pair. -/
lemma grid (he : e ≤ harm p.v.width p.h.width / 4)
    (s : Finset G) {d : ℝ} (hd : 0 ≤ d) (hd' : d ≤ harm p.v.width p.h.width / 4)
    (hs : p.v.width + p.h.width ≤ s.card * d)
    {x : L} (hx : ∀ g ∈ s, ∀ q : ℝ, 0 ≤ q → p.rect g d (q+d) ⊓ Z q ≤ x) :
    shell p Z ≤ x := by
  refine h.shell_bound fun t S hS => hS.pulls.apply fun y hy => ?_
  apply (h.good.grid h.r_mem.1 h.r_mem.2 h.slope (hS.bound.trans he) s hd hd' hs).trans
  refine iSup₂_le fun g hg => iSup₂_le fun u hu => iSup₂_le fun hur ht =>
    hy _ (.gen u g d _) ?_
  apply le_trans _ (hx g hg (t-l*u) (sub_nonneg.mpr ht))
  exact le_inf (inf_le_right.trans inf_le_right)
    ((le_inf (inf_le_right.trans inf_le_left) inf_le_left).trans (hS.le ⟨hu,hur⟩ (by cash)))

/-- Projected packet shift on the first pair. -/
lemma shiftY (he : e ≤ harm p.v.width p.h.width / 4)
    (g : G) {b c d : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : d ∈ Icc 0 (p.v.width / 4)) :
    p.rect g b c ⊓ Z (b+c-d) ≤ shell p Z ⊔ p.v.pkt g d := by
  refine h.rect_bound g b c _ fun t S hS u hu ht => hS.pulls.apply fun y hy => ?_
  apply (p.rect_le_tri a g hu.1 hu.2 hb hc (by cash : l*u+b+c ≤ t+d)).trans
  apply (h.good.replace_vert h.r_mem.1 h.r_mem.2 h.slope (hS.bound.trans he)
    g hd.1 hd.2).trans
  refine sup_le (Coupling.diag_le ?_) (hy _ (.pkt g d) (inf_le_right.trans le_sup_right))
  intro i v hv hvr f hf k hk hcost
  apply hy _ (.gen v i f k)
  apply le_trans _ le_sup_left
  apply le_trans _ (le_shell i hf hk)
  exact le_inf (inf_le_right.trans inf_le_right)
    ((le_inf (inf_le_right.trans inf_le_left) inf_le_left).trans (hS.le ⟨hv,hvr⟩ (by cash)))

end Step
end OAI.NumberTheory.BSD.C07.Multi
