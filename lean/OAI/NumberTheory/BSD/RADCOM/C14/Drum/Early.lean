module
public import OAI.NumberTheory.BSD.RADCOM.C14.Drum.Plays

/-! The early screen of a coherent flag. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C14.Drum
open Sheet Coh OAI.NumberTheory.HeckeWeil.AR Filter

variable {W : Coh} [W.Here] (D : Drum W)

/-- Early tape language for a nonnegative coherent flag. -/
def early (F : ℝ → Thread W) : Strip W :=
  (jumps F).sup fun s => D.spot (F s) s

structure Bright (F : ℝ → Thread W) : Prop extends D.Song F where
  nn : F 0 = D.full

attribute [wt_fwd] Bright.toSong

theorem len_sup_desc {C : Sheet} [C.Length] (F : ℝ → C.Cut) (m : ℝ → ℝ) (s : Finset ℝ)
    (h : ∀ i ∈ s, ∀ Y, (∀ j ∈ s, i < j → F j ≤ Y) → gap (F i) Y ≤ m i) :
    len (s.sup F) ≤ ∑ i ∈ s, m i := by
  induction s using Finset.induction_on_min with
  | empty => simp
  | insert i s l ih =>
    rw [Finset.sup_insert, Finset.sum_insert (fun hi => lt_irrefl i (l i hi))]
    have ih' : len (s.sup F) ≤ ∑ i ∈ s, m i := by
      apply ih
      intro j hj Y hy
      apply h j (Finset.mem_insert_of_mem hj)
      intro k hk hjk
      exact hy k ((Finset.mem_insert.mp hk).resolve_left ((l j hj).trans hjk).ne') hjk
    refine le_trans ?_ (add_le_add le_rfl ih')
    rw [← sub_le_iff_le_add, ← gap_eq_sup]
    exact h i (Finset.mem_insert_self ..) _ fun j hj hij =>
      Finset.le_sup ((Finset.mem_insert.mp hj).resolve_left hij.ne')

namespace Bright
variable {D} (h : D.Good) {F G : ℝ → Thread W} (f : D.Bright F)
variable {c N s u w : ℝ}
include f

theorem bumped (hc : 0 ≤ c) : D.Bright (bump F c) :=
  ⟨f.toSong.bumped c, f.floor f.nn (sub_le_self 0 hc)⟩

theorem nonneg (hs : s ∈ jumps F) : 0 ≤ s :=
  f.jump_lower f.nn hs

theorem horizon : ∃ N, 0 ≤ N ∧ Ceil F N :=
  ((eventually_ge_atTop 0).and f.eventually_ceil).exists

variable [BackAPI] [Reception]
include h

theorem spot_le (hs : 0 ≤ s) : D.spot (F s) s ≤ D.early F := by
  by_cases e : F s = ⊥
  · rw [e, h.spot_bot]
    exact bot_le
  obtain ⟨t,ht,l,r⟩ := f.pick e
  exact (h.spot_mono (f.stable t) r.le hs l).trans
    (Finset.le_sup (f := fun t => D.spot (F t) t) ht)

theorem early_mono (g : D.Bright G) (l : F ≤ G) :
    D.early F ≤ D.early G :=
  Finset.sup_le fun s hs =>
    (h.spot_mono (g.stable s) (l s) (f.nonneg hs) le_rfl).trans
      (g.spot_le h (f.nonneg hs))

variable [BackLocal]

theorem screen (hn : Ceil F N) : D.Screen (D.early F) N :=
  h.screen_join _ _ fun s hs =>
    (h.screen_spot (f.stable s) (f.nonneg hs)).mono (f.jump_upper hn hs)

theorem tree : D.tape.Tree (D.early F) := by
  obtain ⟨_,_,hn⟩ := f.horizon
  exact (f.screen h hn).tree

theorem free (w) : W.Free (D.T w) (D.early F w) := by
  obtain ⟨_,_,hn⟩ := f.horizon
  exact (f.screen h hn).free w

theorem receives (B w) (hs : 0 ≤ s) :
    D.Receives B (F s B) w s (D.early F w) :=
  fun d hd => (h.receives_spot _ _ _ _ d hd).trans
    ((W.extended D.p).bar_mono hd (f.free h w).toBHost (f.spot_le h hs w))

theorem map_le {A : W.C.Ob} {Y} (y : W.Free A Y)
    {g : W.C.Back.Arr} (hg : g :ₒ (D.T w).back ⟶ A.back)
    (l : ∀ B d s, 0 ≤ d → 0 ≤ s →
      (D.v.bredArr d g).map (D.arrival d B (F s B) w s) ≤ D.v.bar d A Y) :
    (W.Harr g).map (D.early F w) ≤ Y := by
  rw [early, Finset.sup_apply, Arr.map_finset_sup]
  exact Finset.sup_le fun s hs => h.map_spot_le y hg fun B d hd => l B d s hd (f.nonneg hs)

variable [DrumAPI] [FiniteSurvival] [Reel.Entropy]

theorem hit (hn : 0 ≤ N) (hc : Ceil F N) : D.Hit F (D.early F) N where
  toScreen := f.screen h hc
  toChord := f.toChord
  nn := f.nn
  nonneg := hn
  receives B w s := f.receives h B w
  upper := by
    rw [mean, f.pay_jumps, Finset.mul_sum, early, Finset.sup_apply]
    apply len_sup_desc
    intro s hs Y hy
    have hlo := f.nonneg hs
    have hhi := f.jump_upper hc hs
    rw [gap_eq, (f.coherent s).len_spot h hlo hhi, mul_sub s, mul_sub,
      ← (f.coherent_after s).len_spot h hlo hhi]
    refine sub_le_sub_left (len_mono (le_inf ?_ ?_)) _
    · exact h.spot_mono (f.stable s) (f.after_le s) hlo le_rfl N
    · obtain ⟨u,hu,e⟩ := f.step.exists_after s
      rw [← e]
      by_cases e0 : F u = ⊥
      · rw [e0, h.spot_bot]
        exact bot_le
      obtain ⟨t,ht,l,r⟩ := f.pick e0
      exact (h.spot_mono (f.stable t) r.le hlo (hu.le.trans l) N).trans
        (hy t ht (hu.trans_le l))

theorem len_early (hw : 0 ≤ w) (hc : Ceil F w) :
    len (D.early F w) = D.ρ * D.mean F :=
  (f.hit h hw hc).total_eq h

theorem eventually_len : ∀ᶠ w in atTop, len (D.early F w) = D.ρ * D.mean F :=
  ((eventually_ge_atTop 0).and f.eventually_ceil).mono fun _ hw => f.len_early h hw.1 hw.2

theorem sharp (B) : D.tape.Sharp (D.early F) (D.ink B) B.mass := by
  obtain ⟨_,hn,hc⟩ := f.horizon
  exact (f.hit h hn hc).sharp h _

/-- Shifting scores prepends a free block. -/
theorem early_bump (hc : 0 ≤ c) (hw : 0 ≤ w) :
    D.early (bump F c) (w+c) = (D.tape.suf (w+c) w).comap (D.early F w) := by
  have g := f.bumped hc
  have lw : w ≤ w+c := le_add_of_nonneg_right hc
  have l (u) : D.early (bump F c) (u+c) ≤
      (D.tape.suf (u+c) u).comap (D.early F u) := by
    rw [early, Finset.sup_apply]
    apply Finset.sup_le
    intro s hs
    have t := sub_nonneg.mpr (g.jump_lower (a := c)
      (by rw [bump, sub_self, f.nn]) hs)
    rwₒ [← Arr.map_le_iff_le_comap]
    exact (h.suf_spot (g.stable s) (le_add_of_nonneg_right hc) (g.nonneg hs) t
      (by linarith)).trans (f.spot_le h t u)
  -- At large width ranks differ by ρc; too-small width use the last
  -- freedom inequality pointing in the appropriate direction.
  apply eq_of_len (l w)
  obtain ⟨u,hu,hc'⟩ := ((eventually_ge_atTop w).and f.eventually_ceil).exists
  have h1 := f.len_early h (hw.trans hu) hc'
  have h2 := g.len_early h (add_nonneg (hw.trans hu) hc) (hc'.bump c)
  rw [h.mean_bump f.toLadder] at h2
  have hd := sub_nonneg.mpr hu
  have hd' := sub_le_self u hw
  have hd'' : u ≤ u+c := le_add_of_nonneg_right hc
  have bound := len_mono (Reel.last_mono (R := D.tape) (u-w) (u+c) (l u))
  rw [h.tape.last_suf_comap hd hd' hd'',
    (g.tree h).len_last h.tape hd (hd'.trans hd''), (f.tree h).len_last h.tape hd hd',
    show u+c-(u-w) = w+c by ring, sub_sub_cancel, h1, h2] at bound
  have e := h.tape.suf_epi hw lw
  have rk := (D.tape.suf (w+c) w).len_add_ker
  rw [e.len_eq, h.tape.src_suf, h.tape.tgt_suf, tape_obj, tape_obj, W.rk_H, W.rk_H,
    h.rank_T hw, h.rank_T (hw.trans lw)] at rk
  rw [Arr.len_comap, e.im, h.tape.tgt_suf, ← Reel.full_eq,
    inf_eq_right.mpr ((f.tree h).bound hw)]
  linarith

theorem early_full (hw : 0 ≤ w) (low : F w = D.full) :
    D.early F w = D.tape.full w := by
  apply eq_of_len ((f.tree h).bound hw)
  have l := f.spot_le h hw w
  rw [low] at l
  apply le_trans _ (len_mono l)
  rw [h.calibrated.len_full hw, h.coherent_full.len_spot h hw le_rfl, mul_one]
  exact le_rfl

theorem last_bump (hc : 0 ≤ c) {d} (hd : 0 ≤ d) (hw : d ≤ w) :
    D.tape.last d (w+c) (D.early (bump F c) (w+c)) =
      D.tape.last d w (D.early F w) := by
  rw [f.early_bump h hc (hd.trans hw), h.tape.last_suf_comap hd hw (le_add_of_nonneg_right hc)]

end Bright
end OAI.NumberTheory.BSD.RADCOM.C14.Drum
