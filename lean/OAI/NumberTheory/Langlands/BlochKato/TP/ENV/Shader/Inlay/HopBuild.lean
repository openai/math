module

public import OAI.NumberTheory.Langlands.BlochKato.TP.ENV.Shader.Inlay.Scene.Ticket
public import OAI.NumberTheory.Langlands.BlochKato.TP.ENV.Shader.Inlay.Scene.Ethical
public import OAI.NumberTheory.Langlands.BlochKato.TP.ENV.Shader.Inlay.Via

import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Gleam.GleamCap

/-!
# Adding tickets along a frozen subdivision
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.ENV.Shader.Inlay

open Local
open scoped LiftChain
open Studio DC BKF

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K]
  {R : Type} [Ring R]
  {p : ℕ} [Fact p.Prime] {W : Warp R (Paint K)}
  {ι : Type} [Fintype ι] [DecidableEq ι]
  {V : Venue p W} {S : Shader p ι} {I J : Gap p} {w : ℤ}



def Subdiv (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (s : Finset ℝ) {δ : ℝ} (_ : 0 < δ) (P : Gap p → Prop),
    (∀ ⦃i j k : Gap p⦄, i.Join j k → P i → P j → P k) →
    (∀ I, I.width < δ → (∀ a ∈ s, ∃ k, ∀ x ∈ I.zone, ix p a x=k) → P I) →
    ∀ I, P I

private lemma freeze {I : Gap p} {a}
    (h : ∃ k, ∀ x ∈ I.zone, ix p a x = k) (x) (hx : x ∈ I.zone) :
    ix p a x = ix p a (anchor I) := by
  obtain ⟨k,hk⟩ := h
  exact (hk _ hx).trans (hk _ (belongs I)).symm

namespace Scene

variable (s : Scene p W ι)

lemma can (sub : Subdiv p) : s.Can s.up := by
  classical
  obtain ⟨u,hu,hk⟩ := via s.eligible s.g.pos
  let v := (Real.log p - (s.h - s.l))/2
  have hv : 0 < v := by
    apply half_pos (sub_pos.mpr (s.g.sash.short.trans_le _))
    exact Real.log_le_log (by norm_num) (by exact_mod_cast (Fact.out : p.Prime).two_le)
  have hm := lt_min hu hv
  apply s.can_top
  intro i j
  refine sub {s.ax,s.cx} hm (fun I => s.Can (s.gapShift I j))
    (fun _ _ _ => s.can_join_x) ?_ i
  intro I wi homI
  refine sub {s.ay,s.cy} hm (fun J => s.Can (s.gapShift I J))
    (fun _ _ _ => s.can_join_y) ?_ j
  intro J wj homJ
  by_cases no : ∀ w, ¬ Could s.l s.h I J w
  · exact s.can_unreal no
  push Not at no
  obtain ⟨w,h⟩ := no
  rw [lt_min_iff] at wi wj
  unfold v at wi wj
  have al := h.aligned (by linarith [wi.2,wj.2])
  obtain ⟨k,height,via⟩ := hk h wi.1.le wj.1.le
  exact s.gap_write al
    ⟨freeze (homI _ (by simp)), freeze (homI _ (by simp)),
      freeze (homJ _ (by simp)), freeze (homJ _ (by simp))⟩ via height

lemma build (sub : Subdiv p) :
    ∃ M : Matrix ι ι s.Map, s.S.Hop s.V s.ax s.cx s.ay s.cy M := by
  choose M h using s.can sub
  exact ⟨Matrix.of M,s.hop _ h⟩

end Scene

theorem hops (sub : Subdiv p) (good : S.Good) {g : Gleam p W (tack K)}
    (vic : g.Vicinal) : S.Hops g := by
  obtain ⟨T,hT,buy⟩ := price good
  refine ⟨T,hT,?_⟩
  intro x y e l h b ax cx ay cy d d' ne he hb elig fee
  let s : Scene p W ι :=
    { toAccount := ⟨S,ax,cx,ay,cy⟩
      V := g.venue x y e
      d := d
      d' := d'
      le := le_trans (le_add_of_nonneg_right
        (map_nonneg (timer p (tack K x)) (mul_pos hT hb).le)) fee
      good := good
      l := l
      h := h
      b := b
      g := vic.fit ne he hb
      part := fun F σ => (vic.fit ne (he.piece F σ) hb).toPairGood
      eligible := elig
      T := T
      price := buy
      pay := fee
      down := fun nm a z => (g.capOne x _ d' a).down_f nm z }
  exact s.build sub

end OAI.NumberTheory.Langlands.BlochKato.TP.ENV.Shader.Inlay
