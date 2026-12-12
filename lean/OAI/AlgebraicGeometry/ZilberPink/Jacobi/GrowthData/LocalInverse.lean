module

public import OAI.NumberTheory.Transcendence.Geo.An.Immersion
public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.GrowthData.Coordinates

/-!
# Tapping a local inverse

Picking uniquely by virtue of injectivity on a coordinate ball.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Jacobi.GrowthData

open OAI.NumberTheory.Transcendence Analytic Geo AG Set Filter _root_.Topology
open PeriodBounds.MarkedSystems

variable (H : Hall) {ι : Type}

def Picks (z : H.Pt → ι → ℂ) (x : H.Pt) (w : ι → ℂ) (y : H.Pt) : Prop :=
  z y = w ∧ ∃ r : ℝ, r ≤ 1 ∧ dist (bar H y) (bar H x) < r ∧
    InjOn z {p | dist (bar H p) (bar H x) < r}

variable {H} {z : H.Pt → ι → ℂ} {x y t : H.Pt} {w : ι → ℂ}

lemma Picks.unique (h : Picks H z x w y) (g : Picks H z x w t) : y = t := by
  obtain ⟨ey,r,-,dy,iry⟩ := h
  obtain ⟨et,s,-,dt,irt⟩ := g
  rcases le_total r s with a|a
  · exact irt (dy.trans_le a) dt (ey.trans et.symm)
  · exact iry dy (dt.trans_le a) (ey.trans et.symm)

open Classical in
def tap (z : H.Pt → ι → ℂ) (x : H.Pt) (w : ι → ℂ) : H.Pt :=
  if h : ∃ y, Picks H z x w y then h.choose else x

lemma Picks.tap_eq (h : Picks H z x w y) : tap z x w = y := by
  have ex : ∃ y, Picks H z x w y := ⟨_,h⟩
  rw [tap,dite_eq_left ex]
  exact ex.choose_spec.unique h

lemma Picks.near (h : Picks H z x w y) (hz : HolIsoAt z y) :
    HolAt (fun p : H.Pt × (ι → ℂ) => tap z p.1 p.2) (x,w) ∧
    ∀ᶠ p in 𝓝 (x,w), Picks H z p.1 p.2 (tap z p.1 p.2) := by
  obtain ⟨rfl,r,le,d,i⟩ := h
  obtain ⟨-,g,hg,e,t⟩ := hz
  have ey : g (z y) = y := e.self_of_nhds
  obtain ⟨s,a,b⟩ := exists_between d
  have c := (bar_emb H).continuous
  change HolAt g (x,z y).2 at hg
  have hc : ContinuousAt (fun p : H.Pt × (ι → ℂ) =>
      dist (bar H (g p.2)) (bar H p.1)) (x,z y) :=
    (c.continuousAt.comp (hg.continuousAt.comp continuousAt_snd)).dist
      (c.continuousAt.comp continuousAt_fst)
  have v : ∀ᶠ p in 𝓝 (x,z y), Picks H z p.1 p.2 (g p.2) := by
    filter_upwards [continuousAt_snd.eventually t,
      hc.eventually
        (gt_mem_nhds (show dist (bar H (g (z y))) (bar H x) < s by rwa [ey])),
      (c.continuousAt.comp continuousAt_fst).eventually
        (Metric.ball_mem_nhds _ (sub_pos.mpr b))] with p q dp m
    refine ⟨q,s,b.le.trans le,dp,i.mono (fun u (du : dist (bar H u) (bar H p.1) < s) => ?_)⟩
    exact (dist_triangle _ (bar H p.1) _).trans_lt (by
      have : dist (bar H p.1) (bar H x) < r-s := m
      linarith)
  exact ⟨(hg.comp regAt_snd).congr (v.mono fun _ p => p.tap_eq.symm),
    v.mono fun _ p => p.tap_eq.symm ▸ p⟩

lemma picks_self (hz : HolIsoAt z x) : Picks H z x (z x) x := by
  obtain ⟨U,m,i⟩ := hz.holImmersionAt.injOn
  rw [(bar_emb H).isEmbedding.isInducing.nhds_eq_comap] at m
  obtain ⟨_,mt,sub⟩ := m
  obtain ⟨r,a,b⟩ := Metric.mem_nhds_iff.mp mt
  exact ⟨rfl,min r 1,min_le_right ..,by rw [dist_self]; positivity,
    i.mono fun _ dp => sub (b (Metric.mem_ball.mpr (lt_of_lt_of_le dp (min_le_left ..))))⟩

variable [Fintype ι]

lemma picks_sa {k} (sz : SA k z) :
    SA k (fun p : (H.Pt × (ι → ℂ)) × H.Pt => Picks H z p.1.1 p.1.2 p.2) := by
  have := bar_sa H (k := k)
  simp only [Picks, InjOn, mem_ofPred_eq]
  sadef

lemma tap_sa {k} (sz : SA k z) :
    SA k (fun p : H.Pt × (ι → ℂ) => tap z p.1 p.2) := by
  have := picks_sa sz
  refine SA.of_iff (fun p y => Picks H z p.1 p.2 y ∨
    (¬ ∃ t, Picks H z p.1 p.2 t) ∧ p.1 = y) (by sadef) ?_
  intro p y
  constructor
  · rintro rfl
    unfold tap; split
    · exact .inl (Exists.choose_spec _)
    · exact .inr ⟨by assumption,rfl⟩
  · rintro (h|⟨h,rfl⟩)
    · exact h.tap_eq
    · rw [tap,dite_eq_right h]
