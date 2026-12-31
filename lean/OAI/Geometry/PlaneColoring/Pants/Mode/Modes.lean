module

public import OAI.Geometry.PlaneColoring.Pants.Mode.Select

@[expose] public section

noncomputable section

namespace OAI.Geometry.PlaneColoring.Pants

open Classical Set Filter _root_.Topology Metric
open scoped ComplexConjugate

namespace Mode.Case

variable (X : Case)

def point (j) := X.C.proj (X.m.site j)

variable {t u : X.P.Token} {j k : X.A.J} {L : Finset Color}

lemma out (j) : X.point j ∈ X.P.Outside :=
  (X.C.tame_tri X.tame (X.A.triple_card _) (X.m.hasColors j)).1

lemma point_dist (hj : j ∈ X.s) (hk : k ∈ X.s) :
    dist (X.point j) (X.point k) ≤ 1.001 :=
  (X.m.site_dist ((X.mem.mp hj).trans (X.mem.mp hk).symm)).trans
    (by linarith [X.A.δ_small])

lemma far (hc : X.P.color t ∈ X.T) (hp : X.probe j) (h : X.resp t j = 0)
    (x) (hx : X.P.Occ t x) : 0.999 ≤ dist (X.point j) x := by
  by_contra! l
  apply one_ne_zero ((X.resp_eq hp 1 ?_).symm.trans h)
  intro k hk
  obtain ⟨hs,e⟩ := Finset.mem_filter.mp hk
  unfold bit
  cases b : X.m.comp.b _ _
  · have hc' : X.P.color (X.m.rep k (X.idx k (X.P.color t))) = X.P.color t :=
      (X.m.rep_color ..).trans (X.idx_spec hs hc).symm
    have ho := (X.C.tame_tri X.tame (X.A.triple_card _) (X.m.hasColors k)).2
    have low : 1 - X.A.δ ≤ dist (X.point k) x :=
      X.m.comp.occ_bound hc' b (ho _ (X.m.rep_mem ..)) hx
    have ll : dist (X.point k) (X.point j) < X.A.δ := X.m.cluster_dist e
    exfalso
    linarith [dist_triangle (X.point k) (X.point j) x,X.A.δ_small]
  · rfl

lemma near (hn : X.resp t ≠ 0) (x) (hx : X.P.Pos t x) :
    ∃ k ∈ X.s, dist (X.point k) x ≤ 1.001 := by
  by_contra! no
  apply hn
  funext j
  apply Finset.sum_eq_zero
  intro k hk
  unfold bit
  cases b : X.m.comp.b _ _
  · rfl
  · exact (not_le.mpr (no k (Finset.mem_filter.mp hk).1)
      ((X.m.comp.pos_bound b (X.C.position (X.m.rep_mem ..)) hx).trans
        (by linarith [X.A.δ_small]))).elim

namespace Pick

variable {X} (p : X.Pick)

/-- Mode in some color. Both the factoring requirement (on *all*
probes) and the two zero coordinates (at select probes) are important. -/
def InMode (f) :=
  ∃ a ∈ X.T, X.Factors f a ∧ ∀ c : X.T, a ≠ c → f (p.select c) = 0

lemma switch (h : p.InMode (X.resp t)) (ha : X.P.AA t u L)
    (hc : X.P.color t ∈ X.T) (c : X.T) (ne : X.P.color t ≠ c) :
    X.resp t (p.select c) = 0 ∧ X.resp u (p.select c) = 0 := by
  have ht : X.resp t (p.select c) = 0 := by
    obtain ⟨a,ha',fa,hz⟩ := h
    by_cases e : a=c
    · subst a
      have hd : X.Double (X.resp t) :=
        ⟨_,hc,_,ha',ne,X.factors_aa ha hc,fa⟩
      rw [p.const hd c ⟨_,hc⟩]
      exact hz _ ne.symm
    · exact hz c e
  refine ⟨ht,?_⟩
  rw [← ht, X.resp_aa ha hc (p.probe c),
    X.resp_aa (X.P.aa_symm ha) (X.P.aa_color ha ▸ hc) (p.probe c),
    p.good c (Finset.mem_erase.mpr ⟨ne,hc⟩) ha]

lemma preserves (h : p.InMode (X.resp t)) (he : X.P.Edge t u)
    (ht : X.P.color t ∈ X.T) (hu : X.P.color u ∈ X.T) :
    p.InMode (X.resp u) := by
  by_cases e : X.P.color t = X.P.color u
  · obtain ⟨_,ha⟩ := X.P.edge_aa he e
    exact ⟨_,hu,X.factors_aa (X.P.aa_symm ha) hu,
      fun c ne => (p.switch h ha ht c (by rwa [e])).2⟩
  · rwa [← X.resp_edge he ht hu e]

def trap := {t | X.P.color t ∈ X.T ∧ ¬ p.InMode (X.resp t)}

lemma nonzero (h : t ∈ p.trap) : X.resp t ≠ 0 := by
  intro e
  apply h.2
  rw [e]
  exact ⟨_,h.1,fun _ _ _ _ _ => rfl,fun _ _ => rfl⟩

lemma pocket : X.P.IsPocket X.T p.trap := by
  refine ⟨fun _ h => h.1, ?_, ?_, ?_⟩
  · have lc : IsLocallyConstant (fun t => t ∈ p.trap) := by
      refine (IsLocallyConstant.iff_eventually_eq _).mpr fun t => ?_
      filter_upwards [X.P.lc_color.eventually_eq t,X.m.comp.lc.eventually_eq t]
        with u hc hb
      simp only [trap,mem_ofPred_eq,hc,X.resp_congr hc hb]
    exact ⟨⟨lc {x | ¬x}⟩, lc {x | x}⟩
  · intro t u x y ht hu hx hy
    obtain ⟨j,hj,lj⟩ := X.near (p.nonzero ht) x hx
    obtain ⟨k,hk,lk⟩ := X.near (p.nonzero hu) y hy
    rw [dist_comm] at lj
    linarith [X.point_dist hj hk, dist_triangle x (X.point j) y,
      dist_triangle (X.point j) (X.point k) y]
  · exact fun _ _ he ht hu =>
      ⟨hu, fun h => ht.2 (p.preserves h (X.P.edge_symm he) hu ht.1)⟩

lemma apart (y) (hy : X.P.Dangerous X.T y) :
    ∃ a, ∀ c : X.T, a ≠ c.val → 0.72 < dist y (X.point (p.select c)) := by
  obtain ⟨t,hc,pos,out⟩ := hy
  have mode : p.InMode (X.resp t) := by
    by_contra h
    exact out _ p.pocket ⟨hc,h⟩
  by_cases ho : X.P.Occ t y
  · obtain ⟨a,-,-,hz⟩ := mode
    refine ⟨a, fun c ne => ?_⟩
    rw [dist_comm]
    exact lt_of_lt_of_le (by norm_num) (X.far hc (p.probe c) (hz c ne) y ho)
  · obtain ⟨u,_,ha,h⟩ := X.P.tame_spindle X.tame pos ho
    refine ⟨X.P.color t, fun c ne => ?_⟩
    obtain ⟨et,eu⟩ := p.switch mode ha hc c ne
    rw [dist_comm]
    exact h _ (X.out _) (X.far hc (p.probe c) et)
      (X.far (X.P.aa_color ha ▸ hc) (p.probe c) eu)

end Pick
end Mode.Case
end OAI.Geometry.PlaneColoring.Pants
