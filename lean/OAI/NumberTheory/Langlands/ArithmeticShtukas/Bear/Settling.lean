module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear.Clasp
public import OAI.NumberTheory.Langlands.LatticeModifications.Heart.Truss
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Settles

/-! Sampling a settling cut. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear

open LatticeModifications Cuisine Tide Stereo Filter

open scoped Ac

open scoped Topology

variable {I J : Type} {U : UFrame I} {W : UFrame J} {N : J → Type} {V : ∀ j, UFrame (N j)}
variable [Serre.Available.{0}]

theorem vote_range (t : Table I) (ok : t.Ok) (p : t.Domain) :
    (t.plan.totalMap (fun i => (p i).obj) t.X (fun i => (p i).incl)).range = t.vote p := by
  have ook := t.plan.ok_monic (fun i => (p i).incl) (fun i => (p i).incl_monic) ok
  apply (t.plan.totalIso t.X ok).hom_monic.push_injective
  rw [← Mor.range_seq,t.plan.totalMap_hom _ _ ook ok, Mor.range_seq,t.push]
  rw [(t.plan.totalIso _ ook).hom_epic.range, Mor.push_top, ← t.plan.sub_range]
  exact t.plan.sub_congr _ (fun i => (p i).range_incl)

private theorem sub_agree {H : I → Heart} (x : (Heart.step U H).C)
    (p q : ∀ i, Sb (x.rep i))
    (h : Tendsto (fun i => rdist (p i) (q i)) U.f (𝓝 0)) :
    (Heart.plan U H).sub x p = (Heart.plan U H).sub x q := by
  let t : Table I := ⟨U,H,x.rep⟩
  have ok : t.Ok := t.plan.ok_rep x
  have eq := tendsto_nhds_unique (t.resonance ok p q) h
  exact (t.push ok p).symm.trans ((congrArg _ (dist_eq_zero.mp eq)).trans (t.push ok q))

variable {H : I → Heart} {π : (W.bind V).Reindex U} {X : ∀ i, (H i).C}

theorem tint_settles (T : Heart.Truss W V U H (slice π))
    (ok : (Heart.plan U H).ok X)
    {a : (mesa U H X).Result} {b : ∀ j, (island H π X j).Result}
    (h : Settles H π X a b) :
    Tint (T.clasp X ok) a b := by
  obtain ⟨p,rfl,h⟩ := h
  rw [← vote_range _ ok p]
  have ook := (Heart.plan U H).ok_monic (fun i => (p i).incl) (fun i => (p i).incl_monic) ok
  exact (tint_range T.scales.exact (T.rel _ X ook ok (fun i => (p i).incl))).trans
    (sub_agree (T.clasp X ok).obj _ b (h.congr' (by
      filter_upwards [island_ok π ok] with j o
      erw [← vote_range _ o,dist_eq_rdist]
      rfl)))

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear
