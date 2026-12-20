module
public import OAI.NumberTheory.EllipticRank.Apex.Mist.Station

@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

open Wind Set

variable {ι : Type} [Fintype ι] {A : Problem ι}

open OAI.NumberTheory.RankCircuits Spectrum
open scoped Pointwise

variable {S : Scene} {a : Chart S ι} {T : Tint}

open Filter Topology

lemma Problem.Range.into {l r : ℝ} (h : A.Range l r)
    {x y z} (e : A.edge x y z)
    {p q : Mom ι} (hx : p ∈ (A.sx x).cone) (hy : q ∈ (A.sy y).cone)
    (hz : p+q ∈ (A.sz z).cone) (pos : 0 < (p+q) none) :
    q none ∈ Icc ((p+q) none * l) ((p+q) none * r) := by
  have t := (inv_pos.mpr pos).le
  have n := h _ _ _ e _ (Sector.smul t hx) _ (Sector.smul t hy)
  rw [← smul_add] at n
  obtain ⟨a,b⟩ := n (Sector.smul t hz) (inv_mul_cancel₀ pos.ne')
  exact ⟨(le_inv_mul_iff₀ pos).mp a, (inv_mul_le_iff₀ pos).mp b⟩

lemma Tint.Good.route (g : T.Good) {d x y : ℝ}
    (hd : d ∈ Ioo 0 (T.q*T.δ))
    (r : x+y ∈ Ioo (1+10*T.q) (2-10*T.q))
    (w : d+y ∈ Icc ((d+x+(d+y))*((1-T.q)*T.δ))
      ((d+x+(d+y))*((1+T.q)*T.δ))) :
    x ∈ Ioo 1 2 ∧ y ∈ Ioo T.δ (2*T.δ) := by
  rw [mem_Ioo,mem_Ioo]
  have t := g.tiny
  have l : 1+T.q ≤ (d+x+(d+y))*(1-T.q) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (show 1+10*T.q ≤ d+x+(d+y) by cash [r.1,hd.1]) (by cash))
    cash
  have u : (d+x+(d+y))*(1+T.q) ≤ 2 := by
    refine le_trans (mul_le_mul_of_nonneg_right
      (show d+x+(d+y) ≤ 2-8*T.q by cash [r.2,hd.2]) (by cash)) ?_
    cash
  rw [← mul_assoc, ← mul_assoc _ (1+T.q)] at w
  have m := (mul_le_mul_of_nonneg_right l g.δ_pos.le).trans w.1
  have n := w.2.trans (mul_le_mul_of_nonneg_right u g.δ_pos.le)
  have ylo : T.δ < y := by linarith only [m,hd.2]
  have yhi : y < 2*T.δ := by linarith only [n,hd.1]
  exact ⟨⟨by linarith only [yhi,r.1,g.δ_le,g.δ_pos],
    by linarith only [ylo,r.2,g.δ_le,g.δ_pos]⟩,ylo,yhi⟩

namespace Beacon
open Mist

variable (B : Beacon A a)

/-- Exterior angular partition (outside sectors). -/
structure Coast where
  sea : B.F.Entry → Finset (Sector ι)
  outside : ∀ j, ∀ k ∈ sea j, Disjoint (interior k.cone) {p | B.G.CoverZ (B.point j) p}

/-- Pairs of wires contributing to probe `j`. -/
def joins (j : B.F.Entry) (i k : A.Wire) :=
  B.J.edge j (B.G.mark i) (B.G.mark k)

variable {B}

/-- Inflation works. From contributing wire halos, can reach probe window
by sums only from the assigned bands on both inputs. Exterior sectors avoid the probe
even upon inflation. -/
structure Good.Ready (g : B.Good) (C : B.Coast) (d : ℝ) : Prop where
  pos : 0 < d
  capture : ∀ j i k, B.joins j i k →
    ∀ p ∈ halo (A.color i) d, ∀ q ∈ halo (A.color k) d,
      p+q ∈ B.J.Z j → p ∈ g.area d i ∧ q ∈ g.area d k
  miss : ∀ j, ∀ k ∈ C.sea j, Disjoint (halo k d) (B.J.Z j)

namespace Good

variable (g : B.Good)
include g

lemma tube (j : B.F.Entry) (f : ℝ → Mom ι) (cf : Continuous f) (z : f 0 = 0) :
    ∀ᶠ d in 𝓝[>] 0, ∀ p ∈ closure (B.J.Z j), B.G.CoverZ (B.point j) (f d + mom ι p) := by
  apply eventually_nhdsWithin_of_eventually_nhds
  apply (g.bank.compact_out j).eventually_forall_of_forall_eventually
  intro p hp
  have lim := ((cf.comp continuous_fst).add
    ((mom ι).continuous.comp continuous_snd)).tendsto (0,p)
  refine lim (mem_interior_iff_mem_nhds.mp (show _ ∈ interior {x | B.G.CoverZ (B.point j) x} from ?_))
  change f 0 + mom ι p ∈ _
  rw [z,zero_add]
  exact (g.margin j p hp).1

/-- Routing for small inflation. After shifting both momenta by tips,
the cone share bound applies by compact containment for probe window, so output
vertical margins suffice to force both inputs inside assigned bands. -/
lemma capture_x (j) (x : A.X) (y : A.Y) (e : B.joins j (.inl x) (.inr y)) :
    ∀ᶠ d in 𝓝[>] 0, ∀ p ∈ halo (A.sx x) d, ∀ q ∈ halo (A.sy y) d,
      p+q ∈ B.J.Z j → p ∈ g.area d (.inl x) ∧ q ∈ g.area d (.inr y) := by
  rw [joins,g.edge] at e
  filter_upwards [g.tube j (fun d => tip (A.sx x) d + tip (A.sy y) d)
      (by fun_prop) (by simp),
    Ioo_mem_nhdsGT (mul_pos g.tint.q_pos g.tint.δ_pos)] with d cover hd p hp q hq hz
  obtain ⟨z,f,w⟩ := cover (p+q) (subset_closure hz)
  have edge : A.edge x y z := (g.groups x y z).mpr (by rw [f]; exact e)
  have r := (g.margin j _ (subset_closure hz)).2
  rw [map_add, add_add_add_comm] at w
  have inc := g.range.into edge (interior_subset hp) (interior_subset hq) w
  simp only [Pi.add_apply,tip_none,mom_none] at inc
  change p.fst + q.fst ∈ Ioo _ _ at r
  obtain ⟨l,u⟩ := g.tint.route hd r (inc (by cash [r.1,hd.1,g.tint.q_pos]))
  exact ⟨⟨⟨l.1,l.2.trans_le (le_of_eq (mul_one _).symm)⟩,hp⟩,u,hq⟩

lemma ready (C : B.Coast) : ∀ᶠ d in 𝓝[>] 0, g.Ready C d := by
  filter_upwards [self_mem_nhdsWithin,
    eventually_all.mpr fun j => eventually_all.mpr fun x =>
      eventually_all.mpr fun y => eventually_all.mpr (g.capture_x j x y),
    eventually_all.mpr fun j => (eventually_all_finset (C.sea j)).mpr
      fun k _ => g.tube j (tip k) (tip_continuous k) (tip_zero k)]
    with d hd capture miss
  refine ⟨hd,?_,fun j k hk => Set.disjoint_left.mpr fun p hp hz =>
    Set.disjoint_left.mp (C.outside j k hk) hp (miss j k hk p (subset_closure hz))⟩
  rintro j (x|y) (x'|y') e
  any_goals exact capture j x y' e
  all_goals rw [joins,g.edge] at e; exact False.elim e

end Good
end Beacon
end OAI.NumberTheory.EllipticRank.Apex
