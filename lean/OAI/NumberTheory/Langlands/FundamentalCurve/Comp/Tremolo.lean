module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Fluting
public import OAI.NumberTheory.Langlands.Shutter.Mica

/-! Bin persistence and functoriality. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp
open ArithmeticIntersections Toric Shutter DyadRoot

variable {C : Ac} [Abel C] [Measured C] [LengthComplete C] {X : C}
variable {D : Ac} [Abel D] {Y : D} [Ranked (Sb Y)] [RankCC (Sb Y)]
  {u : RankMono (Sb X) (Sb Y)}
  {k n : ℕ} [NeZero n] [Fintype (grid k)]
attribute [local instance] Ranked.completeLattice

namespace MDS
variable {a : MDS X}

omit [RankCC (Sb Y)] in
lemma Polished.stick (p : a.Polished u) (z : grid k) (i : Fin (n+1)) :
    (a.tiles (a.toothpick z i)).Persists u :=
  p _ (by rintro (_|_); exact dot_inf; exact pin_dot _)

omit [RankCC (Sb Y)] in
lemma Polished.pleat (p : a.Polished u) : (a.pleat k n).Persists u :=
  fun j => (p.stick _ _ _).both (p.stick _ _ _).compl (stableW j.1 j.2)

variable {X' : C} {Y' : D} [Ranked (Sb Y')] [RankCC (Sb Y')]

structure Tune (a : MDS X) (b : MDS X')
    (u : RankMono (Sb X) (Sb Y)) (v : RankMono (Sb X') (Sb Y'))
    (e : Equiv.Perm (grid k)) (f : Mor Y Y') : Prop where
  w : a.w = b.w
  src : a.Polished u
  dst : b.Polished v
  hit z t : f.push (u (a.pkt (pin z) t)) ≤ v (b.pkt (pin (e z)) t)
  endpt t : f.push (u (a.pkt Site.infinity t)) ≤ v (b.pkt Site.infinity t)

namespace Tune
variable {b : MDS X'} {v : RankMono (Sb X') (Sb Y')}
  {e : Equiv.Perm (grid k)} {f : Mor Y Y'}
  (q : a.Tune b u v e f)
include q
omit [RankCC (Sb Y')]

lemma dim (z : grid k) (i : Fin (n+1)) :
    f.push (u (a.wick z i).dim) ≤ v (b.wick (e z) i).dim := by
  rw [b.wick_dim]
  let s := (q.src.stick z i).after
  change f.push (s.tab (some z)).dim ≤ _
  rw [Facets.dim,Mor.push_le_iff]
  apply iSup_le
  rintro ⟨_|x,h⟩
  · rw [←Mor.push_le_iff]
    exact (q.endpt _).trans (v.monotone (by rw [←q.w]; exact le_sup_left))
  · have n : x ≠ z := by simpa using h
    classical
    rw [←Mor.push_le_iff]
    change f.push (u (a.pkt (pin x) (a.w/2^k - if x = z then _ else 0))) ≤ _
    rw [ite_eq_right n,sub_zero]
    refine (q.hit ..).trans (v.monotone ?_)
    rw [q.w]
    exact le_trans (le_iSup_of_le ⟨_,e.injective.ne n⟩ le_rfl) le_sup_right

lemma curl (z : grid k) (j : Fin n) :
    f.push (u (a.curl z j).lit) ≤ v (b.curl (e z) j).lit := by
  have pp : (b.wick (e z) j.succ).Persists v := q.dst.stick _ _ _
  rw [curl_lit,curl_lit,pp.map_inf (compat_of_le (b.wick_mono _ j.castSucc_lt_succ.le)).symm.2]
  apply le_inf
  · refine (f.push_mono (u.monotone inf_le_left)).trans ?_
    rw [wick_lit,wick_lit,q.w]
    exact q.hit ..
  · exact (f.push_mono (u.monotone inf_le_right)).trans (q.dim ..)

end Tune
end MDS

variable {ι : Type} [Fintype ι]

lemma Rack.fluted_persists {r : Rack X ι} (p : ∀ i, (r.ax i).Polished u) :
    (r.fluted k n).Persists u :=
  fun j => ((r.fits k n).cohere j).meet_persists (fun i => (p i).pleat _)

lemma fluted_sends {X' : C} {Y' : D} [Ranked (Sb Y')] [RankCC (Sb Y')]
    {r : Rack X ι} {s : Rack X' ι}
    {v : RankMono (Sb X') (Sb Y')}
    {e : Equiv.Perm (grid k)} {f : Mor Y Y'}
    (q : ∀ i, (r.ax i).Tune (s.ax i) u v e f) (a) :
    f.push (u ((r.fluted k n).part a)) ≤
      v ((s.fluted k n).part fun i => (e (a i).1, (a i).2)) := by
  refine le_trans ?_ (((s.fits k n).cohere _).map_iInf (fun i => (q i).dst.pleat _)).ge
  refine le_iInf fun i => le_trans ?_ ((q i).curl (a i).1 _)
  exact f.push_mono (u.monotone (iInf_le _ i))

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp
