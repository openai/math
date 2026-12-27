module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.Propagation.Hops.Surface
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.Dipole.Core
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CurveAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Order

/-!
# Radial disks through the tower
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.Propagation.Hops

open Common Scene Ad.RS Set Metric Filter
open scoped BSD.Common.Analytic Topology

variable {T : Tower} {C : Scene T} {U : DivTable T} {N : C.Mark U}
  {σ : Emb} {L : Link T C.τ σ} {n : ℕ+}
open BasisRatio

@[expose] public def low (N : C.Mark U) (a : U.I) : ℂ → (T.C.bc C.τ).pts ℂ :=
  C.foot ∘ N.d a

public lemma low_continuous (a : U.I) :
    ContinuousOn (low N a) (ball 0 N.r) :=
  (foot_continuous C).comp_continuousOn (N.plot a).cont

lemma center (a : U.I) : low N a 0 = U.here C.τ a := by
  rw [U.here_eq, ← N.pt]
  rfl

/-- The unscaled low disks of a radius `s` are disjoint embedded disks. -/
public structure Room (N : C.Mark U) (s : ℝ) : Prop where
  pos : 0 < s
  le : s ≤ N.r
  sep {a b z w} : z ∈ ball 0 s → w ∈ ball 0 s → low N a z = low N b w → a = b ∧ z = w

public lemma room (hn : Radial N) : ∃ s, Room N s := by
  have hd (a) : ÉtAt (low N a) 0 :=
    radial_etale (s := T.refLow.bc C.τ) (t := U.low.bc C.τ) (d := low N a)
      (fun z hz => ((N.plot a).an z hz).app T.j) (U.pos a)
      (by rw [center]; exact U.here_order C.τ a) (hn a) 0 (mem_ball_self N.pos)
  have h : ∀ᶠ z : ℂ × ℂ in 𝓝 (0, 0),
      ∀ a b, low N a z.1 = low N b z.2 → a = b ∧ z.1 = z.2 := by
    refine eventually_all.mpr (fun a => eventually_all.mpr (fun b => ?_))
    by_cases e : a = b
    · subst b
      obtain ⟨p, hp, ha⟩ := hd a
      rw [← ha]
      filter_upwards [continuousAt_fst.eventually (p.source_mem_nhds hp),
        continuousAt_snd.eventually (p.source_mem_nhds hp)] with z hz hz' eq
      exact ⟨rfl, p.injOn hz hz' eq⟩
    · have h : low N a 0 ≠ low N b 0 := by
        rw [center, center]; exact (U.here_inj C.τ).ne e
      have hc := (((hd a).continuousAt.comp (x:=(0, 0)) continuousAt_fst).prodMk_nhds
        ((hd b).continuousAt.comp (x:=(0, 0)) continuousAt_snd))
      exact (hc.eventually (isClosed_diagonal.isOpen_compl.eventually_mem h)).mono
        (fun _ he e => (he e).elim)
  obtain ⟨s, hs, hs'⟩ := Metric.nhds_basis_ball.eventually_iff.mp h
  refine ⟨min s N.r, lt_min hs N.pos, min_le_right .., ?_⟩
  intro a b z w hz hw
  apply hs' (x:=(z, w)) _ a b
  rw [mem_ball, Prod.dist_eq]
  exact max_lt ((mem_ball.mp hz).trans_le (min_le_left ..))
    ((mem_ball.mp hw).trans_le (min_le_left ..))

public lemma link_homeo (L : Link T C.τ σ) : IsHomeomorph L.openMap := by
  obtain ⟨e, h⟩ := L.isoOpen
  rw [h]
  exact (Sch.isoPtHomeo e (.id ℂ)).isHomeomorph

attribute [local instance] Tower.j_open

public lemma meet {G H : Ride C L n} {x y : C.D} (h : G.g x = H.g y) :
    C.foot x = C.foot y := by
  have e := congrArg ((T.p n).app σ) h
  rw [G.lifts.2, H.lifts.2] at e
  exact congrArg (T.j.app C.τ) ((link_homeo L).injective
    ((T.j.isOpenEmbedding_app σ).injective e))

variable {s r : ℝ}

lemma et {G : Ride C L n} {a : U.Index n} (ha : G.Hits N a) (hn : Aligned N L) :
    ÉtOn (G.g ∘ N.d a.base) (ball 0 N.r) := by
  refine radial_etale (t := arm U n σ) (fun _ hz => G.an (N.plot a.base) hz) a.pos ?_
    (fun _ hz => G.radial hn a.base hz)
  rw [Function.comp_apply, ha]
  exact ((U.sec n).order_bc σ _).trans (U.sec_order n a)

lemma separate {G H : Ride C L n} {a b : U.Index n}
    (ha : G.Hits N a) (hb : H.Hits N b) (hs : Room N s)
    {z w} (hz : z ∈ ball 0 s) (hw : w ∈ ball 0 s)
    (e : G.g (N.d a.base z) = H.g (N.d b.base w)) :
    a = b ∧ z = w := by
  obtain ⟨hab, rfl⟩ := hs.sep hz hw (meet e)
  rw [hab] at e
  refine ⟨DivTable.Index.pt_injective (Sch.bcPoint_injective σ ?_), rfl⟩
  refine ha.symm.trans (Eq.trans ?_ hb)
  rw [hab, Tower.unique G.lifts H.lifts e]

public abbrev Bowl (U : DivTable T) (σ : Emb) (n : ℕ+) :=
  Config (((T.X n).bc σ).pts ℂ) (U.Index n)

@[expose] public def Matches (N : C.Mark U) (r : ℝ) (L : Link T C.τ σ)
    (B : Bowl U σ n) : Prop :=
  ∀ a : U.Index n, ∃ G : Ride C L n, G.Hits N a ∧
    ∀ z, (B.hole a).map z = G.g (N.d a.base ((r:ℂ)*z))

public lemma Matches.eq {B : Bowl U σ n} (hb : Matches N r L B)
    {G : Ride C L n} {a} (ha : G.Hits N a) (z) :
    (B.hole a).map z = G.g (N.d a.base ((r:ℂ)*z)) := by
  obtain ⟨H, ha', e⟩ := hb a
  rw [G.unique H ha ha', e]

/-- Lifted disks for any smaller radius, across all embeddings and levels. -/
public lemma rings (hn : Aligned N L) (hs : Room N s) (hr : 0 < r) (hrs : r < s)
    (n : ℕ+) : ∃ B : Bowl U σ n, Matches N r L B := by
  choose G hG using fun a : U.Index n => Ride.thru hn a
  let p (a : U.Index n) :=
    ((et (hG a) hn).mono (ball_subset_ball hs.le)).patch isOpen_ball
      (fun _ hz _ hw e => (separate (hG a) (hG a) hs hz hw e).2)
  let q := Patch.affine 0 (r:ℂ) (by exact_mod_cast hr.ne')
  have hq : MapsTo q (closedBall 0 1) (ball 0 s) := by
    intro z hz
    rw [mem_closedBall_zero_iff] at hz
    simpa [q, abs_of_pos hr] using
      lt_of_le_of_lt (mul_le_of_le_one_right hr.le hz) hrs
  let c (a) : Hole _ := ⟨q.trans (p a), fun _ hz => ⟨trivial, hq hz⟩⟩
  have hd : Pairwise fun a b => Disjoint (c a).disk (c b).disk := by
    intro a b hab
    rw [Set.disjoint_left]
    rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, e⟩
    exact hab (separate (hG a) (hG b) hs (hq hz) (hq hw) e.symm).1
  refine ⟨⟨c, hd⟩, fun a => ⟨G a, hG a, fun z => ?_⟩⟩
  change (p a) (0 + (r:ℂ)*z) = _
  rw [zero_add]
  rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.Propagation.Hops
