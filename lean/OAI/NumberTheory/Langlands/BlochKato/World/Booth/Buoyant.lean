module

public import OAI.NumberTheory.Langlands.BlochKato.World.Horn
public import OAI.NumberTheory.Langlands.BlochKato.MarkerBridge.Meridian

/-!
# The far hull covers active slots
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.World.Booth

open Analysis.Langlands

open Section ArithmeticIntersections Packet Mark

open Square Viewer MarkerBridge

attribute [local instance] World.good

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {C : Reel K} {k : ℕ} {B E : Base} {r : Arith.Reversal B.R E.R}
  {s : Stock E.R} {W : World C k B E r s} [HaveMarker]
  {T : Surface (C.G k)}
  [LMS.CompletionTheory.{0}]
  {b : W.Booth T} {i : Bool} {p : T.Bad} {h : Heat W.Ext}
  {R : b.Room i p → W.Sea p.val → Prop}

open _root_.Filter _root_.Topology

section
omit [HaveMarker] [LMS.CompletionTheory.{0}]

variable (W) (P : Pack)

private def tip (f : Age (C.G k)) :=
  W.stage.slot P (.single 0 f.toProfile)

private def raft (f : Age (C.G k)) :=
  ⨆ n : ℕ, tip W P (f.trunc n)

variable {f g : Age (C.G k)}

private theorem tip_mono (cf : f.Compact) (cg : g.Compact) (d : f ≤ g) :
    tip W P f ≤ tip W P g :=
  W.stage.mds.mono P (Finsupp.single_le_single.mpr (Age.toProfile_mono cf cg d))

private theorem rk_tip (hf : 0 ≤ f) (cf : f.Compact) (width : Age.H f < P.size) :
    P.size * rk (tip W P f) = Age.H f :=
  (W.stage.mds.len P _).trans (by rw [MP.mass_single, Age.mass_toProfile cf hf,
    min_eq_right width.le])

private theorem mono_trunc (hf : 0 ≤ f) :
    Monotone (fun n : ℕ => tip W P (f.trunc n)) := by
  intro m n d
  apply tip_mono W P (Age.compact_trunc ..) (Age.compact_trunc ..)
  intro z
  change f.trunc m z ≤ f.trunc n z
  rw [Age.trunc_apply, Age.trunc_apply]
  have e : (m:ℝ) ≤ n := by exact_mod_cast d
  split
  next hz =>
    rw [ite_eq_left (Set.Icc_subset_Icc (neg_le_neg e) e hz)]
  next =>
    split
    · exact hf z
    · exact le_rfl

private theorem rk_raft (hf : 0 ≤ f) (width : Age.H f < P.size) :
    P.size * rk (raft W P f) ≤ Age.H f := by
  let I := W.mega.space.pred Mat.one
  let := Ranked.metricSpace I
  let : SupConvergenceClass I := RankMetric.supConvergenceClass I
  have t := tendsto_atTop_ciSup (mono_trunc W P hf) (OrderTop.bddAbove _)
  have k := ((continuous_rk.tendsto _).comp t).const_mul P.size
  refine le_of_tendsto' k ?_
  intro n
  have h : Age.H (f.trunc n) ≤ Age.H f := by
    apply Age.H_mono
    intro z
    change f.trunc n z ≤ f z
    rw [Age.trunc_apply]
    split
    · exact le_rfl
    · exact hf z
  have hp : 0 ≤ f.trunc n := by
    intro z
    change 0 ≤ f.trunc n z
    rw [Age.trunc_apply]
    split
    · exact hf z
    · exact le_rfl
  exact (rk_tip W P hp (Age.compact_trunc ..) (h.trans_lt width)).le.trans h

private theorem tip_le_raft (cf : f.Compact) (d : f ≤ g) :
    tip W P f ≤ raft W P g := by
  obtain ⟨D,hD⟩ := cf
  obtain ⟨n,hn⟩ := exists_nat_ge D
  apply le_iSup_of_le n
  apply tip_mono W P ⟨D,hD⟩ (Age.compact_trunc ..)
  intro z
  change f z ≤ g.trunc n z
  rw [Age.trunc_apply]
  split
  · exact d z
  next hz => exact (hD z (fun h => hz (Set.Icc_subset_Icc (neg_le_neg hn) hn h))).le

end

variable (b i p R)

abbrev Buoyant (u : W.mega.space.pred Mat.one) : Prop :=
  W.marker.Refracts (W.spec p.val) (atmosphereScale p.val) u (b.Pond i p R)

variable {b i p R}

private theorem buoyant_iff {u} :
    b.Buoyant i p R u ↔ ∀ t : ℝ, 0 ≤ t → W.vapor p.val u t ∈ b.Pond i p R := by
  constructor
  · exact fun h t ht => h _ (mul_nonneg ht (logPrime_pos _).le)
  · intro h t ht
    specialize h (t / logPrime p.val) (div_nonneg ht (logPrime_pos _).le)
    simpa [World.vapor, div_mul_cancel₀ _ (logPrime_pos _).ne'] using h

theorem wet_iff_buoyant (e : b.water i p R = b.Pond i p R) {u} :
    b.Wet i p R u ↔ b.Buoyant i p R u := by
  rw [Wet, e, buoyant_iff]
  refine ⟨fun h t ht => ?_, fun h t ht => ⟨_,h t ht,rfl⟩⟩
  obtain ⟨z,hz,d⟩ := h t ht
  exact (show z = W.vapor p.val u t from Yard.ext d) ▸ hz

namespace Cruise

variable (c : Cruise b i p h R)
include c

private theorem buoyant_raft (P : Pack) {g} (hp : 0 ≤ g) (hn : T.score.Null g)
    (width : Age.H g < P.size) (u : W.fresh.space.pred Mat.one) (d : Apart P u) :
    b.Buoyant i p R (raft W P g ⊓ W.fresh.emb u) := by
  rw [buoyant_iff]
  intro t ht
  exact ⟨_, note_mem (.test P g u hp hn width d) ht, c.t.test P u hp hn width d t ht⟩

variable [LMS.JTheory.{0}]

theorem buoyant_slot (P : Pack) {f} (hp : 0 ≤ f) (cf : f.Compact)
    (width : Age.H f < P.size) (u : W.fresh.space.pred Mat.one) (d : Apart P u) :
    b.Buoyant i p R (W.stage.slot P (.single 0 f.toProfile) ⊓ W.fresh.emb u) := by
  change b.Buoyant i p R (tip W P f ⊓ _)
  apply W.marker.refracts_approx _ _ c.pond_closed
  intro ε he
  obtain ⟨g,fg,hg,m,_⟩ := c.l.score.majorant_H f _
    (lt_min (sub_pos.mpr width) (mul_pos P.size_pos he))
  rw [← sub_lt_iff_lt_add', lt_min_iff] at m
  have w : Age.H g < P.size := by linarith [m.1]
  have gp := hp.trans fg
  have z := tip_le_raft W P cf fg
  refine ⟨_, inf_le_inf z le_rfl, ?_, c.buoyant_raft P gp hg w u d⟩
  have k : rk (raft W P g) - rk (tip W P f) < ε := by
    apply (mul_lt_mul_iff_right₀ P.size_pos).mp
    rw [mul_sub, rk_tip W P hp cf width]
    linarith [m.2, rk_raft W P gp w]
  have a := Ranked.rk_sup_add_rk_inf (raft W P g) (W.fresh.emb u)
  have b := Ranked.rk_sup_add_rk_inf (tip W P f) (W.fresh.emb u)
  have d := Ranked.rk_strictMono.monotone (sup_le_sup z (le_refl (W.fresh.emb u)))
  linarith

variable [Cart.WindowAPI] [Fam.BasicAPI] [Scope.SunAPI]

theorem buoyant_sup {u v : W.mega.space.pred Mat.one}
    (fu : W.stage.gauge 0 u ≠ ⊤) (fv : W.stage.gauge 0 v ≠ ⊤)
    (d : u ⊓ v = ⊥) :
    b.Buoyant i p R u → b.Buoyant i p R v → b.Buoyant i p R (u ⊔ v) :=
  W.marker.refracts_sup _ _ c.pond_convex c.pond_closed c.pond_zero
    (by rwa [W.full.realizes.height_repCut])
    (by rwa [W.full.realizes.height_repCut]) d

end Cruise

end OAI.NumberTheory.Langlands.BlochKato.World.Booth
