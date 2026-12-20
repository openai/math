module

public import OAI.NumberTheory.BSD.C13.Realize.Tile
public import OAI.NumberTheory.BSD.C06.LexCut.RWidth
public import OAI.NumberTheory.BSD.C12.BLex.Width
public import OAI.NumberTheory.BSD.C08.Diag.Cost
public import OAI.NumberTheory.BSD.C07.Profile.Law
import OAI.NumberTheory.BSD.C08.Diag.Exhaust

noncomputable section
namespace OAI.NumberTheory.BSD.C13.Realize
open RankCircuits.EC (Geo)
open MeasureTheory AG Filter
open scoped Quaternion Topology

@[expose] public section

variable {E : Geo} {J : Scope} {A : AC}
  {G : PhaseGroup}

/-- Regular profile in the box. -/
structure Shade (C : Cost G) (B : Box) where
  p : Profile G
  le : p ≤ B.profile G
  regular : C.Regular p

/-- Vanishing cuts indexed by regular profiles, with a local mask action. -/
structure Glass (C : Cost G) (B : Box)
    (F : BLex (widthChart E J) A) where
  cut : Shade C B → F.RCut
  anti : ∀ {u v : Shade C B}, u.p ≤ v.p → cut v ≤ cut u
  box : ∀ u : Shade C B, u.p = B.profile G → cut u = ⊥
  zero : ∀ u : Shade C B, u.p = 0 → cut u = ⊤
  mask : Set (Z G) → F.gen.Hom F.gen
  diag {ι : Type} [Fintype ι] (e : ι → Set (Z G)) (he : ∀ i, MeasurableSet (e i))
    (hd : Pairwise fun i j => Disjoint (e i) (e j)) (hc : ⋃ i, e i = Set.univ) :
    Diag (fun i => mask (e i))
  locality {U} (hU : MeasurableSet U) (u v : Shade C B) (h : ∀ z ∈ U, u.p z ≤ v.p z) :
    (cut v).toCut ≤ (mask U).comap (cut u).toCut

namespace Glass

variable {C : Cost G} {B : Box} {F : BLex (widthChart E J) A}
  (O : Glass C B F)

/-- Interval call on vanishing cuts (smaller profile gives larger cut). -/
def calls (u v : Shade C B) (W : Width) (t : ℝ) : ℝ :=
  (F.eval W).D.callBetween ((O.cut v).eval W) ((O.cut u).eval W) t

/-- Quotient degree. -/
def mass (u : Shade C B) (W : Width) : ℝ :=
  (F.eval W).mass - (O.cut u).degree W

/-- Quotient length. -/
def rank (u : Shade C B) (W : Width) : ℝ :=
  (F.eval W).rank - (O.cut u).len W

/-- Call identity on pure reference twists, at fixed marker block. -/
def Refs (L : Lamp) (D : Width) : Prop :=
  ∀ (u v : Shade C B), u.p ≤ v.p → ∀ R, GoodWidthIn L.refs R →
    O.calls u v (D + R) (L.g 0 R) = O.calls u v D 0

/-- Quotient energy identity on unrestricted twists, at fixed marker block. -/
structure Dose (L : Lamp) (D : Width) (ρ : ℝ) : Prop where
  rank (u : Shade C B) : O.rank u D = ρ * u.p.mass
  mass (u : Shade C B) (U T : Width) (hU : GoodWidthIn L.scope U) (hT : GoodWidthIn L.scope T) :
    O.mass u (D + (U + T)) - O.mass u (D + U) =
      ρ * ∫ z, L.g z.mark T ∂(LayerLaw.haar G).project u.p

def Pays (S : Split J) (L : Lamp) : Prop :=
  ∀ a, S.Positive a → O.Refs L (S.diag a) ∧ ∃ ρ ≥ 0, O.Dose L (S.diag a) ρ

end Glass
end

variable {G : PhaseGroup} {C : Cost G} {B : Box}

private theorem zone_of_step {P Q : Profile G} (hq : Q ≤ B.profile G)
    {z : Z G} (h : P z < Q z) : z ∈ B.band.zone G := by
  by_contra hn
  exact not_lt_of_ge ((hq z).trans <| (B.profile_of_notMem hn).le.trans (P.nonneg z)) h

private theorem marks_zone {z : Z G} (hz : z ∈ B.band.zone G) :
    B.band.lower ≤ ‖z.mark‖^2 ∧ ‖z.mark‖ ≤ Real.sqrt B.band.upper := by
  have h : ‖z.mark‖^2 ∈ Set.Ioo B.band.lower B.band.upper := by
    rw [Z.norm_mark, Z.rho_sq]; exact Band.freq_mem_Ioo hz
  exact ⟨h.1.le, Real.le_sqrt_of_sq_le h.2.le⟩

/-! ## Descending chains -/

private structure Scale (C : Cost G) (B : Box) (ε : ℝ) where
  n : ℕ
  p : Fin (n+1) → Shade C B
  z : Fin n → Z G
  anti : Antitone fun i => (p i).p
  first : (p 0).p = B.profile G
  last : (p (Fin.last n)).p = 0
  zone i : z i ∈ B.band.zone G
  near (i : Fin n) (x : Z G) : (p i.succ).p x < (p i.castSucc).p x →
    dist x.mark (z i).mark ≤ ε

private theorem scale (g : C.Good) (h : C.Regular (B.profile G)) {ε : ℝ} (hε : 0 < ε) :
    Nonempty (Scale C B ε) := by
  obtain ⟨δ, hδ, hm⟩ := Metric.uniformContinuousOn_iff.mp
    ((B.band.isBounded_zone G).isCompact_closure.uniformContinuousOn_of_continuous
      Z.continuous_mark.continuousOn) ε hε
  obtain ⟨n, p, z, p0, pn, reg, mono, leB, near⟩ :=
    g.chain_seq g.regular_zero h (B.profile G).nonneg (half_pos hδ)
  have zone (j : ℕ) (hj : j < n) := zone_of_step (leB _) (near j hj).1
  have rev (i : Fin n) : n - i.val = n - (i.val+1) + 1 := by omega
  refine ⟨⟨n,
    fun i => ⟨p (n - i.val), leB _, reg _⟩, fun i => z (n - (i.val+1)),
    fun _ _ hij => mono (Nat.sub_le_sub_left hij _), ?_, ?_, fun i => zone _ (by omega), ?_⟩⟩
  · simpa using pn
  · simpa using p0
  · intro i x hq
    let j := n - (i.val+1)
    have hj : j < n := by dsimp [j]; omega
    change p j x < p (n - i.val) x at hq
    rw [rev] at hq
    refine (hm x (subset_closure (zone_of_step (leB _) hq))
      (z j) (subset_closure (zone j hj)) ?_).le
    refine ((near j hj).2.dist ?_).trans_lt (half_lt_self hδ)
    rw [Profile.sub_apply]
    exact (sub_pos.mpr hq).trans_le (le_max_left _ _)

/-! ## Tile events -/

private structure Cells (B : Box) (G : PhaseGroup) (ε : ℝ) where
  n : ℕ
  rep : Fin n → ℍ
  ev : Fin n → Set (Z G)
  me (i) : MeasurableSet (ev i)
  pairwise : Pairwise (Function.onFun Disjoint ev)
  cover : ⋃ i, ev i = Set.univ
  near (i z) : z ∈ ev i → z ∈ B.band.zone G → dist z.mark (rep i) ≤ ε

private theorem cells (B : Box) (G : PhaseGroup) {ε : ℝ} (hε : 0 < ε) :
    Nonempty (Cells B G ε) := by
  -- Clip outside the zone. A finite cover of the quaternion label ball suffices.
  let f := (B.band.zone G).indicator Z.mark
  have mf : Measurable f :=
    Z.continuous_mark.measurable.indicator (B.band.measurableSet_zone G)
  let R := Real.sqrt B.band.upper
  have hb (z) : f z ∈ Metric.closedBall 0 R := by
    rw [Metric.mem_closedBall, dist_zero_right]
    by_cases hz : z ∈ B.band.zone G
    · simpa only [f, Set.indicator_of_mem hz] using (marks_zone hz).2
    · simpa only [f, Set.indicator_of_notMem hz, norm_zero] using Real.sqrt_nonneg B.band.upper
  obtain ⟨s, -, hs, cov⟩ := (isCompact_closedBall (0 : ℍ) R).finite_cover_balls hε
  classical
  have := hs.fintype
  let n := Fintype.card s
  let e : s ≃ Fin n := Fintype.equivFin s
  let r (i : Fin n) : ℍ := (e.symm i).val
  let a (i : Fin n) := f ⁻¹' Metric.ball (r i) ε
  have ma (i) : MeasurableSet (a i) := measurableSet_ball.preimage mf
  refine ⟨⟨n, r, disjointed a, ?_, disjoint_disjointed _, ?_, ?_⟩⟩
  · intro i
    rw [disjointed_eq_inter_compl]
    exact (ma i).inter (.iInter fun _ => .iInter fun _ => (ma _).compl)
  · rw [iUnion_disjointed, Set.eq_univ_iff_forall]
    intro z
    obtain ⟨x, hx, hxz⟩ := Set.mem_iUnion₂.mp (cov (hb z))
    exact Set.mem_iUnion.mpr ⟨e ⟨x, hx⟩, by simpa [a, r] using hxz⟩
  · intro i z hz h
    have hf : f z ∈ Metric.ball (r i) ε := disjointed_le a i hz
    simpa only [f, Set.indicator_of_mem h] using (Metric.mem_ball.mp hf).le

/-! ## Dose slope -/

private theorem integral_cmp (P Q : Profile G) (h : P ≤ Q)
    {f : Z G → ℝ} (hf : Continuous f) {c : ℝ} (hc : ∀ z, P z < Q z → f z ≤ c) :
    (∫ z, f z ∂(LayerLaw.haar G).project Q) -
    (∫ z, f z ∂(LayerLaw.haar G).project P) ≤ c * (Q.mass - P.mass) := by
  have hI (R : Profile G) : Integrable (fun z => R z * f z) (κ G) := by
    refine (R.mulCont _ hf.abs (fun _ => abs_nonneg _)).integrable.mono' ?_ ?_
    · exact (R.measurable.mul hf.measurable).aestronglyMeasurable
    · exact .of_forall fun z => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (R.nonneg z), mul_comm]
        exact le_rfl
  rw [LayerLaw.integral_project_haar, LayerLaw.integral_project_haar]
  simp only [smul_eq_mul, Profile.mass]
  rw [← integral_sub (hI Q) (hI P), ← integral_sub Q.integrable P.integrable,
    ← integral_const_mul]
  refine integral_mono ((hI Q).sub (hI P)) ((Q.integrable.sub P.integrable).const_mul _) ?_
  intro z
  change Q z * f z - P z * f z ≤ c * (Q z - P z)
  rcases (h z).eq_or_lt with he | hz
  · simp [he]
  · rw [← sub_mul, mul_comm c]
    exact mul_le_mul_of_nonneg_left (hc z hz) (sub_nonneg.mpr hz.le)

namespace Glass

variable {E : Geo} {J : Scope} {A : AC} {F : BLex (widthChart E J) A}
  {L : Lamp} {S : Split J} {O : Glass C B F}
  {ε : ℝ}

private theorem Dose.bound {D ρ} (k : O.Dose L D ρ) (hr : 0 ≤ ρ)
    {u v : Shade C B} (h : u.p ≤ v.p)
    {U T} (hU : GoodWidthIn L.scope U) (hT : GoodWidthIn L.scope T)
    {c : ℝ} (hc : ∀ z, u.p z < v.p z → L.g z.mark T ≤ c) :
    (O.mass v (D + (U + T)) - O.mass u (D + (U + T))) -
    (O.mass v (D + U) - O.mass u (D + U)) ≤ c * (O.rank v D - O.rank u D) := by
  rw [sub_sub_sub_comm, k.mass _ _ _ hU hT, k.mass _ _ _ hU hT,
    k.rank, k.rank, ← mul_sub, ← mul_sub, mul_left_comm c]
  exact mul_le_mul_of_nonneg_left
    (integral_cmp _ _ h ((L.continuous_g T).comp Z.continuous_mark) hc) hr

/-! ## Building the Light -/

private def mesh (O : Glass C B F) (s : Scale C B ε) : Mesh F where
  n := s.n
  flag i := O.cut (s.p i)
  mono _ _ h := O.anti (s.anti h)
  first := O.box _ s.first
  last := O.zero _ s.last
  point i := (s.z i).mark

private theorem mesh_degree (s : Scale C B ε) (i : Fin s.n) (W : Width) :
    (O.mesh s).degree i W = O.mass (s.p i.castSucc) W - O.mass (s.p i.succ) W := by
  rw [mass, mass, sub_sub_sub_cancel_left]
  rfl

private theorem mesh_len (s : Scale C B ε) (i : Fin s.n) (W : Width) :
    (O.mesh s).len i W = O.rank (s.p i.castSucc) W - O.rank (s.p i.succ) W := by
  rw [rank, rank, sub_sub_sub_cancel_left]
  rfl

private def δ (n : ℕ) : ℝ := 1 / (n + 1 : ℝ)
private theorem δ_pos (n : ℕ) : 0 < δ n := by unfold δ; positivity

set_option backward.isDefEq.respectTransparency false in
private def light (k : O.Pays S L) (h : L.scope = S.u)
    (s : ∀ n, Scale C B (δ n)) : Light S F where
  lamp := L
  scope_eq := h
  mesh n := O.mesh (s n)
  diam := δ
  diam_nonneg n := (δ_pos n).le
  tendsto_diam := tendsto_one_div_add_atTop_nhds_zero_nat
  bounded := ⟨_, fun n i => (marks_zone ((s n).zone i)).2⟩
  slope := by
    intro n i a ha U T hU hT c hc
    obtain ⟨ρ, hr, d⟩ := (k _ ha).2
    rw [mesh_degree, mesh_degree, mesh_len]
    rw [← h] at hU hT
    exact d.bound hr ((s n).anti Fin.castSucc_lt_succ.le) hU hT
      (fun z hz => hc _ ((s n).near _ z hz))
  call_ref := by
    intro n i a ha R hR
    exact ((k _ ha).1 ((s n).p i.succ) ((s n).p i.castSucc)
      ((s n).anti Fin.castSucc_lt_succ.le) R hR).le

private theorem incidence (s : Scale C B ε) (t : Cells B G ε)
    (i : Fin t.n) (j : Fin s.n) (h : ε + ε < dist (t.rep i) (s.z j).mark) :
    (O.cut (s.p j.succ)).toCut ≤
      (O.mask (t.ev i)).comap (O.cut (s.p j.castSucc)).toCut := by
  refine O.locality (t.me _) _ _ (fun z hz => le_of_not_gt (fun hg => ?_))
  apply h.not_ge
  have hz' := zone_of_step (s.p j.castSucc).le hg
  exact (dist_triangle _ z.mark _).trans
    (add_le_add (by rw [dist_comm]; exact t.near _ _ hz hz') (s.near j z hg))

/-- Energy, reference call and mask laws give a Light, with lower bound
on all mesh labels and a compatible system of tiles. -/
public theorem Pays.realize (k : O.Pays S L) (h : L.scope = S.u) (g : C.Good)
    (r : C.Regular (B.profile G)) :
    ∃ (T : Tiles) (P : T.Partition B G) (l : Light S F) (I : Inlay T l),
      l.lamp = L ∧ (∀ n i, B.band.lower ≤ ‖(l.mesh n).point i‖^2) ∧
        ∀ n i, I.mask n i = O.mask (P.ev n i) := by
  let s n := Classical.choice (scale g r (δ_pos n))
  let t n := Classical.choice (cells B G (δ_pos n))
  have hd : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let T : Tiles := {
    α := fun n => Fin (t n).n
    rep := fun n => (t n).rep
    tol := fun n => δ n + δ n
    tendsto_tol := by simpa only [add_zero] using hd.add hd
  }
  let P : T.Partition B G := {
    ev := fun n => (t n).ev
    measurableSet n := (t n).me
    pairwiseDisjoint n := (t n).pairwise
    cover n := (t n).cover
    near n i z hz hB :=
      ((t n).near i z hz hB).trans (le_add_of_nonneg_right (δ_pos n).le)
  }
  let I : Inlay T (light k h s) := {
    mask n i := O.mask (P.ev n i)
    diag n := O.diag _ (P.measurableSet n) (P.pairwiseDisjoint n) (P.cover n)
    preserve n i j := O.locality (P.measurableSet n i) ((s n).p j) _ (fun _ _ => le_rfl)
    incidence n := incidence (s n) (t n)
  }
  exact ⟨T, P, _, I, rfl, fun n i => (marks_zone ((s n).zone i)).1, fun _ _ => rfl⟩

end Glass

end OAI.NumberTheory.BSD.C13.Realize
