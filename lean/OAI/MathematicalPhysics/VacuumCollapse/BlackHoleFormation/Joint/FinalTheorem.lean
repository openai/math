module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.FinalStatement
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.FinalSeed
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CausalSeed
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ConstraintRadial
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorPath
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorGlobalAPI
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.RecutEnclosure

/-!
# Proof of the final comparison and joint results

Make room for arbitrary insertions in a strictly black ball, in fine AF data
surrounded by a whole neighborhood admitting exterior comparison. Plant the
two kinds of donors (trap and hidden), reserving one port for the family marker.
Under perturbation use the restoration clause of `Insert.Over` for the exterior.
The comparison result thus includes joint success on a neighborhood; take the
union in energy.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped ContDiff

open SmoothBranching

namespace FinalBuild
open SmoothBranching.Extensions

variable {p q : AF} {A E : ℝ} {B : Ball}
open Result Physical.Area
open scoped Matrix.Norms.Elementwise

/-! ## Preparing both sides of a comparison -/

lemma fine_step [AF.API] {K : Set (V 3)} (hK : IsCompact K)
    (he : EqOn q.d p.d Kᶜ) (hf : p.d.Fine p.m) : q.d.Fine q.m := by
  obtain ⟨R, hR⟩ := AF.compact_outside hK
  have e (x) (hx : R ≤ rad x) := he (hR x hx)
  rw [AF.m_eq e]
  exact hf.congr e

lemma ball_exterior (B : Ball) : IsConnected B.closedᶜ := by
  let e := Homeomorph.subRight B.c
  have : B.closedᶜ = e ⁻¹' (rad ⁻¹' Ioi B.r) :=
    Set.ext fun x => (not_le : ¬ rad (x - B.c) ≤ B.r ↔ _)
  rw [this]
  refine e.isConnected_preimage.mpr ⟨?_, isPreconnected_Ioi.preimage_rad (by decide)⟩
  obtain ⟨r, hr⟩ := exists_gt B.r
  obtain ⟨x, hx⟩ := exists_ne (0 : V 3)
  use r • dir x
  rwa [mem_preimage, rad_smul, abs_of_pos (B.pos.trans hr), rad_dir hx, mul_one]

/-- An original as in Comparison, with guarantees for *any* new data
agreeing outside the ball. -/
def Protected (A : ℝ) (B : Ball) (p : AF) (r : Report) : Prop :=
  r.Original A B p ∧
  ∀ {q : AF} {Y : Mission}, EqOn q.d p.d B.closedᶜ → Y.Valid → Y.data = q.d →
    q.m = p.m ∧ ∃ a : Account Y,
      (Report.mk Y a).Exposes A q ∧ (Report.mk Y a).Black B ∧ r.a.Match a ∧
      a.exhibit ⊆ Y.domain B.closedᶜ

/-- Finish the visible conclusions on either side of a change. -/
lemma expose [Lor.PathTheory] [Lor.LimitAPI] [Cau.Plus.DivergenceFreeAPI] {K : Set (V 3)} {d : Data}
    (hB : B.closed ⊆ K) (hc : Cost d K B.closed (A * p.m ^ 2))
    {X : Mission} (hm : X.Valid) (hd : X.data = p.d)
    (he : EqOn d X.data B.closedᶜ)
    {a : Account X} (hv : a.Visible) (hr : a.Room K) :
    (Report.mk X a).Exposes A p ∧ (Report.mk X a).Black B ∧
    a.exhibit ⊆ X.domain B.closedᶜ := by
  have vac := hm.toRicciFlat.two
  have gh := hm.cauchy.gh hm.toGoodOn hm.isOpen
  refine ⟨⟨hm, gh, hd, hv, ?_, ?_, ?_⟩, ?_, ?_⟩
  · obtain ⟨R, tail, signal⟩ := hv.signal
    have good := signal.good (fun _ hx => hv.separated (tail.subset hx))
    exact good.zeroHessian (vac.mono signal.spacetime.isOpen tail.subset)
      hv.polished.chart3 (congrFun hv.round)
  · intro _ b hb df
    obtain ⟨_, _, _, _, mat, aff⟩ := hv.total.comparison b hb
    exact ⟨_, _, _, _, mat, aff (Cau.Plus.DivergenceFreeAPI.sufficient vac hb.collar df hb.iso)⟩
  · obtain ⟨N, hN, all⟩ := hc.enclosure hm he hv.compact hr.2
    exact ⟨N, hN, fun Q hq h => (all Q (hv.frontier.trans h) hq).le⟩
  · rintro _ ⟨x, hx, rfl⟩
    have h := hm.mem x
    have c : X.g.Causal X.U (X.σ x) (X.σ x) := .refl h
    exact ⟨h, fun hf => (hr.1 ⟨hf, _, mem_range_self x, c⟩).2 (Or.inl c) (hB hx)⟩
  · exact fun _ hx => ⟨(hr.1 hx).1, (hr.1 hx).2.trans (compl_subset_compl.mpr hB)⟩

lemma protect [Preserve.API] [Cau.VarAPI]
    [Lor.PathTheory] [Lor.LimitAPI] [Cau.Plus.DivergenceFreeAPI] [AF.API] {K : Set (V 3)}
    (hB : B.closed ⊆ K) (hc : Cost p.d K B.closed (A * p.m ^ 2))
    {X : Mission} (hm : X.Valid) (hd : X.data = p.d)
    {D : Set X.M} (hp : Prototype X.toRegion D) (hk : MapsTo X.σ K D) :
    ∃ r, Protected A B p r := by
  -- Protect the exterior of K; enclosing-area estimates
  -- apply also on the altered side, with the same mass.
  obtain ⟨a, hv, hr, resolves⟩ :=
    Preserve.API.resolve hm hp.1 hk hB B.compact_closed (ball_exterior B)
  obtain ⟨vis, black, -⟩ := expose hB hc hm hd (fun {_} _ => congrFun hd.symm _) hv hr
  refine ⟨⟨X, a⟩, ⟨vis, black, hp.2.1, hp.2.2.exclusions hm.toVacuum⟩, ?_⟩
  intro q Y he hm' hd'
  have hE : q.m = p.m := by
    obtain ⟨R, hR⟩ := AF.compact_outside B.compact_closed
    exact AF.m_eq fun x hx => he (hR x hx)
  obtain ⟨b, hv', hr', match'⟩ := resolves hm' (by rwa [hd, hd', eqOn_comm])
  obtain ⟨v, bl, dom⟩ := expose hB (hE.symm ▸ hc) hm' hd' (hd'.symm ▸ he.symm) hv' hr'
  exact ⟨hE, b, v, bl, match', dom⟩

/-- The fixed comparison datum and ball. -/
lemma base [AF.API] [Seed] [Recut.API] [Prescribe] [Insert.API] [Preserve.API] [Cau.VarAPI]
    [Lor.PathTheory] [Lor.LimitAPI] [Cau.Plus.DivergenceFreeAPI]
    (A : ℝ) (hE : 0 < E) :
    ∃ (p : AF) (B : Ball), p.m = E ∧ p.d.Fine p.m ∧ Insert.Room p.d B.closed ∧
      ∀ᶠ q in 𝓝 p, ∃ r, Protected A B q r := by
  -- Recut, prescribe energy, record the neighborhood guarantee.
  obtain ⟨_, post⟩ := Recut.API.recut _ _ (Seed.pilot A)
  obtain ⟨p, ⟨⟨_, st⟩, K, B, -, hB, ⟨_, hd, hc, hw⟩, ev⟩, hm⟩ := Prescribe.zoom post hE
  have near : ∀ᶠ q in 𝓝 p, ∃ r, Protected A B q r := by
    refine ev.mono ?_
    rintro q ⟨cost, X, valid, data, D, prop, maps⟩
    exact protect hB cost valid data prop maps

  -- Compact changes making room in B; pick one still good.
  have hint : B.c ∈ interior B.closed := interior_maximal B.disk_sub B.isOpen_disk B.center_mem
  obtain ⟨C, v, hC, ht, h⟩ := Insert.API.room p.vac hd hc hw hint
  obtain ⟨R, hR⟩ := AF.compact_outside hC
  let q (i) := p.change (h i).1 (fun x hx => (h i).2.1 (hR x hx))
  have t : Tendsto q atTop (𝓝 p) :=
    AF.tendsto_of_eq (p := p) tendsto_const_nhds (fun x => ht x trivial)
      (Eventually.of_forall fun i x hx => (h i).2.1 (hR x hx))
  obtain ⟨i, hi⟩ := (t.eventually near.eventually_nhds).exists
  exact ⟨q i, B, hm, fine_step hC (h i).2.1 (AF.static_fine st), (h i).2.2, hi⟩

/-! ## Reverse gluing -/

variable {n m k l : ℕ} {r : Report}

/-- Hidden conclusions relative to the important ball. -/
def Planted (B : Ball) (n m : ℕ) (q : AF) : Prop :=
  ∃ Y : Mission, Y.Valid ∧ Y.data = q.d ∧
    ∀ W ⊆ Y.domain B.closedᶜ, Hidden.Success Y W (sites n m)

lemma Protected.alter (h : Protected A B p r)
    (he : EqOn q.d p.d B.closedᶜ) (pl : Planted B n m q) :
    r.Altered A B n m p q := by
  obtain ⟨Y, valid, data, hidden⟩ := pl
  obtain ⟨energy, a, vis, black, mat, dom⟩ := h.2 he valid data
  exact ⟨energy, he, ⟨Y, a⟩, vis, black, mat, hidden _ dom⟩

lemma tends [AF.API] (p : AF) : TendsCOn ∞ (𝓝 p) AF.d p.d univ :=
  fun x _ => AF.tendsC tendsto_id x

/-- Restore originals on a whole neighborhood, thus getting the
(persisting) comparison conclusion whenever locally planted there. -/
lemma restore [AF.API] (near : ∀ᶠ p' in 𝓝 p, ∃ r', Protected A B p' r')
    (ho : Insert.Over p.d B.closed q.d) :
    ∀ᶠ q' in 𝓝 q, Planted B n m q' → HasOriginal A B n m q' := by
  -- z : restored smooth vacuum data, agreeing with q' outside B.
  -- Only need to promote to AF convergence (to the original p).
  obtain ⟨z, ht, hz⟩ := ho.restore (Eventually.of_forall AF.vac) (tends q)
  obtain ⟨R, hR⟩ := AF.compact_outside B.compact_closed
  have : ∀ᶠ q' in 𝓝 q, ∃ p' : AF, z q' = p'.d ∧ EqOn q'.d p'.d B.closedᶜ := by
    refine hz.mono ?_
    rintro q' ⟨vac, he⟩
    exact ⟨q'.change vac (fun x hx => he.symm (hR x hx)), rfl, he⟩
  obtain ⟨v, hv⟩ := this.choice
  have t : Tendsto v (𝓝 q) (𝓝 p) := by
    refine AF.tendsto_of_eq tendsto_id (fun x => ?_)
      (hv.mono fun _ h x hx => h.2.symm (hR x hx))
    exact (ht x trivial).congr
      ((tendsto_fst.eventually hv).mono fun _ h => congrFun h.1 _) .rfl
  filter_upwards [hv, t.eventually near]
  rintro q' ⟨-, he⟩ ⟨r', hr⟩ pl
  exact ⟨_, r', hr.1, hr.alter he pl⟩

/-! ## Donors -/

lemma exists_mission [Cau.DevSeed] [Cau.CBG] (p : AF) :
    ∃ X : Mission, X.Valid ∧ X.data = p.d := by
  obtain ⟨M, g, σ, mg, h⟩ := p.vac.exists_mg
  exact ⟨⟨⟨M, g, univ⟩, σ⟩, mg, h⟩

lemma hidden_donors [AF.API] [Cau.DevSeed] [Cau.CBG] [Hidden.API]
    (hn : 0 < n) {b : Fin n ⊕ Fin m → Ball}
    (hr : ∀ i, 4 * (b i).r < 1)
    (hs : ∀ i, (b i).closed ⊆ B.closed)
    (hd : Pairwise fun i j => Disjoint (b i).closed (b j).closed)
    (N : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ v : Fin n ⊕ Fin m → Data, (∀ i, Insert.Donor (b i) N ε (v i)) ∧
      ∀ q : AF, (∀ i, EqOn q.d (v i) (b i).closed) →
        ∀ᶠ q' in 𝓝 q, Planted B n m q' := by
  have : Nonempty (Fin n ⊕ Fin m) := ⟨.inl ⟨0, hn⟩⟩
  obtain ⟨test, stable, get⟩ := Hidden.API.exists_test
  choose v donor ok using fun i => stable _ (hr i) (sites n m i) N he
  refine ⟨v, donor, fun q hq => ?_⟩
  have : ∀ᶠ q' in 𝓝 q, ∀ i, test (b i) (sites n m i) q'.d :=
    eventually_all.mpr fun i => ok i q.vac (hq i) (Eventually.of_forall AF.vac) (tends q)
  refine this.mono fun q' ht => ?_
  -- Ports are inside B: shadow avoidance of B by the visible region
  -- suffices for keeping all the hidden crossings away from it.
  obtain ⟨X, mg, eq⟩ := exists_mission q'
  obtain ⟨Y, valid, data, hidden⟩ := get hd mg (eq.symm ▸ ht)
  refine ⟨Y, valid, data.trans eq, fun W hw => hidden (fun i x hx => ?_)⟩
  exact ⟨(hw hx).1, (hw hx).2.trans (compl_subset_compl.mpr (hs i))⟩

lemma trap_donors [AF.API] [Trap.API] {b : Fin k ⊕ Fin l → Ball}
    (hr : ∀ i, 4 * (b i).r < 1)
    (hd : Pairwise fun i j => Disjoint (b i).closed (b j).closed)
    (N : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ (v : Fin k ⊕ Fin l → Data) (T : Fin k ⊕ Fin l → Ball),
      (∀ i, Insert.Donor (b i) N ε (v i)) ∧
      ∀ q : AF, (∀ i, EqOn q.d (v i) (b i).closed) →
        ∀ᶠ q' in 𝓝 q, Spheres T q' := by
  have signok : ∀ i : Fin k ⊕ Fin l, sign i = 1 ∨ sign i = -1 :=
    Sum.rec (fun _ => Or.inl rfl) (fun _ => Or.inr rfl)
  choose v T donor sub tr using fun i => Trap.API.donor (hr i) N he (signok i)
  have hs (i) := (sub i).trans (b i).disk_sub
  refine ⟨v, T, donor, fun q hq => ?_⟩
  have : ∀ᶠ q' in 𝓝 q, ∀ i, trapped q'.d (sign i) (T i) :=
    eventually_all.mpr fun i =>
      ((tr i).congr (b i).isOpen_disk (sub i) ((hq i).mono (b i).disk_sub)).stable q.vac (tends q)
  exact this.mono fun q' h => ⟨fun i j hij => (hd hij).mono (hs i) (hs j), h⟩

/-! ## Putting it together -/

lemma comparison_proof
    [AF.API] [Seed] [Recut.API] [Prescribe] [Insert.API] [Preserve.API] [Cau.VarAPI]
    [Lor.PathTheory] [Lor.LimitAPI] [Cau.Plus.DivergenceFreeAPI]
    [Cau.DevSeed] [Cau.CBG] [Hidden.API] [Trap.API] [Distinguish.API] :
    Comparison := by
  intro A E _ hE
  obtain ⟨p, B, hm, fine, room, near⟩ := base A hE
  obtain ⟨r, hr⟩ := near.self_of_nhds
  refine ⟨p, B, r, hm, fine, hr.1, ?_⟩
  intro n m k l d hn _

  -- Take ports in the given numbers plus one more.
  obtain ⟨b, N, ε, ports⟩ := room.ports (Option ((Fin n ⊕ Fin m) ⊕ (Fin k ⊕ Fin l)))
  obtain ⟨v, dv, pl⟩ := hidden_donors hn
    (fun i => ports.radii (some (.inl i))) (fun i => ports.sub _)
    (fun _ _ h => ports.disjoint (fun e => h (Sum.inl.inj (Option.some.inj e))))
    N ports.pos
  obtain ⟨w, T, dw, sph⟩ := trap_donors
    (fun i => ports.radii (some (.inr i)))
    (fun _ _ h => ports.disjoint (fun e => h (Sum.inr.inj (Option.some.inj e))))
    N ports.pos

  -- The reserved port ensures even local distinction.
  obtain ⟨f, smooth, ok⟩ := Distinguish.API.select p.vac ports (Sum.elim v w)
    (Sum.rec dv dw) d
  obtain ⟨R, hR⟩ := AF.compact_outside B.compact_closed
  let u (x) : AF := p.change (ok x).1.vac (fun y hy => (ok x).1.agree (hR y hy))
  refine ⟨u, T, (b none).c, smooth, fun x => ?_⟩
  obtain ⟨over, local_eq, excl, pair⟩ := ok x
  have hidden := pl (u x) (fun i => local_eq (.inl i))
  have spheres := sph (u x) (fun i => local_eq (.inr i))
  refine ⟨fine_step B.compact_closed over.agree fine, hr.alter over.agree hidden.self_of_nhds,
    spheres.self_of_nhds, excl, pair, ?_⟩
  exact spheres.and (hidden.mp (restore near over))

lemma joint_of_comparison (h : Comparison) : JointPhenomenon := by
  intro A hA n hn
  refine ⟨interior {p | ∃ r : Report, r.Exposes A p ∧ r.Inside n 1},
    isOpen_interior, ?_, fun _ hp => (interior_subset hp :)⟩
  intro E hE
  obtain ⟨p, B, r, hm, -, -, many⟩ := h A E hA hE
  obtain ⟨u, _, _, -, ok⟩ := many n 1 0 0 0 hn Nat.one_pos
  obtain ⟨-, altered, -, -, -, ev⟩ := ok 0
  refine ⟨u 0, mem_interior_iff_mem_nhds.mpr (ev.mono ?_), altered.1.trans hm⟩
  rintro q ⟨-, _, _, -, -, -, s, exposes, -, -, inside⟩
  exact ⟨s, exposes, inside⟩

end FinalBuild

open FinalBuild in
public theorem results_of
    [AF.API] [Seed] [Recut.API] [Prescribe] [Insert.API] [Preserve.API] [Cau.VarAPI]
    [Lor.PathTheory] [Lor.LimitAPI] [Cau.Plus.DivergenceFreeAPI]
    [Cau.DevSeed] [Cau.CBG] [Hidden.API] [Trap.API] [Distinguish.API]
    [Distinguish.BridgeAPI] :
    Results :=
  ⟨inferInstance, inferInstance, joint_of_comparison comparison_proof, comparison_proof⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint
