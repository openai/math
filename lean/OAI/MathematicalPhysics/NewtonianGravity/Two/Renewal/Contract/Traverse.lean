module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal.Contract.Moves

import OAI.MathematicalPhysics.NewtonianGravity.Read
import OAI.MathematicalPhysics.NewtonianGravity.Est

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal.Contract
open Set Filter Metric Cplx
open scoped OAI.MathematicalPhysics.NewtonianGravity.FastNormed
    OAI.MathematicalPhysics.NewtonianGravity.Two.Fast
open scoped Topology

variable {d : ℕ} {m : Machine d} {s : Scheme m}
local notation "E" => PC d
local notation "Ec" => Cplx E

section
/-! ### Crossing lookup edges in either direction -/

variable {a : ℝ} {k : ℕ} {K : Set (PC d)}
  {f : Obs m} {R : Table m → ℝ} {e : m.Edge}

structure Gate (m : Machine d) (k : ℕ) : Prop where
  order : 1 ≤ k
  compact (e : m.Edge) : IsCompact e.K
  chart (e : m.Edge) : Chart e.G 1

def walk (f : Obs m) (u : List m.Edge) : Obs m :=
  fun T => (f T).trans (run T.act u)

theorem post_lookup_nominal (f : Obs m) (e : m.Edge) (c : Bool) :
    post f (lookup e c) nominal = f nominal := by
  rw [post, lookup, orient_nominal]; rfl

theorem Gate.post_lookup (h : Gate m k)
    (he : Enters a K 1 e.K (f nominal)) (hf : Stable k a K f R) (c : Bool) :
    Stable k a K (post f (lookup e c)) R := by
  have hs := hf.trans (stable_lookup k e c (h.compact e)) h.order he
  simpa only [one_mul] using hs

theorem Gate.lookup_iff (h : Gate m k)
    (he : Enters a K 1 e.K (f nominal)) :
    Stable k a K f R ↔ Stable k a K (post f (lookup e false)) R := by
  refine ⟨fun hf => h.post_lookup he hf false, fun hg => ?_⟩
  have hs := h.post_lookup (e := e) (by rw [post_lookup_nominal]; exact he) hg true
  have eq : post (post f (lookup e false)) (lookup e true) = f := by
    ext T x : 2
    exact (T e).symm_apply_apply _
  rwa [eq] at hs

theorem Chart.mark_iff {φ : E ≃ E} (h : Chart φ 1) (hk : 1 ≤ k) :
    Stable k a K f R ↔ Stable k a K (mark f φ) R := by
  constructor
  · intro hf
    simpa only [one_mul] using hf.mark hk h
  · intro hg
    have eq : mark (mark f φ) φ.symm = f := by
      ext T x : 2
      exact φ.symm_apply_apply _
    simpa only [inv_one, one_mul, eq] using hg.mark hk h.symm

theorem Gate.one (h : Gate m k) (he : Enters a K 1 e.K (f nominal)) :
    Stable k a K f R ↔ Stable k a K (walk f [e]) R :=
  (h.lookup_iff he).trans ((h.chart e).mark_iff h.order)

variable {l : List (Read m)} {φ : PC d ≃ PC d}

theorem walk_cons (f : Obs m) (e : m.Edge) (u : List m.Edge) :
    walk f (e :: u) = walk (walk f [e]) u := by
  funext T; rw [walk, run_cons]; rfl

/-- Propagate stability along any edge path, if nominal tube entry conditions
hold at each read. The equivalence also handles paths used backwards. -/
theorem Gate.walk_iff (h : Gate m k)
    (hl : Along (f nominal) l φ)
    (he : ∀ r ∈ l, Enters a K 1 r.edge.K r.before) :
    Stable k a K f R ↔ Stable k a K (walk f (l.map Read.edge)) R := by
  induction l generalizing f with
  | nil => rfl
  | cons r l ih =>
    rw [Along] at hl
    have hnom : walk f [r.edge] nominal = r.before.trans r.edge.G :=
      congrArg (·.trans r.edge.G) hl.1
    obtain ⟨hr, he⟩ := List.forall_mem_cons.mp he
    rw [← hl.1] at hr
    rw [List.map_cons, walk_cons]
    exact (h.one hr).trans (ih (by rw [hnom]; exact hl.2) he)

theorem Gate.walk_step (h : Gate m k) (hf : Stable k a K f R)
    (hl : Along (f nominal) l φ)
    (he : ∀ r ∈ l, Enters a K 1 r.edge.K r.before)
    {u : List m.Edge} (hu : u ++ [e] <+: l.map Read.edge) :
    Stable k a K (walk f u) R ∧ ∃ r ∈ l, r.edge = e ∧ walk f u nominal = r.before := by
  obtain ⟨v, hv⟩ := hu
  rw [List.append_assoc, List.singleton_append] at hv
  obtain ⟨u', v', rfl, rfl, hv'⟩ := List.map_eq_append_iff.mp hv.symm
  obtain ⟨r, v', rfl, rfl, -⟩ := List.map_eq_cons_iff.mp hv'
  have hl := (Along.of_split r hl).1
  exact ⟨(h.walk_iff hl (List.forall_mem_append.mp he).1).mp hf,
    r, List.mem_append.mpr (.inr List.mem_cons_self), rfl, hl.run_nominal⟩

variable {q : Request d} {M : ℝ} {b : Bool}

theorem linkAlong {patch holes model} (hs : s.Planned q M patch holes model) (b : Bool) :
    ∃ φ, Along (s.linkStart nominal b) (s.links b) φ := by
  cases b
  · exact ⟨_, show Along (s.emb nominal (m.port false)) _ _ by
      rw [s.emb_nominal]; exact hs.send_along⟩
  · exact ⟨_, show Along (s.link nominal true) _ _ by
      rw [hs.link_nominal]; exact hs.recv_along⟩

theorem Gate.link (h : Gate m k) {patch holes model} (hs : s.Planned q M patch holes model)
    (hf : Stable k a K (fun T => s.emb T (m.port b)) R)
    (he : ∀ r ∈ s.links b, Enters a K 1 r.edge.K r.before) :
    Stable k a K (fun T => s.link T b) R ∧
      Stable k a K (fun T => s.linkStart T b) R := by
  obtain ⟨φ, hl⟩ := linkAlong hs b
  have hi := h.walk_iff (f := fun T => s.linkStart T b) (R := R) hl he
  cases b
  · exact ⟨hi.mp hf, hf⟩
  · have eq : walk (fun T => s.linkStart T true) ((s.links true).map Read.edge) =
        (fun T => s.emb T (m.port true)) :=
      funext fun T => s.linkPlace_full T true
    rw [eq] at hi
    exact ⟨hi.mpr hf, hi.mpr hf⟩

/-! ### Charts -/

section
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

private theorem entire_diag (A : X [×k]→L[ℝ] X) :
    Entire (fun x => A (fun _ => x)) := by
  let D : Cplx X →L[ℂ] Fin k → Cplx X :=
    ContinuousLinearMap.pi (fun _ => ContinuousLinearMap.id ℂ _)
  exact Entire.of_map
    (fun z => (mapMulti A).analyticAt.comp (D.analyticAt z))
    (fun x => mapMulti_ofReal A (fun _ => x))

theorem Entire.add {f g : X → X} (hf : Entire f) (hg : Entire g) :
    Entire (f + g) :=
  Entire.of_map (fun z => (hf z).add (hg z))
    (fun x => by simp only [Pi.add_apply, extend_ofReal, ofReal_add])

theorem entire_poly {f : X → X} (h : IsPoly k f) : Entire f := by
  suffices h' : ∀ j, Entire (taylor j f 0) by rw [← h.taylor_at_zero]; exact h' k
  intro j
  induction j with
  | zero =>
    rw [funext (taylor_zero f 0)]
    exact Entire.of_map (fun _ => analyticAt_const) (fun _ => rfl)
  | succ j ih =>
    rw [funext (taylor_succ j f 0)]
    exact ih.add (entire_diag (((j + 1).factorial : ℝ)⁻¹ • iteratedFDeriv ℝ (j + 1) f 0))

end

theorem chart_word (w : Word d) : Chart w.equiv 1 :=
  ⟨w.isChart, entire_poly w.isPoly, entire_poly w.rev.isPoly⟩

theorem chart_G (e : m.Edge) : Chart e.G 1 := chart_word _

theorem chart_placement (h : IsPlacement M φ) (hM : M ≠ 0) : Chart φ (M ^ 2)⁻¹ := by
  have hr := h.ratio hM
  obtain ⟨u, v, -, -, rfl⟩ := h
  refine ⟨hr, (chart_word v).entire.comp (Entire.comp (g := dil M⁻¹) ?_ (chart_word u).entire),
    ((chart_word u).entire_symm.comp ?_).comp (chart_word v).entire_symm⟩
  · rw [funext (dil_apply (inv_ne_zero hM))]
    exact entire_poly (IsPoly.id.const_smul _)
  · rw [funext (dil_symm_apply (inv_ne_zero hM))]
    exact entire_poly (IsPoly.id.const_smul _)

end

/-! ### Extracting nominal bounds -/

variable {q : Problem d} {port : Door d} {k : ℕ} {M R θ N ρ τ : ℝ}
  {K : Set (PC d)} {e : m.Edge}

/-- At our chosen radix: certified, placements sufficiently small.
`ρ` is a convenient upper bound even after precomposition with the edge map. -/
structure Tuned (s : Scheme m) (q : Problem d) (port : Door d) (k : ℕ) (M R θ N ρ τ : ℝ) : Prop
    extends s.Certified q port k R N M τ where
  order : 1 ≤ k
  region : 1 ≤ R
  θpos : 0 < θ
  positive : 0 < ρ
  quarter : ρ < 1 / 4
  half : ρ < θ / 2
  plain : N⁻¹ ≤ ρ
  growth : (k + 1).factorial * N⁻¹ * max 1 R ^ (k + 1) ≤ ρ

structure ReadInfo (k : ℕ) (M ρ : ℝ) (K : Set E) (r : Read m) : Prop
    extends r.Small k ρ K where
  chart : Chart r.before (M ^ 2)⁻¹

namespace ReadInfo
variable {r : Read m}

theorem contracts (h : ReadInfo k M ρ K r) {a : ℝ} (ha : ρ < a) :
    Contracts r.before K a := by
  intro x hx
  have h := (h.bound x hx).norm_fderiv_le (Nat.succ_pos k)
  rw [fderiv_sub_const] at h
  exact h.trans_lt ha

theorem enters (h : ReadInfo k M ρ K r) (hρ : ρ < 1 / 4) :
    Enters 1 K 1 r.edge.K r.before :=
  ⟨h.convex, h.inside, h.contracts (hρ.trans_eq (by norm_num))⟩

end ReadInfo

structure PuffInfo (k : ℕ) (R : ℝ) (K : Set E) (φ : E ≃ E) : Prop where
  chart : Chart φ 1
  bound : ∀ x ∈ K, CBound (k + 1) φ x R

/-- Bundle of placement bounds for a move. -/
def MoveInfo (k : ℕ) (M R ρ : ℝ) (K : Set E) : Move m → Prop
  | .read r _ => ReadInfo k M ρ K r
  | .inflate φ _ => PuffInfo k R K φ

theorem MoveInfo.legal {j : Move m} (h : MoveInfo k M R ρ K j) (hρ : ρ < 1 / 4) :
    Legal 1 K j := by
  cases j with
  | read =>
    rw [MoveInfo] at h
    exact ⟨⟨_, h.chart⟩, h.enters hρ⟩
  | inflate =>
    rw [MoveInfo] at h
    exact ⟨_, h.chart⟩

theorem disk_compact : IsCompact m.disk := isCompact_closedBall ..

theorem disk_in : ball (0 : E) m.radius ⊆ interior m.disk :=
  interior_maximal ball_subset_closedBall isOpen_ball

namespace Tuned
variable (h : Tuned s q port k M R θ N ρ τ)
include h

theorem one : 1 ≤ M := one_le_two.trans h.radix
theorem pos : 0 < M := zero_lt_two.trans_le h.radix
theorem reg : m.Regular q.patch := h.enlarges.toRegular
theorem cal : Scale.Placed s := Scale.placed h.toPlanned
theorem compact (e : m.Edge) : IsCompact e.K := (h.reg.edge e).compact

theorem gate : Gate m k := ⟨h.order, h.compact, chart_G⟩

theorem setup (hK : IsCompact K) : Setup s k 1 K :=
  ⟨h.order, h.compact, h.cal, one_pos, hK⟩

theorem subset_disk (e : m.Edge) : e.K ⊆ m.disk :=
  (h.reg.input e).trans ball_subset_closedBall

theorem G_maps (e : m.Edge) : MapsTo e.G e.K (interior m.disk) :=
  fun _ hx => disk_in (h.reg.output e ⟨_, hx, rfl⟩)

theorem port_ok : port.Valid := h.valid.door _ h.door

theorem box (b : Bool) : port.box b ⊆ interior m.disk :=
  fun _ hx => disk_in (closedBall_subset_ball h.enlarges.radius
    (h.valid.room ⟨port, h.door, b, hx⟩))

theorem band (b : Bool) : port.band M b ⊆ m.disk :=
  (h.port_ok.band_box h.one b).trans ((h.box b).trans interior_subset)

theorem compact_band (b : Bool) : IsCompact (port.band M b) :=
  h.port_ok.band_compact h.pos b

theorem model_maps (b : Bool) :
    MapsTo (port.model M b) (port.band M b) (interior m.disk) :=
  (h.port_ok.model_box h.one b).mono_right (h.box b)

theorem plain_read {r : Read m} {L : Set E} (hK : K ⊆ L)
    (hc : IsPlacement M r.before) (hr : r.Small k N⁻¹ L) :
    ReadInfo k M ρ K r :=
  ⟨⟨hr.convex, fun _ hx => hr.inside (hK hx), hr.site,
    fun x hx => (hr.bound x (hK hx)).mono h.plain⟩, chart_placement hc h.pos.ne'⟩

theorem through (e : m.Edge) : ∀ r ∈ s.reads e, ReadInfo k M ρ e.K r :=
  fun _ hr => h.plain_read Subset.rfl (h.through_placement e _ hr) (h.through_small e _ hr)

theorem at_source (hK : K ⊆ m.disk) (p : m.Phase) :
    ∀ r ∈ s.chart p, ReadInfo k M ρ K r :=
  fun _ hr => h.plain_read hK (h.chart p _ hr) (h.chart_small p _ hr)

theorem at_target (e : m.Edge) : ∀ r ∈ s.chart e.tgt,
    ReadInfo k M ρ e.K {r with before := e.G.trans r.before} := by
  intro r hr
  have hc := (h.chart _ _ hr).pre (h.reg.edge e).dyadic
  have hs := h.chart_small _ _ hr
  have hm : MapsTo e.G e.K m.disk := (h.G_maps e).mono_right interior_subset
  exact ⟨⟨hs.convex, hs.inside.comp hm, hs.site, fun x hx =>
    ((hs.bound _ (hm hx)).comp (h.bounded e x hx)).mono h.growth⟩, chart_placement hc h.pos.ne'⟩

theorem norm_disk {x : E} (hx : x ∈ m.disk) : ‖x‖ ≤ R := by
  rw [Machine.disk, mem_closedBall, dist_zero_right] at hx
  exact hx.trans h.disk_size

theorem puff_id (hK : K ⊆ m.disk) : PuffInfo k R K (.refl _) :=
  ⟨.refl, fun _ hx => CBound.id.mono (max_le h.region (h.norm_disk (hK hx)))⟩

theorem correct (p : m.Phase) : ∀ j ∈ s.correct p, MoveInfo k M R ρ m.disk j := by
  rw [Scheme.correct, List.forall_mem_cons, insertions, List.forall_mem_map]
  exact ⟨h.puff_id Subset.rfl, h.at_source Subset.rfl p⟩

theorem script (e : m.Edge) (b : Bool) : ∀ j ∈ s.script e b, MoveInfo k M R ρ e.K j :=
  Scheme.script_all (h.puff_id (h.subset_disk e)) (h.at_source (h.subset_disk e) _)
    (h.through e) (show PuffInfo .. from ⟨chart_G e, h.bounded e⟩) (h.at_target e)
    (fun j => by cases j <;> exact id) b

theorem script_length (e : m.Edge) (b : Bool) : ((s.script e b).length : ℝ) ≤ 4 * M := by
  have h1 : ((s.reads e).length : ℝ) ≤ M := by
    have hh := h.len_ub
    rwa [← h.length e, Scheme.sub, List.length_map] at hh
  have h2 : ((s.chart e.src).length : ℝ) + 1 + (s.reads e).length +
      ((s.chart e.tgt).length + 1) ≤ 4 * M := by
    est [h1, h.chart_length e.src, h.chart_length e.tgt, h.radix]
  cases b <;> simpa only [Scheme.script, Bool.false_eq_true, ↓reduceIte,
    undo, List.length_map, List.length_reverse, List.length_append, Scheme.correct,
    insertions, List.length_cons, Nat.cast_add, Nat.cast_one] using h2

theorem ok {l : List (Move m)} (hl : ∀ j ∈ l, MoveInfo k M R ρ K j) : PathOK 1 K l :=
  fun _ hj => (hl _ hj).legal h.quarter

/-! ### Stability -/

omit h in
theorem path_step {req patch holes model} (hp : s.Planned req M patch holes model) (e : m.Edge) (b : Bool) :
    path s (s.script e b) = fun T => lookup e b (s.step T) :=
  funext (fun T => hp.run_script T e b)

theorem stable_step (e : m.Edge) (b : Bool) :
    Stable k 1 e.K (fun T => lookup e b (s.step T)) (fun _ => 1) := by
  have hs := (h.setup (h.compact e)).path (h.ok (h.script e b))
  rwa [total_script, factorPower_zero, path_step h.toPlanned] at hs

theorem stable_emb (p : m.Phase) :
    Stable k 1 m.disk (fun T => s.emb T p) (s.ratio M) := by
  have hs := (h.setup disk_compact).path (h.ok (h.correct p))
  rw [total_correct] at hs
  have hs := hs.mark h.order (chart_placement (h.base p) h.pos.ne')
  simp only [factorPower_one, ← inv_pow] at hs
  exact hs

theorem stable_through (e : m.Edge) (u) (i : m.Edge) (hi : u ++ [i] <+: s.sub e) :
    Stable k 1 e.K (fun T => s.place T e u) (s.ratio M) ∧
    MapsTo (s.place nominal e u) e.K (interior i.K) ∧
    Contracts (s.place nominal e u) e.K (θ / 2) := by
  have hs := (h.stable_emb e.src).shrink one_pos le_rfl (h.compact e) (h.subset_disk e)
  have hl := h.through_along e
  rw [← s.emb_nominal e.src] at hl
  obtain ⟨hs, r, hr, rfl, he⟩ := h.gate.walk_step hs hl
    (fun _ hr => (h.through e _ hr).enters h.quarter) hi
  change s.place nominal e u = _ at he
  rw [he]
  exact ⟨hs, (h.through _ _ hr).inside, (h.through _ _ hr).contracts h.half⟩

theorem stable_act (e : m.Edge) :
    Stable k 1 e.K (fun T : Table m => T.act e) (fun _ => 1) :=
  ((chart_G e).mark_iff h.order).mp (stable_lookup k e false (h.compact e))

/-- Width multiplier for links. -/
structure Width (s : Scheme m) (port : Door d) (M a : ℝ) : Prop where
  pos : 0 < a
  le : a ≤ 1
  enters (b : Bool) : ∀ r ∈ s.links b, Enters a (port.band M b) 1 r.edge.K r.before

theorem width : ∃ a, Width s port M a := by
  have he : ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ b, ∀ r ∈ s.links b,
      Enters a (port.band M b) 1 r.edge.K r.before := by
    refine eventually_all.mpr fun b => (eventually_all_finite (s.links b).finite_toSet).mpr ?_
    intro r hr
    exact eventual_enters (h.compact_band b) one_pos (h.link_convex b r hr)
      (chart_placement (h.link_placement b r hr) h.pos.ne').entire (h.link_inside b r hr)
  obtain ⟨a, ha, he⟩ := ((eventually_Ioc one_pos).and he).exists
  exact ⟨a, ha.1, ha.2, he⟩

variable {a : ℝ}

theorem stable_link (ha : Width s port M a) (b : Bool) :
    Stable k a (port.band M b) (fun T => s.link T b) (s.ratio M) ∧
    Stable k a (port.band M b) (fun T => s.linkStart T b) (s.ratio M) :=
  h.gate.link h.toPlanned
    ((h.stable_emb _).shrink ha.pos ha.le (h.compact_band b) (h.band b)) (ha.enters b)

theorem stable_link_read (ha : Width s port M a)
    (b : Bool) (u) (i : m.Edge) (hi : u ++ [i] <+: s.linkPath b) :
    Stable k a (port.band M b) (fun T => s.linkPlace T b u) (s.ratio M) ∧
    Enters a (port.band M b) 1 i.K (s.linkPlace nominal b u) := by
  obtain ⟨φ, hl⟩ := linkAlong h.toPlanned b
  obtain ⟨hs, r, hr, rfl, he⟩ := h.gate.walk_step (h.stable_link ha b).2 hl (ha.enters b) hi
  change s.linkPlace nominal b u = _ at he
  rw [he]
  exact ⟨hs, ha.enters b r hr⟩

theorem stable (ha : Width s port M a) {f : Obs m} (hw : Watch s port M f K) :
    ∃ R', Stable k a K f R' := by
  cases hw with
  | table e b =>
    exact ⟨_, (stable_lookup k e b (h.compact e)).shrink ha.pos ha.le (h.compact e) Subset.rfl⟩
  | emb p =>
    exact ⟨_, (h.stable_emb p).shrink ha.pos ha.le disk_compact Subset.rfl⟩
  | link b => exact ⟨_, (h.stable_link ha b).1⟩
  | place e u i hi =>
    exact ⟨_, (h.stable_through e u i hi).1.shrink ha.pos ha.le (h.compact e) Subset.rfl⟩
  | linkPlace b u i hi => exact ⟨_, (h.stable_link_read ha b u i hi).1⟩

end Tuned

/-! ### All observations, uniformly -/

/-- Evaluations at family centers, with tolerance going to zero. -/
private def tables (m : Machine d) (k : ℕ) : Filter (Table m) :=
  map (fun A : Fam m => A.T A.center)
    (tiny.bind fun u => 𝓟 {A | A.Good k u.t u.ε})

private theorem at_center {P : Table m → Prop}
    (h : ∀ᶠ u in tiny, ∀ {A : Fam m}, A.Good k u.t u.ε →
      ∀ p ∈ ball A.center A.width, P (A.T p)) :
    ∀ᶠ T in tables m k, P T := by
  refine eventually_map.mpr (eventually_bind.mpr (h.mono fun _ h =>
    eventually_principal.mpr fun A hg => h hg _ (mem_ball_self A.width_pos)))

namespace Tuned

variable {a : ℝ} (h : Tuned s q port k M R θ N ρ τ)
include h

private theorem clear {l : List (Move m)} (hl : ∀ j ∈ l, MoveInfo k M R ρ K j)
    (hK : IsCompact K) : ∀ᶠ T in tables m k, s.Clear T l K θ :=
  (h.setup hK).clear (h.ok hl) h.θpos (fun _ _ hj =>
    ReadInfo.contracts (hl _ hj) h.half)

private theorem emb_safe (p : m.Phase) :
    ∀ᶠ T in tables m k,
      Conformal (s.emb T p) m.disk (s.ratio M T) ∧
      MapsTo (s.emb T p) m.disk (interior m.disk) ∧
      Contracts (s.emb T p) m.disk θ ∧ s.Clear T (s.correct p) m.disk θ := by
  have hs := h.stable_emb p
  apply Eventually.and (at_center hs.ratio)
  apply Eventually.and (at_center (hs.maps isOpen_interior
    (by rw [s.emb_nominal]; exact h.base_in p)))
  refine Eventually.and (at_center (hs.contracts h.order h.θpos ?_))
    (h.clear (h.correct p) disk_compact)
  rw [s.emb_nominal]
  exact fun x hx => (h.shrink p x hx).trans_lt (h.plain.trans_lt h.half)

private theorem separated (p p' : m.Phase) :
    ∀ᶠ T in tables m k, p ≠ p' → Disjoint (s.emb T p '' m.disk) (s.emb T p' '' m.disk) :=
  eventually_all.mpr fun hn =>
    at_center ((h.stable_emb p).disjoint (h.stable_emb p')
      (by rw [s.emb_nominal, s.emb_nominal]; exact h.separate p p' hn))

private theorem edge_safe (e : m.Edge) :
    ∀ᶠ T in tables m k,
      MapsTo (T.act e) e.K (interior m.disk) ∧
      (∀ b, s.Clear T (s.script e b) e.K θ) ∧
      ∀ u i, u ++ [i] <+: s.sub e →
        MapsTo (s.place T e u) e.K (interior i.K) ∧
        Conformal (s.place T e u) e.K (s.ratio M T) ∧
        Contracts (s.place T e u) e.K θ := by
  apply Eventually.and (at_center ((h.stable_act e).maps isOpen_interior (h.G_maps e)))
  apply Eventually.and (eventually_all.mpr fun b => h.clear (h.script e b) (h.compact e))
  refine eventually_step fun u i hi => ?_
  obtain ⟨hs, hm, hc⟩ := h.stable_through e u i hi
  apply Eventually.and (at_center (hs.maps isOpen_interior hm))
  apply Eventually.and (at_center hs.ratio)
  exact at_center (hs.contracts h.order h.θpos hc)

private theorem link_safe (ha : Width s port M a) (b : Bool) :
    ∀ᶠ T in tables m k,
      Conformal (s.link T b) (port.band M b) (s.ratio M T) ∧
      MapsTo (s.link T b) (port.band M b) (interior m.disk) ∧
      ∀ u i, u ++ [i] <+: s.linkPath b →
        MapsTo (s.linkPlace T b u) (port.band M b) (interior i.K) ∧
        MapsTo ((s.linkPlace T b u).trans (T i)) (port.band M b) (interior i.K) ∧
        Conformal (s.linkPlace T b u) (port.band M b) (s.ratio M T) := by
  have hs := (h.stable_link ha b).1
  apply Eventually.and (at_center hs.ratio)
  apply Eventually.and (at_center (hs.maps isOpen_interior
    (by rw [h.link_nominal]; exact h.model_maps b)))
  refine eventually_step fun u i hi => ?_
  obtain ⟨hs, he⟩ := h.stable_link_read ha b u i hi
  have hs' := h.gate.post_lookup he hs false
  apply Eventually.and (at_center (hs.maps isOpen_interior he.maps))
  refine Eventually.and ?_ (at_center hs.ratio)
  exact at_center (hs'.maps isOpen_interior (by rw [post_lookup_nominal]; exact he.maps))

private theorem table_safe :
    ∀ᶠ T in tables m k, T.Regular ∧ 1 / 2 < s.factor T ∧ s.factor T < 2 := by
  apply at_center
  filter_upwards [h.cal.safe k] with _ hs
  exact fun hg _ hp => ⟨hg.regular _ hp, hs.real hg hp⟩

theorem safe : ∀ᶠ u in tiny, ∀ {A : Fam m}, A.Good k u.t u.ε →
    s.Safe q.q M θ (A.T A.center) (port.band M) := by
  have := h.reg.finite_edge
  have := h.reg.finite
  obtain ⟨_, ha⟩ := h.width
  change ∀ᶠ T in tables m k, s.Safe q.q M θ T (port.band M)
  filter_upwards [h.table_safe, eventually_all.mpr h.emb_safe,
    eventually_all.mpr h.edge_safe, eventually_all.mpr (h.link_safe ha),
    eventually_all.mpr fun p => eventually_all.mpr (h.separated p)] with T ht hp he hl hd
  exact {
    regular := ht.1
    factor := ht.2
    actual_in := fun e => (he e).1
    through := fun e => (he e).2.2
    script := fun e => (he e).2.1
    emb := fun p => (hp p).1
    emb_in := fun p => (hp p).2.1
    emb_contracts := fun p => (hp p).2.2.1
    correct := fun p => (hp p).2.2.2
    separated := hd
    link := fun b => (hl b).1
    link_in := fun b => (hl b).2.1
    link_read := fun b => (hl b).2.2
  }

theorem step : ∀ᶠ u in tiny, ∀ {A : Fam m}, A.Good k u.t u.ε → (A.next s).Regular u.t := by
  have := h.reg.finite_edge
  filter_upwards [eventually_all.mpr fun e => eventually_all.mpr fun b =>
    (h.stable_step e b).hol.and (h.stable_step e b).ratio] with u hu
  intro A hg
  refine ⟨fun _ hp e b => (hu e b).2 hg _ hp, fun e b => ?_⟩
  have hh := (hu e b).1 hg
  rw [one_mul] at hh
  exact hh

end Tuned

/-- There are finitely many observations. -/
theorem eventually_watch {ι : Type*} {F : Filter ι} {P : ι → Obs m → Set E → Prop}
    {patch} (hm : m.Regular patch) (h : ∀ ⦃f K⦄, Watch s port M f K → ∀ᶠ i in F, P i f K) :
    ∀ᶠ i in F, ∀ ⦃f K⦄, Watch s port M f K → P i f K := by
  have := hm.finite_edge
  have := hm.finite
  have hp (e : m.Edge) : ∀ᶠ i in F, ∀ u j, u ++ [j] <+: s.sub e →
      P i (fun T => s.place T e u) e.K :=
    eventually_step (fun _ _ hj => h (.place _ _ _ hj))
  have hl (b : Bool) : ∀ᶠ i in F, ∀ u j, u ++ [j] <+: s.linkPath b →
      P i (fun T => s.linkPlace T b u) (port.band M b) :=
    eventually_step (fun _ _ hj => h (.linkPlace _ _ _ hj))
  filter_upwards [eventually_all.mpr hp, eventually_all.mpr hl,
    eventually_all.mpr fun e => eventually_all.mpr fun b => h (.table e b),
    eventually_all.mpr fun p => h (.emb p), eventually_all.mpr fun b => h (.link b)]
    with i hp hl ht he hb
  intro _ _ hw
  cases hw with
  | table => exact ht _ _
  | emb => exact he _
  | link => exact hb _
  | place _ _ _ hj => exact hp _ _ _ hj
  | linkPlace _ _ _ hj => exact hl _ _ _ hj

theorem Tuned.works (h : Tuned s q port k M R θ N ρ τ) :
    ∃ a > 0, ∃ B > 0, ∀ᶠ u in tiny, Works s q port M θ k u.t u.ε a B := by
  obtain ⟨a, ha⟩ := h.width
  have hol : ∀ᶠ u in tiny, ∀ ⦃f K⦄, Watch s port M f K → ∀ {A : Fam m},
      A.Good k u.t u.ε → A.Evol (a * u.t) K f := by
    refine eventually_watch h.reg fun _ _ hw => ?_
    obtain ⟨_, hs⟩ := h.stable ha hw
    exact hs.hol
  have hc : ∀ᶠ B in atTop, ∀ᶠ u in tiny, ∀ ⦃f K⦄, Watch s port M f K → Control k a K f u B := by
    change ∀ᶠ i in atTop.curry tiny, ∀ ⦃f K⦄, Watch s port M f K → Control k a K f i.2 i.1
    refine eventually_watch h.reg fun _ _ hw => ?_
    obtain ⟨_, hs⟩ := h.stable ha hw
    exact hs.control
  obtain ⟨B, hn, hc⟩ := ((eventually_ge_atTop (Scale.cost s)).and hc).exists
  refine ⟨a, ha.pos, B, (Scale.cost_pos _).trans_le hn, ?_⟩
  filter_upwards [h.safe, h.step, hol, hc] with u hs ht hh hc
  refine ⟨hs, ht, fun hg => (h.cal.model hg).1,
    fun hg _ _ hw => ⟨hh hw hg, fun p => (hc hw).size ⟨_, p⟩ hg⟩,
    fun hr hcl hd => ⟨(h.cal.compare hr hcl hd).trans ?_, fun hw => (hc hw).diff hr hcl hd⟩⟩
  exact mul_le_mul_of_nonneg_right hn hd.le

end OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal.Contract
