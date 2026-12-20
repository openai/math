module
public import OAI.NumberTheory.HeckeWeil.T.Volume.Band

/-!
# Transport via an atom
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.T

open OAI.NumberTheory.Transcendence Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis (View)
open Filter Topology
open scoped Classical

variable {K R X Y : Type} [Field K] [Finite R] [Finite X] [Finite Y]

open Gen

variable {C : Tariff K} {r : ℝ} {s : Finset Plane} {g h : Gen K R} {c : ℝ}

namespace Price

variable (P : Price Site C) (r)

lemma band_get {r} (p : Gets C r s c g h) (a : Site) (w : R → ℝ) :
    P.band r g a w ≤ P.band r h a w + ↑c :=
  p.k_solo P (View.separates_atom ..) (Ctx.slotScore ..)

/-! Also allow arbitrary fixed sites, needed when left sent to infinity
with right fixed in strip comparison. -/

variable {V : View Site X} {W : View Site Y} {u : X → ℝ} {v : Y → ℝ}

/-- Generalized fee pricing. -/
def deck (V : View Site X) (u : X → ℝ) (T : Matrix R X K) (a : Site) (w : R → ℝ) :=
  P.score ((View.atom a R).prod V) (pairScore w u) (Function.uncurry T)

omit [Finite X] in
lemma squeezed_view {S : Type} {V : View S X} (hx : V.Separates) :
    V.map (fun _ => (0 : Site)) = View.atom 0 _ := by
  ext a x y
  constructor
  · rintro h rfl; exact hx (fun i => h i rfl)
  · rintro h i e
    rw [show x = y from h e.symm]

omit [Field K] [Finite R] in
lemma squeezed (g : Gen K R) :
    g.view.map (fun _ => (0 : Site)) = View.atom 0 g.X :=
  squeezed_view g.sep

lemma deck_transport (hx : V.Separates) (hy : W.Separates)
    (hu : V.Score u) (hv : W.Score v)
    (A : Matrix Y X K) {T : Matrix R X K} {U : Matrix R Y K}
    (eh : ∀ i y, U i y = mv A (T i) y) :
    ∃ c : ℝ, ∀ (P : Price Site C) a w, P.deck W v U a w ≤ P.deck V u T a w + ↑c := by
  obtain ⟨m, hm⟩ : ∃ m : ℝ, C.toll u v A ≤ ↑m := by
    cases C.toll u v A
    · exact ⟨0, bot_le⟩
    · exact ⟨_, le_rfl⟩
  refine ⟨freight V id (fun _ => 0) + m + freight W (fun _ => 0) id,
    fun Q a w => ?_⟩
  have ineq := ((Q.flux_map V id (fun _ => 0)).prod_left _).score
    ((Ctx.slotScore a w).prod (hu.map _)) (Function.uncurry T)
  have out := ((Q.flux_map W (fun _ => 0) id).prod_left _).score
    ((Ctx.slotScore a w).prod (hv.map _)) (Function.uncurry U)
  rw [View.map_id, squeezed_view hx] at ineq
  rw [View.map_id, squeezed_view hy] at out
  rw [WithBot.coe_add, WithBot.coe_add, ← add_assoc, ← add_assoc]
  refine out.trans (add_le_add_left ?_ _)
  exact (Q.sc_slot (View.separates_atom ..) (Ctx.slotScore a w)
    (Ctx.slotScore 0 u) (Ctx.slotScore 0 v) (IsLocal.atom _ A)
    (T := Function.uncurry T) (U := Function.uncurry U) eh).trans (add_le_add ineq hm)

lemma transport (hg : g.Full) (h : Gen K R) :
    ∃ c : ℝ, ∀ (P : Price Site C) a w, P.band r h a w ≤ P.band r g a w + ↑c := by
  let := Fintype.ofFinite R
  let := Fintype.ofFinite g.X
  obtain ⟨B, hB⟩ := full_iff_exists_mul.mp hg
  let A := (B * h.T).transpose
  have eh (i y) : h.T i y = mv A (g.T i) y := by
    rw [mv_apply]; simp only [A, Matrix.transpose_apply, mul_comm _ (g.T i _)]
    change _ = (g.T * (B * h.T)) _ _
    rw [← Matrix.mul_assoc, hB, Matrix.one_mul]
  exact deck_transport (sep_map g.sep _) (sep_map h.sep _) (g.hs.map _) (h.hs.map _) A eh

lemma fee_gap (hg : g.Full) (hh : h.Full) [Nonempty R] :
    ∃ m, ∀ (P : Price Site C) J w,
      |P.feeReal r g J w - P.feeReal r h J w| ≤ m := by
  obtain ⟨c, hc⟩ := transport (C := C) r hg h
  obtain ⟨d, hd⟩ := transport (C := C) r hh g
  refine ⟨max c d, fun Q J w => ?_⟩
  specialize hc Q (hub J) w
  specialize hd Q (hub J) w
  rw [← Q.fee_coe r hg.tensor_ne_zero, ← Q.fee_coe r hh.tensor_ne_zero,
    ← WithBot.coe_add, WithBot.coe_le_coe] at hc hd
  exact abs_sub_le_iff.mpr ⟨le_max_of_le_right (by linarith), le_max_of_le_left (by linarith)⟩

lemma dist0 (J : ℝ) : dist (hub J) (cloud r 0) = |J| := by
  rw [show cloud r 0 = 0 by simp [cloud], dist_zero_right, norm_hub]

end Price

/-- Hub rent. -/
def rent (C : Tariff K) (R : Type) (J : ℝ) := (J + C.c) * Real.log (Nat.card R)

namespace Price
variable (P : Price Site C) (r)

/-- Hub price net of rent. -/
def net (g : Gen K R) (J : ℝ) := P.hubReal r g J - rent C R J

lemma net_empty [IsEmpty R] (g : Gen K R) (J : ℝ) : P.net r g J = 0 := by
  simp [net, hub_empty, rent]

lemma net_bound (hg : g.Full) :
    ∃ m, ∀ (P : Price Site C) J, 0 ≤ J → |P.net r g J| ≤ m := by
  cases isEmpty_or_nonempty R
  · exact ⟨0, by simp [net_empty]⟩
  obtain ⟨m, hm⟩ := fee_gap (C := C) r hg (full_wire K R 0)
  refine ⟨m, fun Q J hJ => ?_⟩
  specialize hm Q J 0
  rw [← hub_fee, ← hub_fee, hub_wire, dist0, abs_of_nonneg hJ] at hm
  exact hm

lemma net_anti (hg : g.Full) : Antitone (P.net r g) := by
  intro I J hij
  cases isEmpty_or_nonempty R
  · rw [net_empty, net_empty]
  have h := P.band_dist r g 0 (hub I) (hub J)
  rw [dist_hub, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hij), ← hub_band, ← hub_band,
    ← P.hub_coe r hg.tensor_ne_zero, ← P.hub_coe r hg.tensor_ne_zero,
    ← WithBot.coe_add, WithBot.coe_le_coe] at h
  unfold net rent
  linarith

lemma net_lim (hg : g.Full) : Tendsto (P.net r g) atTop (𝓝 (P.vol r g)) := by
  cases isEmpty_or_nonempty R
  · simp [vol, funext (P.net_empty r g)]
  obtain ⟨m, hm⟩ := net_bound (C := C) r hg
  have bb : BddBelow (Set.range (P.net r g)) :=
    ⟨-m, by rintro _ ⟨J, rfl⟩
            exact (abs_le.mp (hm P (max J 0) (le_max_right ..))).1.trans
              (P.net_anti r hg (le_max_left ..))⟩
  have h := tendsto_atTop_ciInf (P.net_anti r hg) bb
  rw [vol, ite_eq_left ‹Nonempty R›]
  change Tendsto _ _ (𝓝 (limUnder atTop (P.net r g)))
  rwa [h.limUnder_eq]

lemma net_ge (hg : g.Full) (J : ℝ) : P.vol r g ≤ P.net r g J :=
  (P.net_anti r hg).le_of_tendsto (P.net_lim r hg) J

lemma vol_bnd (hg : g.Full) : Bounded (fun P : Price Site C => P.vol r g) := by
  obtain ⟨m, hm⟩ := net_bound (C := C) r hg
  exact ⟨m, fun Q => le_of_tendsto (Q.net_lim r hg).abs
    ((eventually_ge_atTop 0).mono (hm Q))⟩

lemma total_bnd (hg : g.Full) : Bounded (fun P : Price Site C => P.total r g) :=
  (Bounded.const _).mul (vol_bnd r hg)

end Price

end OAI.NumberTheory.HeckeWeil.T
