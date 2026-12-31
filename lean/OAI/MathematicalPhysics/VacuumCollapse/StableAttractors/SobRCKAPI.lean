module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobRCKDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CBd
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPD
import Mathlib.Topology.ExtendFrom
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcLineJet -- internal
import Mathlib.Data.Set.Finite.List
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Basic API for CKSpace

Completeness; `CKOn`/`CKBd` (Cᵏ on the interior with bounded jets continuous to
boundary); boundary limits under a cone condition with one derivative
loss (`LipDomain.ckBd_of_succ`); basic operations.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

open Filter Set
open scoped Topology Accelerate FastAdditive

variable {E F ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

namespace CKSpace

/-- Pass a coordinate-line derivative through a uniform limit. -/
private theorem limit_line {P : Type} {l : Filter P} [l.NeBot]
    {u v : P → E → F} {f g : E → F}
    (hu : TendstoUniformly u f l) (hv : TendstoUniformly v g l)
    {s : Set E} (hs : IsOpen s) {x e : E} (hx : x ∈ s)
    (h : ∀ n y, y ∈ s → HasLineDerivAt ℝ (u n) (v n y) y e) :
    HasLineDerivAt ℝ f (g x) x e := /-impl-/ by
  let L (t : ℝ) := x + t • e
  have hc : Continuous L := continuous_const.add (continuous_id.smul continuous_const)
  have h0 : L 0 = x := by simp [L]
  have hd : HasDerivAt (f ∘ L) ((g ∘ L) 0) 0 := by
    apply hasDerivAt_of_tendstoUniformlyOn (f := fun n => u n ∘ L)
      (hs.preimage hc) (hv.comp L).tendstoUniformlyOn _
      (fun t _ => hu.tendsto_at _) (show L 0 ∈ s from h0.symm ▸ hx)
    exact Eventually.of_forall fun n t ht => line_shift (h n _ ht)
  rw [Function.comp_apply, h0] at hd
  exact hd

variable [Axes E ι] {s : Set E} {k : ℕ}

theorem jet_mk (f : List ι → E → F) (h : Good k s f) :
    (mk f h).jet = f := rfl

section Algebra
variable (f g : CKSpace k s F) (c : ℝ)

@[simp] theorem jet_zero : (0 : CKSpace k s F).jet = 0 := rfl
@[simp] theorem jet_add : (f + g).jet = f.jet + g.jet := rfl
@[simp] theorem jet_neg : (-f).jet = -f.jet := rfl
@[simp] theorem jet_sub : (f - g).jet = f.jet - g.jet := rfl
@[simp] theorem jet_smul : (c • f).jet = c • f.jet := rfl

@[simp] theorem val_zero : (0 : CKSpace k s F).val = 0 := rfl
@[simp] theorem val_add : (f + g).val = f.val + g.val := rfl
@[simp] theorem val_neg : (-f).val = -f.val := rfl
@[simp] theorem val_sub : (f - g).val = f.val - g.val := rfl
@[simp] theorem val_smul : (c • f).val = c • f.val := rfl
end Algebra

theorem dist_jet_le (f g : CKSpace k s F) (w) (x) :
    dist (f.jet w x) (g.jet w x) ≤ dist f g := by
  rw [dist_eq_norm, dist_eq_norm]
  exact (f-g).bound w x

/-- Evaluation of a jet component at a point. -/
def eval (w : List ι) (x : E) : CKSpace k s F →L[ℝ] F :=
  LinearMap.mkContinuous
    { toFun := fun u => u.jet w x
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1 fun u => (u.bound w x).trans (one_mul _).symm.le

theorem eval_apply (w : List ι) (x : E) (u : CKSpace k s F) :
    eval w x u = u.jet w x := rfl

instance [CompleteSpace F] : CompleteSpace (CKSpace k s F) := by
  apply Metric.complete_of_cauchySeq_tendsto
  intro u hu
  have hex (w) (x) : ∃ y, Tendsto (fun n => (u n).jet w x) atTop (𝓝 y) :=
    cauchySeq_tendsto_of_complete ((eval w x).uniformContinuous.comp_cauchySeq hu)
  choose f hf using hex
  have close (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ n in atTop, ∀ w x, dist (f w x) ((u n).jet w x) ≤ ε := by
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu ε hε
    exact (eventually_ge_atTop N).mono fun n hn w x =>
      le_of_tendsto ((hf w x).dist tendsto_const_nhds)
        ((eventually_ge_atTop N).mono fun m hm =>
          (dist_jet_le ..).trans (hN m hm n hn).le)
  have ht (w) : TendstoUniformly (fun n => (u n).jet w) (f w) atTop :=
    Metric.tendstoUniformly_iff.mpr fun ε hε =>
      (close _ (half_pos hε)).mono fun n hn x =>
        lt_of_le_of_lt (hn w x) (half_lt_self hε)
  have hg : Good k s f := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact fun w => (ht w).tendstoUniformlyOn.continuousOn
        (Eventually.of_forall (fun n => (u n).good.continuousOn w)).frequently
    · exact fun w x hx => tendsto_nhds_unique (hf w x)
        (tendsto_const_nhds.congr (fun n => ((u n).good.vanishes w x hx).symm))
    · exact fun i w hw x hx => limit_line (ht _) (ht _) isOpen_interior hx
        (fun n => (u n).good.deriv i w hw)
    · obtain ⟨n, hn⟩ := (close _ zero_lt_one).exists
      refine ⟨1 + ‖u n‖, fun w x => ?_⟩
      rw [← dist_zero_right]
      refine (dist_triangle _ _ _).trans (add_le_add (hn w x) ?_)
      rw [dist_zero_right]
      exact (u n).bound w x
  refine ⟨mk f hg, Metric.tendsto_nhds.mpr fun ε hε =>
    (close _ (half_pos hε)).mono fun n hn => ?_⟩
  rw [dist_comm, dist_eq_norm]
  refine lt_of_le_of_lt (norm_le _ fun w x => ?_) (half_lt_self hε)
  exact le_trans (dist_eq_norm _ _).symm.le (hn w x)

theorem norm_le_of_interior (u : CKSpace k s F) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ w : List ι, w.length ≤ k → ∀ x ∈ interior s, ‖u.jet w x‖ ≤ r) : ‖u‖ ≤ r := by
  refine u.norm_le fun w x => ?_
  by_cases hx : k < w.length ∨ x ∉ closure (interior s)
  · rw [u.good.vanishes w x hx, norm_zero]
    exact hr
  push Not at hx
  exact le_on_closure (h w hx.1) (u.good.continuousOn w).norm continuousOn_const hx.2

theorem ext {u v : CKSpace k s F} (h : EqOn u.val v.val (interior s)) : u = v := by
  have hi (w : List ι) (hw : w.length ≤ k) : EqOn (u.jet w) (v.jet w) (interior s) := by
    induction w with
    | nil => exact h
    | cons i w ih =>
      intro x hx
      have hw' : w.length < k := hw
      exact (u.good.deriv i w hw' x hx).unique
        ((v.good.deriv i w hw' x hx).congr_of_eventuallyEq
          ((isOpen_interior.eventually_mem hx).mono fun _ hy => ih hw'.le hy))
  refine sub_eq_zero.mp (norm_le_zero_iff.mp
    ((u-v).norm_le_of_interior le_rfl fun w hw x hx => ?_))
  change ‖u.jet w x - v.jet w x‖ ≤ 0
  rw [hi w hw hx, sub_self, norm_zero]

theorem continuousOn (u : CKSpace k s F) :
    ContinuousOn u.val (closure (interior s)) :=
  u.good.continuousOn []

theorem ckBd (u : CKSpace k s F) : CKBd k u.val s ‖u‖ :=
  ⟨u, le_rfl, fun _ _ => rfl⟩

end CKSpace

variable [Axes E ι] {s t : Set E} {j k : ℕ} {f g : E → F} {r r' : ℝ} {x : E}

/-- Canonical representative in CKSpace (for CK functions). -/
def ckRep (k : ℕ) (f : E → F) (s : Set E) : CKSpace k s F :=
  Classical.epsilon fun u => EqOn u.val f (closure (interior s))

theorem CKOn.rep (hf : CKOn k f s) :
    EqOn (ckRep k f s).val f (closure (interior s)) := by
  obtain ⟨_, u, _, hu⟩ := hf
  exact Classical.epsilon_spec (p := fun u : CKSpace k s F => EqOn u.val f _) ⟨u, hu.symm⟩

namespace CKBd

theorem ckOn (h : CKBd k f s r) : CKOn k f s := ⟨r, h⟩

theorem rep (h : CKBd k f s r) : EqOn (ckRep k f s).val f (closure (interior s)) :=
  h.ckOn.rep

theorem norm_le (h : CKBd k f s r) : ‖ckRep k f s‖ ≤ r := by
  obtain ⟨u, hn, hu⟩ := id h
  rw [CKSpace.ext ((h.rep.trans hu).mono subset_closure)]
  exact hn

theorem nonneg (h : CKBd k f s r) : 0 ≤ r :=
  (norm_nonneg _).trans h.norm_le

theorem mono (h : CKBd k f s r) (hr : r ≤ r') : CKBd k f s r' :=
  ⟨_, h.norm_le.trans hr, h.rep.symm⟩

theorem congr (h : CKBd k f s r) (he : EqOn f g (closure (interior s))) :
    CKBd k g s r :=
  ⟨_, h.norm_le, he.symm.trans h.rep.symm⟩

theorem add (hf : CKBd k f s r) (hg : CKBd k g s r') :
    CKBd k (f + g) s (r + r') :=
  ⟨_, (norm_add_le ..).trans (add_le_add hf.norm_le hg.norm_le),
    fun _ hx => congrArg₂ (· + ·) (hf.rep hx).symm (hg.rep hx).symm⟩

theorem sub (hf : CKBd k f s r) (hg : CKBd k g s r') :
    CKBd k (f - g) s (r + r') :=
  ⟨_, (norm_sub_le ..).trans (add_le_add hf.norm_le hg.norm_le),
    fun _ hx => congrArg₂ (· - ·) (hf.rep hx).symm (hg.rep hx).symm⟩

theorem smul (hf : CKBd k f s r) (c : ℝ) : CKBd k (c • f) s (‖c‖ * r) :=
  ⟨_, (norm_smul_le c _).trans (mul_le_mul_of_nonneg_left hf.norm_le (norm_nonneg _)),
    fun _ hx => congrArg (c • ·) (hf.rep hx).symm⟩

theorem continuousOn (h : CKBd k f s r) : ContinuousOn f (closure (interior s)) :=
  (ckRep k f s).continuousOn.congr h.rep.symm

theorem norm_apply_le (h : CKBd k f s r) (hx : x ∈ closure (interior s)) :
    ‖f x‖ ≤ r := by
  rw [← h.rep hx]
  exact ((ckRep k f s).bound [] x).trans h.norm_le

/-- Introduce a CK bound using unnormalized jets. -/
theorem of_jet (hr : 0 ≤ r) (u : List ι → E → F)
    (he : EqOn f (u []) (closure (interior s)))
    (hc : ∀ w : List ι, w.length ≤ k → ContinuousOn (u w) (closure (interior s)))
    (hd : ∀ (i : ι) (w : List ι), w.length < k → ∀ x ∈ interior s,
      HasLineDerivAt ℝ (u w) (u (i :: w) x) x (axis E i))
    (hb : ∀ w : List ι, w.length ≤ k → ∀ x ∈ interior s, ‖u w x‖ ≤ r) :
    CKBd k f s r := by
  classical
  let v (w : List ι) (x) := if w.length ≤ k ∧ x ∈ closure (interior s) then u w x else 0
  have hv (w : List ι) (hw : w.length ≤ k) : EqOn (v w) (u w) (closure (interior s)) :=
    fun _ hx => ite_eq_left ⟨hw, hx⟩
  have hv' (w x) : ‖v w x‖ ≤ r := by
    unfold v
    split
    · rename_i h
      exact le_on_closure (hb w h.1) (hc w h.1).norm continuousOn_const h.2
    · rwa [norm_zero]
  have good : CKSpace.Good k s v := by
    refine ⟨?_, ?_, ?_, ⟨r, hv'⟩⟩
    · intro w
      by_cases hw : w.length ≤ k
      · exact (hc w hw).congr (hv w hw)
      · exact continuousOn_const.congr fun _ _ => ite_eq_right (fun h => hw h.1)
    · intro w x h
      exact ite_eq_right (fun hh => h.elim (not_lt_of_ge hh.1) (fun hx => hx hh.2))
    · intro i w hw x hx
      rw [hv (i :: w) hw (subset_closure hx)]
      exact (hd i w hw x hx).congr_of_eventuallyEq
        ((isOpen_interior.eventually_mem hx).mono fun _ hy => hv w hw.le (subset_closure hy))
  exact ⟨.mk v good, CKSpace.norm_le _ hv', he.trans (hv [] (Nat.zero_le _)).symm⟩

theorem mono' (h : CKBd k f s r) (hj : j ≤ k) (ht : interior t ⊆ interior s) :
    CKBd j f t r := by
  obtain ⟨u, hn, hu⟩ := h
  exact of_jet ((norm_nonneg _).trans hn) u.jet (hu.mono (closure_mono ht))
    (fun w _ => (u.good.continuousOn w).mono (closure_mono ht))
    (fun i w hw x hx => u.good.deriv i w (hw.trans_le hj) x (ht hx))
    (fun w _ x _ => (u.bound w x).trans hn)

theorem lower (h : CKBd k f s r) (hj : j ≤ k) : CKBd j f s r :=
  h.mono' hj Subset.rfl

theorem restrict (h : CKBd k f s r) (ht : t ⊆ s) : CKBd k f t r :=
  h.mono' le_rfl (interior_mono ht)

/-- Introduce CK bound from continuous extensions of interior derivatives. -/
theorem of_interior (hr : 0 ≤ r)
    (hf : ContinuousOn f (closure (interior s))) (hi : COn k f (interior s))
    (hc : ∀ w : List ι, w.length ≤ k → ∃ g,
      ContinuousOn g (closure (interior s)) ∧ EqOn g (pds w f) (interior s))
    (hb : ∀ w : List ι, w.length ≤ k → ∀ x ∈ interior s, ‖pds w f x‖ ≤ r) :
    CKBd k f s r := by
  choose! g hg he using hc
  refine of_jet hr g ?_ hg ?_ ?_
  · have h0 : ([] : List ι).length ≤ k := Nat.zero_le _
    exact (he [] h0).symm.of_subset_closure hf (hg [] h0) subset_closure Subset.rfl
  · intro i w hw x hx
    rw [he (i :: w) hw hx]
    have h : CAt 1 (pds w f) x := (hi x hx).pds w (by rw [add_comm]; exact_mod_cast hw)
    exact (h.diff1.hasFDerivAt.hasLineDerivAt _).congr_of_eventuallyEq
      ((isOpen_interior.eventually_mem hx).mono fun _ hy => he w hw.le hy)
  · intro w hw x hx
    rw [he w hw hx]
    exact hb w hw x hx

/-- Introduce CK bound from ambient regularity. -/
theorem of_cOn (hr : 0 ≤ r) (hc : COn k f (closure (interior s)))
    (hb : ∀ w : List ι, w.length ≤ k → ∀ x ∈ interior s, ‖pds w f x‖ ≤ r) :
    CKBd k f s r :=
  of_interior hr hc.continuousOn (fun x hx => hc x (subset_closure hx))
    (fun w hw =>
      ⟨_, (hc.pds (l := 0) w (by rw [zero_add]; exact_mod_cast hw)).continuousOn,
        fun _ _ => rfl⟩) hb

end CKBd

theorem CBd.ckBd (h : CBd k f r) (s : Set E) : CKBd k f s r :=
  CKBd.of_cOn ((norm_nonneg _).trans (h.bound [] (Nat.zero_le _) 0))
    (fun _ _ => h.reg.contDiffAt) (fun w hw x _ => h.bound w hw x)

theorem CKSpace.finite_words (ι : Type) [Finite ι] (k : ℕ) :
    {w : List ι | w.length ≤ k}.Finite :=
  List.finite_length_le _ _

namespace CKOn

theorem lower (h : CKOn k f s) (hj : j ≤ k) : CKOn j f s :=
  h.elim fun _ hb => (hb.lower hj).ckOn

theorem restrict (h : CKOn k f s) (ht : t ⊆ s) : CKOn k f t :=
  h.elim fun _ hb => (hb.restrict ht).ckOn

theorem congr (h : CKOn k f s) (he : EqOn f g (closure (interior s))) : CKOn k g s :=
  h.elim fun _ hb => (hb.congr he).ckOn

theorem continuousOn (h : CKOn k f s) : ContinuousOn f (closure (interior s)) :=
  h.elim fun _ hb => hb.continuousOn

theorem ckAt (h : CKOn k f s) (x) : CKAt k f s x :=
  ⟨_, univ_mem, h.restrict inter_subset_left⟩

theorem of_interior [Finite ι] (hs : IsCompact (closure (interior s)))
    (hf : ContinuousOn f (closure (interior s))) (hi : COn k f (interior s))
    (hc : ∀ w : List ι, w.length ≤ k → ∃ g,
      ContinuousOn g (closure (interior s)) ∧ EqOn g (pds w f) (interior s)) :
    CKOn k f s := by
  have hb : ∀ᶠ r : ℝ in atTop, ∀ w : List ι, w.length ≤ k →
      ∀ x ∈ interior s, ‖pds w f x‖ ≤ r := by
    apply (CKSpace.finite_words ι k).eventually_all.mpr
    intro w hw
    obtain ⟨g, hg, he⟩ := hc w hw
    obtain ⟨c, hc⟩ := hs.exists_bound_of_continuousOn hg
    refine (eventually_ge_atTop c).mono fun r hr x hx => ?_
    rw [← he hx]
    exact (hc x (subset_closure hx)).trans hr
  obtain ⟨r, hb, hr⟩ := (hb.and (eventually_ge_atTop 0)).exists
  exact ⟨r, CKBd.of_interior hr hf hi hc hb⟩

theorem of_cOn [Finite ι] (hs : IsCompact (closure (interior s)))
    (hc : COn k f (closure (interior s))) : CKOn k f s :=
  of_interior hs hc.continuousOn (fun x hx => hc x (subset_closure hx))
    (fun w hw =>
      ⟨_, (hc.pds (l := 0) w (by rw [zero_add]; exact_mod_cast hw)).continuousOn,
        fun _ _ => rfl⟩)

end CKOn

theorem CAt.ckAt [Finite ι] [LocallyCompactSpace E] (h : CAt k f x) (s : Set E) :
    CKAt k f s x := by
  obtain ⟨u, hu, hxu, hf⟩ := exists_compact_subset isOpen_interior
    (mem_interior_iff_mem_nhds.mpr h.ev_nat)
  have hs : closure (interior (s ∩ u)) ⊆ u :=
    closure_minimal (interior_subset.trans inter_subset_right) hu.isClosed
  exact ⟨u, mem_interior_iff_mem_nhds.mp hxu,
    CKOn.of_cOn (hu.of_isClosed_subset isClosed_closure hs)
      (fun _ hy => interior_subset (hf (hs hy)))⟩

namespace CKAt

theorem lower (h : CKAt k f s x) (hj : j ≤ k) : CKAt j f s x :=
  h.elim fun _ ⟨hx, hf⟩ => ⟨_, hx, hf.lower hj⟩

theorem mono (h : CKAt k f s x) (ht : t ⊆ s) : CKAt k f t x :=
  h.elim fun _ ⟨hx, hf⟩ => ⟨_, hx, hf.restrict (inter_subset_inter_left _ ht)⟩

theorem eventually (h : CKAt k f s x) : ∀ᶠ y in 𝓝 x, CKAt k f s y := by
  obtain ⟨u, hx, hf⟩ := h
  exact (eventually_eventually_nhds.mpr hx).mono fun _ hy => ⟨u, hy, hf⟩

end CKAt

section Regularity

variable [Finite ι]

private theorem CKSpace.jet_reg (u : CKSpace k s F) :
    COn k u.val (interior s) ∧ ∀ w : List ι, (w.length : ℕ∞) ≤ k →
      EqOn (pds w u.val) (u.jet w) (interior s) := /-impl-/ by
  let := Fintype.ofFinite ι
  exact of_line_jet isOpen_interior u.jet
    (fun w _ => (u.good.continuousOn w).mono subset_closure)
    (fun i w hw => u.good.deriv i w (by exact_mod_cast hw))

theorem CKSpace.cOn (u : CKSpace k s F) : COn k u.val (interior s) :=
  u.jet_reg.1

theorem CKSpace.jet_eq_pds (u : CKSpace k s F) (w : List ι) (hw : w.length ≤ k) :
    EqOn (u.jet w) (pds w u.val) (interior s) :=
  (u.jet_reg.2 w (by exact_mod_cast hw)).symm

theorem CKOn.cOn (h : CKOn k f s) : COn k f (interior s) :=
  fun x hx => ((ckRep k f s).cOn x hx).congr
    ((isOpen_interior.eventually_mem hx).mono fun _ hy => (h.rep (subset_closure hy)).symm)

theorem CKOn.jet_eq (h : CKOn k f s) (w : List ι) (hw : w.length ≤ k) :
    EqOn ((ckRep k f s).jet w) (pds w f) (interior s) :=
  fun _ hx => ((ckRep k f s).jet_eq_pds w hw hx).trans
    (pds_congr w ((isOpen_interior.eventually_mem hx).mono fun _ hy =>
      h.rep (subset_closure hy)))

theorem CKAt.cAt (h : CKAt k f s x) (hx : x ∈ interior s) : CAt k f x := by
  obtain ⟨u, hu, hf⟩ := h
  exact hf.cOn x (mem_interior_iff_mem_nhds.mpr
    (inter_mem (mem_interior_iff_mem_nhds.mp hx) hu))

theorem CKBd.cOn (h : CKBd k f s r) : COn k f (interior s) :=
  h.ckOn.cOn

theorem CKBd.bound (h : CKBd k f s r) (w : List ι) (hw : w.length ≤ k)
    (x) (hx : x ∈ interior s) : ‖pds w f x‖ ≤ r := by
  rw [← h.ckOn.jet_eq w hw hx]
  exact ((ckRep k f s).bound w x).trans h.norm_le

theorem CKOn.ckBd (h : CKOn k f s) (hr : 0 ≤ r)
    (hb : ∀ w : List ι, w.length ≤ k → ∀ x ∈ interior s, ‖pds w f x‖ ≤ r) :
    CKBd k f s r := by
  refine ⟨_, (ckRep k f s).norm_le_of_interior hr ?_, h.rep.symm⟩
  intro w hw x hx
  rw [h.jet_eq w hw hx]
  exact hb w hw x hx

theorem ckBd_univ_iff : CKBd k f univ r ↔ CBd k f r :=
  ⟨fun h =>
    ⟨contDiff_iff_contDiffAt.mpr fun x => h.cOn x (by simp),
      fun w hw x => h.bound w hw x (by simp)⟩,
    fun h => h.ckBd univ⟩

end Regularity

section PlusOne

private theorem shift_bound [Fintype ι]
    {v y : E} {t : ℝ} (ht : 0 ≤ t)
    (hf : ∀ a ∈ Icc (0 : ℝ) t, DifferentiableAt ℝ f (y + a • v))
    (hb : ∀ i : ι, ∀ a ∈ Icc (0 : ℝ) t, ‖pd i f (y + a • v)‖ ≤ r) :
    dist (f y) (f (y + t • v)) ≤ (∑ i : ι, ‖Axes.coord i v‖ * r) * t := /-impl-/ by
  let L (a : ℝ) := y + a • v
  have hd (a) (ha : a ∈ Icc (0 : ℝ) t) :
      HasDerivAt (f ∘ L) (fderiv ℝ f (L a) v) a :=
    line_shift ((hf a ha).hasFDerivAt.hasLineDerivAt v)
  have hn (a) (ha : a ∈ Ico (0 : ℝ) t) :
      ‖fderiv ℝ f (L a) v‖ ≤ ∑ i : ι, ‖Axes.coord i v‖ * r := by
    rw [fderiv_eq_sum]
    exact norm_sum_le_of_le _ fun i _ => (norm_smul_le ..).trans
      (mul_le_mul_of_nonneg_left (hb i _ (Ico_subset_Icc_self ha)) (norm_nonneg _))
  rw [dist_comm, dist_eq_norm]
  simpa only [Function.comp_apply, L, zero_smul, add_zero, sub_zero] using
    norm_image_sub_le_of_norm_deriv_right_le_segment
      (fun a ha => (hd a ha).continuousAt.continuousWithinAt)
      (fun a ha => (hd a (Ico_subset_Icc_self ha)).hasDerivWithinAt) hn t ⟨ht, le_rfl⟩

variable [Finite ι]

/-- Sample all fields simultaneously near the boundary point x: take z=x+t•v
for t small. Join each nearby point y to z by a segment still in the cone. -/
private theorem cone_sample {v : E} (hc : Inward s x v) (hx : x ∈ closure s)
    {u : Set E} (hu : u ∈ 𝓝 x) {ε : ℝ} (hε : 0 < ε) (B : ℝ) :
    ∃ z ∈ interior s, ∀ᶠ y in 𝓝 x, y ∈ interior s →
      ∀ f : E → F, (∀ y ∈ interior s ∩ u, DifferentiableAt ℝ f y) →
        (∀ i : ι, ∀ y ∈ interior s ∩ u, ‖pd i f y‖ ≤ B) → dist (f y) (f z) < ε := by
  obtain ⟨δ, hδ, hc⟩ := hc
  -- A time t small enough uniformly in nearby initial points and velocities.
  let := Fintype.ofFinite ι
  let C (w : E) := ∑ i : ι, ‖Axes.coord i w‖ * B
  have near : ∀ᶠ p : (E × E) × ℝ in 𝓝 ((x, v), 0),
      p.1.1 + p.2 • p.1.2 ∈ u ∧ C p.1.2 * p.2 < ε := by
    have hC : Continuous C :=
      continuous_finsetSum _ fun i _ => (Axes.coord i).continuous.norm.mul continuous_const
    exact ((continuous_fst.fst.add (continuous_snd.smul continuous_fst.snd)).continuousAt.eventually
      (by simpa using hu)).and
      (((hC.comp continuous_fst.snd).mul continuous_snd).continuousAt.eventually
        (gt_mem_nhds (by simpa using hε)))
  obtain ⟨U, hU, V, hV, huv⟩ := mem_nhds_prod_iff.mp near
  obtain ⟨t, ht, ht'⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (inter_mem hV (ge_mem_nhds hδ))
  have ta (a) (ha : a ∈ Icc (0 : ℝ) t) : a ∈ V ∧ a ≤ δ :=
    ht' (show dist a 0 ≤ t by simpa [abs_of_nonneg ha.1] using ha.2)
  obtain ⟨htV, htδ⟩ := ta t ⟨ht.le, le_rfl⟩
  refine ⟨_, hc x hx (by simpa using hδ.le) v (by simpa using hδ.le) t ⟨ht, htδ⟩, ?_⟩
  -- Aim from y.
  let w y := t⁻¹ • (x - y) + v
  have hw : Tendsto w (𝓝 x) (𝓝 v) := by
    have h : Continuous w :=
      (continuous_const.smul (continuous_const.sub continuous_id)).add continuous_const
    simpa only [w, sub_self, smul_zero, zero_add] using h.tendsto x
  filter_upwards [(tendsto_id.prodMk_nhds hw) hU, Metric.closedBall_mem_nhds x hδ,
    hw (Metric.closedBall_mem_nhds v hδ)] with y hyU hyδ hwδ hy f hf hb
  have seg (a) (ha : a ∈ Icc (0 : ℝ) t) : y + a • w y ∈ interior s ∩ u := by
    refine ⟨?_, (huv (a := ((y, w y), a)) ⟨hyU, (ta a ha).1⟩).1⟩
    rcases ha.1.eq_or_lt with rfl | ha0
    · simpa using hy
    exact hc y (subset_closure (interior_subset hy)) hyδ (w y) hwδ a ⟨ha0, (ta a ha).2⟩
  rw [show x + t • v = y + t • w y by unfold w; rw [smul_add, smul_inv_smul₀ ht.ne']; abel]
  exact (shift_bound ht.le (fun a ha => hf _ (seg a ha)) (fun i a ha => hb i _ (seg a ha))).trans_lt
    (huv (a := ((y, w y), t)) ⟨hyU, htV⟩).2

variable [CompleteSpace F]

private theorem cone_limit {v : E} (hc : Inward s x v) (hx : x ∈ closure (interior s))
    {u : Set E} (hu : u ∈ 𝓝 x)
    (hf : ∀ y ∈ interior s ∩ u, DifferentiableAt ℝ f y)
    (hb : ∀ i : ι, ∀ y ∈ interior s ∩ u, ‖pd i f y‖ ≤ r) :
    ∃ b, Tendsto f (𝓝[interior s] x) (𝓝 b) := by
  have := mem_closure_iff_nhdsWithin_neBot.mp hx
  refine cauchy_map_iff_exists_tendsto.mp
    (Metric.cauchy_iff.mpr ⟨by infer_instance, fun ε hε => ?_⟩)
  obtain ⟨z, -, hz⟩ := cone_sample (F := F) hc (closure_mono interior_subset hx) hu (half_pos hε) r
  refine ⟨Metric.ball (f z) (ε/2), ?_, fun a ha b hb =>
    (dist_triangle_right a b _).trans_lt <| (add_lt_add ha hb).trans_eq (add_halves _)⟩
  rw [mem_map, mem_nhdsWithin_iff_eventually]
  exact hz.mono fun _ h hy => h hy f hf hb

/-- A bound through one extra derivative suffices; localized version. -/
theorem LipDomain.ckBd_of_succ_local (hs : LipDomain s) {u : Set E} (hu : IsOpen u)
    (ht : t ⊆ s) (htu : closure (interior t) ⊆ u)
    (hr : 0 ≤ r) (hf : ContinuousOn f (closure (interior s) ∩ u))
    (hi : COn (k+1 : ℕ) f (interior s ∩ u))
    (hb : ∀ w : List ι, w.length ≤ k+1 → ∀ y ∈ interior s ∩ u, ‖pds w f y‖ ≤ r) :
    CKBd k f t r := by
  have hs' := closure_mono (interior_mono ht)
  have hsu : interior t ⊆ interior s ∩ u :=
    subset_inter (interior_mono ht) (subset_closure.trans htu)
  have hk : (k : ℕ∞) ≤ ↑(k+1 : ℕ) := by exact_mod_cast Nat.le_succ k
  refine CKBd.of_interior hr (hf.mono (subset_inter hs' htu))
    (fun x hx => (hi x (hsu hx)).lower hk) ?_
    (fun w hw x hx => hb w (Nat.le.step hw) x (hsu hx))
  intro w hw
  have hd (x) (hx : x ∈ interior s ∩ u) : DifferentiableAt ℝ (pds w f) x :=
    ((hi x hx).pds (l := 1) w (by
      rw [add_comm]; exact_mod_cast Nat.succ_le_succ hw)).diff1
  refine ⟨extendFrom (interior s) (pds w f), continuousOn_extendFrom hs' ?_, ?_⟩
  · intro x hx
    obtain ⟨v, hv⟩ := hs x (closure_mono interior_subset (hs' hx))
    exact cone_limit hv (hs' hx) (hu.mem_nhds (htu hx)) hd
      (fun i => hb (i :: w) (Nat.succ_le_succ hw))
  · intro x hx
    exact extendFrom_eq (hs' (subset_closure hx))
      (hd x (hsu hx)).continuousAt.continuousWithinAt

/-- A bound through one extra derivative suffices. -/
theorem LipDomain.ckBd_of_succ (hs : LipDomain s)
    (hr : 0 ≤ r) (hf : ContinuousOn f (closure (interior s)))
    (hi : COn (k+1 : ℕ) f (interior s))
    (hb : ∀ w : List ι, w.length ≤ k+1 → ∀ y ∈ interior s, ‖pds w f y‖ ≤ r) :
    CKBd k f s r :=
  hs.ckBd_of_succ_local isOpen_univ Subset.rfl (subset_univ _) hr
    (hf.mono inter_subset_left) (fun _ hx => hi _ hx.1)
    (fun w hw _ hx => hb w hw _ hx.1)

theorem LipDomain.ckAt_of_succ (hs : LipDomain s)
    {u : Set E} (hu : IsOpen u) (hx : x ∈ u)
    (hf : ContinuousOn f (closure (interior s) ∩ u))
    (hi : COn (k+1 : ℕ) f (interior s ∩ u))
    (hb : ∀ w : List ι, w.length ≤ k+1 → ∀ y ∈ interior s ∩ u, ‖pds w f y‖ ≤ r) :
    CKAt k f s x := by
  obtain ⟨ε, hε, he⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hu.mem_nhds hx)
  refine ⟨_, Metric.closedBall_mem_nhds x hε, max r 0,
    hs.ckBd_of_succ_local hu inter_subset_left ?_ (le_max_right ..) hf hi
      (fun w hw y hy => (hb w hw y hy).trans (le_max_left ..))⟩
  exact (closure_minimal (interior_subset.trans inter_subset_right)
    Metric.isClosed_closedBall).trans he

end PlusOne

namespace CKSpace

variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Postcompose with a continuous linear map. -/
def map (L : F →L[ℝ] G) : CKSpace k s F →L[ℝ] CKSpace k s G := by
  let T (u : CKSpace k s F) (w) (x) := L (u.jet w x)
  have hb (u w x) : ‖T u w x‖ ≤ ‖L‖ * ‖u‖ :=
    (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (u.bound w x) (norm_nonneg _))
  have hg (u) : Good k s (T u) :=
    { continuousOn w := L.continuous.comp_continuousOn (u.good.continuousOn w)
      vanishes w x hx := by simp only [T, u.good.vanishes w x hx, map_zero]
      deriv i w hw x hx :=
        L.hasFDerivAt.comp_hasDerivAt _ (u.good.deriv i w hw x hx)
      bounded := ⟨_, hb u⟩ }
  exact LinearMap.mkContinuous
    { toFun := fun u => mk _ (hg u)
      map_add' := fun _ _ => jet_inj (funext fun _ => funext fun _ => map_add L _ _)
      map_smul' := fun _ _ => jet_inj (funext fun _ => funext fun _ => map_smul L _ _) }
    ‖L‖ (fun u => norm_le _ (hb u))

@[simp] theorem jet_map (L : F →L[ℝ] G) (u : CKSpace k s F) (w) (x) :
    (map L u).jet w x = L (u.jet w x) := rfl

@[simp] theorem val_map (L : F →L[ℝ] G) (u : CKSpace k s F) (x) :
    (map L u).val x = L (u.val x) := rfl

theorem norm_map_le (L : F →L[ℝ] G) : ‖map (k := k) (s := s) L‖ ≤ ‖L‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun u =>
    norm_le _ fun w x =>
      (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (u.bound w x) (norm_nonneg _))

/-- Pair two CK fields. -/
def pair : CKSpace k s F × CKSpace k s G →L[ℝ] CKSpace k s (F × G) :=
  (map (.inl ℝ F G)).comp (.fst ..) + (map (.inr ℝ F G)).comp (.snd ..)

@[simp] theorem jet_pair (u : CKSpace k s F × CKSpace k s G) (w) (x) :
    (pair u).jet w x = (u.1.jet w x, u.2.jet w x) := by
  exact Prod.ext (add_zero _) (zero_add _)

@[simp] theorem val_pair (u : CKSpace k s F × CKSpace k s G) (x) :
    (pair u).val x = (u.1.val x, u.2.val x) :=
  jet_pair u [] x

theorem norm_pair_apply (u : CKSpace k s F × CKSpace k s G) : ‖pair u‖ = ‖u‖ := by
  apply le_antisymm
  · refine norm_le _ fun w x => ?_
    rw [jet_pair]
    exact max_le_max (u.1.bound w x) (u.2.bound w x)
  · have h (w x) := (pair u).bound w x
    simp only [jet_pair, Prod.norm_def, max_le_iff] at h
    exact max_le (norm_le _ fun w x => (h w x).1) (norm_le _ fun w x => (h w x).2)

end CKSpace

theorem ckBd_const (k : ℕ) (s : Set E) (c : F) :
    CKBd k (fun _ => c) s ‖c‖ := by
  classical
  refine CKBd.of_jet (norm_nonneg _) (fun w _ => if w = [] then c else 0)
    (fun _ _ => (ite_eq_left rfl).symm) (fun _ _ => continuousOn_const) ?_ ?_
  · intro i w _ x _
    rw [ite_eq_right (List.cons_ne_nil i w)]
    exact hasDerivAt_const ..
  · intro w _ x _
    split
    · exact le_rfl
    · rw [norm_zero]
      exact norm_nonneg _

namespace CKSpace

/-- Constant field inclusion (the zero map if interior is empty). -/
def const (k : ℕ) (s : Set E) : F →L[ℝ] CKSpace k s F := by
  let T (c : F) := ckRep k (fun _ => c) s
  have ht (c : F) (x) (hx : x ∈ interior s) : (T c).val x = c :=
    (ckBd_const ..).rep (subset_closure hx)
  exact LinearMap.mkContinuous
    { toFun := T
      map_add' := fun a b => ext (fun x hx =>
        (ht _ x hx).trans (congrArg₂ (· + ·) (ht a x hx) (ht b x hx)).symm)
      map_smul' := fun r c => ext (fun x hx =>
        (ht _ x hx).trans (congrArg (r • ·) (ht c x hx)).symm) }
    1 (fun c => (ckBd_const k s c).norm_le.trans (one_mul _).symm.le)

theorem val_const (c : F) (hx : x ∈ closure (interior s)) :
    (const k s c).val x = c :=
  (ckBd_const ..).rep hx

theorem norm_const_le : ‖const (F := F) k s‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    (fun c => (ckBd_const k s c).norm_le.trans (one_mul _).symm.le)

end CKSpace

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
