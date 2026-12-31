module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal.Access
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Pin.ActionAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.CalTemporal
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Lite
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Param.CalTurfArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact

/-!
# Access: tools around a pin

Transversality can be witnessed on a line that is merely differentiable
at zero in high norms (see 'secant' below). We show stability under
repetition, and give the sign test, used in constructing and testing paths.

Part of Xa1, Xf2 (also Ac-Ae).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal

set_option autoImplicit false
@[expose] public section
noncomputable section

open scoped Ultra.UPar
open Cyl Ultra Filter Set
open Bichar (Phase)
open scoped Topology ContDiff
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise

local notation "C" p:arg k:arg => Cyc p k (EAlg.Ten ℝ)

variable {z : Zone} {p : ℕ} {g : Fabric} {d : Pin.Device} {e : Phase}

/-! ## Secants -/

namespace Secant
variable {k j : ℕ}

theorem of_cyc {line : ℝ → C p j} {v : C p j}
    (hd : HasDerivAt line v 0) (hk : k ≤ j) :
    Secant k (fun t => (line t).val) v.val := by
  have h := Cyc.tends hd.tendsto_slope_zero
  simp only [zero_add, Cyc.val_smul, Cyc.val_sub] at h
  exact fun x hx => (h x hx).of_le (by exact_mod_cast hk)

private theorem converges {ι : Type} {l : Filter ι} [l.NeBot] {f : ι → C p k}
    (hp : 0 < p)
    (ht : TendsCOn k l (fun i => (f i).val) g X) :
    ∃ h : C p k, Tendsto f l (𝓝 h) := by
  classical
  let v (x : V 4) := if x = 0 then 0 else g x
  have tv : TendsCOn k l (fun i => (f i).val) v X := by
    intro x hx
    apply (ht _ hx).congr (.of_forall fun _ => rfl)
    filter_upwards [isOpen_X.eventually_mem hx] with y hy
    exact (ite_eq_right hy).symm
  have tv' (x : V 4) : Tendsto (fun i => (f i).val x) l (𝓝 (v x)) := by
    by_cases hx : x = 0
    · subst x; simp [v]
    exact (tv x hx).tendsto.comp (tendsto_id.prodMk tendsto_const_nhds)
  have echo : Echo p v := fun x =>
    tendsto_nhds_unique (tv' _) ((tv' x).congr fun i => ((f i).echo x).symm)
  refine ⟨Cyc.lift p k v, (Cyc.tendsto_iff hp).mpr ?_⟩
  have cd : IsCd k v := ⟨by simp [v], fun hx => (tv _ hx).contDiffAt⟩
  rw [Cyc.val_lift hp echo cd]
  exact tv

theorem lift {line : ℝ → Fabric} {slope : Fabric} (h : Secant k line slope)
    (hp : 0 < p)
    (hc : ∀ᶠ t in 𝓝 0, Echo p (line t) ∧ IsCd k (line t)) :
    ∃ ℓ : ℝ → C p k, (∀ᶠ t in 𝓝 0, (ℓ t).val = line t) ∧ DifferentiableAt ℝ ℓ 0 := by
  let ℓ := fun t => Cyc.lift p k (line t)
  have he : ∀ᶠ t in 𝓝 0, (ℓ t).val = line t :=
    hc.mono fun _ h => Cyc.val_lift hp h.1 h.2
  have ht : TendsCOn k (𝓝[≠] 0) (fun t : ℝ => (t⁻¹ • (ℓ t - ℓ 0)).val) slope X := by
    refine fun x hx => (h x hx).congr ?_ (.of_forall fun _ => rfl)
    filter_upwards [tendsto_fst.eventually (he.filter_mono nhdsWithin_le_nhds)] with z hz
    rw [Cyc.val_smul, Cyc.val_sub, he.self_of_nhds, hz]
  obtain ⟨v, hv⟩ := converges hp ht
  refine ⟨ℓ, he, (HasDerivAt.differentiableAt (f' := v) ?_)⟩
  simpa only [hasDerivAt_iff_tendsto_slope_zero, zero_add] using hv

end Secant

/-! ## Device continuation -/

theorem Zone.M_le_U (z : Zone) : z.θ.M ≤ z.U :=
  Nat.le_mul_of_pos_left _ (by decide : 0 < 100)

theorem Zone.Proper.three_le_M (hz : z.Proper) : 3 ≤ z.θ.M := by upar at hz.valid.tower

theorem Zone.Proper.two_le_M (hz : z.Proper) : 2 ≤ z.θ.M :=
  (by decide : 2 ≤ 3).trans hz.three_le_M

theorem Zone.Proper.two_le_U (hz : z.Proper) : 2 ≤ z.U :=
  hz.two_le_M.trans z.M_le_U

namespace Floor

theorem cage_sliced (hg : Floor z p g) (hz : z.Proper) :
    ∀ x ∈ interior (Pin.cage z.K), Sliced (ge g x) :=
  fun x hx => ((hg.pin_setup hz).regular x (interior_subset hx)).sliced

variable {ι : Type} {l : Filter ι} {f : ι → Fabric}

private theorem plus (ht : TendsCOn 2 l f g X)
    {S : Set (V 4)} (ho : IsOpen S) (hs : ∀ x ∈ S, Sliced (ge g x)) :
    Bichar.Plus l (fun i => ge (f i)) (fun _ => Bichar.Corr.unit) (ge g) S := by
  have h := (tendsCOn_back (by decide) ht .e).mono (subset_univ S)
  exact Bichar.plus_of_tends (Bichar.baseLimit_of_symm ho h hs
    (fun _ _ => .of_forall fun _ => back_symm .e _ _)) h

theorem armed_near [Pin.DeviceAPI] (hg : Floor z p g) (hz : z.Proper)
    (hd : d.Armed (ge g) (shift p) 1 (Pin.cage z.K))
    (hc : TendsCOn 2 l f g X) :
    ∀ᶠ i in l, d.Armed (ge (f i)) (shift p) 1 (Pin.cage z.K) :=
  (hd.persists (plus hc isOpen_interior (hg.cage_sliced hz))
    tendsto_const_nhds tendsto_const_nhds).1

theorem signed [Pin.SignAPI] (hg : Floor z p g) (hz : z.Proper)
    (ht : Tangency z p g e)
    (hd : d.Centered (ge g) (shift p) (Pin.cage z.K) e)
    [l.IsCountablyGenerated] (hf : ∀ᶠ i in l, Floor z p (f i))
    (hc : TendsCOn 2 l f g X) :
    ∀ᶠ i in l, d.Signed (ge (f i)) (shift p) z.K := by
  let S := {x | Bichar.Regular (ge g) x}
  have ho : IsOpen S := isOpen_iff_mem_nhds.mpr fun _ hx => Bichar.Regular.eventually hx
  have hs : Pin.cage z.K ⊆ S := fun _ hx => (hg.pin_setup hz).regular _ hx
  refine eventually_iff_near.mpr fun i hi =>
    hd.signed (hg.pin_setup hz) ht ?_ tendsto_const_nhds hs ?_
  · exact hi.ev (hf.mono fun _ h => h.pin_setup hz)
  · exact plus (hc.reindex hi) ho (fun _ hx => Bichar.Regular.sliced hx)

end Floor

theorem split_iff_read_pos (hd : d.Signed (ge g) (shift p) z.K) :
    (∃ e, Split z p g e) ↔ 0 < d.read (ge g) (shift p) := by
  constructor
  · rintro ⟨e, he⟩
    refine lt_of_le_of_ne (not_lt.mp fun h => hd.neg h ⟨_, he.toTrapped⟩) ?_
    exact fun h => he.not_tangency (hd.zero h.symm)
  · intro h
    obtain ⟨e, he⟩ := hd.pos h
    exact ⟨e, he.split⟩

theorem Tangency.centered (h : Tangency z p g e)
    (ha : d.Armed (ge g) (shift p) 1 (Pin.cage z.K))
    (hd : d.Signed (ge g) (shift p) z.K) :
    d.Centered (ge g) (shift p) (Pin.cage z.K) e := by
  have hr := le_antisymm
    (not_lt.mp ((split_iff_read_pos (z := z) hd).not.mp fun ⟨_, hs⟩ => h.not_split hs))
    (not_lt.mp fun hh => hd.neg hh ⟨_, h.toTrapped⟩)
  exact ⟨ha, h.uniq _ (hd.zero hr).toTrapped, hr⟩

theorem Tangency.axis_device [Pin.DeviceAPI] (h : Tangency z p g e) :
    ∃ d : Pin.Device, d.Centered (ge g) (shift p) (Pin.cage z.K) e ∧
      ∃ i : Fin 3, d.dir = Pi.single i 1 ∨ d.dir = Pi.single i (-1) := by
  obtain ⟨i, hi⟩ : ∃ i, e.2 i ≠ 0 := by
    by_contra! hh
    exact (h.stays 0).lives.start.2 (funext hh)
  have ht := (h.enclosed.stays (shift p)).mono (W := interior (Pin.cage z.K))
    (preimage_interior_subset_interior_preimage continuous_sp)
  rcases lt_or_gt_of_ne hi with hi|hi
  · obtain ⟨d, hd, -, hc⟩ := h.exists_centered ht (Pi.single i 1)
      (by rwa [dotProduct_single, mul_one])
    exact ⟨d, hc, i, .inl hd⟩
  · obtain ⟨d, hd, -, hc⟩ := h.exists_centered ht (Pi.single i (-1))
      (by rwa [dotProduct_single, mul_neg_one, neg_lt_zero])
    exact ⟨d, hc, i, .inr hd⟩

/-! ## Rank witness calculations -/

theorem Floor.pin_step (hg : Floor z p g) (hz : z.Proper)
    {v : Fabric} (hv : IsCd 3 v) : Pin.Step (ge g) (ge v) (Pin.cage z.K) where
  sliced := hg.cage_sliced hz
  symm _ _ := back_symm .e _ _
  cd x _ := contDiffAt_back (by decide)
    ((hg.cd.contDiffAt (place_ne .e x)).of_le (by exact_mod_cast hz.three_le_M))
  cd_var x _ := contDiffAt_back (by decide) (hv.contDiffAt (place_ne .e x))

theorem repeat_period (p n : ℕ) : shift (p * n : ℕ) = n * shift p := by
  rw [mul_comm p n, Nat.cast_mul, shift_mul, Int.cast_natCast]

variable [Pin.DeviceAPI] {line : ℝ → Fabric} {slope : Fabric}

theorem Secant.shot_diff
    (h : Secant z.U line slope)
    (hg : Floor z p g) (hz : z.Proper)
    (h₀ : line 0 = g)
    (hc : ∀ᶠ t in 𝓝 0, Echo p (line t) ∧ IsCd z.U (line t))
    (hd : d.Armed (ge g) (shift p) 1 (Pin.cage z.K)) :
    DifferentiableAt ℝ (fun t => d.shot (ge (line t)) (shift p) 1) 0 := by
  obtain ⟨ℓ, he, hv⟩ := h.lift hg.reg.hp hc
  have hg' : (ℓ 0).val = g := he.self_of_nhds.trans h₀
  rw [← hg'] at hg hd
  refine ((hd.cyc_cd_shot hz.two_le_U (hg.cage_sliced hz)).differentiableAt one_ne_zero
    |>.comp 0 hv).congr_of_eventuallyEq ?_
  filter_upwards [he] with t ht
  rw [Function.comp_apply, ht]

theorem Secant.deriv_repeat {d' : Pin.Device} {n : ℕ}
    (h : Secant z.U line slope)
    (hg : Floor z p g) (hz : z.Proper)
    (h₀ : line 0 = g)
    (hc : ∀ᶠ t in 𝓝 0, Echo p (line t) ∧ IsCd z.U (line t))
    (hd : d.Centered (ge g) (shift p) (Pin.cage z.K) e)
    (hd' : d'.Centered (ge g) (shift (p * n : ℕ)) (Pin.cage z.K) e) :
    (e.2 ⬝ᵥ d'.dir) * deriv (fun t => d'.read (ge (line t)) (shift (p * n : ℕ))) 0 =
    n * ((e.2 ⬝ᵥ d.dir) * deriv (fun t => d.read (ge (line t)) (shift p)) 0) := by
  obtain ⟨ℓ, he, hv⟩ := h.lift hg.reg.hp hc
  have hg' : (ℓ 0).val = g := he.self_of_nhds.trans h₀
  rw [← hg'] at hg hd hd'
  have hr {D : Pin.Device} {P : ℝ} (hD : D.Centered (ge (ℓ 0).val) P (Pin.cage z.K) e) :
      deriv (fun t => D.read (ge (line t)) P) 0 =
        D.dRead (ge (ℓ 0).val) P (ge (deriv ℓ 0).val) := by
    apply HasDerivAt.deriv
    refine (hD.toArmed.dRead_cyc hz.two_le_U (hg.cage_sliced hz)
      rfl hv.hasDerivAt).congr_of_eventuallyEq ?_
    filter_upwards [he] with t ht
    rw [ht]
  rw [repeat_period] at hd' ⊢
  rw [hr hd, hr hd']
  refine hd.dRead_repeat hd' (hg.pin_step hz ?_) ((ℓ 0).echo.back .e) ((deriv ℓ 0).echo.back .e)
  exact (deriv ℓ 0).isCd.of_le (by exact_mod_cast hz.three_le_M.trans z.M_le_U)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal
