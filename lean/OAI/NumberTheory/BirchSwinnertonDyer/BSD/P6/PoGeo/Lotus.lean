module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Petal
import Mathlib.Analysis.Complex.AbsMax
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ProperTopology

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo

open Plate Rim Filter _root_.Topology Topology

namespace Lotus

variable {X : Type} [TopologicalSpace X] {M : Scene X}
variable {d : ℕ} {x : X}

theorem dv_blue {f : X → ℂ} (hf : M.HolAt (Salon ℂ) f x) :
    (M.J x).Blue (M.dv f x) :=
  hf.respects

theorem df_both {f : X → ℂ} (hf : M.HolAt (Salon ℂ) f x) :
    (M.J x).Both 1 0 (M.df f x) := by
  rw [hf.smooth.df_apply]
  exact (dv_blue hf).both

private theorem row (l : List (X → ℂ)) (hl : ∀ f ∈ l, M.HolAt (Salon ℂ) f x) :
    let v := (l.map M.toStage.df).prod
    M.Good v x ∧ M.d v x = 0 ∧ (M.J x).Right 0 (v x) := by
  induction l with
  | nil => exact ⟨M.good_one, congrFun M.d_one x, (M.J x).rightTint.deg_one⟩
  | cons f l ih =>
    have hf := hl f (by simp)
    obtain ⟨g,c,r⟩ := ih (fun _ m => hl _ (by simp [m]))
    simp only [List.map_cons,List.prod_cons]
    refine ⟨hf.smooth.good_df.mul g, ?_, (df_both hf).right.mul r⟩
    rw [hf.smooth.good_df.d_mul g,hf.smooth.d_df,c,zero_mul,mul_zero,zero_add]

theorem vol_closed {a : X → Fin d → ℂ} (ha : M.HolAt (Salon _) a x) :
    M.d (vol M.toStage a) x = 0 ∧ (M.J x).Both d 0 (vol M.toStage a x) := by
  obtain ⟨_,c,r⟩ := row (List.ofFn fun i y => a y i) (by
    intro f hf
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hf
    exact ha.apply i)
  rw [List.map_ofFn] at c r
  exact ⟨(vol_agree ha.smooth).d.eq.trans c,
    (M.J x).bi.both_of_right (by rw [vol_eq ha.smooth]; exact r)
      (by rw [add_zero]; exact deg_vol _ _ _)⟩

theorem smul_closed (dim : M.cdim x = d) {v : M.Form}
    (good : M.Good v x) (closed : M.d v x = 0)
    (top : (M.J x).Left d (v x))
    {f : X → ℂ} (hf : M.HolAt (Salon ℂ) f x) :
    M.d (f • v) x = 0 := by
  rw [good.d_smul_fn hf.smooth, closed, smul_zero,add_zero]
  apply (M.J x).zero_of_high ((df_both hf).left.mul top).high
  change ↑(M.cdim x) < (1:ℤ) + _
  rw [dim]
  omega

/-- A ratio multiplying a nowhere-vanishing pure holomorphic-type closed
form has to be holomorphic, if the product is smooth closed.
Does not use the degree otherwise. -/
theorem hol_ratio {v : M.Form} {f : X → ℂ}
    (good : ∀ x, M.Good v x) (closed : M.d v = 0)
    (right : ∀ x, (M.J x).Right 0 (v x)) (nz : ∀ x, v x ≠ 0)
    (good' : ∀ x, M.Good (f • v) x) (closed' : M.d (f • v) = 0) :
    M.Hol (Salon ℂ) f := by
  have smooth x : M.SmoothAt (Room ℂ) f x :=
    (M.good_combo_iff (fun _ : Unit => good x)
      (linearIndependent_unique_iff.mpr (nz x)) (c := fun _ => f)).mp
      (by simpa using good' x) ()
  intro x
  refine ⟨smooth x,Eventually.of_forall fun y => ?_⟩
  change (M.J y).Blue (M.dv f y)
  have eq := (good y).d_smul_fn (smooth y)
  rw [closed',closed,Pi.zero_apply,smul_zero,add_zero,(smooth y).df_apply] at eq
  rw [Turn.blue_iff_right,Turn.right_iff_minus]
  intro t
  have s := congrArg (Blade.contract ((M.J y).minus t)) eq.symm
  rw [Blade.contract_of_mul, ((M.J y).minus_mem t).contract_eq_zero (right y),mul_zero,
    sub_zero,map_zero] at s
  rw [Blade.contract_of,(smul_eq_zero.mp s).resolve_right (nz y),zero_smul]

theorem eq_at_max {f : X → ℂ} (hf : M.HolAt (Salon ℂ) f x)
    (max : ∀ z, ‖f z‖ ≤ ‖f x‖) : ∀ᶠ y in 𝓝 x, f y = f x := by
  obtain ⟨s,p,h,_⟩ := M.exists_chart x
  have g := h.holAt_salon.mp hf
  have e := Complex.eventually_eq_of_isLocalMax_norm
    (g.eventually_analyticAt.mono fun _ a => a.differentiableAt)
    (Eventually.of_forall fun z => by simpa [h.eq] using max (p z))
  filter_upwards [h.continuousAt.eventually e,h.eventually] with y hy hy'
  simpa [h.eq,hy'.eq] using hy

end Lotus

namespace Specimen.Good

open scoped Common.Analytic

variable {d : ℕ} {p : Specimen d ℂ} (h : p.Good)

theorem volume_both (x : h.space) : (h.view.J x).Both d 0 (h.volume x) := by
  obtain ⟨a,l,ha,_,_,_,e⟩ := h.volume_local x
  rw [e.eq]
  exact (Lotus.vol_closed ha).2.smul _

theorem volume_closed : h.stage.d h.volume = 0 := by
  funext x
  obtain ⟨a,l,ha,_,hl,_,e⟩ := h.volume_local x
  rw [e.d.eq]
  obtain ⟨c,t⟩ := Lotus.vol_closed ha
  exact Lotus.smul_closed (h.cdim x) (good_vol ha.smooth) c t.left hl

local notation "here" => RingHom.id ℂ

theorem hol_constant {f : h.space → ℂ} (hf : h.view.Hol (Salon ℂ) f)
    (fixed : ∀ x, f (h.deck.pt here x) = f x) :
    ∃ c, ∀ x, f x = c := by
  classical
  have := h.nonempty_pt
  have := p.Y_proper
  have : CompactSpace h.space := p.Y.compactSpace_pt_of_universallyClosed _
  obtain ⟨x,_,max⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hf.continuous.norm.continuousOn
  let k (y) := decide (f y = f x)
  have lc : IsLocallyConstant k := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro y
    by_cases e : f y = f x
    · filter_upwards [Lotus.eq_at_max (hf y) (fun z => e.symm ▸ max (Set.mem_univ z))]
        with t ht
      simp [k,ht]
    · filter_upwards [hf.continuous.continuousAt.eventually_ne e] with t ht
      simp [k,e,ht]
  exact ⟨f x,fun y => by
    simpa [k] using h.constant_of_deck lc (by simp [k,fixed]) y x⟩

theorem ratio_at {v : h.stage.Form}
    (deg : h.stage.Deg d v) (right : ∀ x, (h.view.J x).Right 0 (v x)) (x) :
    ∃ s : ℂ, v x = s • h.volume x := by
  obtain ⟨a,l,ha,b,_,nz,e⟩ := h.volume_local x
  rw [e.eq,← (deg.apply x).eq,(coframe ha b).hol_top (right x),Pi.smul_apply']
  exact ⟨_ / l x, by rw [smul_smul, div_mul_cancel₀ _ nz]; rfl⟩

/-- Any anti, closed smooth d-form in the top filtration step is
a global constant times the CY volume form. -/
theorem ratio {v : h.stage.Form}
    (good : ∀ x, h.stage.Good v x) (closed : h.stage.d v = 0)
    (deg : h.stage.Deg d v) (high : ∀ x, (h.view.J x).High d (v x))
    (anti : h.stage.pull h.stage (h.deck.pt here) v = -v) :
    ∃ c : ℂ, v = c • h.volume := by
  have right x : (h.view.J x).Right 0 (v x) := by
    have q := high x
    rw [show (d : ℤ) = (h.view.cdim x : ℤ) from congrArg _ (h.cdim x).symm] at q
    have left : (h.view.J x).Left (h.view.cdim x) (v x) := (h.view.J x).left_of_high_top q
    rw [h.cdim x] at left
    exact ((h.view.J x).bi.both_of_left (j := 0) left
      (by rw [add_zero]; exact deg.apply x)).right
  choose f hf using h.ratio_at deg right
  have e : v = f • h.volume := funext hf
  subst v
  obtain ⟨c,hc⟩ := h.hol_constant (Lotus.hol_ratio h.volume_good h.volume_closed
    (fun x => (h.volume_both x).right) h.volume_ne good closed) (by
      intro x
      rw [Stage.pull_smul_fn,h.volume_deck,smul_neg,neg_inj] at anti
      exact (smul_left_injective ℂ (h.volume_ne x)) (congrFun anti x))
  exact ⟨c, by funext x; rw [hf,hc]; rfl⟩

end Specimen.Good

namespace Specimen

variable {d : ℕ} (p : Specimen d ℂ)
open scoped Common.Analytic
local notation "here" => RingHom.id ℂ

def mark (i : Fin (d+1)) (x : p.T.pt here) : ℂ := (-1)^i.val * x.val i

def beam (i : Fin (d+1)) (x : p.T.pt here) (j : Fin d) : ℂ := x.val (i.succAbove j)

theorem mark_hol (i) : (p.T.scene here).Hol (Salon ℂ) (p.mark i) :=
  fun x => ((p.T.scene here).holAt_const _).mul ((p.rays_hol x).apply i)

theorem beam_hol (i) : (p.T.scene here).Hol (Salon _) (p.beam i) :=
  fun x => .pi (fun _ => (p.rays_hol x).apply _)

theorem mist_sum :
    p.mist = ∑ i, p.mark i • vol p.Tstage (p.beam i) := by
  funext x
  rw [Finset.sum_apply]
  rfl

theorem mist_good (x : p.T.pt here) : p.Tstage.Good p.mist x := by
  rw [mist_sum]
  exact p.Tstage.good_sum fun i _ =>
    (good_vol (p.beam_hol i x).smooth).smul_fn (p.mark_hol i x).smooth

theorem mist_closed : p.Tstage.d p.mist = 0 := by
  rw [mist_sum,map_sum]
  refine Finset.sum_eq_zero fun i _ => funext fun x => ?_
  obtain ⟨c,t⟩ := Lotus.vol_closed (p.beam_hol i x)
  exact Lotus.smul_closed (p.T_dim.cdim x)
    (good_vol (p.beam_hol i x).smooth) c t.left (p.mark_hol i x)

theorem mist_left (x : p.T.pt here) : ((p.T.scene here).J x).Left d (p.mist x) := by
  rw [mist_sum, Finset.sum_apply]
  exact Tint.deg_sum _ fun i _ => (Lotus.vol_closed (p.beam_hol i x)).2.left.smul _

theorem smul_mist_closed {x : p.T.pt here} {f : p.T.pt here → ℂ}
    (hf : (p.T.scene here).HolAt (Salon ℂ) f x) :
    p.Tstage.d (f • p.mist) x = 0 :=
  Lotus.smul_closed (p.T_dim.cdim x) (p.mist_good x)
    (congrFun p.mist_closed x) (p.mist_left x) hf

end Specimen
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo
