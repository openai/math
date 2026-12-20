module

public import OAI.NumberTheory.EllipticRank.Geo.Loupe

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Geo

open OAI.NumberTheory.RankCircuits NSA Growth HX HX.Obj
open Housing
open scoped Classical
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : Sig G} {C : HX G kx}

@[trop_unfold] def gap (p : ★(Stage)) (G : Scale) (k : ℕ) := 1/(G.res (Abar p))^k

variable {p : ★(Stage)}
open scoped Track SAM.Clock

@[internal] def rate (f : Steps p) : ℝˢ := ★(f.r.beta)
@[internal] def keep (f : Steps p) : Tests p ⟶ᵢ IPred (Points p) := ★(f.theta)
@[internal] def good (f : Steps p) : IPred (Points p) := ★(f.ok)

open scoped Stage Rise in
/-- Retention readable in the sense required for amplification. -/
theorem reads (f : Steps p) (d : Tests p) : SAM.Reads (reso p) (poseX f) (good f) (keep f d) := by
  refine ⟨★(Rise.Stamp p), ?_, ★(f.scan d), bands p, ?_⟩
  · standardize; infer_instance
  standardize
  rw [Nat.card_eq_fintype_card]
  exact ⟨Rise.stamp_bound p, by rises, fun _ _ _ _ => f.start ..,
    fun i hi _ => ⟨⟨i,hi⟩,fun _ hx _ hy ex ey prox =>
      f.next _ ⟨i,hi⟩ hx hy (ex.trans ey.symm) prox⟩, fun x _ y _ e h =>
        f.final.mpr (e ▸ f.final.mp h)⟩

theorem cols_rate (f : Steps p) : (cols f : ℝˢ) ≤ rate f * Rows p := by
  standardize; exact f.r.cols_le

@[internal] def weight {p : ★(Stage)} (m : Masks p) : ℝˢ := ★(stake m)

namespace Track

@[scoped trop_trigger weight] theorem weight_bd (m : Masks p) :
    0 ≤ weight m ∧ weight m ≤ 1/2 := by
  standardize
  simpa using p.stake_rule m

end Track

namespace Console
variable {V : C.Obj} (a : Console p V) (f : Steps p)

/-- For scalar replay. -/
theorem view_dim (m : Masks p) {P : Window p} (e : ★(P = Seat m)) :
    (a.view P).dim = G.res (weight m) := by
  rw [show a.view P = a.seats m by unfold seats; congr 1; standardize with e; exact e]
  exact a.sized m (by standardize; rfl)

variable [Track p G]

private theorem loss_dim :
    (a.X f).obj.dim - (a.zoom (mouth f) (good f)).dim ≤ gap p G 99 := by
  let m : Masks p := ★(f.lost f.suite)
  have e := a.dim_add (P:=aperture (mouth f) (good f))
    (Q:=★(Seat (f.lost f.suite))) (R:=mouth f)
    (by standardize; rw [←f.focus_not_ok]; intro i; unfold focus; tauto)
    (by standardize; rw [←f.focus_not_ok]; intro i; unfold focus; tauto)
  rw [Sub.dim_obj,X,e,a.zoom_dim,add_sub_cancel_left,
    a.view_dim m (by unfold m; standardize; rfl)]
  have h : weight m ≤ 1/(Abar p)^100 := by
    unfold m; standardize; simpa using f.lost_bound
  rtrop only [h,Track.weight_bd m,Track.link p G]

theorem input_dim : (a.X f).obj.dim ≤ gap p G 62 := by
  let m : Masks p := ★(f.input)
  have h : weight m ≤ Abar p / Rows p := by
    unfold m; standardize; exact f.input_stake
  rw [Sub.dim_obj, X, a.view_dim m (by unfold m; standardize; rfl)]
  rtrop only [h,Track.link p G]

open IPred

/-- Each test retention gives monicity for bare on the retained mask. -/
private theorem laser_ker (d : Tests p) :
    a.zoom (mouth f) (keep f d) ⊓ ((a.rig f).bare d).ker = ⊥ := by
  let s : Notes p := iconst _ (0 : ℤˢ)
  have e : a.view (aperture (mouth f) (keep f d)) ⊓ (a.run (note f s fullP) f).ker = ⊥ := by
    apply a.test_ready
    unfold s; standardize
    refine ⟨Recipe.gate .., ?_⟩
    rw [f.focus_theta]
    change ∃ g Q, Ready p.e p.stock p.L⁻¹ g ∧ onGate Q
      (((f.solo 0).filter (fun _ => True)).table f) _ = _
    rw [Recipe.full]
    exact f.test_gate _
  apply bot_unique; rw [Sub.le_iff]
  intro x hx
  rw [Sub.mem_bot, ← Sub.inc_eq_zero, ← Sub.mem_bot, ← e,Sub.mem_inf,Hom.mem_ker]
  rw [Sub.mem_inf,Hom.mem_ker,zoom,Hom.mem_preimage] at hx
  have k : a.shift f s fullP x = 0 := hx.2
  exact ⟨hx.1,by rw [← a.shift_inc,k,Hom.apply_zero]⟩

open scoped Stage in
/-- Laser input to amplification, with common small loss and coverage. -/
def laser : (a.rig f).Laser (reso p) (rate f) (gap p G 99) where
  bound_x := by
    change ∀ x i, |poseX f x i| ≤ _
    standardize
    exact fun x i => (f.posX_bound x i).trans (by rises)
  bound_y := by
    change ∀ y i, |poseY p y i| ≤ _
    standardize
    exact fun y i => (posY_bound y i).trans (by rises)
  bound_z := by
    change ∀ z i, |poseZ f z i| ≤ _
    standardize
    exact fun z i => (f.posZ_bound z i).trans (by rises)
  dim_x := (a.input_dim f).trans (by rtrop only [Track.link p G])
  nonneg := by standardize; linarith [f.r.beta_rule]
  le_one := by standardize; exact f.r.beta_rule.2
  θ := keep f
  good := good f
  coverage := by
    change ∀ x, x ∈ good f → rate f ≤ SAM.Rig.freq (keep f) x
    standardize; exact f.coverage
  reads := reads f
  loss d := by
    change (_ - (a.zoom (mouth f) (good f)).dim) +
      (a.zoom (mouth f) (keep f d) ⊓ _).dim ≤ _
    rw [a.laser_ker,Sub.dim_bot,add_zero]
    exact a.loss_dim f

end Console
end OAI.NumberTheory.EllipticRank.Geo
