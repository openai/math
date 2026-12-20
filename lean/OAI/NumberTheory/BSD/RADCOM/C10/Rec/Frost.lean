module
public import OAI.NumberTheory.BSD.RADCOM.C10.Rec.Dock
public import OAI.NumberTheory.BSD.RADCOM.C10.Geo.Append
import OAI.NumberTheory.BSD.RADCOM.C10.Geo.Basic

import OAI.NumberTheory.BSD.RADCOM.HMat.Schur
import OAI.NumberTheory.BSD.RADCOM.C10.Qry.Install
import OAI.NumberTheory.BSD.RADCOM.HMat.Tactic

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C10.Stage
open Filter Topology

variable {s : Kit} {Ω : Samples} {D C : Type} [Fintype D] {a : D → C}

/-- Freeze data, from a sufficiently small c > 0. -/
structure Frost (S : Stage s Ω a) where
  t : ℝ
  τ : ℝ
  c : ℝ
  τ_pos : 0 < τ
  τ_lt : τ < t
  c_pos : 0 < c
  legal : (S.P.enlarge D).Legal
    (S.X.block ((-2*c*t) • S.B) ((4*(1-c^2*t)) • 1))

namespace Frost

theorem exists_data (S : Stage s Ω a) {t τ} (hτ : 0 < τ) (ht : τ < t) :
    ∃ f : S.Frost, f.t = t ∧ f.τ = τ := by

  let k (c : ℝ) : HMat D :=
    (3-4*c^2*t) • 1 - ((2*c*t)^2) • (S.margin⁻¹.pull S.B)
  have hk : Continuous k := by unfold k; fun_prop
  have hp : (k 0).PosDef := by
    simpa [k] using HMat.posDef_one.smul (ι := D) (show (0:ℝ)<3 by norm_num)
  have he : ∀ᶠ c in 𝓝[>] 0, (k c).PosDef :=
    (hk.continuousAt.mono_left nhdsWithin_le_nhds).eventually
      (HMat.isOpen_posDef.eventually_mem hp)
  obtain ⟨c,hc,h⟩ := (eventually_mem_nhdsWithin.and he).exists
  refine ⟨⟨t, τ, c, hτ, ht, hc, ?_⟩, rfl, rfl⟩
  rw [S.legal_enlarge, HMat.posDef_block_iff, and_iff_right S.margin_pos]
  convert h using 1
  dsimp only [HMat.schur, k]
  hmat

variable {S : Stage s Ω a} (f : S.Frost)

theorem t_pos : 0 < f.t := f.τ_pos.trans f.τ_lt

/-- Geometry before install. -/
def pre : S.toGeo.Append a where
  cross := (-2*f.c*f.t) • S.B
  bot := (4*(1-f.c^2*f.t)) • 1
  B := (2*f.c) • 1
  cross_color := Geo.colored_smul _ S.B_color
  bot_color := Geo.colored_smul _ QMat.Graded.one
  B_color := Geo.colored_smul _ QMat.Graded.one
  legal := f.legal

def H (Z : HMat D) := f.t • (1 : HMat D) - Z

def res (Z : HMat D) := f.c^2 • f.H Z

def arc := f.pre.geo.dom ∩ {Z | (f.H Z).PosDef}

theorem smul_mem_arc {z : ℝ} (hz : 0 ≤ z) (ht : z < f.t) : z • 1 ∈ f.arc :=
  ⟨f.pre.geo.smul_one_mem_dom hz, by
    change (f.t • 1 - z • (1 : HMat D)).PosDef
    rw [← sub_smul]
    exact HMat.posDef_one.smul (sub_pos.mpr ht)⟩

theorem τ_mem : f.τ • 1 ∈ f.arc := f.smul_mem_arc f.τ_pos.le f.τ_lt

theorem zero_mem : 0 ∈ f.arc := by simpa using f.smul_mem_arc le_rfl f.t_pos

theorem continuous_H : Continuous f.H := continuous_const.sub continuous_id

theorem isOpen_arc : IsOpen f.arc :=
  f.pre.geo.isOpen_dom.inter (HMat.isOpen_posDef.preimage f.continuous_H)

theorem H_pos {Z} (h : Z ∈ f.arc) : (f.H Z).PosDef := h.2

theorem res_pos {Z} (h : Z ∈ f.arc) : (f.res Z).PosDef :=
  (f.H_pos h).smul (pow_pos f.c_pos _)

local notation "R" => Pins.half (Function.Embedding.inr : D ↪ Geo.I S.toGeo ⊕ D)

/-- The block before installation. M stands for the desired top-left after. -/
def before (Z : HMat D) (M : HMat S.I) : HMat (S.I ⊕ D) :=
  (M - (f.H Z).push S.B).block ((-2*f.c) • (S.B * (f.H Z).mat))
    ((4:ℝ) • (1 - f.res Z))


theorem base_before (Z) :
    f.pre.geo.base Z = f.before Z (S.base (f.t • 1)) := by
  change S.X.block ((-2*f.c*f.t) • S.B) ((4*(1-f.c^2*f.t)) • 1) +
    Z.push (S.B.vcat ((2*f.c) • 1)) = _
  dsimp only [before, Geo.base, res, H]
  hmat

theorem cov_before (Z ω) :
    f.pre.geo.cov Z ω = f.before Z (S.cov (f.t • 1) ω) := by
  unfold Geo.cov
  rw [f.base_before, f.pre.geo_noise]
  dsimp only [before]
  hmat

theorem res_before (Z M) : (R).res (f.before Z M) = f.res Z := by
  rw [Pins.res, Pins.half_inr_mat]
  change 1 - (f.before Z M).pull (QMat.vcat 0 ((1/2:ℝ) • (1 : QMat D D))) = _
  dsimp only [before]
  hmat


theorem inv_res {Z} (h : Z ∈ f.arc) :
    (f.res Z)⁻¹ = (f.c^2)⁻¹ • (f.H Z)⁻¹ := by
  apply HMat.ext
  apply QMat.inv_eq_of_mul_eq_one
  dsimp only [res]
  hmat [f.c_pos, (f.H_pos h).mul_inv]

def after (Z : HMat D) (M : HMat S.I) : HMat (S.I ⊕ D) :=
  M.block ((-2/f.c) • S.B) ((4:ℝ) • ((f.res Z)⁻¹ - 1))

theorem after_before {Z} (h : Z ∈ f.arc) {M} (hp : (f.before Z M).PosDef) :
    (R).after (f.before Z M) = f.after Z M := by
  have hr : ((R).res (f.before Z M)).PosDef := by rw [f.res_before]; exact f.res_pos h
  rw [(R).after_eq hp hr, f.res_before, Pins.half_inr_mat]
  change f.before Z M + (f.res Z)⁻¹.push
    ((f.before Z M).mat * QMat.vcat 0 ((1/2:ℝ) • (1 : QMat D D))) = _
  unfold after
  rw [f.inv_res h]
  dsimp only [before, res]
  hmat [f.c_pos, (f.H_pos h).mul_inv]


theorem res_le {Z} (h : Z ∈ f.arc) : f.res Z ≤ 1 := by
  have hp : f.pre.geo.P.Legal (f.pre.geo.base Z) := h.1
  have v := (R).res_le_one hp.pos.nonneg
  rwa [f.base_before, f.res_before] at v

@[instance_reducible] def d : S.Dock where
  G := f.pre.geo
  e := f.pre.extension
  «R» := (R)
  free := S.P.free_dockEmb D
  target := f.res (f.τ • 1)
  pos := f.res_pos f.τ_mem
  le := f.res_le f.τ_mem

theorem emb_anc : f.d.e.pe.anc = (.inl : S.I ↪ S.I ⊕ D) := rfl

theorem legal_after {Z} (h : Z ∈ f.arc) :
    f.d.Q.Legal (f.after Z (S.base (f.t • 1))) := by
  have hp : f.pre.geo.P.Legal (f.pre.geo.base Z) := h.1
  rw [f.base_before] at hp
  rw [← f.after_before h hp.pos]
  refine f.d.split.legal_after hp ?_
  change ((R).res _).PosDef
  rw [f.res_before]
  exact f.res_pos h

/-- Post-installation stage (color only needed pre-installation). -/
@[instance_reducible] def J : Stage s Ω (fun _ : D => ()) where
  I := S.I ⊕ D
  P := f.d.Q
  pos := S.pos.sumMap (.refl D)
  c := fun _ => ()
  X := f.after 0 (S.base (f.t • 1))
  noise := f.d.G.noise
  B := QMat.vcat 0 ((2/f.c) • 1)
  pins := S.half.dock D
  X_color := ⟨by intros; rfl, fun _ _ => trivial⟩
  B_color := ⟨by intros; rfl, fun _ _ => trivial⟩
  noise_nonneg := f.d.G.noise_nonneg
  noise_cont := f.d.G.noise_cont
  legal := f.legal_after f.zero_mem
  toScale := S.toScale

def ψ (Z : HMat D) := (f.H Z)⁻¹ - (f.H 0)⁻¹

theorem base_after {Z} (h : Z ∈ f.arc) :
    f.after Z (S.base (f.t • 1)) = f.J.base (f.ψ Z) := by
  change _ = f.after 0 (S.base (f.t • 1)) + (f.ψ Z).push (QMat.vcat 0 ((2/f.c) • 1))
  unfold after ψ
  rw [f.inv_res h, f.inv_res f.zero_mem]
  hmat

theorem ψ_dom {Z} (h : Z ∈ f.arc) : f.ψ Z ∈ f.J.dom := by
  change f.d.Q.Legal (f.J.base _)
  rw [← f.base_after h]
  exact f.legal_after h

theorem res_cov (Z ω) : f.d.R.res (f.d.G.cov Z ω) = f.res Z := by
  change (R).res (f.pre.geo.cov Z ω) = _
  rw [f.cov_before, f.res_before]


theorem cov_after {Z} (h : Z ∈ f.arc) (ω) :
    f.d.R.after (f.d.G.cov Z ω) = f.J.cov (f.ψ Z) ω := by
  have hp := (f.pre.geo.cov_legal h.1 ω).pos
  rw [f.cov_before] at hp
  change (R).after (f.pre.geo.cov Z ω) = f.J.base (f.ψ Z) + f.J.noise ω
  rw [f.cov_before, f.after_before h hp, ← f.base_after h]
  change f.after Z (S.base (f.t • 1) + S.noise ω) =
    f.after Z (S.base (f.t • 1)) + (S.noise ω).block 0 0
  unfold after
  hmat

theorem select_cov (V ω) :
    (f.J.cov V ω).select f.d.e.pe.anc = S.cov (f.t • 1) ω := by
  change (f.after 0 (S.base (f.t • 1)) + V.push (QMat.vcat 0 ((2/f.c) • 1)) +
    (S.noise ω).block 0 0).select Sum.inl = S.base (f.t • 1) + S.noise ω
  unfold after
  hmat

theorem select_B (x : QCol D) : QMat.select f.d.e.pe.anc * (f.J.B * x) = (0 : QCol S.I) := by
  change QMat.select Sum.inl *
    ((QMat.vcat 0 ((2/f.c) • 1) : QMat (S.I ⊕ D) D) * (x : QCol D)) = 0
  hmat


theorem R_link (x : QCol D) : f.d.R.mat.adj * (f.d.G.B * x) = f.c • x := by
  change (R).mat.adj * ((S.B.vcat ((2*f.c) • 1)) * x) = _
  rw [Pins.half_inr_mat]
  change (QMat.vcat 0 ((1/2:ℝ) • (1 : QMat D D))).adj *
    ((S.B.vcat ((2*f.c) • 1)) * x) = _
  hmat

set_option maxHeartbeats 800000 in
theorem after_link {Z} (h : Z ∈ f.arc) (ω) (x : QCol D) :
    f.d.R.afterLink (f.d.G.cov Z ω) (f.d.G.B * x) =
      f.J.B * ((f.H Z)⁻¹.mat * x) := by
  rw [Pins.afterLink, f.res_cov]
  change (S.B.vcat ((2*f.c) • 1)) * x + _ =
    QMat.vcat 0 ((2/f.c) • 1) * ((f.H Z)⁻¹.mat * x)
  rw [f.inv_res h]

  rw [QMat.mul_assoc _ f.d.R.mat.adj, f.R_link]
  have aux : (S.B.vcat ((2*f.c) • 1)) * x +
      (f.pre.geo.cov Z ω).mat * (R).mat *
        ((f.c^2)⁻¹ • (f.H Z)⁻¹).mat * (f.c • x) =
      (QMat.vcat 0 ((2/f.c) • 1) : QMat (S.I ⊕ D) D) * ((f.H Z)⁻¹.mat * x) := by
    rw [f.cov_before, Pins.half_inr_mat]
    dsimp only [before, res]
    hmat [f.c_pos, (f.H_pos h).mul_inv]
  dsimp only [d]
  exact aux

end Frost
end OAI.NumberTheory.BSD.RADCOM.C10.Stage
