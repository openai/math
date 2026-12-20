module
public import OAI.NumberTheory.BSD.C10.Project.Film
public import OAI.NumberTheory.BSD.C10.Reactor.CubeAPI
public import OAI.NumberTheory.BSD.C10.Query.API
public import OAI.NumberTheory.BSD.C10.DSL.Covariance
public import OAI.NumberTheory.BSD.C10.Decouple.API
import OAI.NumberTheory.BSD.C10.Project.Seal
import OAI.NumberTheory.BSD.C10.Project.Stopping
import OAI.NumberTheory.BSD.C10.Stage.RankTr
import OAI.NumberTheory.BSD.C09.Quaternion.Basic
import OAI.NumberTheory.BSD.C10.Stability.Proof
import OAI.NumberTheory.RankCircuits.Cash

set_option autoImplicit false

open OAI.NumberTheory.ShaFiniteness Stage Transport
open scoped Matrix Quaternion
open scoped Transport.External

namespace OAI.NumberTheory.BSD.C10

section

variable {e : Engine} {E : e.External} {I : Idx} {Ω : Sample}

namespace XStage

theorem rho_sup_sub (r : XStage I Ω) (U : Formula e r.cfg E) {V W : Formula e r.cfg E}
    (h : V ≤ W) :
    r.rho 0 (U ⊔ W) - r.rho 0 W ≤ r.rho 0 (U ⊔ V) - r.rho 0 V := by
  have hm := r.rho_mono 0 (inf_le_inf (le_refl U) h)
  cash only [hm,r.rho_val 0 U W,r.rho_val 0 U V]

variable [DSL] [e.Good] [e.N.Master]
variable {r : XStage I Ω} {V : Formula e r.cfg E} {κ s b : ℝ}
  (z : r.Stop κ s V b)

theorem last_le (W : Formula e r.cfg E) :
    r.rho (s • 1) W ≤ z.t.rho 0 ((W.tr z.f.hom).cyl z.G) := by
  let f : (r.shift _ (r.scalar_legal_brake z.ha.1)).Emb z.t :=
    ⟨z.f,z.B,z.X⟩
  rw [rho_cyl,z.vol,mul_one]
  change _ ≤ z.t.rho 0 (W.tr f.hom)
  rw [f.rho_tr z.t.legal_zero, shift_rho, add_zero]
  exact r.rho_antitone W (r.scalar_legal_brake z.ha.1)
    (smul_le_smul_of_nonneg_right z.ha.2 QHerm.pd_one.nonneg)

theorem restore_of
    (t : XStage I Ω) (f : r.Emb t) (hk : r.Keeps t f.emb)
    (G : e.External) (hm : ∀ S : Supply e, S.Has G) (hv : G.lim.vol = 1)
    (g : Formula e z.t.cfg (E ⊗ₓ z.G) → Formula e t.cfg (E ⊗ₓ G))
    (hsup : ∀ U W, g (U ⊔ W) = g U ⊔ g W)
    (hr : ∀ U, t.rho 0 (g U) = z.t.rho 0 U)
    (hl : ∀ W : Formula e r.cfg E,
      g ((W.tr z.f.hom).cyl z.G) ≤ (W.tr f.hom).cyl G)
    (hs : t.Sharp (g z.U) z.Q) :
    Nonempty (r.Snapshot κ s V b) := by
  refine ⟨⟨t, f, @hk, G, hm, hv, g z.U, z.Q, hs, z.trace, ?_⟩⟩
  intro W
  have hw : t.rho 0 ((W.tr f.hom).cyl G) = r.rho 0 W := by
    rw [rho_cyl,hv,mul_one,f.rho_tr t.legal_zero]
  have h := t.rho_sup_sub (g z.U) (hl W)
  rw [hw, ← hsup, hr, hr] at h
  rw [rhoDist, hw, hr]
  cash only [h, z.bound W, last_le z W]

variable [QueryAPI] [e.Queryable]

include z in
theorem restore : Nonempty (r.Snapshot κ s V b) := by
  obtain ⟨t, f, i, g, hf, hk, hB, h, hfree⟩ :=
    r.resetHatch z.t z.ha.1 z.f (@z.keeps) z.B z.X
  inhabit Ω.pts
  obtain ⟨x,hx⟩ := (h 0 default).exists_exit (t.legal_zero default)
  have hv := (h 0 default).vol_one e x hx
  refine restore_of z t f hk (z.G ⊗ₓ e.out x)
    (fun S => (z.mem S).tens (S.out x))
    (by rw [External.tens_lim,TensorVol.vol_tens,z.vol,hv,mul_one])
    (fun U => (g.drop x U).roll) ?_ ?_ ?_ ?_
  · intro U W
    rw [g.drop_sup, Formula.roll_sup]
  · intro U
    rw [rho_roll]
    refine Ω.mean_congr fun w => ?_
    rw [(h 0 w).rank_drop x (t.legal_zero w) hx, hv,mul_one]
  · intro W
    rw [← Formula.roll_cyl_cyl, Emb.hom, hf]
    exact Formula.roll_le (g.drop_le x _)
  · exact (sharp_replay g x hx hB h hfree z.sharp).roll

variable (r)

theorem brake [Decouple] (W : Formula e r.cfg E)
    {l d : ℝ} (hd : 0 < d) (hl : d < l) :
    Nonempty (r.Brake W l d) := by
  obtain ⟨t, f, g, hk, h⟩ := r.freezeHatch l
  have ok := t.scalar_legal_brake hd.le
  inhabit Ω.pts
  obtain ⟨x,hx⟩ := (h hl default).1.exists_exit (ok default)
  have hv := (h hl default).1.vol_pos e x hx
  let G := e.weight (e.out x).lim.vol⁻¹
  have hv : (e.out x).lim.vol * G.lim.vol = 1 := by
    rw [e.weight_lim_vol_of_nonneg (inv_nonneg.mpr hv.le), mul_inv_cancel₀ hv.ne']
  refine ⟨⟨t,f,@hk,e.out x ⊗ₓ G,fun S => (S.out x).tens (S.weight _),
    (TensorVol.vol_tens ..).trans hv,
    ((g.drop x W).cyl G).roll, ?_, ?_, ?_⟩⟩
  · rw [← Formula.roll_cyl_cyl]
    exact Formula.roll_le (Formula.cyl_le_cyl_brake (g.drop_le x W))
  · rw [rho_roll,rho_cyl,rho,rho,← Sample.mean_mul_const]
    refine Ω.mean_congr fun w => ?_
    rw [(h hl w).1.rank_drop x (ok w) hx,mul_assoc,hv,mul_one]
  · intro a ha
    have he := ha.2.trans_lt hl
    obtain ⟨Q,hQ⟩ := (t.shift _ (t.scalar_legal_brake ha.1)).sharp_frozen g x W
      (QHerm.pd_one.smul (sub_pos.mpr he))
      (fun w => (h he w).1.res) (fun w => (h he w).2)
    exact ⟨_,(hQ.cyl G).roll⟩

end XStage

end

public theorem recovery [DSL] [QueryAPI] [Decouple] [CubeAPI] : Recovery where
  exists_film h :=
    h.of_snapshots (snapshots_of_brake_restore _ (fun r _ W => r.brake W)
      (fun z => XStage.restore z))
  stable h v := h.vertical_stability v

end OAI.NumberTheory.BSD.C10
