module
public import OAI.NumberTheory.BSD.RADCOM.C04.Packet.API
public import OAI.NumberTheory.BSD.RADCOM.C13.BankTask
public import OAI.NumberTheory.BSD.RADCOM.C13.Bank.Paths
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Map
import OAI.NumberTheory.BSD.RADCOM.Pencil.Wall.WallPD
import OAI.NumberTheory.BSD.RADCOM.C04.Packet.Fundamentals

/-!
# The renewed base system, degree law and model
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C13.Opening
open Sheet Ob Arr Cut
open Translation Cube

variable {T : Tower} [T.Bridge] {W D : Coh} [W.Coords] [D.Coords]
  {P : GoodSet} [W.RRegular P] [D.RRegular P] [EvalTheory] {G : QGroup}
  {i : W.Strong D} [i.Coords] {Q : Tests T W.N} {R : Rotation (W.evalBase P) G}
  {K : ℝ} {n : ℕ} {M : Mix T D n} {j : Fin n} {o : Renew.Output W D P G T}
  {d : ℕ} {v : PhaseV T W P G} {V : Vertical T D}
  {Q' : Tests T D.N} {s : PhaseV T D P G}
  (h : Stock i Q R K M j o (d := d) v V Q' s)
include h


theorem event0 :
    Renew.Event i.toMap (·.Ready R) (·.Ready (R.push i)) (o.J.obj 0) 0 (o.renew 0) := by
  simpa using h.renewal.valid.event .zero

def spectator : D.N.Ob := (o.J.obj 0).narrow (event0 h).neutral

theorem spectator_rank : (spectator h).rk = 1 := by
  rw [← Coh.r_widen]
  exact (event0 h).rank

def model : PacketRF D P T.E := s.q.right (spectator h)

variable {A u : HMat ℕ} (ha : A.DP (Y d))
include ha

theorem renewed (hu : u.Width {va}) : (o.renew u (v.phase A)).fam.IsRF P :=
  ((h.renewal.valid.event hu).ready (h.before.ready ha)).isRF

theorem renewed_ρ (hu : u.Width {va}) :
    (o.renew u (v.phase A)).fam.ρ = (v.q.rf A).ρ :=
  ((h.renewal.valid.event hu).protect (h.before.ready ha)).rho

theorem baseRF : (Vertical.base v o A).IsRF P := renewed h ha .zero

theorem base_ρ : (Vertical.base v o A).ρ = (v.q.rf A).ρ := renewed_ρ h ha .zero

theorem protect :
    Renew.Protect i.toMap (o.J.obj 0) 0 (v.phase A) (o.renew 0 (v.phase A)) :=
  (event0 h).protect (h.before.ready ha)

theorem push_rf : s.q.rf A = i.c.table (v.q.rf A) :=
  congrArg PhaseRF.fam (h.phase ha)


omit ha in
theorem full [PacketRF.Transport] : (model h).Full (Y d) 1 K := by
  simpa only [model, spectator_rank, one_mul] using! h.finalStage.full.right (spectator h)

omit ha in
theorem modelRF : ((model h).rf A).IsRF P := D.isRF _

theorem model_rf :
    (model h).rf A = (i.c.table (v.q.rf A)).right (o.J.obj 0) := by
  rw [← push_rf h ha]
  exact D.rf_star P (s.q.X A) (spectator h)

theorem matching : Renew.Match P 0 ((model h).rf A) (Vertical.base v o A) := by
  rw [model_rf h ha]
  exact (protect h ha).matchesSlots

theorem match_obj (B w) :
    D.η.ob ((Vertical.base v o A).S B w) = (model h).gS A B w := by
  simpa only [add_zero] using (matching h ha).obj B w

theorem match_res (B C w) :
    D.η.arr ((Vertical.base v o A).res B C w) = D.η.arr (((model h).rf A).res B C w) := by
  simpa only [add_zero] using (matching h ha).res B C w


omit h ha [D.RRegular P] [EvalTheory] in
private theorem renewal_path {F G : D.C.RF} (x : Renew.Match P 0 F G)
    (a : F.IsRF P) (b : G.IsRF P) :
    Path P (slots F) (slots G) (fun j => (D.η.ob (F.S j.1 j.2)).id) where
  left := typed a
  right := typed b
  spec j := by simpa only [add_zero] using! x.spec j.1 j.2
  edge e := by
    have eqn : (slots G).edge e = (slots F).edge e := by
      cases e with
      | res B C w => simpa only [add_zero] using! x.res B C w
      | rad B p u w => simpa only [add_zero] using! x.rad B p u w
    have t := (typed a).edge e
    erw [eqn, id_comp t.tgt, comp_id t.src]
  special s hs := by
    simpa only [Renew.matchArrow,add_zero] using! (x.cross hs.hp hs.hh hs.cross s.w).symm

theorem renewalPath : Path P (slots ((model h).rf A)) (slots (Vertical.base v o A))
    (fun j => ((model h).gS A j.1 j.2).id) :=
  renewal_path (matching h ha) (modelRF h) (baseRF h ha)


theorem base_r (B w) :
    D.r ((Vertical.base v o A).S B w) = W.r (v.q.S A B w) := by
  rw [(baseRF h ha).rank_S, base_ρ h ha]
  exact ((h.before.ready ha).isRF.rank_S ..).symm

theorem base_d (B w) :
    D.d ((Vertical.base v o A).S B w) = W.d (v.q.S A B w) := by
  have r : (s.q.rf A).ρ = (v.q.rf A).ρ := by
    rw [push_rf h ha]
    exact i.r _
  have sd := Coh.RRegular.sd (baseRF h ha)
    (show (s.q.rf A).IsRF P from (h.finalStage.ready ha).isRF) (.slot B w)
  rw [r,base_ρ h ha,push_rf h ha] at sd
  have pos : (v.q.rf A).ρ ≠ 0 := (h.before.ready ha).ρ_pos.ne'
  exact (mul_right_cancel₀ pos sd).trans (i.d _)

/-- Common transformation from the old generic cuts. -/
def send (X : W.G.Cut) : D.G.Cut :=
  i.g.cut X * (D.η.ob (spectator h).widen).full

theorem transfer {B x} (hx : (v.phase A).Stable B x) (w) :
    D.Reg ((Vertical.base v o A).S B w) (send h (x w)) ∧
    D.qdeg ((Vertical.base v o A).S B w) (send h (x w)) ≤ W.qdeg (v.q.S A B w) (x w) := by
  have p := (protect h ha).transfer rfl hx w
  refine ⟨p.1,?_⟩
  rw [Coh.qdeg,Coh.qdeg,base_d h ha]
  exact sub_le_sub_left p.2 _


omit ha in
theorem model_axes (k B w g b) : (model h).axes A k B w g b =
    s.q.axes A k B w g b * (D.η.ob (o.J.obj 0)).full := rfl

variable [RFTransport]

omit ha in
theorem model_axes_send (k B w g b) :
    (model h).axes A k B w g b = send h (v.q.axes A k B w g b) := by
  rw [model_axes]
  have eq : s.q.axes A k B w g b = i.g.cut (v.q.axes A k B w g b) := by
    rw [h.push]; rfl
  rw [eq]
  rfl

omit ha in
theorem model_wall (p e) :
    (D.gv P e).arr ((model h).d p A) =
      i.g.arr ((W.gv P e).arr (v.q.d p A)) * (D.η.ob (o.J.obj 0)).id := by
  change (D.gv P e).arr (s.q.d p A ⋆[D.ract P] (spectator h).id) = _
  have eq : s.q.d p A = (i.rf P).arr (v.q.d p A) := by rw [h.push]; rfl
  rw [D.arr_gv_star, eq, i.arr_gv_rf, Ob.widen_id, Sheet.Map.arr_idT]
  rfl


theorem shorten {k} {r : ℝ} (hk : k ∈ Y d) (hr : RatReal r) (hr' : 0 ≤ r) :
    let p : Wall ℤ := ⟨QMat.unitRow k, 0, r⟩
    ∀ B w, D.Integral ((Vertical.base v o A).S B w) ((Vertical.base v o (A+p.wt)).S B w)
      ((D.gv P (.slot B w)).arr ((model h).d p A)) := by
  intro p B w
  have a' : (A+p.wt).DP (Y d) := by
    obtain ⟨q,rfl⟩ := hr
    simpa only [p, Wall.wt, QMat.sq_unitRow, Rat.cast_smul_eq_qsmul]
      using ha.step hk (show 0 ≤ q by exact_mod_cast hr')
  have hp : (WallDom.rat (Y d)).Step p := ⟨(PacketRow.axis hk).ray,hr,hr'⟩
  have hf : (v.phase A).IsHom (v.phase (A+p.wt)) (fun e => (W.vertex P e).arr (v.q.d p A)) :=
    ⟨(W.rack P).isHom_raw_of_on (h.before.full.wall.laws.typed.on ha.wallPD.valid hp),
      h.before.proj_wall ha hk hr hr'⟩
  obtain ⟨g,hg,eg⟩ := (event0 h).lift (h.before.ready ha) (h.before.ready a') hf
  have em : (D.gv P (.slot B w)).arr ((model h).d p A) = D.η.arr (g (.slot B w)) := by
    rw [model_wall]
    simpa only [add_zero] using! (eg B w).symm
  rw [em]
  exact ⟨(baseRF h ha).bundle_S .., (baseRF h a').bundle_S ..,
    D.η.arr_on (hg.fam.on _), _, hg.fam.on _, rfl⟩

end OAI.NumberTheory.BSD.RADCOM.C13.Opening
