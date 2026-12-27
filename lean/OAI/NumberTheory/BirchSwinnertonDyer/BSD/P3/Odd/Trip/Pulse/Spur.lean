module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Odd.Trip.Route

/-!
# Route for an impulse

y to x in two steps (switch, straight) with the final stamp an
archimedean pin. There is also an audit rectangle, accessible
from both ends by increases. Reading there will allow bounding
prefix error.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Odd.Trip.Pulse

open P2 P4 Scenic
variable (q : Pulse)

/-- D -/
def field : Grade := ux (q.b.atDepth q.p) + uy (q.h • B)

def mouth : Port true where
  panel
    | false => ⟨less q.b q.F,q.p,q.p+q.t⟩
    | true => ⟨q.bg,0,q.u⟩
  a := q.h
  pad := pinB q.i₁

def lip : Halt false where
  d := q.field - uy (q.P.nu • B) + lap q.P
  a := q.a
  time := q.z - q.p + 2*q.t
  pad := pinB q.i₂

def crest : Port false where
  panel
    | false => ⟨q.b,q.p-q.t,q.z⟩
    | true => ⟨pinB q.d,0,q.d⟩
  a := q.a
  pad := pinB q.i₂

def spur : Passage true false false where
  start := q.mouth
  mid := q.lip
  finish := q.crest
  penultimate := q.crest.halt.d
  first := ⟨q.S,q.P.nu • B,0,pinB q.n,0,q.V⟩
  second := ⟨q.P,q.d • Pole.H,(q.h-q.d) • B,0,q.t,0⟩

def platform : Grade :=
  q.field + ux (q.t • Pole.H) + ux (q.i₂ • B) + uy (q.i₁ • B)

def auditStart : ℝ := q.p-2*q.t

def auditX : Panel := ⟨plus q.b (pinB (2*q.i₂)),q.auditStart,q.auditStart+q.L⟩
def auditY : Panel := ⟨pinB (q.h+q.i₁),0,q.d⟩

def audit : Grade := ux q.auditX.pole + uy q.auditY.pole

lemma audit_eq :
    q.audit = q.platform + (q.spur.second.charge + q.spur.pen.extra) := by
  simp [audit,auditX,auditY,Panel.pole,Backdrop.atDepth,auditStart,platform,field,
    spur,Passage.pen,crest,Halt.extra,Port.halt,Bill.charge,Bill.feePole,Bill.lossPole,
    pole_zero,two_mul,add_smul,Pole.H,sub_smul,ux,uy]
  abel

lemma crest_d :
    q.crest.halt.d = q.field + ux (q.t • Pole.H) - uy ((q.h-q.d) • B) := by
  rw [xy]
  simp [crest,field,Panel.pole,Backdrop.atDepth,ux,uy,Pole.H,sub_smul]
  abel

namespace Proper
variable {T : Primary} {q : Pulse} (h : Proper T q)
include h

lemma mouth_d :
    q.mouth.halt.d = q.field - ux q.F.pole := by
  rw [xy]
  simp [mouth,field,Panel.pole,Backdrop.atDepth,ux,uy,h.bg]
  abel

lemma h_pos : 0 < q.h := h.d_pos.trans_le h.reach
lemma u_pos : 0 < q.u := h.d_pos.trans_le h.read

lemma Fnn : 0 ≤ q.F.pole := (add_nonneg h.bpay.nonneg (Bn h.n_nn)).trans h.fund

lemma mouth_entire : q.mouth.Entire := by
  simp [mouth,Port.Entire,Backdrop.mass]
  have z := h.width
  dsimp [Backdrop.mass] at z
  linarith

lemma mouth_good : q.mouth.Good := by
  refine ⟨h.h_pos,?_,?_,?_,h.mouth_entire.le⟩
  · simpa [mouth] using Bn h.i₁_nn
  · rintro (_|_)
    · exact le_add_of_nonneg_right h.t_nn
    · exact h.u_pos.le
  · simpa [mouth,Backdrop.mass,h.bg,Bw] using h.wide_in

lemma L_nn : 0 ≤ q.L := by linarith [h.t_nn,h.prefix_size]
lemma z_ge : q.p+q.t ≤ q.z := by linarith [h.through,h.t_nn,h.prefix_size]

lemma crest_good : q.crest.Good := by
  refine ⟨h.a_pos,?_,?_,?_,?_⟩
  · simpa [crest] using Bn h.i₂_nn
  · rintro (_|_)
    · exact (sub_le_self q.p h.t_nn).trans ((le_add_of_nonneg_right h.t_nn).trans h.z_ge)
    · exact h.d_pos.le
  · simpa [crest,Backdrop.mass,Bw] using h.wide_end
  · simp [crest,Backdrop.mass,Bw]

lemma first_good : q.spur.first.Good T q.mouth.halt q.lip where
  seam_nn := h.S_nn
  pin_nn := Bn (nuNN h.P_nn)
  cash_nn := by simpa [spur] using Bn h.n_nn
  loss_nn := le_rfl
  fare_nn := h.bpay.nonneg
  funded := by
    rw [h.mouth_d]
    simp [spur,Bill.ticket,Bill.charge,Bill.feePole,Bill.lossPole,Bill.report,Bill.den,
      Bill.pinCut,lip,ux,uy]
    have fee : 0 ≤ ux (q.F.pole - (q.V.pole + q.n • B)) + lap q.P :=
      add_nonneg (Twist.unary_nonneg _ (sub_nonneg.mpr h.fund)) (Twist.pair_nonneg _ _ h.P_nn)
    convert le_add_of_nonneg_right fee using 1
    simp [ux]
    abel
  guard := by simpa [spur,Bill.feePole,Bill.lossPole] using h.guardCo
  critical := by
    simp [spur,Bill.stamp,Bill.seamCut,lip,field,ux,uy,lap,
      Twist.width_pair (by decide : false ≠ true),Bw,Seam.mass_rev,h.h]
  null := by
    simpa [spur,Bill.stamp,Bill.seamCut,lip,field,ux,uy,lap,SeamTuple.pair_apply]
      using (show q.P-q.S ∈ nulls Seam from h.Ps)
  straight e := by cases e
  switch _ := by
    refine ⟨h.lit,h.bck,h.bpay,?_,?_⟩
    · simpa [spur,lip,mouth,Port.halt,Bill.feePole,Bill.lossPole,add_smul] using h.guardCi
    · simpa [spur,lip,mouth,Port.halt,Halt.guardPole,Bill.longPole,Bill.lossPole]
        using h.return_guard

lemma second_good : q.spur.second.Good T q.lip q.crest.halt where
  seam_nn := h.P_nn
  pin_nn := smul_nonneg h.d_pos.le Pole.H_nonneg
  cash_nn := pole_zero.ge
  loss_nn := h.t_nn
  fare_nn := pole_zero.ge
  funded := by
    rw [Bill.report,crest_d]
    simp [spur,Bill.ticket,Bill.charge,Bill.feePole,Bill.lossPole,Bill.den,Bill.seamCut,
      pole_zero,lip,ux,uy,lap]
    have fee : 0 ≤ uy (q.P.nu • B) := Twist.unary_nonneg _ (Bn (nuNN h.P_nn))
    convert le_add_of_nonneg_right fee using 1
    dsimp [uy]
    abel
  guard := by simpa [spur,Bill.feePole,Bill.lossPole,pole_zero] using h.guardD
  critical := by
    rw [xy]
    simp [spur,Bill.stamp,Bill.pinCut,ux,uy,crest,Panel.pole,Backdrop.mass,Bw,Pole.H]
  null := by rw [xy]; simp [Bill.stamp,Bill.pinCut,ux,uy]
  straight _ := by
    refine ⟨rfl,?_,rfl,Bn (sub_nonneg.mpr h.reach),apart_pins ?_ _ _⟩
    · simp [lip,spur,crest,Port.halt]
      linarith
    · simp
  switch e := (e rfl).elim

lemma spur_good : q.spur.Good T where
  start := h.mouth_good
  entire := h.mouth_entire
  mid := by
    refine ⟨h.crest_good.pad_nn,h.a_pos,?_⟩
    change 0 ≤ q.z - q.p + 2*q.t
    linarith [h.t_nn,h.z_ge]
  finish := h.crest_good
  first := h.first_good
  second := h.second_good
  tail := le_rfl

lemma entrance : q.spur.start.halt.padded ≤ q.platform := by
  simp only [spur,Halt.padded,h.mouth_d,platform,Halt.extra]
  simp only [Port.halt,mouth,pinB_pole]
  apply add_le_add_left
  exact ((sub_le_self _ (Twist.unary_nonneg _ h.Fnn)).trans
    (le_add_of_nonneg_right (Twist.unary_nonneg _ (smul_nonneg h.t_nn Pole.H_nonneg)))).trans
    (le_add_of_nonneg_right (Twist.unary_nonneg _ (Bn h.i₂_nn)))

lemma arrival : q.spur.finish.halt.padded ≤ q.platform := by
  simp only [spur,Halt.padded,crest_d,platform,Halt.extra]
  simp only [Port.halt,crest,pinB_pole]
  exact (add_le_add_left (sub_le_self _
    (Twist.unary_nonneg _ (Bn (sub_nonneg.mpr h.reach)))) _).trans
    (le_add_of_nonneg_right (Twist.unary_nonneg _ (Bn h.i₁_nn)))

lemma tally_le :
    q.spur.first.tally q.spur.start.halt q.spur.mid ≤
      q.platform + (q.spur.second.den + q.spur.mid.extra) := by
  simp [spur,Bill.tally,Bill.den,Bill.seamCut,Bill.pinCut,lip,Halt.padded,Halt.extra,
    Port.halt,mouth,platform,lap,ux,uy]
  have fee : 0 ≤ ux (q.t • Pole.H) + uy ((q.h-q.d) • B) + ux (q.i₂ • B) :=
    add_nonneg (add_nonneg (Twist.unary_nonneg _ (smul_nonneg h.t_nn Pole.H_nonneg))
      (Twist.unary_nonneg _ (Bn (sub_nonneg.mpr h.reach)))) (Twist.unary_nonneg _ (Bn h.i₂_nn))
  convert le_add_of_nonneg_right fee using 1
  dsimp [ux,uy]
  abel

lemma audit_end : q.p+q.t ≤ q.auditX.t := by
  simp only [auditX,auditStart]
  linarith [h.prefix_size]

lemma toAudit : q.platform ≤ q.audit := by
  rw [audit_eq]
  exact le_add_of_nonneg_right (add_nonneg h.spur_good.second.charge h.spur_good.pen.extra)

end Proper

lemma Moves.spur {I : Type} {v : I → ℝ} {q : I → Pulse} (m : Moves v q) :
    Passage.Cheap v (fun i => (q i).spur) := by
  have a : Port.Cheap v (fun i => (q i).mouth) := by
    refine ⟨?_,?_⟩
    · rintro (_|_)
      · refine ⟨?_,m.p,m.p.add m.t⟩
        simp only [mouth,less_pole]; exact m.b.sub m.F
      · exact ⟨m.bg,.const ..,m.u⟩
    · simp only [mouth,pinB_pole]; exact .smul (.const ..) m.i₁
  have b : Port.Cheap v (fun i => (q i).crest) := by
    refine ⟨?_,?_⟩
    · rintro (_|_)
      · exact ⟨m.b,m.p.sub m.t,m.z⟩
      · refine ⟨?_,.const ..,m.d⟩
        simp only [crest,pinB_pole]; exact .smul (.const ..) m.d
    · simp only [crest,pinB_pole]; exact .smul (.const ..) m.i₂
  have e : Calm v (fun i => (q i).field) :=
    .add (.unary _ (m.b.sub (.smul (.const ..) m.p))) (.unary _ (.smul (.const ..) m.h))
  refine ⟨a,⟨?_,b.pad⟩,b,b.halt.d,?_,?_⟩
  · exact (e.sub (.unary _ (.smul (.const ..) m.P.seam_nu))).add (.pair _ _ m.P)
  · refine ⟨m.S,.smul (.const ..) m.P.seam_nu,.const ..,?_,.const ..⟩
    simp only [Pulse.spur,pinB_pole]; exact .smul (.const ..) m.n
  · exact ⟨m.P,.smul (.const ..) m.d,.smul (.const ..) (m.h.sub m.d),.const ..,m.t⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Odd.Trip.Pulse
