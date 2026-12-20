module

public import OAI.NumberTheory.BSD.RADCOM.C10.Var.Service
import OAI.NumberTheory.BSD.RADCOM.C10.Rec.Reset
import OAI.NumberTheory.BSD.RADCOM.C10.Geo.Append
import OAI.NumberTheory.BSD.RADCOM.C10.Stage.Rank
import OAI.NumberTheory.BSD.RADCOM.C10.Stage.Lift
import OAI.NumberTheory.BSD.RADCOM.C10.Qry.Install
import OAI.NumberTheory.BSD.RADCOM.QMat.Rank.Graded
import OAI.NumberTheory.BSD.RADCOM.HMat.Tactic

/-!
# Wing return

Above an extension of a shifted geometry, shave off an increment
of covariance extending the shift, selected by the positive margin
matrix. Reinstall that increment by clear dock.

Discharges both return services.
-/

namespace OAI.NumberTheory.BSD.RADCOM.C10
namespace Stage

variable {s : Kit} {Ω : Samples} {D C : Type} [Finite D] {a : D → C}

private lemma shave {G H : Geo Ω a} {z : ℝ} (hz : 0 < z)
    (e : (G.shift z hz.le).Ext H) :
    ∃ A : QMat H.I D, A.Colored H.c a ∧
      QMat.select e.pe.anc * A = G.B ∧ H.P.Legal (H.X - (z • (1 : HMat D)).push A) := by
  let α : QMat G.I H.I := QMat.select e.pe.anc
  let M := H.margin
  let N : HMat G.I := (G.shift z hz.le).margin
  let Y : HMat D := z • 1
  have hM : M.PosDef := H.margin_pos
  have hN : N.PosDef := (G.shift z hz.le).margin_pos
  have hY : Y.PosDef := HMat.posDef_one.smul hz
  have he : M.push α = N := e.margin_eq
  have h : (N - Y.push G.B).PosDef := by
    change ((G.X + Y.push G.B - G.floor) - Y.push G.B).PosDef
    rw [add_sub_right_comm, add_sub_cancel_right]
    exact G.margin_pos

  let A := M.mat * α.adj * N⁻¹.mat * G.B
  refine ⟨A, ?_, ?_, ?_⟩
  · have ha : α.Colored G.c H.c := QMat.Graded.select (congrFun e.color)
    have hn : N.mat.Colored G.c G.c := (G.shift z hz.le).margin_color
    exact ((H.margin_color.mul ha.adj).mul hn.inv).mul G.B_color
  · change α * A = G.B
    dsimp only [A]
    hmat [he, hN.mul_inv]
  rw [Pins.legal_iff, and_iff_right H.legal.base_pos, sub_right_comm, ← H.floor_eq]
  change (M - Y.push A).PosDef
  have dual {I : Type} [Finite I] {L : HMat I} (hL : L.PosDef) (B : QMat I D) :
      (Y⁻¹ - L⁻¹.pull B).PosDef ↔ (L - Y.push B).PosDef := by
    have he := pd_dual L B Y⁻¹
    rw [and_iff_right hL, and_iff_right hY.inv, hY.inv_inv] at he
    rw [he, show Y.pull B.adj = Y.push B by hmat]
  rw [← dual hM]
  have he' : M⁻¹.pull A = N⁻¹.pull G.B := by
    dsimp only [A]
    hmat [he, hM.mul_inv, hN.mul_inv]
  rwa [he', dual hN]


variable [s.Law]

private lemma resetWing {S H : Stage s Ω a} {z : ℝ} (hz : 0 < z)
    (e : (S.shift z hz.le).Ext H) :
    ∃ (T : Stage s Ω a) (f : S.Ext T) (r : H.Tpl → T.Tpl),
      Monotone r ∧ (∀ U, r (e.lift U) ≤ f.lift U) ∧
      ∀ Z, 0 ≤ Z → ∀ U, T.ρ Z (r U) = H.ρ Z U := by
  obtain ⟨A,hA,ha,hleg⟩ := shave hz e.geo
  let Y : HMat D := z • 1
  have hY : Y.PosDef := HMat.posDef_one.smul hz
  have hc : Y.mat.Colored a a := Geo.colored_smul _ QMat.Graded.one
  let J : Stage s Ω a := { H with
    X := H.X - Y.push A
    X_color := H.X_color.sub ((hA.mul hc).mul hA.adj)
    legal := hleg }
  have he : J.X.select e.geo.pe.anc = S.X := by
    let α : S.I → H.I := e.geo.pe.anc
    change (H.X - Y.push A).select α = S.X
    have h : H.X.select α = S.X + Y.push S.B := e.geo.X_eq
    change QMat.select α * A = S.B at ha
    hmat [ha, h]
  let i : S.Ext J := ⟨
    ⟨e.geo.pe, e.geo.free, e.geo.color, he, e.geo.B_eq, e.geo.noise_eq⟩,
    e.amp⟩
  obtain ⟨d,h⟩ := J.exists_clear hA hY
  refine ⟨d.T, i.trans d.extn, d.descend, d.descend_mono, fun U => ?_, fun Z hZ U => ?_⟩
  · rw [i.trans_lift]
    exact d.descend_le (i.lift U)
  · rw [h.ρ (d.G.mem_dom hZ)]
    refine congrArg H.avg (funext fun ω => congrArg U.rk ?_)
    change H.X - Y.push A + Z.push H.B + H.noise ω + Y.push A =
      H.X + Z.push H.B + H.noise ω
    abel


theorem wingReturn (s : Kit) [s.Law] : s.WingReturn where
  reset S z hz H e U := by
    obtain ⟨T,f,r,hr,le,w⟩ := resetWing hz e
    refine ⟨T, f, r U, fun _ hZ => w _ hZ U, fun V => ?_⟩
    have h := T.zero_mem_dom
    refine (T.dist_triangle h _ (r (e.lift V)) _).trans ?_
    rw [T.dist_of_le _ (le V), f.ρ_lift h, w _ le_rfl,
      e.ρ_lift H.zero_mem_dom, shift_ρ, add_zero, ← add_sub_assoc]
    refine sub_le_sub ?_ le_rfl
    refine add_le_add ?_ le_rfl
    unfold dist
    rw [← w _ le_rfl, ← w _ le_rfl]
    exact sub_le_sub
      (T.ρ_mono h (sup_le (hr le_sup_left) (hr le_sup_right)))
      (T.ρ_mono h (le_inf (hr inf_le_left) (hr inf_le_right)))

end Stage

public theorem returnService : ReturnService where
  pos := Stage.posReturn
  wing := Stage.wingReturn

end OAI.NumberTheory.BSD.RADCOM.C10
