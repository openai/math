module

public import OAI.NumberTheory.BSD.C07.Rays.API
public import OAI.NumberTheory.BSD.C07.Rays.Shear
public import OAI.NumberTheory.BSD.C07.Pair.Plus.Display
public import OAI.NumberTheory.BSD.C07.Pair.BoardAPI
import OAI.NumberTheory.BSD.C07.Rays.Lab
import OAI.NumberTheory.BSD.C07.Rays.Split

set_option autoImplicit false

open OAI.NumberTheory.RankCircuits.EC (Geo)
namespace OAI.NumberTheory.BSD.C07
open EP Rays C06.Pair AG
open scoped ComplexOrder

variable [_root_.OAI.NumberTheory.BSD.RFClosed] [_root_.OAI.NumberTheory.BSD.C07.ShearAPI]
  [_root_.OAI.NumberTheory.BSD.C07.CoupledCutsAPI] [_root_.OAI.NumberTheory.BSD.C07.VerticalAPI]
  [_root_.OAI.NumberTheory.BSD.C07.AmbientAPI] [_root_.OAI.NumberTheory.BSD.C07.BoardAPI]
  [_root_.OAI.NumberTheory.BSD.AG.stage.GradeAPI] [_root_.OAI.NumberTheory.BSD.AG.EncodeAPI]
  [_root_.OAI.NumberTheory.BSD.LexLength] [_root_.OAI.NumberTheory.BSD.AG.stage.PDDAPI]
  [_root_.OAI.NumberTheory.BSD.LexSiteAPI] [_root_.OAI.NumberTheory.BSD.EP.EulerAPI]

private lemma run
    {S : ArithSys} {E G : Geo} {cv ch : Color}
    {κ η : Type} [Finite κ] [Finite η] {Y Z J : Scope}
    {C : Coupled S E G cv ch κ η Y Z J}
    (M : Lab C)
    (h : C.Valid) {d K : ℝ} (hp : C.pkt.Valid .full d K) (hm : C.marks.IsFull) :
    (u M.R.v * u (M.R.w C.z)) • M.cut.dualEuler = 0 := by
  have hy := h.view.uni
  have hz := h.uni
  have hd := M.display h le_rfl
  refine M.R.vanish C.z hy hz h.parts.union M.cut ?_ ?_ ?_
  · rw [← M.wt]
    exact hd.ambient.gen
  · rw [← M.wt]
    exact hd.good
  intro t ht
  have v := M.R.V_good hy t
  have w := M.R.W_good C.z hz t
  have hv : M.R.V t ≤ C.view.wt (M.aa (M.R.wide t)) := by
    rw [Lab.aa, View.wt_fill]
    exact M.R.V_le_wide hy ht.pos.le
  have hw := M.wide ht.pos.le
  rw [Scene.path, h.vol_split v w, h.len_split v w (c := M.cc (M.R.wide t)) hv
    (M.R.W_le_wide C.z hz ht.pos.le) (M.display h hw)]
  have hl := M.R.D.pos
  have hlt : M.R.D.L < M.R.wide t :=
    lt_of_lt_of_le (by unfold Scene.small; linarith only [hl]) hw
  obtain ⟨g, shear⟩ := ShearAPI.shear h M.R.h (.int _ M.R.s) hl.le
    (c := M.cc (M.R.wide t)) (fun _ => hl.trans hlt) hlt hlt
    (t := M.R.tilted t) (M.R.W_eq C.z hz t)
  exact M.wave_upper h hp hm ht g shear

public theorem fillRays : RaysAPI where
  vanish := by
    intro S E G cv ch κ η _ _ Y Z J C h d K hp hm y j hy hj τ l e hl s
    obtain ⟨D,hf,ht⟩ := Envelope.for_two C.B (e false) (e true)
    let M : Lab C :=
      ⟨⟨D, Focus.ofPair y hy, Focus.ofPair j hj, s⟩, τ, l, e, hl, by
        rintro (_|_) <;> assumption⟩
    have eq : M.cut = C.diags (C.view.e ∘ y) j τ l e := by
      dsimp only [Lab.cut, Lab.i, Lab.j, M]
      rw [Focus.pick_ofPair, Focus.pick_ofPair]
    rw [← eq]
    exact run M h hp hm

end OAI.NumberTheory.BSD.C07
