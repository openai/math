module

public import OAI.NumberTheory.BSD.Central.Nearest.Def
public import OAI.NumberTheory.BSD.Central.Nearest.Clear
public import OAI.NumberTheory.BSD.Cat.Neutral.Map
public import OAI.NumberTheory.BSD.Cat.Neutral.Tensor
public import OAI.NumberTheory.BSD.C03.Strong.Defs
public import OAI.NumberTheory.BSD.C03.Slope.Conv
import OAI.NumberTheory.BSD.Central.Nearest.Tensor
import OAI.NumberTheory.BSD.Cat.LinkCoherence
import OAI.NumberTheory.BSD.C03.Strong.Pressure
import OAI.NumberTheory.BSD.C08.Scale.Cylinder
import OAI.NumberTheory.BSD.Cat.Grid.CutFlat
import OAI.NumberTheory.BSD.Prob.Degree.ZeroDist

noncomputable section

namespace OAI.NumberTheory.BSD.AC.Bundle

variable {A : AC} {B : A.Bundle}

private theorem nonpos (h : B.Neutral) (u) : B.D.d u ≤ 0 := by
  by_cases hu : B.Good u
  · simpa only [d_D, zero_mul] using h.slopesLE.price_le hu
  · exact (B.price_of_not_good hu).le

public theorem clearDist_le (u : B.Cut) {v} (hv : B.Clear v) :
    B.clearDist u ≤ dist v u :=
  ciInf_le (f := fun w : {w // B.Clear w} => dist w.val u)
    ⟨0, by rintro _ ⟨_, rfl⟩; exact dist_nonneg⟩ ⟨v, hv⟩

private theorem dist_eq (h : B.Neutral) (u : B.Cut) :
    B.clearDist u = B.D.zeroDist u := by
  obtain ⟨v, hv, hv', hvu⟩ := B.closed_D.exists_zeroDist (nonpos h) u
  have vc : B.Clear v := ⟨h, B.deg_eq_zero.mpr ⟨hv, hv'⟩⟩
  let : Nonempty {v // B.Clear v} := ⟨⟨v, vc⟩⟩
  refine le_antisymm ((clearDist_le u vc).trans_eq ((dist_comm ..).trans hvu)) (le_ciInf ?_)
  rintro ⟨w, hw⟩
  obtain ⟨wr, wz⟩ := B.deg_eq_zero.mp hw.2
  exact (B.D.zeroDist_le wr wz u).trans_eq (dist_comm ..)

public theorem exists_nearest_clear (h : B.Neutral) (u : B.Cut) :
    ∃ v, B.Clear v ∧ dist v u = B.clearDist u := by
  obtain ⟨v, hv, hv', hvu⟩ := B.closed_D.exists_zeroDist (nonpos h) u
  exact ⟨v, ⟨h, B.deg_eq_zero.mpr ⟨hv, hv'⟩⟩,
    (dist_comm ..).trans (hvu.trans (dist_eq h u).symm)⟩

private theorem clearDist_of_pressure {A' : AC} {B' : A'.Bundle}
    (h : B.Neutral) (h' : B'.Neutral)
    (u : B.Cut) (u' : B'.Cut) {c : ℝ} (hc : 0 ≤ c)
    (hlen : HeckeWeil.AR.len u' = c * HeckeWeil.AR.len u)
    (hp : ∀ t : ℝ, B'.D.pressure t (Penalty.one (2*t) u') =
      c * B.D.pressure t (Penalty.one (2*t) u)) :
    B'.clearDist u' = c * B.clearDist u := by
  rw [dist_eq h, dist_eq h']
  exact B.closed_D.zeroDist_scale B'.closed_D (nonpos h) (nonpos h') _ _ hc hlen
    (fun t _ => hp t)

end OAI.NumberTheory.BSD.AC.Bundle

public section

namespace OAI.NumberTheory.BSD.AC
open ShaFiniteness Stage Obj AddFun

variable {A A' : AC}

theorem Map.Link.clearDist {F : Map A A'} [F.G.Vol] [F.PresDegree] [F.PresTilt]
    {B : A.Bundle} {B' : A'.Bundle} (l : F.Link B B') (h : B.Neutral) (u : B.Cut) :
    B'.clearDist (l.fiber.cut u) = B.clearDist u := by
  refine (Bundle.clearDist_of_pressure h (l.neutral_iff.mpr h) u _ zero_le_one
    (by rw [l.fiber.len_cut, one_mul]) ?_).trans (one_mul _)
  intro t
  rw [← Penalty.one_push, l.pressure, one_mul]

theorem defect_nG (A : AC) (X : A.N.Obj) (u : (A.nb X).Cut) :
    (A.nG.root X).defect u = (A.nb X).clearDist u := by
  apply le_antisymm
  · obtain ⟨v, hv, he⟩ := Bundle.exists_nearest_clear (A.nb_neutral X) u
    obtain ⟨V, rfl⟩ : v ∈ Set.range A.nG.cut := A.range_nG_cut X ▸ hv
    refine ((A.nG.root X).defect_le V u).trans_eq ?_
    rw [root_cut]
    exact he
  · refine (A.nG.root X).le_defect fun V => ?_
    rw [root_cut]
    exact Bundle.clearDist_le u (A.clear_nG_cut V)

theorem Map.Link.defect_comp
    {F : Map A A'} [F.G.Vol] [F.PresDegree] [F.PresTilt]
    {X : A.N.Obj} {Y : A'.N.Obj}
    (l : F.Link (A.nb X) (A'.nb Y))
    {H : AddFun A.N A'.N} (m : H.Link X Y)
    (hc : ∀ U, A'.nG.cut (m.cut U) = l.fiber.cut (A.nG.cut U))
    (v : (A.nG.obj X).Cut) :
    ((A'.nG.root Y).comp m).defect (l.fiber.cut v) =
      (A'.nG.root Y).defect (l.fiber.cut v) := by
  rw [A'.defect_nG, l.clearDist (A.nb_neutral X), ← A.defect_nG]
  refine iInf_congr fun U => ?_
  rw [AddFun.Link.comp_cut, root_cut, root_cut, hc]
  exact congrArg₂ (· + ·) (l.fiber.gap_cut ..) (l.fiber.gap_cut ..)

theorem Map.defect_comp_nG₂
    {A'' : AC} {F : Map A A'} {K : Map A' A''}
    [F.G.Vol] [F.PresDegree] [F.PresTilt]
    [K.G.Vol] [K.PresDegree] [K.PresTilt] [F.PresNeutral] [K.PresNeutral]
    {X : A.N.Obj} {Y : A'.N.Obj} {Z : A''.N.Obj}
    (l : F.N.Link X Y) (k : K.N.Link Y Z)
    (v : (A.nG.obj X).Cut) :
    ((A''.nG.root Z).comp (k.comp l)).defect
      ((K.nbLink k).fiber.cut ((F.nbLink l).fiber.cut v)) =
      (A''.nG.root Z).defect ((K.nbLink k).fiber.cut ((F.nbLink l).fiber.cut v)) := by
  let m := (K.nbLink k).comp (F.nbLink l)
  have cut (v) : m.fiber.cut v = (K.nbLink k).fiber.cut ((F.nbLink l).fiber.cut v) :=
    AddFun.Link.comp_cut ..
  rw [← cut]
  refine m.defect_comp (k.comp l) (fun U => ?_) v
  rw [AddFun.Link.comp_cut, cut, A.nG_cut, A''.nG_cut, K.clearCut_link_cut, F.clearCut_link_cut]

variable [A.Tensor] [A.Tilted] [A.Ntensor]

theorem Bundle.clearDist_tens_top {B C : A.Bundle}
    (h : B.Neutral) (k : C.Neutral) (u : B.Cut) :
    (B ⊗ᵦ C).clearDist (u ⊗ₛ ⊤) = B.clearDist u * C.rank := by
  rw [mul_comm]
  refine clearDist_of_pressure h (h.tens k) _ _ C.rank_nonneg ?_ ?_
  · rw [Obj.Cut.len_tens_top, mul_comm]; rfl
  intro t
  exact Bundle.pressure_tens_top (.one (2*t) u) k t

variable (A) in
theorem cylindrical_nG : A.nG.Cylindrical :=
  AddFun.Cylindrical.of_links fun X Y => ⟨_, _, A.nG.root X, A.nG.root Y, fun u => by
    rw [A.nG_root_tens, A.defect_nG, A.defect_nG]
    exact Bundle.clearDist_tens_top (A.nb_neutral X) (A.nb_neutral Y) u⟩

end OAI.NumberTheory.BSD.AC
