module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Slicing.Reel

/-!
# Disk estimates on the reel, before going up the tower
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer

open AlgebraicGeometry CategoryTheory Filter BSD.Common

namespace BSD.P4.Slicing

open Interp

local notation "Ω" => AlgebraicClosure ℚ

attribute [local instance] Site.j_open

variable {I : Type} {S : Scene I} {W : Site}
variable {B : Stock W}

open PowerSeries BSD.P2

attribute [local instance] PenOK.curve PenOK.j smooth_B smooth_U smooth_C smooth_O

variable {F : Folio S B} {Y : System W}
variable {v : AbsPlace}


lemma Scene.cost_lower {a : Ω} {x : I → Ω} (h : S.scalar.Good a x) (ha : a ≠ 0) :
    ∀ᶠ t in S.cost, ∀ A : World t.v, t.c⁻¹ ≤ ‖A.σ (x t.i)‖ := by
  obtain ⟨e,g⟩ := S.scalar.inv' h (isUnit_iff_ne_zero.mpr ha)
  simp only [Ring.inverse_eq_inv] at g
  filter_upwards [S.cost_scalar g, S.cost_base e] with t ht he A
  rw [← A.norm_eq,map_inv₀,norm_inv] at ht
  simpa using one_div_le_one_div_of_le
    (inv_pos.mpr (norm_pos_iff.mpr ((map_ne_zero A.σ).mpr he.ne_zero))) ht

lemma sep_O (P : Pen W) [PenOK P] : IsSeparated P.O.scheme.hom := by
  have := P.C.proper_curve
  rw [← Over.w P.j.scheme]
  infer_instance

attribute [local instance] sep_O

namespace Folio.Reel

variable (R : F.Reel)

def arc (i : Option I) (c j b) :=
  Option.elim i (R.nib c j b).anchor (R.nib c j b).arc

lemma arc_center (i c j b) :
    B.pen.O.center (R.arc i c j b) = (F.div i c).point (R.idx i c j b) := by
  cases i
  · exact R.center ..
  · exact R.pt ..

abbrev baseArc (i c j b) :=
  (B.pen.j ≫ B.pen.q).onPts _ (R.arc i c j b)

lemma arc_spans (i c j b) : B.pen.R.SpansAt (R.baseArc i c j b) := by
  have h : B.pen.R.SpansAt (W.B.center (R.baseArc i c j b)) := by
    rw [baseArc, Sch.NatHom.center_app, arc_center]
    exact (F.div i c).regular _

  have : IsLocalHom (constantCoeff (R := Ω)) := ⟨fun _ => isUnit_iff_constantCoeff.mpr⟩
  exact (B.pen.R.basicOpen.contains_map_local_iff _ _ _).mp h

def series (i c j b) (e : Color) :=
  B.pen.L.taylor (R.baseArc i c j b) (R.arc_spans i c j b).frame (F.div i e).U

lemma series_good (c j b e) :
    S.arc.Good (R.series none c j b e) (fun i => R.series (some i) c j b e) :=
  Scene.good_taylor B.pen.R _ _ ((R.nib c j b).tracks.map (B.pen.j ≫ B.pen.q)) (F.sheet e).vec

lemma series_order (T : DoubleTower B.pen Y) (c j b) :
    (R.series none c j b c).order = F.weight c j := by
  have := pen_ok T
  let d := F.div none c
  let u := R.idx none c j b
  let p := (show B.pen.O.RegularArc (R.arc none c j b) from
    (R.nib c j b).regular).param (R.arc_center ..)
  have h : (d.U.pull B.pen.q).order (d.image u) = (F.tab T none c).mult u :=
    (F.tab T none c).order u
  rw [F.mult] at h
  exact ((d.U.pull B.pen.q).order_param_smooth (B.pen.j.mapParam p)
    (R.arc_spans none c j b).frame).symm.trans h


lemma coeff_ne (T : DoubleTower B.pen Y) (c j b) :
    (R.series none c j b c).coeff (F.weight c j) ≠ 0 := by
  have h := R.series_order T c j b
  have hn : R.series none c j b c ≠ 0 := by
    intro e
    simp [e] at h
  simpa [h] using coeff_order hn

/-- Realization and estimates at radius reciprocal to budget. -/
structure Fine (i : I) (A : World v) (budget : ℝ) (c : Color) (j : F.Row c) (b : Bool) : Prop where
  disk : ∃ d : B.pen.O.pt (A.disk budget⁻¹),
    A.Realizes B.pen.O (R.arc (some i) c j b) d ∧
    B.pen.Regular d.point ∧ (∃ g : W.U.AffChart, g.contains d.point) ∧
    ∀ h, A.eval B.pen.O (A.σ ((R.nib c j b).touch i)) h d =
      B.pen.O.map A.σ rfl (R.nib c j b).center
  lower : budget⁻¹ ≤ ‖((R.series (some i) c j b c).map A.σ).coeff (F.weight c j)‖
  bound (e) : DiskSeries.Bound ((R.series (some i) c j b e).map A.σ) budget⁻¹ budget

lemma cost_fine (T : DoubleTower B.pen Y) (c j b) :
    ∀ᶠ t in S.cost, ∀ A : World t.v, R.Fine t.i A t.c c j b := by
  have := pen_ok T
  have := SmoothOfRelativeDimension.smooth 1 B.pen.O.scheme.hom
  obtain ⟨g,hg⟩ := W.U.exists_affChart_contains ((F.div none c).pt j)

  let U := (B.pen.R.basicOpen.pull (B.pen.j ≫ B.pen.q)) ⊓
    (Sch.OpenSub.ofOpens g.opens).pull B.pen.forget
  have hU : U.contains (R.nib c j b).center := by
    unfold U
    rw [R.center, Sch.OpenSub.contains_inf]
    exact ⟨(F.div none c).regular j,hg⟩
  have bd := eventually_all.mpr fun e => S.arc_cost (R.series_good c j b e)
  have lo := Scene.cost_lower (S.arc_coeff (R.series_good c j b c) _) (R.coeff_ne T c j b)
  filter_upwards [bd, lo, (R.nib c j b).visit, Scene.cost_disk_open (R.nib c j b).tracks U hU]
    with t hb hl hv hu A
  obtain ⟨d,hd,v⟩ := hv A
  obtain ⟨d',hd',hu⟩ := hu A
  obtain rfl := hd.unique hd'
  obtain ⟨hR,hg⟩ := (Sch.OpenSub.contains_inf ..).mp hu
  refine ⟨⟨d,hd,hR,⟨g,hg⟩,v⟩,?_,fun e => hb e A⟩
  rw [coeff_map]
  exact hl A


structure Stage (i : I) (p : Pole) : Prop where
  nonneg : 0 ≤ p
  pin : p.IsPin
  arch (v : AbsPlace) : v.IsArch → 1 ≤ p (.inl v)
  denom (v : AbsPlace) (A : World v) (k : ℕ) : 0 < k → k ≤ B.cap →
    Real.exp (-p (.inl v)) ≤ ‖(k : A.K)‖
  fine (v : AbsPlace) (A : World v) : ∀ c j b, R.Fine i A (Real.exp (p (.inl v))) c j b

def Curtain (t : Scene.Test I) : Prop :=
    (∀ c j b (A : World t.v), R.Fine t.i A t.c c j b) ∧
    (∀ k : Set.Ioc 0 B.cap, ∀ A : World t.v, t.c⁻¹ ≤ ‖A.σ (k.1 : Ω)‖) ∧
    (t.v.IsArch → Real.exp 1 ≤ t.c)

lemma cost_curtain (T : DoubleTower B.pen Y) :
    ∀ᶠ t in S.cost, R.Curtain t := by
  change ∀ᶠ t in S.cost, _ ∧ _ ∧ _
  simp only [eventually_and, eventually_all]
  refine ⟨fun c j b => R.cost_fine T c j b, fun k => ?_, S.cost_arch _⟩
  exact Scene.cost_lower (S.scalar.const (k.1 : Ω)) (by change (k.1 : Ω) ≠ 0; exact_mod_cast k.2.1.ne')

lemma stage {i : I} {p : Pole} (hp : 0 ≤ p) (pin : p.IsPin)
    (hi : ∀ v, R.Curtain ⟨i,v, Real.exp (p (.inl v))⟩) :
    R.Stage i p := by
  refine ⟨hp,pin,fun v h => Real.exp_le_exp.mp ((hi v).2.2 h), ?_,
    fun v A c j b => (hi v).1 c j b A⟩
  intro v A k hk hk'
  rw [Real.exp_neg, ← map_natCast A.σ]
  exact (hi v).2.1 ⟨k,hk,hk'⟩ A

lemma exists_stage (T : DoubleTower B.pen Y) :
    ∃ p, S.Profile p ∧ ∀ᶠ i in S.base, R.Stage i (p i) := by
  obtain ⟨p,hp,he⟩ := S.cost_extract (R.cost_curtain T)
  exact ⟨p,hp,he.mono fun i => R.stage (hp.nonneg i) (hp.pin i)⟩

end Folio.Reel


variable (p : Pole) (d : ℕ) (n : ℕ+)

lemma level_eq (A : World v) (h : 1 ≤ ‖((n : ℕ) : A.K)‖) :
    levelCost p d n (.inl v) = p (.inl v) := by
  apply level_bound
  rwa [← A.norm_eq, map_natCast]

lemma level_radius (A : World v) :
    Real.exp (-(levelCost p d n (.inl v))) ≤
      Real.exp (-p (.inl v)) * ‖((n : ℕ) : A.K)‖^(2*d) := by
  rw [levelCost,Pole.add_apply,Pole.smul_apply,Pole.negPart_apply,Pole.growth_inl,
    ← A.norm_eq, map_natCast]
  have hn : 0 < ‖((n : ℕ) : A.K)‖ := norm_pos_iff.mpr (by exact_mod_cast n.pos.ne')
  conv_rhs => rw [← Real.exp_log hn]
  rw [← Real.exp_nat_mul, ← Real.exp_add,Real.exp_le_exp]
  push_cast
  have e : -(Real.log ‖((n : ℕ) : A.K)‖) ≤ (Real.log ‖((n : ℕ) : A.K)‖)⁻ := le_sup_left
  linarith [mul_le_mul_of_nonneg_left e (show 0 ≤ 2*(d:ℝ) by positivity)]

end BSD.P4.Slicing

end OAI.NumberTheory.BirchSwinnertonDyer
