module

public import OAI.NumberTheory.BSD.C06.Match.Side
public import OAI.NumberTheory.BSD.C06.Match.Site
public import OAI.NumberTheory.BSD.C03.ExtD.Envelope
public import OAI.NumberTheory.BSD.C03.ExtD.Recon
public import OAI.NumberTheory.BSD.Cat.Env.Lift
import OAI.NumberTheory.BSD.C03.Strong.Ops
import OAI.NumberTheory.BSD.C03.Grid.Basic
import OAI.NumberTheory.BSD.C03.Slope.Law
import OAI.NumberTheory.BSD.Prob.Degree.Law
import OAI.NumberTheory.BSD.Cat.Env.IntervalMore
import OAI.NumberTheory.BSD.Cat.BundleTensor
import OAI.NumberTheory.BSD.C03.TensPi
import OAI.NumberTheory.BSD.Cat.LinkPre

noncomputable section

namespace OAI.NumberTheory.BSD.C06.Match.Pair

open ShaFiniteness Stage Obj HeckeWeil.AR AC C03.ExtD

public structure Criterion {A : AC} [A.Tensor] (p : Pair A) : Prop where
  scale : p.Proportional
  dense (X : A.Bundle) (u) (h : p.Matched X u) :
    u ∈ closure {u | p.Matched X u ∧ (p.b ⊗ᵦ X).Good u}
  mx (X : A.Bundle) (q : Penalty (p.b ⊗ᵦ X).Cut) (h : ∀ u ∈ q, p.Matched X u) (s : ℝ) :
    ∃ u, p.Matched X u ∧ ((p.b ⊗ᵦ X).D.penalize q).Opt s u
  conv (X Y : A.Bundle) (q : Penalty (p.b ⊗ᵦ X).Cut) (r : Penalty (p.b ⊗ᵦ Y).Cut)
      (h : ∀ u ∈ q, p.Matched X u) (g : ∀ v ∈ r, p.Matched Y v) :
    ((p.b ⊗ᵦ (X ⊗ᵦ Y)).D.penalize (q.push (carry Y.fiber) + r.push (carryL X.fiber))).law =
      ((p.b ⊗ᵦ X).D.penalize q).law * ((p.b ⊗ᵦ Y).D.penalize r).law

/-! ## Realizing costs on a transported model of generators -/

namespace Lift

open Envelope
variable {A B : AC} [A.Tensor] [B.Tensor]

-- Link bundle generators X ↔ R.bundle X, generic J.root.
-- Unit and tensor comparison isos on this model are precisely those of J.

section
variable {D : Stage} [D.Tensor] (J : AddFun A.G D) [J.Monoidal]

theorem unitIso :
    (A.fiberModel.post J).unitIso = J.unitIso :=
  congrArg (fun e => e.trans J.unitIso) (J.mapIso_refl A.G.unit)

theorem tensIso (X Y : A.Bundle) :
    (A.fiberModel.post J).tensIso X Y =
      ((J.root X.fiber).tens (J.root Y.fiber)).iso := by
  calc
    _ = J.tensIso X.fiber Y.fiber :=
      congrArg (fun e => e.trans (J.tensIso X.fiber Y.fiber))
        (J.mapIso_refl (X.fiber ⊗ₒ Y.fiber))
    _ = _ := by
      apply Iso.ext_hom
      change _ = ((J.obj X.fiber).id ⊗ₕ (J.obj Y.fiber).id) ∘ₒ _
      rw [id_tens_id, Hom.id_comp]

end

section
variable {J : AddFun A.G B.G} [J.Monoidal]
variable {c : Costs (A.fiberModel.post J)} (R : Realization B c.chart)

omit [A.Tensor] [B.Tensor] [J.Monoidal] in
theorem target (X : A.Bundle) (Y : B.Bundle) (l : J.Link X.fiber Y.fiber)
    (e : R.bundle X ≅ᵦ Y) (h : e.fiber = l.iso) :
    Trail.Target (fun X : A.Bundle => X) R.bundle (fun X => J.root X.fiber) X Y l := by
  refine ⟨X, .refl _, e, ?_⟩
  rw [h]
  simpa only [AddFun.Link.change, AddFun.root_iso, Iso.symm_refl, Iso.refl_trans]
    using! (J.root X.fiber).rel_change l

variable [LiftGap] [J.Exact]

theorem lift (tr : R.Tensor (A.fiberModel.post J).paletteTensor)
    (aff : ∀ X : A.Bundle, Trail.Test 1 0 X (R.bundle X) (J.root X.fiber)) :
    ∃ s : Map.Fiber A B J, s.toMap.Degree 1 0 ∧ Nonempty s.MonoidalOver ∧
      ∀ X : A.Bundle, ∃ l : s.toMap.Link X (R.bundle X), l.fiber = J.root X.fiber := by
  exact Trail.lift_monoidal_family (fun X : A.Bundle => X) R.bundle (fun X => J.root X.fiber)
    (fun X => ⟨X, .refl X⟩)
    (fun X Y => target R _ _ _ (R.pairIso X Y) rfl)
    aff
    (target R _ _ _ tr.unitIso (unitIso J))
    (fun X Y => target R _ _ _ (tr.tensIso X Y) (tensIso J X Y))

theorem transport (tr : R.Tensor (A.fiberModel.post J).paletteTensor)
    (old : ∀ (X : A.Bundle) (U), X.Good U → (c.d X).extd (J.cut U) = X.price U)
    (cost : ∀ (X : A.Bundle) (q : Penalty X.Cut),
      ((c.d X).penalize (q.push J.cut)).call = (X.D.penalize q).call) :
    ∃ s : Map.Fiber A B J, Nonempty s.MonoidalOver ∧
      s.toMap.PresDegree ∧ s.toMap.PresTilt ∧
      ∀ (X : A.Bundle) (U), (s.toMap.bundle X).deg U = (c.d X).extd U := by
  have aff (X : A.Bundle) : Trail.Test 1 0 X (R.bundle X) (J.root X.fiber) := by
    intro U hu
    rw [J.root_cut, one_mul, zero_mul, add_zero]
    have d := (R.deg X (J.cut U)).trans (old X U hu)
    have g := (Bundle.deg_ne_bot ..).mp (d ▸ WithBot.coe_ne_bot)
    exact ⟨g, WithBot.coe_eq_coe.mp ((Bundle.deg_eq _ g).symm.trans d)⟩
  obtain ⟨s, d, m, link⟩ := lift R tr aff
  have h (X : A.Bundle) (U) : (s.toMap.bundle X).deg U = (c.d X).extd U := by
    obtain ⟨l, e⟩ := link X
    rw [← l.iso.deg_map, l.iso_fiber, e, J.root_iso]
    change (R.bundle X).deg ((s.toMap.bundle X).fiber.id.map U) = _
    rw [Hom.id_map]
    exact R.deg X U
  refine ⟨s, m, s.toMap.presDegree_iff.mpr d, s.toMap.presTilt_of_exists ?_, h⟩
  intro X t q
  have deq : (s.toMap.bundle X).D = c.d X :=
    Degree.extd_ext _ _ fun U => (congrFun (Bundle.extd_D _) U).trans (h X U)
  refine ⟨_, s.toMap.root X, ?_⟩
  have f : _ = J.cut := funext (@AddFun.root_cut _ _ X.fiber J)
  rw [deq, show (s.toMap.root X).fiber.cut = J.cut from f]
  exact congrFun (cost X q) _

end
end Lift

/-! ## Reconstruction with background -/

variable {A : AC} [A.Tensor] (p : Pair A) (X Y : A.Bundle)

@[implicit_reducible] def scene : Cat.Ambient A.fiberModel where
  H := A.G
  F := AddFun.id A.G
  volF _ := rfl
  b := p.b.fiber

theorem scene_old (u : X.Cut) : p.scene.old (x := X) u = ⊤ ⊗ₛ u :=
  tensLeft_cut p.b.fiber u

theorem scene_rightIso :
    p.scene.rightIso X Y = (p.b.fiber.assoc X.fiber Y.fiber).symm := by
  apply Iso.ext_hom
  change (p.b.fiber.assoc X.fiber Y.fiber).symm.hom ∘ₒ
    (p.b.fiber.id ⊗ₕ (X.fiber ⊗ₒ Y.fiber).id) = _
  rw [id_tens_id, Hom.comp_id]

theorem scene_right : p.scene.right Y (x := X) = carry Y.fiber := by
  funext u
  change (p.scene.rightIso X Y).symm.hom.map (Y.fiber.tensRight.cut u) = _
  rw [scene_rightIso, Iso.symm_symm, tensRight_cut]
  rfl

theorem scene_left : p.scene.left X (y := Y) = carryL X.fiber := by
  funext v
  rw [Cat.Ambient.left, scene_right]
  rfl

theorem retained (h : p.Proportional) : p.scene.IsRetained p.Matched where
  old {x} u := p.scene_old x u ▸ p.matched_old x u
  inf := Matched.inf
  map f _ h := h.map _ _
  comap f _ h := h.comap _ _
  right y _ _ h := by rw [scene_right]; exact h.carry y
  closed x := h.closed x

theorem independent (h : p.Proportional) : p.scene.Independent p.Matched := by
  intro X Y u v hu hv
  rw [Cat.Ambient.disc, scene_right, scene_left, sub_eq_zero]
  exact h.rectangle X Y hu hv

/-! ## Costs in the ambient and on retained cuts -/

def costs : Costs p.scene.model where
  d X := (p.b ⊗ᵦ X).D
  closed X := Bundle.closed_D _
  prod {X Y} u v := by
    rw [Bundle.extd_D, Bundle.extd_D, Bundle.extd_D]
    exact ((p.b.tensProd X Y).symm.deg_map (u.prod v)).trans (Bundle.deg_prod ..)
  iso e u := by
    rw [Bundle.extd_D, Bundle.extd_D]
    exact ((Bundle.Iso.refl p.b).tens (A.unseedIso e)).deg_map u

theorem b_mass : p.b.mass = 0 :=
  p.neutral_b.1.trans (zero_mul _)

theorem b_old (u) (h : X.Good u) :
    (p.b ⊗ᵦ X).deg (⊤ ⊗ₛ u) = X.price u := by
  rw [Bundle.deg_eq _ (p.b.good_tens X p.b.good_top h),
    p.b.price_top_tens X h, b_mass, p.rank_b, zero_mul, zero_add, one_mul]

theorem lower : p.costs.RightLower p.Matched := by
  rintro (X : A.Bundle) (Y : A.Bundle) u _ (h : (p.b ⊗ᵦ X).Good u)
  rw [scene_right]
  refine ⟨((p.b.assoc X Y).good_map _).mpr (Bundle.good_tens _ Y h Y.good_top), ?_⟩
  change (p.b ⊗ᵦ X).D.d u * Y.rank + len u * (p.b ⊗ᵦ Y).D.d ⊤ ≤
    (p.b ⊗ᵦ (X ⊗ᵦ Y)).D.d ((p.b.assoc X Y).fiber.map (u ⊗ₛ ⊤))
  rw [Bundle.d_D, Bundle.d_D, Bundle.d_D, Bundle.price_top, Bundle.mass_tens, b_mass,
    p.rank_b, one_mul, zero_mul, zero_add, Bundle.Iso.price_map, Bundle.price_tens_top _ _ h]

theorem old_call [A.Tilted] (q : Penalty X.Cut) :
    ((p.b ⊗ᵦ X).D.penalize (q.push (fun u => ⊤ ⊗ₛ u))).call = (X.D.penalize q).call := by
  have n : p.b.D.law = 1 := by
    simpa [p.rank_b, Law.amp] using! Bundle.neutral_iff_law.mp p.neutral_b
  have t := Tilted.convolution p.b X 0 q
  rw [Penalty.zero_push, zero_add, Degree.penalize_zero, n, one_mul] at t
  rw [← ((p.b ⊗ᵦ X).closed_D.penalize _).call_law,
    ← (X.closed_D.penalize _).call_law, t]

variable {p}

theorem upper (h : p.Criterion) : p.costs.CallUpper p.Matched := by
  intro X Y q r hq hr t
  rw [scene_right, scene_left, ← ((p.costs.closed _).penalize _).call_law]
  exact le_of_eq (congrArg (fun l => l.call t) (h.conv X Y q r hq hr))

-- Reconstructed cuts are precisely the matched cuts.
variable (K : p.scene.Reconstruction p.Matched)

theorem obs (U) : (K.link X).cut (K.J.cut U) = ⊤ ⊗ₛ U :=
  (K.old U).trans (p.scene_old X U)

theorem recon_extd (u) :
    ((p.costs.reconstruct K).d X).extd u = (p.b ⊗ᵦ X).deg ((K.link X).cut u) :=
  congrFun (p.b ⊗ᵦ X).extd_D _

theorem recon_old (u) (g : X.Good u) :
    ((p.costs.reconstruct K).d X).extd (K.J.cut u) = X.price u := by
  rw [recon_extd, obs]
  exact p.b_old X u g

theorem recon_call [A.Tilted] (h : p.Criterion) (q : Penalty X.Cut) :
    (((p.costs.reconstruct K).d X).penalize (q.push K.J.cut)).call = (X.D.penalize q).call := by
  rw [p.costs.reconstruct_call K h.mx, q.push_push]
  erw [funext (obs X K)]
  exact p.old_call X q

/-! ## What the reconstructed extension looks like -/

def couple : K.R.Link (K.J.obj X.fiber ⊗ₒ K.J.obj Y.fiber)
    ((p.b.fiber ⊗ₒ X.fiber) ⊗ₒ Y.fiber) :=
  ((K.link (X ⊗ᵦ Y)).pre ((A.fiberModel.post K.J).tensIso X Y).symm).relink
    (p.b.fiber.assoc X.fiber Y.fiber).symm

theorem couple_old (U) :
    (couple X Y K).cut (((K.J.root X.fiber).tens (K.J.root Y.fiber)).cut U) =
      U.edge23 p.b.fiber := by
  rw [couple, AddFun.Link.relink_cut, AddFun.Link.pre_cut, Lift.tensIso]
  let l := (K.J.root X.fiber).tens (K.J.root Y.fiber)
  have u : l.iso.symm.hom.map (l.cut U) = K.J.cut U :=
    Iso.symm_hom_map l.iso _
  rw [u, obs (X ⊗ᵦ Y)]
  rfl

theorem couple_left (U) :
    (couple X Y K).cut (U ⊗ₛ ⊤) = ((K.link X).cut U).edge12 Y.fiber := by
  have h := K.right Y (x := X) U
  rw [tensRight_cut, scene_right] at h
  rw [couple, AddFun.Link.relink_cut, AddFun.Link.pre_cut]
  apply (congrArg (fun v => (p.b.fiber.assoc X.fiber Y.fiber).symm.hom.map v) h).trans
  exact Iso.symm_hom_map ..

theorem couple_right (U) :
    (couple X Y K).cut (⊤ ⊗ₛ U) = ((K.link Y).cut U).edge13 X.fiber := by
  have h := K.left X (y := Y) U
  rw [tensLeft_cut, scene_left] at h
  rw [couple, AddFun.Link.relink_cut, AddFun.Link.pre_cut]
  apply (congrArg (fun v => (p.b.fiber.assoc X.fiber Y.fiber).symm.hom.map v) h).trans
  exact assoc_carryL _ _

def reflect (B : AC.Over K.D) (t : B.Tensor) (s : Map.Fiber A B.toAC K.J)
    (deg : ∀ (X : A.Bundle) (U),
      (s.toMap.bundle X).deg U = ((p.costs.reconstruct K).d X).extd U) :
    letI : B.toAC.G.Tensor := K.tensor
    letI := t.toTensor
    (m : s.MonoidalOver) → letI := m.toMonoidal; p.Reflection s.toMap :=
  letI : B.toAC.G.Tensor := K.tensor
  letI := t.toTensor
  fun m => letI := m.toMonoidal; {
    R := K.R
    exactR := K.exactR
    volR := K.volR
    see X := K.link X
    deg_see X U := ((deg X U).trans (recon_extd X K U)).symm
    old_see X := obs X K
    mem_range X U := (K.ret_iff X U).symm
    pair X Y := couple X Y K
    old_pair X Y := couple_old X Y K
    left_pair X Y := couple_left X Y K
    right_pair X Y := couple_right X Y K
  }

/-! ## Assembly -/

private theorem pack (S : Site) (p : Pair S.A)
    {B : AC} [B.Tensor] [B.Tilted] [B.Trimmed] [B.Dense]
    (F : Strong S.A B) (r : p.Reflection F.toMap) :
    ∃ f : S.Ext, Nonempty (p.Reflection f.F.toMap) := by
  have shifts (s : ℝ) : ∃ X : B.Bundle, X.rank = 1 ∧ X.Semistable s := by
    obtain ⟨X,v,h⟩ := S.shifts s
    exact ⟨_, (F.root X).rank_eq.trans v, (F.root X).semistable_iff.mpr h⟩
  exact ⟨⟨{ A := B, scalable := F.scalable, shifts := shifts }, F⟩, ⟨r⟩⟩

public theorem Criterion.reflects [Cat.RetainedTensors] [ReconstructionTheorem]
    [EnvelopeTheorem] [LiftGap]
    {S : Site} {p : Pair S.A} (h : p.Criterion) :
    ∃ f : S.Ext, Nonempty (p.Reflection f.F.toMap) := by
  obtain ⟨K⟩ := p.scene.reconstruct S.A.bundleSeed_essSmall S.A.fiberModel_generates
    p.rank_b (p.retained h.scale) (p.independent h.scale)
  obtain ⟨g,u⟩ := ReconstructionTheorem.reconstruct_grid_tilted p.costs K h.mx p.lower (upper h)
  obtain ⟨B,R,gen,t,tr,tilt⟩ :=
    EnvelopeTheorem.realize _ S.A.bundleSeed_essSmall
      (K.J.map_unit_injective Tensor.unit_injective) g u
  let : B.toAC.G.Tensor := K.tensor
  let := t.toTensor
  have dense : B.toAC.Dense := gen.dense (p.costs.reconstruct_dense K h.dense)
  have trim : B.toAC.Trimmed := by
    constructor
    intro Z
    obtain ⟨X,e⟩ := K.gen Z
    exact ⟨R.bundle X,e⟩
  obtain ⟨s,⟨m⟩,d,k,e⟩ := Lift.transport R tr (fun X => recon_old X K) (fun X => recon_call X K h)
  exact pack S p
    { toMap := s.toMap, monoidal := m.toMonoidal, volG := K.volJ }
    (reflect K B t s e m)

end OAI.NumberTheory.BSD.C06.Match.Pair
