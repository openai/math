module

public import OAI.NumberTheory.BSD.C08.Replace.Compare
public import OAI.NumberTheory.BSD.C07.Profile.TransferDefs
import OAI.NumberTheory.BSD.C08.Pose.Price
public import OAI.NumberTheory.BSD.C07.Profile.Price
import OAI.NumberTheory.BSD.C07.Profile.Transfer
import OAI.NumberTheory.BSD.C07.Persistence.Strong
import OAI.NumberTheory.BSD.Cat.Ultra.CutTens
import OAI.NumberTheory.BSD.C03.Grid.Basic
import OAI.NumberTheory.BSD.Cat.Grid.CutFlat

/-!
# Gain on stable cuts

For a comparison through a box pose, the part of the stable cylinder
is transferred, by nearness and comparison. We compute the price of
this part using the induction formulas at both endpoints.
-/

@[expose] public section
noncomputable section

open Filter Topology OAI.NumberTheory.HeckeWeil.AR
open OAI.NumberTheory.ShaFiniteness Stage
namespace OAI.NumberTheory.BSD

variable {A A' : AC} [A.Tensor] [A'.Tensor]
variable {pr : Set Nat.Primes} {V : PlaceEnv A pr} {V' : PlaceEnv A' pr} {G : PhaseGroup}
variable {I : Type} {u : Ultrafilter I}
variable {R : Rot V G} {R' : Rot V' G} {S : AC.Strong A A'}
variable {T : AC.Transport u (fun _ => A) A'}

namespace C08.Replace
open AC
variable (z : Scene R R' S T)

section posed

open Bundle

omit [A.Tensor] in
private theorem lower_part {C X : A.Bundle} (P : C.Pose X) {U : C.Cut} (h : C.Good U) :
    C.price (P.hi ⊓ U) - C.price (P.lo ⊓ U) ≤ X.price (P.part U) := by
  have s := C.price_super P.good_lo (P.good_hi.inf h)
  have e : P.pre (P.part U) = P.lo ⊔ P.hi ⊓ U := by rw [P.pre_part', inf_comm]
  rw [← e, P.price_pre (P.good_part h), ← inf_assoc, inf_eq_left.mpr P.le,
      add_assoc] at s
  exact sub_le_iff_le_add.mpr (le_of_add_le_add_left s)

private theorem part_tens {B C X Y : A.Bundle} (P : B.Pose X) (Q : C.Pose Y)
    (U : B.Cut) (W : C.Cut) :
    (P.tens Q).part (U ⊗ₛ W) = P.part U ⊗ₛ Q.part W := by
  change (P.ι.fiber ⊗ₕ Q.ι.fiber).comap ((P.π.fiber ⊗ₕ Q.π.fiber).map _) = _
  rw [Obj.Hom.map_tens,
    Obj.Hom.comap_tens_of_injective P.fiber_injective Q.fiber_injective]
  rfl

end posed

private theorem part_cyl {B C X : A.Bundle} (P : C.Pose X) (U : B.Cut) :
    ((Bundle.Pose.full B).tens P).fiber.part (U ⊗ₛ ⊤) = U ⊗ₛ ⊤ := by
  have t : P.part ⊤ = ⊤ := by
    change P.ι.fiber.comap (P.π.fiber.map ⊤) = _
    rw [Obj.Hom.map_top, Obj.Hom.range_eq_top.mpr P.fiber_surjective, Obj.Hom.comap_top]
  have f : (Bundle.Pose.full B).part U = U := by
    change B.fiber.id.comap (B.fiber.id.map U) = _
    rw [Obj.Hom.id_map, Obj.Hom.id_comap]
  exact (part_tens _ P U ⊤).trans (by rw [t, f])

theorem Scene.cut {X : A.G.Obj} (U : X.Cut) :
    z.M.F.G.cut U = S.G.cut U ⊗ₛ ⊤ := by
  change (z.J.fiber.tensRight.comp S.G).cut _ = _
  rw [AddFun.comp_cut, Obj.tensRight_cut]

variable {z} {x : MObj R} {B : Box} {L : ∀ w, (x.x.slot B w).Cut}

private theorem flight (h : x.masks.Stable B L) (w : ℝ) (i : I) (hi : 0 ≤ z.c i) :
    (x.flight B .full w z.c (C := z.C) (fun _ => .refl _) u i).fiber.map (L w ⊗ₛ ⊤)
      = L (w+z.c i) ⊗ₛ ⊤ := by
  rw [MObj.flight, BDiag.leap_eq _ _ _ hi]
  exact (Obj.Hom.map_tens (x.x.srad B _ _).fiber (z.C i).fiber.id _ _).trans
    (by rw [h.rad, Obj.Hom.id_map])

/-- A stable cut can be tracked through any realized box query. -/
theorem rel_part (h : x.masks.Stable B L) {w : ℝ} {Y : I → A.Bundle} {y : A'.Bundle}
    {Q : ∀ i, (x.x.slot B (w+z.c i) ⊗ᵦ z.C i).Pose (Y i)}
    {s : z.M.WeakLink (x.x.slot B w) y} {m : T.Link Y y}
    (a : x.Juxtaposed B .full w z.c (fun _ => .refl _) z.shadow Q u)
    (r : z.K.Realized x B .full w z.c (fun _ => .refl _) z.shadow Q
      z.l.fiber m.fiber s.fiber.iso) :
    m.fiber.relCut (fun i => (Q i).part (L (w+z.c i) ⊗ₛ ⊤)) (s.fiber.cut (L w)) := by
  refine r.covers.close T.limit
    (a.near.part (U := fun _ => L w ⊗ₛ ⊤) ?_) ?_
  · exact tendsto_const_nhds.congr' (a.nonneg.mono
      (fun i hi => (dist_eq_zero.mpr (flight h w i hi)).symm))
  · rw [z.cut]
    exact ((z.K.rel_cut (L w)).tens z.l.fiber.rel_top).congr
      (fun i => (part_cyl (z.shadow i) (L w)).symm)

variable [A.Ambient] [R.Rich] [InduceAPI] [StableAPI]

private theorem lower {C X : A.Bundle} {P : C.Pose X} {c : ℝ} (M : Model x c P)
    (h : x.masks.Stable B L) (w : ℝ) :
    X.rank * (x.x.slot B w).price (L w) + (X.mass + X.rank * c) * x.masks.moment B w (L w)
      ≤ (M.obj.slot B w).price ((M.frame.slot B w).part (L (w+c) ⊗ₛ ⊤)) := by
  refine le_trans (le_of_eq ?_) (lower_part _ ((h.good _).tens C.good_top))
  have hi : (M.frame.slot B w).hi = x.masks.hat R B (w+c) C P.hi := M.slot_hi ..
  have lo : (M.frame.slot B w).lo = x.masks.hat R B (w+c) C P.lo := M.slot_lo ..
  erw [hi, lo, x.inductionLaw.stable_price M.code_hi h, x.inductionLaw.stable_price M.code_lo h,
    x.base.stableLaw.affine h w (w+c), add_sub_cancel_left, x.base.stableLaw.moment_eq h (w+c) w,
    P.len_hi, P.price_hi]
  ring

theorem Compare.stable (d : Compare z x) (h : x.masks.Stable B L) (w : ℝ) :
    (d.y.slot B w).Good ((d.slot B w).fiber.cut (L w)) ∧
      (x.x.slot B w).price (L w) ≤ (d.y.slot B w).price ((d.slot B w).fiber.cut (L w)) := by
  have t := (z.run.tendsto_rank.mul_const ((x.x.slot B w).price (L w))).add
    (z.run.tendsto_mass.mul_const (x.masks.moment B w (L w)))
  rw [one_mul, zero_mul, add_zero] at t
  have r := rel_part h (d.juxt B w) (d.real B w)
  rw [← r.eq]
  exact (d.dl.slot B w).upper _ _ fun _ hs =>
    (t.eventually (le_mem_nhds hs)).mono fun i hi =>
    ⟨Bundle.Pose.good_part _ ((h.good _).tens (z.C i).good_top),
      hi.trans (lower (d.model i) h w)⟩

end C08.Replace

/-! ## Cost equality after full renewal

We can invoke universal costs in the target, comparing with the direct
extension family. This step doesn't need the internal construction.
-/

open Masks

variable [A'.Ambient]
variable [SlotAPI] [GenericAPI] [InterpolationAPI] [StableAPI] [DiagTheory] [MasksKernel]

/-- Slot cost universality across systems with a compatible arithmetic functor. -/
theorem MObj.cost_across (M : V.Map V') {c : ℝ} (hp : M.F.RFProps V V' c)
    (hc : ∃ e : V.EMap V', e.Compat M.F c ∧ R' = R.map e)
    (x : MObj R) (y : MObj R') (hr : y.x.rho = c * x.x.rho)
    {B : Box} {P : Profile G} (hb : P ≤ B.profile G) (hl : P.Lsc)
    (hg : x.masks.SlotGood B P) :
    y.masks.SlotGood B P ∧
      ∀ w, y.masks.slotCost B w P = c * x.masks.slotCost B w P := by
  obtain ⟨_, he, rfl⟩ := hc
  let := hp.scales.scaling
  let l := M.F.droot x.x
  have f := x.full.map l hp
  let d := M.rlink l x.pre f.toPre
  have g := x.masks.gain_of_link d hp.degree l.slot (fun _ _ => rfl)
  have t := x.good.transfer d f.toPre hp.scales he g
  have r := (d.rho x.pre f.toPre hp.scales).trans hr.symm
  obtain ⟨hy, e⟩ := t.slotCost_compare y.good f y.full r hb hl (g.slot x.base hg).1
  exact ⟨hy, fun w => (e w).symm.trans
    (x.masks.transfer_slotCost d hp.degree hg w (l.slot B w) rfl)⟩

theorem ReSetting.bag_across [A.Ambient] [BagAPI] (K : ReSetting R R' S T)
    (x : MObj R) (y : MObj R') (hr : y.x.rho = x.x.rho)
    {B : Box} {k : SlotKey G} (hk : x.masks.BagGood B k) :
    y.masks.BagGood B k ∧ ∀ w, (y.bag B k w).mass = (x.bag B k w).mass := by
  obtain ⟨g, e⟩ := x.cost_across K.env (S.rfProps (fun p => (K.mapPlace p).bare))
    K.transfer y (by rw [hr, one_mul]) hk.le hk.lsc hk.slotGood
  have hy : y.masks.BagGood B k := ⟨hk.le, hk.lsc, g⟩
  refine ⟨hy, fun w => ?_⟩
  rw [(x.base.bagLaw hk).mass_eq, (y.base.bagLaw hy).mass_eq, e, one_mul]

end OAI.NumberTheory.BSD
