module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Margin.Triangle
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GalDescent

/-!
# The second arm

Interpret the tuple calculations around the quadratic cocycle.
An opposite tuple ticket gives a rational point of the quadratic
twist B of the quintic kernel A. The cocycle measures exactly the
displacement of a geometric origin of its trace fiber. Over ℚ the
same difference calculation as for that cocycle shows every lift
is diagonal.
-/

set_option autoImplicit false
@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Margin

open BSDSpec.Quintic BSDSpec.Quintic.Margins
open Common CategoryTheory Wheel

attribute [local instance] quad field

open BSDSpec.Abelian in
attribute [local instance_reducible] Common.Weil.BC Common.Weil.BC.left Common.Weil.BC.right Common.Weil.BC.map RingPushout.desc
  Points.WR.Tensor Points.WR.left Points.WR.right Points.WR.desc

open scoped Classical
open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Fiber (Chart Tuple onQ)

variable {l : Lamp} {F : EC ℚ} {B : AV ℚ} {K : Type} [Field K] [CharZero K]
local notation "J" => AlgebraicClosure K
local notation "A" => Fiber.A F
local notation "W" => res B key l

structure Pulse (l : Lamp) (M : Type) [Field M] [CharZero M] where
  c : Chart (AlgebraicClosure M)
  i : Ω →ₐ[ℚ] AlgebraicClosure M
  root_eq : i (l root) = c.u

lemma pulse (l : Lamp) (K : Type) [Field K] [CharZero K] : Nonempty (Pulse l K) :=
  let i : Ω →ₐ[ℚ] AlgebraicClosure K := IsAlgClosed.lift
  ⟨⟨⟨IsAlgClosed.lift,_,by rw [←map_pow,emb_sq,map_ofNat]⟩,i,rfl⟩⟩

namespace Twist

open GS.NatHom

section

variable {D : AV ℚ} (t : Twist l D B) (p : Pulse l K)

def through : D.pts J ≃+ B.pts J :=
  GS.isoPt (X := D.toGS.bc (algebraMap ℚ J)) (Y := B.toGS.bc (algebraMap ℚ J))
    ⟨t.e.hom.mapOver p.i, t.e.inv.mapOver p.i,
      by rw [← comp_mapOver,Iso.hom_inv_id,id_mapOver],
      by rw [← comp_mapOver,Iso.inv_hom_id,id_mapOver]⟩ (.id J)

lemma cross (x) (a) :
    (W).coord p.i a (t.k.onPts J x) = flip a • t.through p x := by
  have h := congrArg (mapOver · p.i) (t.k_proj a)
  rw [comp_mapOver,baseChange_mapOver,zsmul_mapOver] at h
  exact congr($(h).onBase x)

lemma cross_zero (x) :
    (W).coord p.i 0 (t.k.onPts J x) = t.through p x := by rw [cross]; simp [flip]

def step (g : GalAbs K) := π l (GalAbs.restrict p.i g)

lemma ladder (g : GalAbs K) : (onQ g).comp p.i = p.i.comp (GalAbs.restrict p.i g).toAlgHom :=
  AlgHom.ext fun x => (GalAbs.restrict_apply p.i g x).symm

lemma surface (g : GalAbs K) : g p.c.u = p.c.u ↔ step p g = 0 := by
  have h := spoke_gal key l (GalAbs.restrict p.i g) 0
  rw [spoke_zero,zero_add] at h
  calc
    _ ↔ (GalAbs.restrict p.i g) (l root) = l root := by
        have u : Function.Injective p.i := p.i.injective
        have eq : p.i ((GalAbs.restrict p.i g) (l root)) = g (p.i (l root)) :=
          GalAbs.restrict_apply p.i g (l root)
        rw [← u.eq_iff,eq,p.root_eq]
    _ ↔ (GalAbs.restrict p.i g).toAlgHom.comp l = l :=
      ⟨fun e => root_ext e,fun e => DFunLike.congr_fun e root⟩
    _ ↔ _ := by rw [h,← (spoke_injective key l).eq_iff (b := 0),spoke_zero]; rfl

lemma signed (g : GalAbs K) (x) :
    B.mapPts (onQ g) (t.through p x) =
      if g p.c.u = p.c.u then t.through p (D.mapPts (onQ g) x)
      else -t.through p (D.mapPts (onQ g) x) := by
  rw [← cross_zero,map_coord _ _ _ _ _ (ladder p g),← onPts_mapPts,cross,zero_add,surface]
  change flip (step p g) • _ = _
  unfold flip; split <;> simp

end

lemma carries (D : AV ℚ) (g : GalAbs K) (x : D.pts K) :
    D.mapPts (onQ g) (D.extend K J x) = D.extend K J x := by
  rw [GS.extend,GS.mapPts_mapPts]
  congr 2
  exact AlgHom.ext g.commutes

variable (t : Twist l (Fiber.A F) B) (p : Pulse l K)

local notation "layout" => Fiber.kcoords F p.c.emb

def ticket : B.pts K →+ Tuple F J :=
  (layout).comp ((t.through p).symm.toAddMonoidHom.comp (B.extend K J))

lemma ticket_sum (x) : ∑ i, t.ticket p x i = 0 := Fiber.sum_kcoords ..

lemma ticket_inj : Function.Injective (t.ticket p) :=
  (Fiber.kcoords_injective ..).comp
    ((t.through p).symm.injective.comp (B.extend_injective K J))

def Opp (r : Tuple F J) : Prop :=
  ∀ g, p.c.act p.c (onQ g) r = if g p.c.u = p.c.u then r else -r

lemma opp_layout (x) :
    Opp p (layout x) ↔ ∀ g, B.mapPts (onQ g) (t.through p x) = t.through p x := by
  refine forall_congr' fun g => ?_
  rw [signed, ← Fiber.kcoords_act F _ p.c p.c]
  split
  · rw [(t.through p).injective.eq_iff,(Fiber.kcoords_injective ..).eq_iff]
  · rw [neg_eq_iff_eq_neg, ← map_neg (t.through p), ← map_neg layout,
      (t.through p).injective.eq_iff,(Fiber.kcoords_injective ..).eq_iff]

lemma ticket_opp (x) : Opp p (t.ticket p x) :=
  (t.opp_layout p ((t.through p).symm _)).mpr fun g => by rw [AddEquiv.apply_symm_apply]; exact carries ..

lemma ticket_range {r : Tuple F J} (h : Opp p r) (s : ∑ i, r i = 0) :
    ∃ x, t.ticket p x = r := by
  obtain ⟨y,rfl⟩ := (Fiber.kcoords_image F p.c.emb r).mpr s
  obtain ⟨x,hx⟩ := B.gal_descend_of_tower (K := K) (t.through p y) ((t.opp_layout p y).mp h)
  refine ⟨x, congrArg layout ?_⟩
  change (t.through p).symm (B.extend K J x) = _
  rw [hx,AddEquiv.symm_apply_apply]

def wind (x : B.pts K) : (W).X.pts J :=
  (W).slot p.i 1 (B.extend K J x)

lemma aug_wind (x) :
    (W).aug.onPts J (wind p x) = B.extend K J x := aug_slot ..

lemma unique (u v : (W).X.pts J)
    (a : (W).aug.onPts J u = (W).aug.onPts J v)
    (b : (W).coord p.i 0 u = (W).coord p.i 0 v) : u = v := by
  rw [aug_onPts W p.i,aug_onPts W p.i,pair_sum,pair_sum,b] at a
  refine (W).coord_ext p.i fun j => ?_
  rcases binary j with rfl|rfl
  · exact b
  · exact add_left_cancel a

def mark (r : Tuple F J) (g : GalAbs K) :=
  if g p.c.u = p.c.u then 0 else r

lemma aug_k (x) : (W).aug.onPts K (t.k.onPts K x) = 0 :=
  ((t.col.kernel _ _).2 _).mpr ⟨x,rfl⟩

lemma displacement (x y g) :
    layout y = mark p (t.ticket p x) g ↔
    t.k.onPts J y = (W).X.mapPts (onQ g) (wind p x) - wind p x := by
  have neutral :
      (W).aug.onPts J (t.k.onPts J y) =
      (W).aug.onPts J ((W).X.mapPts (onQ g) (wind p x) - wind p x) := by
    rw [aug_k,map_sub,onPts_mapPts,aug_wind,carries,sub_self]
  refine Iff.trans ?_ ⟨unique p _ _ neutral,congrArg ((W).coord p.i 0)⟩
  rw [mark,surface,cross_zero,wind,map_slot _ _ _ _ _ (ladder p g),carries,map_sub,
    coord_slot, coord_slot, _root_.ite_eq_right (by decide : (1 : ZMod 2) ≠ 0), sub_zero]
  change _ ↔ _ = if 1 + step p g = 0 then _ else _
  rcases binary (step p g) with e|e
  · rw [e,_root_.ite_eq_left rfl,_root_.ite_eq_right (by decide)]
    rw [map_eq_zero_iff _ (Fiber.kcoords_injective ..),
      map_eq_zero_iff _ (t.through p).injective]
  · rw [e,_root_.ite_eq_right (by decide),_root_.ite_eq_left (by decide)]
    change layout y = layout ((t.through p).symm _) ↔ _
    rw [(Fiber.kcoords_injective ..).eq_iff,AddEquiv.eq_symm_apply]

lemma shifted (x y) :
    (∀ g, p.c.act p.c (onQ g) (layout y) - layout y = mark p (t.ticket p x) g) ↔
    ∀ g, (W).X.mapPts (onQ g) (wind p x - t.k.onPts J y) =
      wind p x - t.k.onPts J y := by
  refine forall_congr' fun g => ?_
  rw [← Fiber.kcoords_act F _ p.c p.c, ← map_sub, displacement, map_sub,onPts_mapPts,map_sub]
  exact eq_comm.trans sub_eq_sub_iff_sub_eq_sub

lemma onPts_extend {X Y : GS ℚ} (v : X ⟶ Y) (x) :
    v.onPts J (X.extend K J x) = Y.extend K J (v.onPts K x) :=
  v.onPts_mapPts _ _

include t in
lemma trace_all
    (h : ∀ r : Tuple F J, Opp p r → ∑ i, r i = 0 →
      Fiber.Solves p.c (mark p r)) :
    Function.Surjective ((W).aug.onPts K) := by
  intro x
  obtain ⟨_,sr,u⟩ := h _ (t.ticket_opp p x) (t.ticket_sum p x)
  obtain ⟨y,rfl⟩ := (Fiber.kcoords_image F p.c.emb _).mpr sr
  obtain ⟨z,hz⟩ := (W).X.gal_descend_of_tower (K := K) _ ((t.shifted p x y).mp u)
  refine ⟨z,B.extend_injective K J ?_⟩
  rw [← onPts_extend,hz,map_sub,aug_k,aug_wind,sub_zero]

lemma diagonal_of_equal (u : (W).X.pts K) (j : Ω →ₐ[ℚ] J)
    (h : ∀ a b, (W).coord j a ((W).X.extend K J u) = (W).coord j b ((W).X.extend K J u)) :
    ∃ x, (W).diag.onPts K x = u := by
  obtain ⟨x,hx⟩ := B.gal_descend_of_tower (K := K)
    ((W).coord j 0 ((W).X.extend K J u)) (fun g =>
      ((W).map_coord j j (onQ g) (GalAbs.restrict j g) (AlgHom.ext fun v => (GalAbs.restrict_apply j g v).symm) 0 _).trans
      (by rw [carries]; exact h ..))
  refine ⟨x,(W).X.extend_injective K J ((W).coord_ext j fun a => ?_)⟩
  rw [← onPts_extend,coord_diag,hx]; exact h ..

include t in
lemma diagonal
    (twice : ∀ r y : Tuple F J,
      (∑ i, r i = 0) → Opp p r →
      (∑ i, y i = 0) → (∀ g, p.c.act p.c (onQ g) y - y = mark p r g) →
      -y + -y = r) :
    Function.Surjective ((W).diag.onPts K) := by
  intro u
  let x := (W).aug.onPts K u
  have ex : Function.Exact (t.k.onPts J) ((W).aug.onPts J) :=
    (t.col.kernel _ _).2
  obtain ⟨y,hy⟩ := (ex (wind p x - (W).X.extend K J u)).mp
    (by rw [map_sub,aug_wind,onPts_extend]; exact sub_self _)
  have eq : wind p x - t.k.onPts J y = (W).X.extend K J u := by
    rw [hy,sub_sub_cancel]
  have db : -y + -y = (t.through p).symm (B.extend K J x) := by
    apply Fiber.kcoords_injective F p.c.emb
    rw [map_add,map_neg]
    exact twice _ _ (t.ticket_sum p x) (t.ticket_opp p x) (Fiber.sum_kcoords ..)
      ((t.shifted p x y).mpr fun g => by rw [eq,carries])
  have dz : -(t.through p y) + -(t.through p y) = B.extend K J x := by
    rw [← map_neg, ← map_add, db,AddEquiv.apply_symm_apply]
  refine diagonal_of_equal u p.i ?_
  rw [← eq]
  have ht j : (W).coord p.i j (wind p x - t.k.onPts J y) = -(t.through p y) := by
    rw [map_sub,wind,coord_slot,cross,← dz]
    rcases binary j with rfl|rfl <;> simp [flip]
  exact fun a b => (ht a).trans (ht b).symm

lemma stable (h : Function.Surjective ((W).diag.onPts ℚ)) :
    Function.Bijective (B.extend ℚ L) := by
  refine ⟨B.extend_injective _ _,fun x => ?_⟩
  obtain ⟨v,rfl⟩ := (evalPts B key l).surjective x
  obtain ⟨y,rfl⟩ := h v
  exact ⟨_,(evalPts_diag B key l y).symm⟩

lemma trace_diag (x) : (W).aug.onPts K ((W).diag.onPts K x) = x + x := by
  rw [← two_smul ℕ]; exact congr($(diag_aug W).onPts K x)

lemma trace_iff (h : Function.Surjective ((W).diag.onPts K)) (y) :
    (∃ u, (W).aug.onPts K u = y) ↔ ∃ x, y = x + x := by
  constructor
  · rintro ⟨u,rfl⟩
    obtain ⟨x,rfl⟩ := h u
    exact ⟨_,trace_diag _⟩
  · rintro ⟨x,rfl⟩; exact ⟨_,trace_diag x⟩

end Twist
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Margin
