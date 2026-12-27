module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LiftFile.Passage

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

namespace AV

open Function

variable {A : AV ℚ} {P : Biext A.toGS A.toGS} {n : ℕ} [NeZero n]
    {W H : Type} [AddCommGroup W] [AddCommGroup H]

namespace Exhibit

variable (X : A.Exhibit P n W H)

/-- With both leaves in the relators and the second lift flat, no
fixed-mod-tail condition is needed on the first lift. -/
lemma c_flat_right {f} (hf : cycMod ℚ n f = 1)
    {w z : W} (hw : X.leaf w ∈ A.relators n f) (hz : X.Flat f z) :
    X.c f (X.leaf w) (X.leaf z) = X.pair (X.i (X.d f w)) z := by
  obtain ⟨v,h,k⟩ := (X.lift ..).mp hw
  rw [X.c_sym, ← h, X.c_leaf hf hz k, ← X.sym _ hf hz (z := w),
    ← X.char_leaf ⟨_,hz⟩,h,X.char_leaf]

end Exhibit
end AV

open MarkDivision Function

namespace FrameGrid.Seat

variable {R A : Type} [CommRing R] [AddCommGroup A]
variable {P : FrameGrid R A A} {r : ℕ}
variable {S B : Type} [CommRing S] [AddCommGroup B] {Q : FrameGrid S B B}
variable {M : Seat P r} {N : Seat Q r} {n : ℕ}

lemma Arrow.map_motion (a : M.Arrow N) (f : Arrow M M) (f' : Arrow N N)
    (h : ∀ x, a.points (f.points x) = f'.points (a.points x)) (w : M.GroupW n) :
    a.wmap n (incl n M.u (f.motion n w)) =
      incl n N.u (f'.motion n (a.wmap n w)) := by
  rw [a.motion_wmap _ _ h]
  exact send_incl ..

/-- Evaluation on row commutes with torus map. -/
lemma Arrow.dot_tor (a : M.Arrow N) (t) (y : Row r) :
    dot (fun i => a.unit.toAdditive (t i)) y =
      a.unit.toAdditive (dot t y) := by simp only [dot_apply,map_sum,map_zsmul]

end FrameGrid.Seat

open scoped LocalNorm
open BSDSpec.Conductor IsLocalRing
open MarkDivision Function FrameGrid

namespace LiftFile

variable {A : AV ℚ} {P : Biext A.toGS A.toGS} {r n : ℕ}
variable (C : LiftFile A.toGS r) (q : Nat.Primes)

open Seat

abbrev channel : (C.reduction q).Arrow (C.sea q) :=
  (C.sheet q).L.stepSeat _ (pad' q) rfl

lemma channel_fixed (s) :
    (C.seaF q).points ((C.channel q).points s) = (C.channel q).points s :=
  ((C.sheet q).L.frob_fixed ..).mpr ⟨s,rfl⟩

lemma sea_unit (a) : (C.seaF q).unit a = a ^ q.val := by
  apply Units.ext
  change qfrob (pad' q) _ = _
  rw [qfrob_apply,card_localRes_padic,Units.val_pow_eq_pow_val]

variable {C q} [NeZero n]

lemma special_part {y : Row r} (hd : n ∣ q.val - 1) (s t)
    (he : (C.reduction q).u y = n • s + (C.reduction q).tor t) :
    ∃ d : (C.sea q).Raw n, d.y = y ∧
      ((C.seaF q).motion n (emit d)).val =
        (C.sea q).tor (((q.val - 1)/n) • fun i => (C.channel q).unit.toAdditive (t i)) := by
  let t' i := (C.channel q).unit.toAdditive (t i)
  choose b hb using fun i => unit_div (t' i).toMul (NeZero.pos n)
  let a i := Additive.ofMul (b i)
  have ha : n • a = t' := funext fun i => Additive.toMul.injective (hb i)
  let z := (C.channel q).points s + (C.sea q).tor a

  have hz : n • z = (C.sea q).u y := by
    rw [← (C.channel q).points_u,he,map_add,map_nsmul,Arrow.points_tor]
    unfold z
    rw [smul_add, ← map_nsmul (C.sea q).tor,ha]
  refine ⟨⟨_,_,hz⟩,rfl,?_⟩
  rw [Arrow.motion, delta_emit]
  change (C.seaF q).points z - z = (C.sea q).tor (_ • t')
  unfold z
  rw [map_add,C.channel_fixed,add_sub_add_left_eq_sub,Arrow.points_tor,← map_sub,
    ← ha, ← mul_smul,Nat.div_mul_cancel hd]
  apply congrArg
  rw [sub_eq_iff_eq_add,← succ_nsmul,Nat.sub_add_cancel (show 1 ≤ q.val from q.prop.pos)]
  exact funext fun _ => Additive.toMul.injective (C.sea_unit q _)

def Lands (w : C.sky.GroupW n) (v : (C.sea q).GroupW n) : Prop :=
  ∃ x, Above w x ∧ (C.down q).wmap n x = v

omit [NeZero n] in
lemma Lands.leaf_eq {w : C.sky.GroupW n} {v : (C.sea q).GroupW n}
    (h : Lands w v) : leaf w = leaf v := by
  obtain ⟨x,h,rfl⟩ := h
  simpa only [Arrow.wmap,leaf_send] using congrArg leaf h

omit [NeZero n] in
lemma Lands.motion {w : C.sky.GroupW n} {v : (C.sea q).GroupW n} (h : Lands w v) :
    Lands (incl n _ ((C.rot (wind q)).motion n w)) (incl n _ ((C.seaF q).motion n v)) := by
  obtain ⟨x,h,rfl⟩ := h
  refine ⟨_,?_,(C.down q).map_motion _ _ (C.down_comm q) _⟩
  unfold Above at *
  rw [(C.localArrow q).map_motion _ _ (C.local_comm q),(C.up q).map_motion _ _ (C.up_comm q),h]

lemma Lands.pair {w z : C.sky.GroupW n} {v t : (C.sea q).GroupW n}
    (h : Lands w v) (k : Lands z t) :
    microRes q (C.logPair w z) = ((C.seaGlass q).pair v t).toMul.val := by
  obtain ⟨x,h,rfl⟩ := h
  obtain ⟨y,k,rfl⟩ := k
  exact above_pair h k

lemma lands_of (hg : C.Good q) (w : C.sky.GroupW n) : ∃ v : (C.sea q).GroupW n, Lands w v := by
  obtain ⟨x,h⟩ := (up_bijective hg n).surjective ((C.localArrow q).wmap n w)
  exact ⟨_,x,h.symm,rfl⟩

lemma wind_tame (hd : n ∣ q.val - 1) : ¬ q.val ∣ n := by
  have := q.prop.one_lt
  exact Nat.not_dvd_of_pos_of_lt (NeZero.pos n)
    (lt_of_le_of_lt (Nat.le_of_dvd (by omega) hd) (by omega))

lemma wind_cyc (hd : n ∣ q.val - 1) : cycMod ℚ n (wind q) = 1 := by
  apply Units.ext
  rw [wind,cycMod_arithFrob (ratPlace q) (wind_tame hd)]
  change (q.val : ZMod n) = 1
  simpa [Nat.cast_sub q.prop.one_lt.le,sub_eq_zero] using (ZMod.natCast_eq_zero_iff ..).mpr hd

namespace Displays

variable (D : C.Displays n P) (hg : C.Good q) (hd : n ∣ q.val - 1)
include D hg hd

lemma lands_onto (v : (C.sea q).GroupW n) : ∃ w, Lands w v := by
  obtain ⟨x,rfl⟩ := (D.down_bijective hg (wind_tame hd)).surjective v
  obtain ⟨w,h⟩ := (C.local_bijective q n).surjective ((C.up q).wmap n x)
  exact ⟨w,x,h,rfl⟩

variable {y z : Row r}
    (hy : Modn.mk n (C.marks.point y) ∈ A.relators n (wind q))
    (hz : Modn.mk n (C.marks.point z) ∈ A.relators n (wind q))

include hy hz

/-- Computation of c using any available special-fiber division modulo
the torus. -/
lemma special_read (s t) (he : (C.reduction q).u y = n • s + (C.reduction q).tor t) :
    microRes q (D.profile.c (wind q) (Modn.mk n (C.marks.point y)) (Modn.mk n (C.marks.point z))) =
      pad' q (dot t z).toMul.val ^ ((q.val - 1)/n) := by
  obtain ⟨d,ey,h⟩ := special_part hd s t he
  obtain ⟨w,hw⟩ := D.lands_onto hg hd (emit d)
  obtain ⟨v,ez,p⟩ := (D.exhibit.lift ..).mp hz
  obtain ⟨u,hv⟩ := lands_of hg v
  have e : D.exhibit.leaf w = Modn.mk n (C.marks.point y) := by
    change C.row n (leaf w) = _
    rw [hw.leaf_eq,leaf_emit,ey]
    rfl
  have k : leaf u = Modn.mk n z := hv.leaf_eq.symm.trans (D.frame.injective ez)
  obtain ⟨b,rfl,kb⟩ := leaf_rep k
  rw [← e] at hy
  refine (congrArg₂ (fun a b => microRes q (D.exhibit.c (wind q) a b)) e ez).symm.trans ?_
  rw [D.exhibit.c_flat_right (wind_cyc hd) hy p]
  refine (hw.motion.pair hv).trans ?_
  rw [(C.seaGlass q).pair_tail b h,kb]

  have scale {X : Type} [AddCommGroup X] (m : ℕ) (x : Fin r → X) : dot (m • x) z = m • dot x z := by
    simp only [dot_apply,Pi.smul_apply]
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun _ _ => smul_comm ..
  rw [scale,(C.channel q).dot_tor]
  rfl

omit hd in
lemma base_read (hq : 2*n ∣ q.val - 1)
    (s t) (he : (C.integral q).u y = n • s + (C.integral q).tor t) :
    ∃ u : (ZMod q.val)ˣ, reduce q (dot t z).toMul.val = ZMod.cast u.val ∧
      power q n hq u =
        D.profile.c (wind q) (Modn.mk n (C.marks.point y)) (Modn.mk n (C.marks.point z)) := by
  have hd : n ∣ q.val - 1 := dvd_trans (dvd_mul_left ..) hq
  let e : LocalRes ℚ_[q] ≃+* ZMod q.val := PadicInt.residueField
  let u := Units.map (e.toRingHom.comp (reduce q)).toMonoidHom (dot t z).toMul
  have hu : reduce q (dot t z).toMul.val = ZMod.cast u.val := by
    apply e.injective
    rw [ZMod.cast_eq_val,map_natCast,ZMod.natCast_zmod_val]
    rfl
  refine ⟨u,hu,microRes_injective q (wind_tame hd) ?_⟩
  let a := (C.sheet q).L.moveSeat (C.integral q) (reduce q)
  have h := congrArg a.points he
  rw [a.points_u,map_add,map_nsmul,a.points_tor] at h
  rw [power_formula,D.special_read hg hd hy hz _ _ h,a.dot_tor]
  change _ = pad' q (reduce q (dot t z).toMul.val) ^ _
  rw [hu,ZMod.cast_eq_val,ZMod.cast_eq_val,map_natCast]

end Displays
end LiftFile
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
