module

public import OAI.NumberTheory.Langlands.AG.Dormant.Val

/-! # Passing the valuation to weak K -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.AG.Dormant
open Space _root_.CategoryTheory

variable {k : Type} [Field k]

lemma Bare.total {X : Room k} {V : Type*} [AddCommGroup V] [Module ℚ V]
    {R} {P M} (b : Bare X P M) (t : Total (V:=V) X R) :
    euler X R P = R M := by
  rw [euler,finsum_eq_single _ (0:ℤ),zpow_zero,one_smul]
  · exact t.iso (b.dress _) b.iso.some
  · intro n h
    rw [t.van (b.away _ h),smul_zero]

universe u
variable {C : Clock.{u} k} {i : C.I}

abbrev Shadow (i : C.I) := Germ Ghost i
abbrev shade (i : C.I) := sendGerm Ghost haunt i

lemma shade_zero {x} (e : shade i x = 0) : Next i (fun _ u => u.push x = 0) :=
  (germ_zero.mp e).next.then fun _ _ h => haunt_zero h

def decode (i : C.I) (P : i.room.Gen) : Shadow i :=
  germ Ghost i fun j u => euler j.room (value j) (u.gen P)

variable [CladAPI k] [DressAPI k] [Forge C]

lemma oftenDress (P : i.room.Gen) :
    Often i (fun j u => Dress j.room (u.gen P)) :=
  fun _ u => (Forge.weave (u.gen P)).map fun _ _ w _ v =>
    w.dress.pull v.toArrow

variable [Confluent C] [TriangleAPI.{max 1 u} k]

lemma decode_add {P Q S : i.room.Gen} (e : WPerf.Triangle P.val Q.val S.val) :
    decode i Q = decode i P + decode i S := by
  rw [decode,decode,decode,← map_add]
  refine germ_eq (((oftenDress P).both (oftenDress Q)).both (oftenDress S) |>.mono ?_)
  exact fun j _ h => (value_total j).triangle h.1.1 h.1.2 h.2 (e.pullF _)

def effect (i : C.I) : i.room.K →ₗ[ℚ] Shadow i :=
  WK.lift (fun P h => decode i ⟨P,h⟩) (fun _ _ _ _ _ _ e => decode_add e)

lemma bare_effect {P M} (b : Bare i.room P M) {x} (f : Flag i.atAge M x) :
    effect i (bill i.room P) = shade i x := by
  rw [effect,bill,WK.lift_of]
  exact germ_eq (Often.always fun j u =>
    ((b.pull u.toArrow).total (value_total j)).trans (f.pull u.toRise).value)

end OAI.NumberTheory.Langlands.AG.Dormant
