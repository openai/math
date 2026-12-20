module
public import OAI.NumberTheory.EllipticRank.Flux.Request
public import OAI.NumberTheory.EllipticRank.HX.Fares
public import OAI.NumberTheory.EllipticRank.HX.Spell
public import OAI.NumberTheory.EllipticRank.HX.Travel

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Flux

open Gems FQ OAI.NumberTheory.RankCircuits NSA HX Growth
set_option synthInstance.maxSize 4096
attribute [local implicit_reducible] HX.Knobs.prod HX.Knobs.pi

variable {z : FQ.Input}

variable {m : Mill z} {X Y Z : m.C.Obj}
variable {I : NSA.Obj.{0}} [z.G.Small I] {A : I → m.C.Obj}

theorem charge_nonneg (U : X.Sub) : 0 ≤ charge m U := m.ht_isWeight.nonneg _

theorem charge_change (U V : X.Sub) :
    charge m U ≤ charge m V + m.lip * U.travel V := by
  rw [←HX.Obj.Sub.travel_zone]
  exact m.ht_change ..

theorem charge_submod (U V : X.Sub) :
    charge m (U ⊓ V) + charge m (U ⊔ V) ≤ charge m U + charge m V :=
  m.ht_isWeight.submod ..

theorem charge_prod (U : X.Sub) (V : Y.Sub) :
    charge m (U.prod V) = charge m U + charge m V :=
  m.ht_isWeight.prod U.zone V.zone

theorem charge_pi (U : ∀ i, (A i).Sub) (hA : Legal A := by legal) (hU : Legal U := by legal) :
    charge m (HX.Obj.Sub.pi U) = Scale.sum (fun i => charge m (U i)) := by
  rw [charge, HX.Obj.Sub.zone_pi]
  exact m.ht_isWeight.pi (fun i => (U i).zone)

theorem charge_pow (U : X.Sub) (I : NSA.Obj.{0}) [z.G.Small I] :
    charge m (U.pow I) = z.G.res (hcard I) * charge m U := by
  rw [HX.Obj.Sub.pow, charge_pi (fun _ => U), Scale.sum_const]

theorem Bare.prod (h : Bare X) (k : Bare Y) : Bare (X ×ₕ Y) :=
  ⟨m.ht_isWeight.prod_zero h.1 k.1, m.ht_isWeight.prod_zero h.2 k.2⟩

theorem Bare.pi (h : ∀ i, Bare (A i)) (hA : Legal A := by legal) : Bare (Πₕ i, A i) := by
  rw [Bare,HX.Obj.pi_num hA,HX.Obj.pi_den]
  exact ⟨m.ht_isWeight.pi_zero (fun i => (h i).1), m.ht_isWeight.pi_zero (fun i => (h i).2)⟩

theorem Bare.pow (h : Bare X) (I : NSA.Obj.{0}) [z.G.Small I] : Bare (X.pow I) :=
  Bare.pi (fun _ => h)

theorem Bare.charge_bot (h : Bare X) : charge m (⊥ : X.Sub) = 0 := h.2

theorem Bare.charge_top (h : Bare X) : charge m (⊤ : X.Sub) = 0 := h.1

private theorem grade_desc
    {u : z.sig.Arr X.wire Y.wire} (h : Descends X Y u) (U : X.Sub) (V : Y.Sub) :
    charge m (U ⊓ h.hom.preimage V) + charge m (h.hom.image U ⊔ V) ≤
       charge m U + charge m V := by
  unfold charge
  rw [HX.Obj.Sub.zone_inf,HX.Obj.Sub.zone_sup,h.zone_image,h.zone_preimage]
  have e : U.zone ⊓ X.num.whereIn u V.zone = U.zone.whereIn u V.zone := by
    ext x
    simp
    exact fun hx _ => U.hi hx
  rw [sup_assoc,sup_eq_right.mpr V.lo,e]
  exact m.ht_isWeight.grade_whereIn ..

variable {f : X ⟶ₕ Y}

/-- Charge splicing for a spelled map by zone splicing. -/
theorem charge_spell (p : Spell f) (U : X.Sub) (V : Y.Sub) :
    charge m (U ⊓ f.preimage V) + charge m (f.image U ⊔ V) ≤ charge m U + charge m V := by
  simpa only [p.hom] using grade_desc p.desc U V

theorem charge_image_fst_le (U : (X ×ₕ Y).Sub) :
    charge m ((Hom.fst X Y).image U) ≤ charge m U := by
  have h := Zone.image_mono (Knobs.fst X.wire Y.wire) U.lo
  have k : X.den ≤ U.zone.image (Knobs.fst ..) :=
    le_trans (Zone.prod_image_fst X.den Y.den).symm.le h
  rw [Hom.fst,charge, Descends.zone_image, sup_eq_left.mpr k]
  exact m.ht_isWeight.image_le ..

/-- Clean maps allow splicing charges between arbitrary subobjects. -/
theorem Clean.splice (h : Clean f) (U : X.Sub) (V : Y.Sub) :
    charge m (U ⊓ f.preimage V) + charge m (f.image U ⊔ V) ≤ charge m U + charge m V := by
  let G := f.graph ⊓ (Hom.fst X Y).preimage U
  let H := G ⊓ (Hom.snd X Y).preimage V
  have e : (Hom.snd X Y).image G = f.image U := by
    ext
    simp [G,hx_mem,HX.Obj.El.exists_pair,and_assoc]
  have d : (Hom.fst X Y).image H = U ⊓ f.preimage V := by
    ext; simp [H,G,hx_mem,HX.Obj.El.exists_pair,and_assoc]
  rw [←d, ←e]
  have s := charge_spell (Spell.fst X Y) f.graph U
  rw [show charge m f.graph = 0 from h, zero_add] at s
  exact (add_le_add (charge_image_fst_le H) le_rfl).trans
    ((charge_spell (Spell.snd X Y) G V).trans
      (add_le_add ((le_add_of_nonneg_right (charge_nonneg _)).trans s) le_rfl))

theorem Clean.zero_num (h : Clean f) : charge m (⊤ : X.Sub) = 0 := by
  have e : (Hom.fst X Y).image f.graph = ⊤ := by
    ext; simp [hx_mem,HX.Obj.El.exists_pair]
  rw [←e]
  exact le_antisymm ((charge_image_fst_le _).trans_eq h) (charge_nonneg _)

theorem Clean.zero_den (h : Clean f) : charge m (⊥ : Y.Sub) = 0 := by
  have s := charge_spell (Spell.fst X Y) f.graph ⊥
  have e : f.graph ⊓ (Hom.fst X Y).preimage ⊥ = (⊥ : X.Sub).prod ⊥ := by
    ext; simp; rw [and_comm]; exact and_congr_right fun hx => by rw [hx,Hom.apply_zero,eq_comm]
  rw [e, charge_prod, show charge m f.graph = 0 from h,sup_bot_eq] at s
  exact le_antisymm (by linarith [charge_nonneg ((Hom.fst X Y).image f.graph)]) (charge_nonneg _)

theorem Clean.charge_image_le (h : Clean f) (U : X.Sub) :
    charge m (f.image U) ≤ charge m U := by
  have s := h.splice U ⊥
  rw [sup_bot_eq,h.zero_den,add_zero] at s
  exact (le_add_of_nonneg_left (charge_nonneg _)).trans s

theorem Clean.charge_preimage_le (h : Clean f) (V : Y.Sub) :
    charge m (f.preimage V) ≤ charge m V := by
  have s := h.splice ⊤ V
  rw [top_inf_eq,h.zero_num,zero_add] at s
  exact (le_add_of_nonneg_right (charge_nonneg _)).trans s

/-- Spelled maps between bare objects are clean. -/
theorem Clean.spell (p : Spell f) (x : Bare X) (y : Bare Y) : Clean f := by
  have g : ((Hom.id X).pair f).image ⊤ = f.graph := by
    ext a; simp [hx_mem]
    constructor
    · rintro ⟨_,rfl⟩; simp
    · intro h
      exact ⟨a.fst, by simp [h]⟩
  have s := charge_spell ((Spell.id X).pair p) ⊤ ⊥
  rw [x.charge_top,(x.prod y).charge_bot,zero_add,sup_bot_eq,g] at s
  exact le_antisymm ((le_add_of_nonneg_left (charge_nonneg _)).trans s) (charge_nonneg f.graph)

theorem Clean.zero (x : Bare X) (y : Bare Y) : Clean (0 : X ⟶ₕ Y) :=
  .spell (.zero ..) x y

theorem Clean.id (x : Bare X) : Clean (Hom.id X) := .spell (.id _) x x

/-- Zero-cost subobject. -/
def Washed (U : X.Sub) := charge m U = 0

theorem Clean.washed_graph (h : Clean f) : Washed f.graph := h

theorem Bare.washed_top (x : Bare X) : Washed (⊤ : X.Sub) := x.charge_top

theorem Bare.washed_bot (x : Bare X) : Washed (⊥ : X.Sub) := x.charge_bot

namespace Washed
variable {U : X.Sub} {V : Y.Sub}

theorem image (hu : Washed U) (h : Clean f) : Washed (f.image U) :=
  le_antisymm ((h.charge_image_le U).trans_eq hu) (charge_nonneg _)

theorem preimage (hv : Washed V) (h : Clean f) : Washed (f.preimage V) :=
  le_antisymm ((h.charge_preimage_le V).trans_eq hv) (charge_nonneg _)

theorem viaImage (hu : Washed U) (p : Spell f) (y : Bare Y) : Washed (f.image U) := by
  have s := charge_spell p U ⊥
  rw [sup_bot_eq,y.charge_bot,hu,add_zero] at s
  exact le_antisymm ((le_add_of_nonneg_left (charge_nonneg _)).trans s) (charge_nonneg _)

theorem viaPre (hv : Washed V) (p : Spell f) (x : Bare X) : Washed (f.preimage V) := by
  have s := charge_spell p ⊤ V
  rw [top_inf_eq,x.charge_top,hv,add_zero] at s
  exact le_antisymm ((le_add_of_nonneg_right (charge_nonneg _)).trans s) (charge_nonneg _)

theorem prod (hu : Washed U) (hv : Washed V) : Washed (U.prod V) :=
  m.ht_isWeight.prod_zero hu hv

theorem inf {T : X.Sub} (hu : Washed U) (ht : Washed T) : Washed (U ⊓ T) :=
  m.ht_isWeight.inf_zero hu ht

theorem sup {T : X.Sub} (hu : Washed U) (ht : Washed T) : Washed (U ⊔ T) :=
  m.ht_isWeight.sup_zero hu ht

theorem pi {T : ∀ i, (A i).Sub} (h : ∀ i, Washed (T i))
    (hA : Legal A := by legal) (hT : Legal T := by legal) : Washed (HX.Obj.Sub.pi T) := by
  rw [Washed,charge_pi T]
  unfold Washed at h
  simp [h]

end Washed
