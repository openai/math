module

public import OAI.NumberTheory.BSD.C11.G.PlaneDegree
public import OAI.NumberTheory.ShaFiniteness.Bundle.Stage.Exact
import OAI.NumberTheory.RankCircuits.Cash

/-!
# A single pair of degrees

In the moment comparison we work one pair of objects at a time.
As in a degree chart, we ask that the degrees add on rectangles.
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C11.G
open HeckeWeil.AR ShaFiniteness Stage Obj

variable {C : Stage} {X Y : C.Obj}

namespace Pair
variable (R : (X ×ₒ Y).Cut)

lemma inf_left (U : X.Cut) :
    R ⊓ U.prod ⊥ = ((inl ..).comap R ⊓ U).prod ⊥ := by
  ext ⟨x,y⟩
  by_cases h : y = 0
  · subst y; simp
  · simp [h]

lemma inf_right (V : Y.Cut) :
    R ⊓ Cut.prod ⊥ V = Cut.prod ⊥ ((inr ..).comap R ⊓ V) := by
  ext ⟨x,y⟩
  by_cases h : x = 0
  · subst x; simp
  · simp [h]

lemma sup_left :
    R ⊔ Cut.prod ⊤ ⊥ = Cut.prod ⊤ ((snd ..).map R) := by
  simpa [Cut.prod, sup_comm] using ((snd ..).comap_sup_map ⊥ R).symm

lemma sup_right :
    R ⊔ Cut.prod ⊥ ⊤ = ((fst ..).map R).prod ⊤ := by
  simpa [Cut.prod, sup_comm] using ((fst ..).comap_sup_map ⊥ R).symm

lemma len_left :
    len R = len ((inl ..).comap R) + len ((snd ..).map R) := by
  have h := len_val R (Cut.prod ⊤ ⊥)
  rw [inf_left, sup_left, inf_top_eq, Cut.len_prod, Cut.len_prod, Cut.len_prod] at h
  cash only [h]

lemma len_right :
    len R = len ((inr ..).comap R) + len ((fst ..).map R) := by
  have h := len_val R (Cut.prod ⊥ ⊤)
  rw [inf_right, sup_right, inf_top_eq, Cut.len_prod, Cut.len_prod, Cut.len_prod] at h
  cash only [h]

end Pair

variable [C.Full]

/-- Rectangle rule for two degrees. -/
structure Pair (D : Degree X.Cut) (E : Degree Y.Cut) (F : Degree (X ×ₒ Y).Cut) : Prop where
  prod (U V) : F.extd (U.prod V) = D.extd U + E.extd V

namespace Pair

variable {D : Degree X.Cut} {E : Degree Y.Cut} {F : Degree (X ×ₒ Y).Cut}
variable {U : X.Cut} {V : Y.Cut} {R : (X ×ₒ Y).Cut}

lemma mk' (hr : ∀ (U : X.Cut) V, F.reg (U.prod V) ↔ D.reg U ∧ E.reg V)
    (hd : ∀ U V, D.reg U → E.reg V → F.d (U.prod V) = D.d U + E.d V) : Pair D E F where
  prod U V := by
    by_cases hu : D.reg U
    · by_cases hv : E.reg V
      · rw [F.extd_eq ((hr ..).mpr ⟨hu,hv⟩), D.extd_eq hu, E.extd_eq hv, hd _ _ hu hv,
          WithBot.coe_add]
      · simp [hv, hr, E.extd_not hv]
    · simp [hu, hr, D.extd_not hu]

variable (p : Pair D E F)
include p

lemma reg_prod : F.reg (U.prod V) ↔ D.reg U ∧ E.reg V := by
  rw [← F.extd_ne_bot, p.prod, WithBot.add_ne_bot, D.extd_ne_bot, E.extd_ne_bot]

lemma reg (hu : D.reg U) (hv : E.reg V) : F.reg (U.prod V) := p.reg_prod.mpr ⟨hu,hv⟩

lemma d_prod (hu : D.reg U) (hv : E.reg V) : F.d (U.prod V) = D.d U + E.d V := by
  apply WithBot.coe_eq_coe.mp
  rw [← F.extd_eq (p.reg hu hv), p.prod, D.extd_eq hu, E.extd_eq hv, WithBot.coe_add]

lemma d_top : F.d ⊤ = D.d ⊤ + E.d ⊤ := by simpa using p.d_prod D.reg_top E.reg_top

lemma split_left (h : F.reg R) :
    D.reg ((inl ..).comap R) ∧ E.reg ((snd ..).map R) ∧
    F.d R ≤ D.d ((inl ..).comap R) + E.d ((snd ..).map R) := by
  have ha := p.reg D.reg_top E.reg_bot
  have hl := F.reg_inf h ha
  have hr := F.reg_sup h ha
  have hz := F.supermod h ha
  rw [inf_left, inf_top_eq] at hl hz
  rw [sup_left] at hr hz
  rw [p.reg_prod] at hl hr
  refine ⟨hl.1, hr.2, ?_⟩
  rw [p.d_prod D.reg_top E.reg_bot, p.d_prod hl.1 hl.2, p.d_prod hr.1 hr.2] at hz
  cash only [hz]

lemma split_right (h : F.reg R) :
    E.reg ((inr ..).comap R) ∧ D.reg ((fst ..).map R) ∧
    F.d R ≤ E.d ((inr ..).comap R) + D.d ((fst ..).map R) := by
  have ha := p.reg D.reg_bot E.reg_top
  have hl := F.reg_inf h ha
  have hr := F.reg_sup h ha
  have hz := F.supermod h ha
  rw [inf_right, inf_top_eq] at hl hz
  rw [sup_right] at hr hz
  rw [p.reg_prod] at hl hr
  refine ⟨hl.2, hr.1, ?_⟩
  rw [p.d_prod D.reg_bot E.reg_top, p.d_prod hl.1 hl.2, p.d_prod hr.1 hr.2] at hz
  cash only [hz]

lemma call (t : ℝ) : F.call t = D.call t + E.call t := by
  apply le_antisymm
  · refine F.call_le fun S h => ?_
    obtain ⟨hu,hv,hd⟩ := p.split_left h
    rw [len_left S]
    cash only [hd, D.le_call hu t, E.le_call hv t]
  · rw [← le_sub_iff_add_le]
    refine D.call_le fun U hu => ?_
    rw [le_sub_comm]
    refine E.call_le fun V hv => ?_
    have h := F.le_call (p.reg hu hv) t
    rw [p.d_prod hu hv, Cut.len_prod] at h
    cash only [h]

lemma put (t : ℝ) : F.put t = D.put t + E.put t := by
  rw [F.put_eq, D.put_eq, E.put_eq, p.call, p.d_top]
  unfold total
  have h : len (⊤ : (X ×ₒ Y).Cut) = len (⊤ : X.Cut) + len (⊤ : Y.Cut) := by
    simp
  rw [h]
  ring

end Pair

variable {β : Set.Ioc (0 : ℝ) 1}

/-- Rectangle rule for two matrix degrees. -/
structure Pairing (D : PlaneDegree β X.Cut) (E : PlaneDegree β Y.Cut)
    (F : PlaneDegree β (X ×ₒ Y).Cut) : Prop where
  reg_prod {U : X.Cut} {V} : F.reg (U.prod V) ↔ D.reg U ∧ E.reg V
  dm_prod {U V} : D.reg U → E.reg V → F.dm (U.prod V) = D.dm U + E.dm V

namespace Pairing

variable {D : PlaneDegree β X.Cut} {E : PlaneDegree β Y.Cut} {F : PlaneDegree β (X ×ₒ Y).Cut}
variable {U : X.Cut} {V : Y.Cut} {R : (X ×ₒ Y).Cut}

lemma mk' (h : ∀ x, Pair (D.pp (Herm.outer x)) (E.pp (Herm.outer x)) (F.pp (Herm.outer x))) :
    Pairing D E F where
  reg_prod := (h 0).reg_prod
  dm_prod hu hv := by
    apply Plane.eq_iff_outer.mpr
    intro x
    rw [inner_add_right, ← D.d_pp (Plane.outer_nonneg _),
      ← E.d_pp (Plane.outer_nonneg _), ← F.d_pp (Plane.outer_nonneg _)]
    exact (h x).d_prod hu hv

variable (p : Pairing D E F)
include p

lemma reg (hu : D.reg U) (hv : E.reg V) : F.reg (U.prod V) := p.reg_prod.mpr ⟨hu,hv⟩

lemma dm_top : F.dm ⊤ = D.dm ⊤ + E.dm ⊤ := by simpa using p.dm_prod D.reg_top E.reg_top

lemma pp {A} (hA : 0 ≤ A) : Pair (D.pp A) (E.pp A) (F.pp A) :=
  Pair.mk' (fun _ _ => p.reg_prod) (fun U V hu hv => by
    rw [F.d_pp hA, p.dm_prod hu hv, inner_add_right, D.d_pp hA, E.d_pp hA])

lemma zero : Pair (D.pp 0) (E.pp 0) (F.pp 0) := p.pp le_rfl

lemma split_left (h : F.reg R) :
    D.reg ((inl ..).comap R) ∧ E.reg ((snd ..).map R) ∧
    F.dm R ≤ D.dm ((inl ..).comap R) + E.dm ((snd ..).map R) := by
  obtain ⟨h₁,h₂,-⟩ := p.zero.split_left h
  refine ⟨h₁, h₂, Plane.le_iff.mpr fun A hA => ?_⟩
  rw [inner_add_right, ← F.d_pp hA, ← D.d_pp hA, ← E.d_pp hA]
  exact ((p.pp hA).split_left h).2.2

lemma split_right (h : F.reg R) :
    E.reg ((inr ..).comap R) ∧ D.reg ((fst ..).map R) ∧
    F.dm R ≤ E.dm ((inr ..).comap R) + D.dm ((fst ..).map R) := by
  obtain ⟨h₁,h₂,-⟩ := p.zero.split_right h
  refine ⟨h₁, h₂, Plane.le_iff.mpr fun A hA => ?_⟩
  rw [inner_add_right, ← F.d_pp hA, ← D.d_pp hA, ← E.d_pp hA]
  exact ((p.pp hA).split_right h).2.2

end Pairing

namespace Pair

/-! ## Comparison via relations -/

variable {U : X.Cut} {V : Y.Cut} {R : (X ×ₒ Y).Cut}

def pull (R : (X ×ₒ Y).Cut) (V : Y.Cut) : X.Cut :=
  (inl ..).comap (R ⊔ Cut.prod ⊥ V)

def push (R : (X ×ₒ Y).Cut) (U : X.Cut) : Y.Cut :=
  (inr ..).comap (R ⊔ U.prod ⊥)

omit [C.Full] in
lemma mem_pull {x} : x ∈ pull R V ↔ ∃ y ∈ V, (x,y) ∈ R := by
  change (x,(0:Y)) ∈ R ⊔ Cut.prod ⊥ V ↔ _
  rw [Cut.mem_sup]
  constructor
  · rintro ⟨⟨x',y⟩,h,⟨w,z⟩,k,e⟩
    obtain ⟨hw,hz⟩ := Cut.mem_prod.mp k
    change w = 0 at hw
    subst w
    obtain ⟨he, he'⟩ := Prod.ext_iff.mp e
    rw [← show x' = x from (add_zero x').symm.trans he]
    refine ⟨y, ?_, h⟩
    rw [eq_neg_of_add_eq_zero_left (show y + z = 0 from he')]
    exact V.neg_mem hz
  · rintro ⟨y,hy,h⟩
    exact ⟨_,h,(0,-y),⟨rfl,V.neg_mem hy⟩,Prod.ext (add_zero x) (add_neg_cancel y)⟩

omit [C.Full] in
lemma mem_push {y} : y ∈ push R U ↔ ∃ x ∈ U, (x,y) ∈ R := by
  change ((0:X),y) ∈ R ⊔ U.prod ⊥ ↔ _
  rw [Cut.mem_sup]
  constructor
  · rintro ⟨⟨x,y'⟩,h,⟨z,w⟩,k,e⟩
    obtain ⟨hz,hw⟩ := Cut.mem_prod.mp k
    change w = 0 at hw
    subst w
    obtain ⟨he',he⟩ := Prod.ext_iff.mp e
    rw [← show y' = y from (add_zero y').symm.trans he]
    refine ⟨x, ?_, h⟩
    rw [eq_neg_of_add_eq_zero_left (show x + z = 0 from he')]
    exact U.neg_mem hz
  · rintro ⟨x,hx,h⟩
    exact ⟨_,h,(-x,0),⟨U.neg_mem hx,rfl⟩,Prod.ext (add_neg_cancel x) (add_zero y)⟩

omit [C.Full] in
lemma len_pull (R : (X ×ₒ Y).Cut) (V : Y.Cut) :
    len R + len V =
    len ((inr ..).comap R ⊓ V) + len (pull R V) + len ((snd ..).map R ⊔ V) := by
  have h := len_val R (Cut.prod ⊥ V)
  rw [inf_right, Cut.len_prod, len_left (_ ⊔ _), Hom.map_sup, snd_map_prod,
      Cut.len_prod] at h
  unfold pull
  cash only [h]

variable {D : Degree X.Cut} {E : Degree Y.Cut} {F : Degree (X ×ₒ Y).Cut}
variable (p : Pair D E F)
include p

lemma reg_pull (hr : F.reg R) (hv : E.reg V) : D.reg (pull R V) :=
  (p.split_left (F.reg_sup hr (p.reg D.reg_bot hv))).1

lemma reg_push (hr : F.reg R) (hu : D.reg U) : E.reg (push R U) :=
  (p.split_right (F.reg_sup hr (p.reg hu E.reg_bot))).1

lemma pull_le (hr : F.reg R) (hv : E.reg V) :
    F.d R + E.d V ≤
      E.d ((inr ..).comap R ⊓ V) + D.d (pull R V) + E.d ((snd ..).map R ⊔ V) := by
  have h := F.supermod hr (p.reg D.reg_bot hv)
  rw [inf_right, p.d_prod D.reg_bot hv,
      p.d_prod D.reg_bot (E.reg_inf (p.split_right hr).1 hv)] at h
  have h' := (p.split_left (F.reg_sup hr (p.reg D.reg_bot hv))).2.2
  rw [Hom.map_sup, snd_map_prod] at h'
  unfold pull
  cash only [h,h']

lemma push_le (hr : F.reg R) (hu : D.reg U) :
    F.d R + D.d U ≤
      D.d ((inl ..).comap R ⊓ U) + E.d (push R U) + D.d ((fst ..).map R ⊔ U) := by
  have h := F.supermod hr (p.reg hu E.reg_bot)
  rw [inf_left, p.d_prod hu E.reg_bot,
      p.d_prod (D.reg_inf (p.split_left hr).1 hu) E.reg_bot] at h
  have h' := (p.split_right (F.reg_sup hr (p.reg hu E.reg_bot))).2.2
  rw [Hom.map_sup, fst_map_prod] at h'
  unfold push
  cash only [h,h']

end Pair

namespace Pair

/-- A relation with both projections invertible. -/
structure Bij (R : (X ×ₒ Y).Cut) : Prop where
  left : (inl ..).comap R = ⊥
  right : (inr ..).comap R = ⊥
  fst : (X.fst Y).map R = ⊤
  snd : (X.snd Y).map R = ⊤

lemma bij {R : (X ×ₒ Y).Cut} (r : len R = X.vol) (s : len R = Y.vol)
    (h : (inr ..).comap R = ⊥) (k : (X.snd Y).map R = ⊤) : Bij R := by
  have h₁ := len_left R
  have h₂ := len_right R
  rw [k] at h₁
  rw [h] at h₂
  change len R = len (⊤ : X.Cut) at r
  change len R = len (⊤ : Y.Cut) at s
  refine ⟨?_, h, ?_, k⟩
  · symm
    apply eq_of_len_eq bot_le
    cash only [s,h₁,len_bot (L := X.Cut)]
  · apply eq_of_len_eq le_top
    cash only [r,h₂,len_bot (L := Y.Cut)]

namespace Bij
variable {R : (X ×ₒ Y).Cut} (b : Bij R)
include b

omit [C.Full] in
lemma len_eq_fst : len R = X.vol := by rw [len_right, b.right, b.fst]; simp
omit [C.Full] in
lemma len_eq_snd : len R = Y.vol := by rw [len_left, b.left, b.snd]; simp

section
omit [C.Full]

lemma pull_push (U : X.Cut) : pull R (push R U) = U := by
  ext x
  rw [mem_pull]
  constructor
  · rintro ⟨y, hy, h⟩
    obtain ⟨w, hw, h'⟩ := mem_push.mp hy
    have hh : x - w ∈ (inl ..).comap R := by
      change (x-w, (0:Y)) ∈ R
      rw [← sub_self y]
      exact R.sub_mem h h'
    rw [b.left] at hh
    rw [sub_eq_zero.mp (show x-w = 0 from hh)]
    exact hw
  · intro hx
    have h : x ∈ (X.fst Y).map R := by rw [b.fst]; trivial
    obtain ⟨⟨_,y⟩, hy, rfl⟩ := Hom.mem_map.mp h
    exact ⟨y, mem_push.mpr ⟨_,hx,hy⟩, hy⟩

lemma push_pull (V : Y.Cut) : push R (pull R V) = V := by
  ext y
  rw [mem_push]
  constructor
  · rintro ⟨x, hx, h⟩
    obtain ⟨w, hw, h'⟩ := mem_pull.mp hx
    have hh : y - w ∈ (inr ..).comap R := by
      change ((0:X), y-w) ∈ R
      rw [← sub_self x]
      exact R.sub_mem h h'
    rw [b.right] at hh
    rw [sub_eq_zero.mp (show y-w = 0 from hh)]
    exact hw
  · intro hy
    have h : y ∈ (X.snd Y).map R := by rw [b.snd]; trivial
    obtain ⟨⟨x,_⟩, hx, rfl⟩ := Hom.mem_map.mp h
    exact ⟨x, mem_pull.mpr ⟨_,hy,hx⟩, hx⟩

def iso : X.Cut ≃o Y.Cut where
  toFun := push R
  invFun := pull R
  left_inv := b.pull_push
  right_inv := b.push_pull
  map_rel_iff' {U V} := by
    change push R U ≤ push R V ↔ U ≤ V
    constructor
    · intro h
      rw [← b.pull_push U, ← b.pull_push V]
      intro x hx
      obtain ⟨y,hy,k⟩ := mem_pull.mp hx
      exact mem_pull.mpr ⟨y,h hy,k⟩
    · intro h y hy
      obtain ⟨x,hx,k⟩ := mem_push.mp hy
      exact mem_push.mpr ⟨x,h hx,k⟩

lemma len_iso (U : X.Cut) : len (b.iso U) = len U := by
  have h := len_pull R (push R U)
  rw [b.right, b.snd, bot_inf_eq, top_sup_eq, b.pull_push, b.len_eq_snd] at h
  change len (⊤ : Y.Cut) + len (b.iso U) = _ at h
  rw [Cut.len_bot] at h
  cash only [h]

end

lemma extd_iso {D : Degree X.Cut} {E : Degree Y.Cut} {F : Degree (X ×ₒ Y).Cut}
    (p : Pair D E F) (hr : F.reg R) (hx : F.d R = D.d ⊤) (hy : F.d R = E.d ⊤) (U : X.Cut) :
    E.extd (b.iso U) = D.extd U := by
  change E.extd (push R U) = _
  by_cases hu : D.reg U
  · have hv := p.reg_push hr hu
    have h := p.push_le hr hu
    have k := p.pull_le hr hv
    rw [b.left, b.fst, bot_inf_eq, top_sup_eq, D.d_bot] at h
    rw [b.right, b.snd, bot_inf_eq, top_sup_eq, E.d_bot, b.pull_push] at k
    rw [D.extd_eq hu, E.extd_eq hv, WithBot.coe_eq_coe]
    cash only [h,k,hx,hy]
  · rw [D.extd_not hu, E.extd_not]
    intro hv
    exact hu (b.pull_push U ▸ p.reg_pull hr hv)

end Bij
end Pair
end OAI.NumberTheory.BSD.C11.G
