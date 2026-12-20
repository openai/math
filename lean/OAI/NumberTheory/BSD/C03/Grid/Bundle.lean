module

public import OAI.NumberTheory.BSD.C03.Grid.Basic
public import OAI.NumberTheory.BSD.C03.Slope.Defs
public import OAI.NumberTheory.BSD.Cat.Grid.NetTens

@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.BSD
variable {A : AC} {ι κ : Type*} [PartialOrder ι] [PartialOrder κ]

namespace AC.Bundle
variable (B : A.Bundle) {x y : B.Cut}

theorem grid [A.Tensor] (D : A.Bundle) : (B.rect D).Grid B.D D.D (B ⊗ᵦ D).D where
  reg_box := B.good_tens D
  d_box := B.price_tens D
  d_cross := B.price_cross D


theorem diamond_iff_sat_sup (hx : B.Good x) (hy : B.Good y) :
    B.D.Diamond x y ↔ B.sat (x ⊔ y) = B.sat x ⊔ B.sat y := by
  rw [eq_comm, B.sup_sat_eq_iff hx hy, add_comm (B.price (x ⊔ y))]
  exact ⟨fun h => h.eq, fun h => ⟨hx,hy,h⟩⟩

end AC.Bundle

theorem Degree.Diamond.sat_sup {B : A.Bundle} {x y : B.Cut} (h : B.D.Diamond x y) :
    B.sat (x ⊔ y) = B.sat x ⊔ B.sat y :=
  (B.diamond_iff_sat_sup h.left h.right).mp h

namespace AC.Bundle

/-! ## From arithmetic nets to generic nets -/

variable (B : A.Bundle) (N : Net ι B.obj.Cut)

/-- Generic image of an arithmetic net. -/
def genericNet : Net ι B.Cut where
  toFun s := B.generic (N s)
  map_top' := by simp
  map_bot' := by simp
  map_inf' := by simp [generic_inf]
  map_sup' := by simp [generic_sup]

@[simp] theorem genericNet_apply (s) : B.genericNet N s = B.generic (N s) := rfl

@[simp] theorem genericNet_hi (i) : (B.genericNet N).hi i = B.generic (N.hi i) := rfl

@[simp] theorem genericNet_lo (i) : (B.genericNet N).lo i = B.generic (N.lo i) := rfl

@[simp] theorem genericNet_wt (i) : (B.genericNet N).wt i = N.wt i := by simp [Net.wt]


theorem flat_genericNet (hn : ∀ s, TF (N s).quot) : (B.genericNet N).Flat B.D where
  diamond s t := by
    refine (B.diamond_iff_sat_sup (B.good_generic _) (B.good_generic _)).mpr ?_
    rw [← generic_sup, ← map_sup,
        B.sat_generic (hn _), B.sat_generic (hn _), B.sat_generic (hn _), map_sup]

theorem genericNet_dw (hn : ∀ s, TF (N s).quot) (i) :
    (B.genericNet N).dw B.D i = A.dlen (N.hi i) - A.dlen (N.lo i) := by
  rw [Net.dw, d_D, genericNet_hi, genericNet_lo]
  exact congrArg₂ (· - ·) (B.price_generic (hn _)) (B.price_generic (hn _))

end AC.Bundle

/-! ## From generic flat nets to saturated arithmetic nets -/

namespace Net.Flat
variable {B : A.Bundle} {N : Net ι B.Cut} (h : N.Flat B.D)
include h

theorem good (s) : B.Good (N s) := h.reg s

theorem good_hi (i) : B.Good (N.hi i) := h.good _

theorem good_lo (i) : B.Good (N.lo i) := h.good _

/-- Lift a generic flat net to an arithmetic net of saturated cuts. -/
def sat : Net ι B.obj.Cut where
  toFun s := B.sat (N s)
  map_top' := by simp
  map_bot' := by simp
  map_inf' s t := by rw [map_inf, B.sat_inf (h.good _) (h.good _)]
  map_sup' s t := by rw [map_sup, (h.diamond s t).sat_sup]

@[simp] theorem sat_apply (s) : h.sat s = B.sat (N s) := rfl


@[simp] theorem sat_hi (i) : h.sat.hi i = B.sat (N.hi i) := rfl

@[simp] theorem sat_lo (i) : h.sat.lo i = B.sat (N.lo i) := rfl

@[simp] theorem sat_wt (i) : h.sat.wt i = N.wt i :=
  congrArg₂ (· - ·) (h.good_hi i).len_sat (h.good_lo i).len_sat

theorem free_quot_sat (s) : TF (h.sat s).quot := B.free_quot_sat _

@[simp] theorem genericNet_sat : B.genericNet h.sat = N :=
  Net.ext fun s => B.generic_sat (h.good s)

theorem sat_eq_sup [Finite ι] (s) :
    B.sat (N s) = s.cells.sup fun i => B.sat (N.hi i) :=
  h.sat.eq_sup s

theorem sat_hi_inf {i s t} (hst : LowerSet.Single i s t) :
    B.sat (N.hi i) ⊓ B.sat (N s) = B.sat (N.lo i) :=
  (inf_comm ..).trans (h.sat.inf_hi hst)

theorem sat_hi_sup {i s t} (hst : LowerSet.Single i s t) :
    B.sat (N.hi i) ⊔ B.sat (N s) = B.sat (N t) :=
  (sup_comm ..).trans (h.sat.sup_hi hst)

/-! ## Product nets -/

variable [A.Tensor] [Finite ι] [Finite κ] {D : A.Bundle} {M : Net κ D.Cut}
  (k : M.Flat D.D)
include k

theorem tens : (N.tens M).Flat (B ⊗ᵦ D).D :=
  (B.grid D).flat_net h k


theorem tens_dw (p : ι × κ) :
    (N.tens M).dw (B ⊗ᵦ D).D p = N.dw B.D p.1 * M.wt p.2 + N.wt p.1 * M.dw D.D p.2 :=
  (B.grid D).net_dw h.reg k.reg p

theorem price_tens (s) :
    (B ⊗ᵦ D).price (N.tens M s) =
      s.cells.sum fun p => N.dw B.D p.1 * M.wt p.2 + N.wt p.1 * M.dw D.D p.2 :=
  (B.grid D).d_net h k s

theorem sat_tens_prod (s t) :
    (B ⊗ᵦ D).sat (N.tens M (s ×ˢ t)) = B.sat (N s) ⊗ₛ D.sat (M t) := by
  rw [tens_prod, B.sat_tens D (h.good s) (k.good t)]

theorem sat_tens_hi (p : ι × κ) :
    (B ⊗ᵦ D).sat ((N.tens M).hi p) = B.sat (N.hi p.1) ⊗ₛ D.sat (M.hi p.2) := by
  rw [tens_hi, B.sat_tens D (h.good_hi _) (k.good_hi _)]

theorem sat_tens_eq (s) :
    (B ⊗ᵦ D).sat (N.tens M s) =
      s.cells.sup fun p => B.sat (N.hi p.1) ⊗ₛ D.sat (M.hi p.2) := by
  rw [(h.tens k).sat_eq_sup]
  simp_rw [h.sat_tens_hi k]

end Net.Flat

namespace AC.Bundle
variable (B : A.Bundle)

theorem sat_genericNet (N : Net ι B.obj.Cut) (hn : ∀ s, TF (N s).quot) :
    (B.flat_genericNet N hn).sat = N :=
  Net.ext fun s => B.sat_generic (hn s)

/-! ## A cell corner -/

variable [A.Tensor] (D : A.Bundle) {a x : B.Cut} {b y : D.Cut}
  (ha : B.Good a) (hx : B.Good x) (hb : D.Good b) (hy : D.Good y)
  (hax : a ≤ x) (hby : b ≤ y)

include ha hx hb hy

theorem good_tens_sup : (B ⊗ᵦ D).Good (a ⊗ₛ y ⊔ x ⊗ₛ b) :=
  (ha.tens hy).sup (hx.tens hb)

include hax hby

theorem price_tens_sup :
    (B ⊗ᵦ D).price (a ⊗ₛ y ⊔ x ⊗ₛ b) =
      (B ⊗ᵦ D).price (a ⊗ₛ y) + (B ⊗ᵦ D).price (x ⊗ₛ b) - (B ⊗ᵦ D).price (a ⊗ₛ b) :=
  (B.grid D).d_corner hax hby ha hx hb hy


theorem diamond_tens_pair : (B ⊗ᵦ D).D.Diamond (a ⊗ₛ y) (x ⊗ₛ b) where
  left := ha.tens hy
  right := hx.tens hb
  eq := by
    rw [d_D, B.price_tens_sup D ha hx hb hy hax hby,
      ← Obj.Cut.tens_inf_inf, inf_eq_left.mpr hax, inf_eq_right.mpr hby,
      add_sub_cancel]

theorem sat_tens_sup :
    (B ⊗ᵦ D).sat (a ⊗ₛ y ⊔ x ⊗ₛ b) =
      B.sat a ⊗ₛ D.sat y ⊔ B.sat x ⊗ₛ D.sat b := by
  rw [(B.diamond_tens_pair D ha hx hb hy hax hby).sat_sup,
    B.sat_tens D ha hy, B.sat_tens D hx hb]

end AC.Bundle
end OAI.NumberTheory.BSD
