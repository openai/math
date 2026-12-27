module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Anchor.Chute
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Courier
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Shift
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.CastStage
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Box.SoundG.Repr
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Ward.WardLaws

/-!
# Leg kernel calculation

At thickness `n` = coefficient height, the jet readings imply the
following row and column criteria on step packets at every thickness
`m ≤ n`:

* Raising cutoff kills horizontal coefficients of grade ≥ m modulo
  scalar reduction to thickness m, i.e. kills rows silent on grade m−1.
* For every column from filtration m the kernel of scalar reduction to
  thickness m contributes only the image of raising cutoff.

Thus dividing out raised cutoff will read precisely positive horizontal
graded pieces, each at thickness equal to its grade.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX

open Rect P2 SharedCat _root_.CategoryTheory CategoryTheory Limits

private theorem split_col {𝒜 : Type*} [Category* 𝒜] [Abelian 𝒜]
    {U V X Y Z : 𝒜} {f : U ⟶ V} {i : X ⟶ Y} {d : Y ⟶ Z}
    (id : ExactPair i d) (epi : Epi d)
    (p : Projective Y) (q : Projective Z) (col : Y ⟶ V)
    (fact : ∃ g, i ≫ col = g ≫ f) :
    ∃ a b, col = a ≫ f + d ≫ b := by
  obtain ⟨s,ds⟩ := Projective.factors (𝟙 Z) d
  have zd : (𝟙 _ - d ≫ s) ≫ d = 0 := by
    rw [Preadditive.sub_comp, Category.id_comp, Category.assoc, ds, Category.comp_id, sub_self]
  obtain ⟨t,ht⟩ : ∃ t, t ≫ i = 𝟙 _ - d ≫ s :=
    ⟨_,id.exact.liftFromProjective_comp _ zd⟩
  obtain ⟨g,hg⟩ := fact
  refine ⟨t ≫ g, s ≫ col, ?_⟩
  rw [Category.assoc, ← hg, ← Category.assoc, ht, Preadditive.sub_comp, Category.assoc,
    Category.id_comp, sub_add_cancel]


variable {C : Context} {W : WX C}

namespace Anchor

variable {i : W.α} {D : Backdrop C} {p : Packet} {ps qs : List (Cut W.T)} {x : W.I}
variable (Y : Primary) {m : ℕ} {a : Rect.Caps} {d : W.T}
variable (h : W.Anchor i D Y.height p ps x)

/-- Bottom to top. -/
abbrev up (_h : W.Anchor i D Y.height p ps x) (g : Glass C.R) (d) :=
  W.flexAt g ps Y x p.slab.bottom p.slab.hi d


/-- Leg cost, multiplied by m. -/
private abbrev cost (m : ℕ) :=
  m • W.bandCut h.light x p.slab.bottom_hi

open Log Common Hodge
open scoped ObjLinear

variable (l : Nat.Primes)

/-- Horizontal row. -/
abbrev line (d) (u : Module.Dual ℚ_[l] (Y.dR l)) :=
  (Γmap ((h.ward_top.jet Y l).row u)).app d

/-- Horizontal column. -/
abbrev rail (d) (v : Y.dR l) :=
  (Γmap ((h.ward_top.jet Y l).col v)).app d


variable (k : W.Anchor i D m p qs x) (le : m ≤ Y.height)

/-- Height reduction. -/
abbrev reduce (le : m ≤ Y.height) (g : Glass C.R) (d) :=
  (Γmap (QSlot.res _ _ _ (h.restr k g (.lower _ le) 1))).app d


private theorem flex_reduce (le : m ≤ Y.height) (g : Glass C.R) :
    W.flex g ps Y x p.slab.bottom p.slab.hi ≫
      QSlot.res _ _ _ (h.restr k g (.lower _ le) _) =
    QSlot.res _ _ _ (h.restr k g (.lower _ le) _) ≫
      W.flex g qs Y x p.slab.bottom p.slab.hi := by
  unfold flex evalG0
  rw [← evalG_descend g (W.flex_has Y h.light h.orderly p.slab.bottom_hi)
    (k.orderly (W.voice_ok _ _ _ k.light))
    (k.orderly (W.voice_ok _ _ _ k.light)) (h.contact k (.lower _ le))]
  apply NatTrans.ext; funext d
  rw [NatTrans.comp_app, NatTrans.comp_app, Sat.nat_app, Sat.nat_app, Sat.res_descend]


theorem up_line_zero (d) (u : Module.Dual ℚ_[l] (Y.dR l))
    (hu : ∀ v ∈ DR.fil (Hodge.base l) (Y.obj.localRep l).V (1-m), u v = 0) :
    h.up Y _ d ≫ h.line Y l d u ≫ h.reduce Y k le _ d = 0 := by
  unfold up flexAt line reduce
  rw [← NatTrans.comp_app, ← Γmap_comp,
    h.ward_top.row_res Y l k.ward_top (h.contact k (.lower _ le)) u,
    ← NatTrans.comp_app, ← Γmap_comp, ← Category.assoc, h.flex_reduce Y k le, Category.assoc]
  rw [show W.flex _ qs Y x _ _ ≫ (k.ward_top.jet Y l).row u = 0 from
    k.ward_top.cutoff_row_thick Y l p.slab.bottom_hi m k.band_restr u hu]
  simp

private theorem scalar_projective {n} (k : W.Anchor i D n p qs x) (hd : W.Deck i D p a d)
    (g : Glass C.R) : Projective ((Γ (W.stage g qs 1)).obj d) :=
  Obj.projective ((k.sound_one hd).push g).repr


variable {s : Scene} {I : Slab}

/-- Column criterion on step packets (as opposed to arbitrary plates,
    where thickness across multiple factors would matter). -/
theorem rail_split (h : W.Anchor i D Y.height (.step s I) ps x)
    (k : W.Anchor i D m (.step s I) qs x)
    (hd : W.Deck i D (.step s I) a d)
    (v : Y.dR l) (hv : v ∈ DR.fil (Hodge.base l) (Y.obj.localRep l).V (-m)) :
    ∃ f g, h.rail Y l d v = f ≫ h.up Y _ d + h.reduce Y k le _ d ≫ g := by
  let e := d - (h.cost Y m).val
  have ed : e ≤ d := sub_le_self _ (h.cost Y m).property
  have eq : e + (h.cost Y m).val = d := sub_add_cancel _ _
  have δ := h.step_exact k (.towerPlus _ l) le hd ed eq
  refine split_col δ.1 δ.2 (h.scalar_projective hd _) (k.scalar_projective hd _) _ ?_
  exact h.ward_top.cutoff_column Y l _ _ h.band_restr m v hv ed eq

end Anchor
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX
