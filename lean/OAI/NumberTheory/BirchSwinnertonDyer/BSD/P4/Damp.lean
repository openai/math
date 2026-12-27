module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Gimbal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Ratios
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Primary.FlagFrame

/-!
# Kernel identification for step markers

Finite-place rows of all positive grades, silent on the preceding
flag level and landing in the scalar slot reduced to the tested
thickness, detect exactly the residue. This descends the local
calculation of Ratios at the slot, using split surjectivity of the
physical projection (step nozzle).
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
open _root_.CategoryTheory CategoryTheory Limits Log Rect

variable {C : Context}

namespace Rect.Backdrop

open Common Hodge

variable (D : Backdrop C) (Y : Primary)

abbrev trickle (p : Packet) {m} (le : m ≤ Y.height) :=
  plumb (le_refl D) (.lower p le)


@[expose]
def Muffled (p : Packet) (l : Nat.Primes)
    {T} (f : T ⟶ (fwd C l).obj (D.warm Y p)) : Prop :=
  ∀ m, 0 < m → ∀ (le : m ≤ Y.height)
    (u : Module.Dual ℚ_[l] (Y.dR l))
    (_ : Y.Silent l (m-1) u),
  f ≫ D.anthem Y p l u ≫ (fwd C l).map (D.trickle Y p le) = 0

end Rect.Backdrop

private structure SplitKernel {𝒜 : Type*} [Category* 𝒜] [Preadditive 𝒜]
    {U V X : 𝒜} (f : U ⟶ V) (g : V ⟶ X) : Prop where
  zero : f ≫ g = 0
  total : ∃ i j, g ≫ i + j ≫ f = 𝟙 _


namespace SplitKernel

variable {𝒜 : Type*} [Category* 𝒜] [Preadditive 𝒜]
variable {U V X : 𝒜} {f : U ⟶ V} {g : V ⟶ X}

private theorem of_iso {V' : 𝒜} {f' : U ⟶ V'} {g' : V' ⟶ X}
    (h : SplitKernel f g) (e : V' ⟶ V) [IsIso e]
    (ef : f' ≫ e = f) (ge : e ≫ g = g') :
    SplitKernel f' g' := by
  subst f; subst g'
  obtain ⟨i,j,v⟩ := h.total
  refine ⟨(Category.assoc ..).symm.trans h.zero, i ≫ inv e, e ≫ j, ?_⟩
  rw [← cancel_mono e, Preadditive.add_comp, Category.assoc, Category.assoc, Category.assoc,
    IsIso.inv_hom_id, Category.comp_id, Category.assoc, Category.assoc,
    ← Preadditive.comp_add, v, Category.comp_id, Category.id_comp]

private theorem of_half {R : Type} [Ring R] {S : Subring R} {A B D : Raw R}
    {a : A ⟶ B} {b : B ⟶ D} (h : Half S a b) (F : Raw R ⥤ 𝒜) [F.Additive] :
    SplitKernel (F.map a) (F.map b) := by
  obtain ⟨i,j,_,v,_⟩ := h.split
  refine ⟨?_, F.map i, F.map j, ?_⟩
  · rw [← F.map_comp, h.zero, F.map_zero]
  rw [← F.map_comp, ← F.map_comp, ← F.map_add, v, F.map_id]

private theorem killed (h : SplitKernel f g) {A B : 𝒜}
    {x : A ⟶ V} {y : V ⟶ B} (xg : x ≫ g = 0) (fy : f ≫ y = 0) :
    x ≫ y = 0 := by
  obtain ⟨i,j,v⟩ := h.total
  rw [← Category.id_comp y, ← v, Preadditive.add_comp, Category.assoc j, fy, comp_zero, add_zero,
    Category.assoc, ← Category.assoc x, xg, zero_comp]

private theorem kills_col (h : SplitKernel f g) {A B D : 𝒜} {x : A ⟶ B} {r : B ⟶ D}
    {y : B ⟶ V} (split : ∃ i j, y = i ≫ f + r ≫ j)
    (xr : x ≫ r = 0) : x ≫ y ≫ g = 0 := by
  obtain ⟨i,j,rfl⟩ := split
  rw [Preadditive.add_comp, Category.assoc, h.zero, comp_zero, zero_add, Category.assoc r,
    ← Category.assoc, xr, zero_comp]

end SplitKernel

namespace WX

open P2 SharedCat
open scoped ObjLinear

variable {W : WX C} {i : W.α}

namespace Box.SeesG

variable {x y : W.Box} {A B : Dress C} {g : Glass C.R}

private theorem cast_plus (hx : x.SeesG g i A) (hy : y.SeesG g i B) (u v : x.secG g ⟶ y.secG g) :
    hx.send hy (u + v) = hx.send hy u + hx.send hy v := by
  simp only [send,Functor.map_add,RepBy.send_add]


private theorem cast_sum (hx : x.SeesG g i A) (hy : y.SeesG g i B)
    {ι : Type} [Fintype ι] (f : ι → (x.secG g ⟶ y.secG g)) :
    hx.send hy (∑ j, f j) = ∑ j, hx.send hy (f j) :=
  map_sum (AddMonoidHom.mk' (hx.send hy) (cast_plus hx hy)) f Finset.univ

end Box.SeesG

namespace Anchor

variable {x : W.I} {ps qs : List (Cut W.T)}
variable {D : Backdrop C} {s : Scene} {I : Slab}
variable (Y : Primary) (h : W.Anchor i D Y.height (.step s I) ps x)
variable (l : Nat.Primes)

local notation "ℊ" => Glass.towerPlus C.R l
local notation "o" => Packet.step s I

private abbrev rise : (fwd C l).obj (D.uq Y o I.bottom 0) ⟶ (fwd C l).obj (D.warm Y o) :=
  (h.cuff ℊ (h.deck 0) Y I.bottom).send (h.hot ℊ h.base_stamp Y) (h.up Y _ _)

private abbrev rung (v : Y.dR l) :
    (fwd C l).obj (D.ground Y.height o) ⟶ (fwd C l).obj (D.warm Y o) :=
  (h.baseFloor ℊ h.base_stamp).send (h.hot ℊ h.base_stamp Y) (h.rail Y l _ v)


private theorem fwd_rise :
    h.rise Y l ≫ (fwd C l).map (D.preheat Y o 0) =
      (fwd C l).map (D.ratchet Y h.here 0 I.bottom_hi) := by
  rw [h.fwd_preheat Y l (h.deck 0) le_rfl, h.fwd_ratchet Y l (h.deck 0)]
  erw [rise, ← Box.SeesG.send_comp]
  erw [(Γ _).map_id, Category.comp_id]
  rfl


private theorem kernel_rise :
    SplitKernel (h.rise Y l) ((fwd C l).map (D.marker Y h.here)) := by
  have := (D.iso_preheat Y h.here le_rfl).iso
  exact (SplitKernel.of_half (D.nozzle_half Y h.here I le_rfl 0) (fwd C l)).of_iso _
    (h.fwd_rise Y l)
    ((Functor.map_comp ..).symm.trans (congrArg _ (D.preheat_nozzle Y h.here le_rfl)))


variable {m : ℕ}

private theorem fwd_trickle (le : m ≤ Y.height) (k : W.Anchor i D m (.step s I) qs x) :
    (fwd C l).map (D.trickle Y o le) =
      (h.baseFloor ℊ h.base_stamp).send (k.baseFloor ℊ h.base_stamp) (h.reduce Y k le _ _) := by
  have z := h.send_baseFloor k ℊ (.lower _ le) le_rfl le_rfl h.base_stamp h.base_stamp
  rw [Box.SendsG.hom_eq_res_same] at z
  exact z.symm


private theorem fwd_line (u) :
    D.anthem Y o l u = (h.hot ℊ h.base_stamp Y).send (h.baseFloor ℊ h.base_stamp) (h.line Y l _ u) :=
  (h.send_anthem Y h.base_stamp l u).symm

include h in
private theorem muffled {T} (f : T ⟶ (fwd C l).obj (D.warm Y o))
    (z : f ≫ (fwd C l).map (D.marker Y h.here) = 0) :
    D.Muffled Y o l f := by
  intro m pos le u hu
  apply (h.kernel_rise Y l).killed z
  obtain ⟨qs,y,k⟩ := h.covers.anchor (p := o) m
  obtain rfl := h.root_eq k
  erw [h.fwd_trickle Y l le k, h.fwd_line Y l, rise,
    ← Box.SeesG.send_comp, ← Box.SeesG.send_comp]
  unfold Primary.Silent Primary.flag at hu
  rw [show -((m-1 : ℕ) : ℤ) = 1-m from by omega] at hu
  exact (congrArg _ (h.up_line_zero Y l k le _ u hu)).trans (Box.SeesG.send_zero ..)


open Common Hodge

private theorem rung_split (le : m ≤ Y.height) (v : Y.dR l)
    (hv : v ∈ DR.fil (Hodge.base l) (Y.obj.localRep l).V (-m)) :
    ∃ a b, h.rung Y l v = a ≫ h.rise Y l + (fwd C l).map (D.trickle Y o le) ≫ b := by
  obtain ⟨qs,y,k⟩ := h.covers.anchor (p := o) m
  obtain rfl := h.root_eq k
  obtain ⟨a,b,e⟩ := h.rail_split Y l le k (h.deck 0) v hv
  refine ⟨(h.baseFloor ℊ h.base_stamp).send (h.cuff ℊ (h.deck 0) Y I.bottom) a,
    (k.baseFloor ℊ h.base_stamp).send (h.hot ℊ h.base_stamp Y) b, ?_⟩
  erw [rung, rise, h.fwd_trickle Y l le k, e, Box.SeesG.cast_plus,
    ← Box.SeesG.send_comp, ← Box.SeesG.send_comp]


private theorem rail_total {ι : Type} [Fintype ι]
    (b : Module.Basis ι ℚ_[l] (Y.dR l)) (d) :
    ∑ j, h.line Y l d (b.coord j) ≫ h.rail Y l d (b j) = 𝟙 _ := by
  have z := congrArg (fun f => (sections ..).map (NatTrans.app f d)) ((h.ward_top.jet Y l).total b)
  simp only [NatTrans.app_sum,NatTrans.comp_app,NatTrans.id_app,
    Functor.map_sum,Functor.map_comp] at z
  exact z.trans (CategoryTheory.Functor.map_id ..)


private theorem rung_total {ι : Type} [Fintype ι]
    (b : Module.Basis ι ℚ_[l] (Y.dR l)) :
    ∑ j, D.anthem Y o l (b.coord j) ≫ h.rung Y l (b j) = 𝟙 _ := by
  have e := congrArg ((h.hot ℊ h.base_stamp Y).send (h.hot ℊ h.base_stamp Y))
    (h.rail_total Y l b h.base)
  rw [Box.SeesG.cast_sum, Box.SeesG.send_id] at e
  exact (Finset.sum_congr rfl (fun j _ => by
    erw [h.fwd_line Y l,rung, ← Box.SeesG.send_comp])).trans e


private theorem quiet {T} (f : T ⟶ (fwd C l).obj (D.warm Y o))
    (z : D.Muffled Y o l f) :
    f ≫ (fwd C l).map (D.marker Y h.here) = 0 := by
  obtain ⟨ι,i,b,flag⟩ := Y.flag_basis l
  erw [← Category.comp_id f, ← h.rung_total Y l b, Preadditive.comp_sum, Preadditive.sum_comp]
  refine Finset.sum_eq_zero fun j _ => ?_
  obtain ⟨m, le, hv, hu⟩ := flag j
  rw [← Category.assoc f, Category.assoc (_ ≫ _)]
  apply (h.kernel_rise Y l).kills_col (h.rung_split Y l le _ hv)
  rcases Nat.eq_zero_or_pos m with rfl|pos
  · exact ((fwd C l).map_isZero (D.ground_zero h.here)).eq_of_tgt ..
  rw [Category.assoc]
  exact z m pos le _ (hu pos)

end Anchor
end WX

namespace Rect.Backdrop


open Common Hodge

theorem marker_step_kernel (D : Backdrop C) (Y : Primary)
    {s : Scene} (hs : Here C s.face) (I : Slab) (l : Nat.Primes)
    {T} (f : T ⟶ (fwd C l).obj (D.warm Y (.step s I))) :
    f ≫ (fwd C l).map (D.marker Y (p := .step s I) hs) = 0 ↔
      D.Muffled Y (.step s I) l f := by
  obtain ⟨_,_,_,_,_,h⟩ := D.exists_anchor (p := .step s I) Y.height hs
  exact ⟨h.muffled Y l f, h.quiet Y l f⟩

end Rect.Backdrop
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
