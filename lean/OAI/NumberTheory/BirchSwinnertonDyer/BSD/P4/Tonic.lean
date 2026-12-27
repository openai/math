module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Backdrop.PitchKey
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Backdrop.Zip

/-!
# Tones for the arithmetic packets

Cell identification. Warm and slot formulas for tones.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.Rect
open _root_.CategoryTheory CategoryTheory Limits
open P3.Stars


open Log
namespace Backdrop

variable {C : Context} (D : Backdrop C) (Y : Primary)
variable {p : Packet} (hp : Here C p.face)

theorem tether_cell (A : Plate) (ha : Here C A.face) :
    D.tether Y (p := .cell A) ha (D.reference_free (.cell A)) =
      eqToIso (D.cell_evening Y A ha) := by
  have p := (D.onto_marker Y (p := .cell A) ha).epi
  apply Iso.ext
  rw [← cancel_epi (D.marker Y (p := .cell A) ha), D.marker_tether]
  exact (D.marker_cast Y ha).symm

variable {l : Nat.Primes} {j : ℕ} {u : Module.Dual ℚ_[l] (Y.dR l)}


@[reassoc]
theorem marker_tone_low (pos : 0 < j) (le : j ≤ Y.height) (hu : Y.Silent l (j-1) u) :
    (fwd C l).map (D.marker Y hp) ≫ D.tone Y hp l j u =
      D.anthem Y p l u ≫ (fwd C l).map (D.trickle Y p le) := by
  rw [tone, ← Category.assoc, Proj.Hom.toFinite, ← Functor.map_comp, marker_tether]
  exact D.shot_row Y hp (D.reference_free p) pos le hu

@[reassoc]
theorem marker_tone (pos : 0 < j) (hu : Y.Silent l (j-1) u) :
    (fwd C l).map (D.marker Y hp) ≫ D.tone Y hp l j u =
      flick Y (le_refl D) (n := j) (.refl p) l u := by
  rw [flick]
  split
  next le => exact D.marker_tone_low Y hp pos le hu
  next lt => rw [tone_high _ _ _ _ (not_le.mp lt), comp_zero]

@[reassoc]
theorem see_tone {s} (hs : Here C s.face) (I : Slab)
    {c a} (ha : (D.wide Y s c).High a)
    (pos : 0 < j) (hu : Y.Silent l (j-1) u) :
    (fwd C l).map (D.see Y s I c ha) ≫ D.tone Y (p := .step s I) hs l j u =
      (fwd C l).map (D.spark Y hs I c a) ≫
        flick Y (le_refl D) (n := j) (.refl (.step s I)) l u := by
  rw [← D.spark_marker Y hs, Functor.map_comp, Category.assoc, marker_tone _ _ _ pos hu]

end Backdrop
end BSD.P4.Rect

namespace BSD.P4.WX
open _root_.CategoryTheory CategoryTheory P2 SharedCat Rect Log
open scoped ObjLinear

variable {C : Context} {W : WX C} {i : W.α} {l : Nat.Primes}

theorem Box.SeesG.send_scale
    {x y : W.Box} {X Y : Dress C}
    (h : x.SeesG (.towerPlus _ l) i X)
    (k : y.SeesG (.towerPlus _ l) i Y)
    (z : ℚ_[l]) (f) :
    h.send k (z • f) = z • h.send k f := by
  unfold send
  rw [Functor.map_smul, RepBy.send_smul]


namespace Anchor

variable {D : Backdrop C} {p : Packet} {ps qs : List (Cut W.T)} {d : W.T} {x y : W.I}

private theorem send_thin {m j} (le : j ≤ m)
    (h : W.Anchor i D m p ps x) (hd : W.Deck i D p 0 d)
    (k : W.Anchor i D j p qs y) (e : d ≤ k.base) (l : Nat.Primes) :
    (h.pocket (.towerPlus _ l) hd).send (k.baseFloor _ k.base_stamp)
        (Gspan (k.orderly.drop _ (h.contact k (.lower p le)) W.one_ok) e) =
      ((D.pocket m p 1 0).res (D.baseFloor j p)).finite l := by
  let t := Spanway.lower p le
  let g := Glass.towerPlus C.R l
  have eq := (h.sends k g t e 1).hom_eq_res (h.restr k g t 1)
  refine (congrArg _ eq.symm).trans ?_
  exact (h.pocket (.clear _) hd).send_push_of_works (k.baseFloor _ k.base_stamp)
    (by rw [Backdrop.pocket_zero]; exact Backdrop.works_floor t le_rfl k.here _) g
    (h.sends k _ t e 1) _

variable (Y : Primary) {c : ℝ} (w : W.Ward ps x c)
variable {j : ℕ} {u : Module.Dual ℚ_[l] (Y.dR l)}

private theorem col_nozzle (v : Y.dR l) (h : W.Anchor i D Y.height p ps x)
    (hd : W.Deck i D p 0 d) (hc : p.slab.hi ≤ c)
    (pos : 0 < j) (le : j ≤ Y.height) (hu : Y.Silent l (j-1) u) :
    (h.pocket (.towerPlus _ l) hd).send (h.cuff _ hd Y c)
        ((Γmap ((w.jet Y l).col v)).app d) ≫
      (fwd C l).map (D.nozzle Y p c 0) ≫ D.tone Y h.here l j u =
    u v • ((D.pocket Y.height p 1 0).res (D.baseFloor j p)).finite l := by
  obtain ⟨qs,y,k⟩ := h.covers.anchor (p := p) j
  have e : d ≤ k.base := k.stamp_mono (by rw [k.base_stamp,(W.deck_zero ..).mp hd])
  erw [D.nozzle_def Y h.here, Functor.map_comp, Category.assoc, Backdrop.marker_tone_low _ _ _ pos le hu,
    Backdrop.trickle,h.read_plumb Y l k le_rfl (.lower p le) hd le_rfl e hc u]
  erw [← Box.SeesG.send_comp,before_Gspan, Ward.endRow_of_src _ _ _ _ w,
    ← Category.assoc,(w.jet Y l).col_row,Linear.smul_comp,Category.id_comp]
  erw [Gspan,Γmap_smul,NatTrans.app_smul,Linear.smul_comp, Box.SeesG.send_scale]
  exact congrArg _ (h.send_thin le hd k e l)


end Anchor

end BSD.P4.WX

namespace BSD.P4.Rect.Backdrop

open _root_.CategoryTheory CategoryTheory P2 SharedCat Log
open scoped ObjLinear

variable {C : Context} (D : Backdrop C) (Y : Primary) {p : Packet} (hp : Here C p.face)

theorem nozzle_column {c} (hc : p.slab.hi ≤ c) {l : Nat.Primes} (v : Y.dR l)
    {W : WX C} [Subsingleton W.α] {i : W.α} {ps : List (Cut W.T)} {d : W.T} {x : W.I}
    (place : W.k i x = p.root) (w : W.Ward ps x c)
    (s : ((W.shelf ps 1).box d).SeesG (.towerPlus _ l) i (D.pocket Y.height p 1 0))
    (t : ((W.shelf ps (W.voice Y x c)).box d).SeesG (.towerPlus _ l) i (D.cuff Y p c 0))
    {j : ℕ} (pos : 0 < j) (le : j ≤ Y.height) {u} (hu : Y.Silent l (j-1) u) :
    s.send t ((Γmap ((w.jet Y l).col v)).app d) ≫
      (D.nozzle Y p c 0).toFinite l ≫ D.tone Y hp l j u =
    u v • ((D.pocket Y.height p 1 0).res (D.baseFloor j p)).finite l := by
  have h : W.Anchor i D Y.height p ps x :=
    ⟨⟨inferInstance,s.subset⟩,congrArg TCell.ps s.addr,place⟩
  exact h.col_nozzle Y w v (congrArg TCell.d s.addr) hc pos le hu

end BSD.P4.Rect.Backdrop

end OAI.NumberTheory.BirchSwinnertonDyer
