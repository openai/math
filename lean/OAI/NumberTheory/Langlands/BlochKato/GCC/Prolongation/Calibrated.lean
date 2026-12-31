module

public import OAI.NumberTheory.Langlands.LocalWDAPI
public import OAI.NumberTheory.Langlands.BlochKato.GCC.Original
public import OAI.NumberTheory.Langlands.BlochKato.GCC.Prolongation.Raw
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import OAI.NumberTheory.Langlands.RootsBasic
import OAI.NumberTheory.Langlands.TateBasic
import OAI.NumberTheory.Langlands.BlochKato.GCC.LieWindow
import OAI.NumberTheory.Langlands.BlochKato.GCC.Prolongation.Component
import OAI.NumberTheory.Langlands.BlochKato.GCC.Prolongation.Diagonal
import OAI.NumberTheory.Langlands.BlochKato.GCC.Prolongation.Ordinary
import OAI.NumberTheory.Langlands.BlochKato.GCC.Prolongation.Project
import OAI.NumberTheory.Langlands.BlochKato.GCC.Prolongation.Square
import OAI.NumberTheory.Langlands.BlochKato.GCC.Prolongation.Tabs
import OAI.NumberTheory.Langlands.LocalWeil.MapDegree

/-!
# Raw calibration away from the coefficient prime
-/

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.BlochKato.GCC.Prolongation

open Langlands

/-! ### From compatible pairs to the raw character identity -/

section
open Langlands.WeilDegree _root_.NumberField

open Function Langlands.FRep
open Module Module.End

variable [PeriodRings] {p : ℕ} [Fact p.Prime] {ι : QpBar p ≃+* ℂ} [LocalWDData] [LocalWDTheory]
    {W : Type} [Group W] [TopologicalSpace W] [GalCompact W] {D : Wall ι W}
    {v : FinPlace ℚ} {l : ClosureHom ℚ v.Comp}
    {L : Source v →ₜ* W}

lemma raw_phase
    (full : Full D.label) (h : Compatible ι D.label (.id W) l L)
    {F : Type} [Field F] [NumberField F] {e : ClosureHom ℚ F} (s : Extension l e)
    {g : LocalWeil s.u.Comp} {z : KF W e}
    (hp : s.u.p.val ≠ p) (hg : deg g ≠ 0)
    (hz : (z : W) = L (s.map (g,1)))
    {X : FRep (QpBar p) (AbsGal F)} (hX : X.Geometric) (hs : X.Simple) :
    ((X.map ι.toRingHom).roots (sigmaAt s.loc g)).map phase =
      (D.label.row e X).roots z := by
  rw [raw_roots ι hX s.loc_base hp hg]
  exact (h.all_plays s hX hs).roots (full.simple e hX hs).1 hz

variable [GeoAPI] (full : Full D.label) (h : Compatible ι D.label (.id W) l L)
include full h

lemma tuple_tate (res : Restored D)
    {w : Window ι} {g : LocalWeil v.Comp} (hp : v.p.val ≠ p) (hg : deg g ≠ 0)
    {x : w.Room} (hx : Tuple w l g x)
    {i : w.I} (hi : Cyclo (w.x i)) :
    x i = 1 := by
  let X := tateLine ℚ p 1
  let e := ClosureHom.id ℚ
  let Y := D.label.row e X
  let z : KF W e := ⟨L (g,1),(mem_KF ..).mpr ⟨_,ClosureHom.id_galMap_apply _⟩⟩
  have a : ((w.x i).val.roots (projection l (g,1))).map phase = Y.roots z := by
    rw [Iso.roots hi]
    exact raw_phase full h (Extension.self l) hp hg
      (congrArg L (Extension.self_map l (g,1)).symm)
      (eligible_tate 1).1 (simple_of_dim_one (dim_tateLine ..))
  have one : Y.ρ z = 1 := by
    obtain ⟨_,_,_,_,_,f,_,_,a,_,r,_⟩ := res
    change (D.label.row e X).ρ z = 1
    rw [D.label_row _ (eligible_tate 1)]
    change (D.see e (gold ι) z).val = 1
    rw [D.see_self,← a,(r (f z)).mp ⟨_,rfl⟩ _ gold_cyclo]
    rfl
  have hz : Y.roots z = Y.roots 1 := by rw [roots,roots,charpoly,charpoly,map_one,one]
  rw [hz,roots_one_group] at a
  obtain ⟨J,_,B,r,br⟩ := hx i
  refine Units.ext (B.ext fun j => ?_)
  have he : (r j).val ∈ (w.x i).val.roots (projection l (g,1)) := by
    rw [roots,charpoly, Polynomial.mem_roots (LinearMap.charpoly_monic _).ne_zero,
      ← hasEigenvalue_iff_isRoot_charpoly,hasEigenvalue_iff]
    intro hb
    exact B.ne_zero j ((show B j ∈ (⊥ : Submodule ℂ _) from by
      rw [← hb]; exact mem_eigenspace_iff.mpr (br j).1))
  have ho : phase (r j).val = 1 :=
    (Multiset.mem_replicate.mp (a ▸ Multiset.mem_map.mpr ⟨_,he,rfl⟩)).2
  rw [(br j).2]
  unfold phase at ho
  rw [ho,one_smul]
  rfl


omit [PeriodRings] [GeoAPI] [LocalWDData] [LocalWDTheory] full h in
private lemma trace_roots {B : Type} [Group B] {Y : FRep ℂ B}
    {b : B} {y : (End ℂ Y)ˣ}
    (hy : Angular (Y.ρ.asGroupHom b) y) :
    LinearMap.trace ℂ _ y.val = ((Y.roots b).map phase).sum :=
  (angular_trace hy).trans (by
    have e : Y.roots b = (Y.ρ.asGroupHom b).val.charpoly.roots := by
      rw [roots,charpoly]; rfl
    rw [e])

open scoped RoomTopology
variable [LAG.CompactAPI] [IndGeomAPI]

/-- Taking the raw angle on the defining list, we can conjugate
it into the compact in a way that matches one additional trace
on the field tab (at the same prolongation). -/
theorem calibrate_one
    (res : Restored D)
    {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
    [_root_.OAI.NumberTheory.Langlands.GlobalLanglandsGroup.HasLoc K] (act : Actuation K ι)
    {w : Window ι} {i : w.I} (hi : Cyclo (w.x i))
    {g : LocalWeil v.Comp} (hp : v.p.val ≠ p) (hg : deg g ≠ 0)
    {x : w.Room} (hx : Tuple w l g x)
    {F : Type} [Field F] [NumberField F] {e : ClosureHom ℚ F} {k : KF W e}
    (hk : (k : W) = L (g,1))
    {X : FRep (QpBar p) (AbsGal F)} (hX : X.Geometric) (hs : X.Simple) :
    ∃ z ∈ Window.cx ((D.toDisplay.pack w).comp (KF.subtype W e)).range,
    ∃ a : KF W e, D.toDisplay.pack w a = z * x * z⁻¹ ∧
      (D.label.row e X).char a = (D.label.row e X).char k := by
  obtain ⟨s⟩ := exists_extension K l e
  have hker (u) (hu : ContinuousMonoidHom.id W u = 1) : u ∈ KF W e :=
    (show u = 1 from hu).symm ▸ (KF W e).one_mem
  obtain ⟨t',ht'⟩ := (h.lands surjective_id hker s _).mp ⟨k,hk⟩
  let t := t'.1
  have ht : LocalWeil.map s.g s.continuous t = g := congrArg Prod.fst ht'
  have htg : deg t ≠ 0 := by
    intro he
    apply hg
    rw [← ht,LocalWeil.deg_map,he,mul_zero]
  have hk' : (k : W) = L (s.map (t,1)) :=
    hk.trans (congrArg L (Prod.ext ht.symm rfl))
  have hp' : s.u.p.val ≠ p := by
    have he : resChar s.u.Comp = resChar v.Comp := by
      rw [resChar_eq_iff, ← map_natCast s.g.base,
        (s.g.base.isometry_of_continuous_local s.continuous).norm_map_of_map_zero (map_zero _),
        ← resChar_eq_iff]
    rw [← s.u.resChar_comp, he, v.resChar_comp]
    exact hp
  have hc : projection l (g,1) = e.galMap (sigmaAt s.loc t) := by
    change l.galMap (LocalWeil.toGalois _ g) = _
    rw [← ht, LocalWeil.toGalois_map, ← ClosureHom.comp_galMap_apply,
      s.square, ClosureHom.comp_galMap_apply]
    rfl
  let T := slot ι X (.of_simple hX hs)
  obtain ⟨y,hy⟩ := slot_angular e act s.loc_base hp' htg T
  obtain ⟨z,hz,a,ha,tr⟩ := res.raw e hi (sigmaAt s.loc t)
    (by rw [← hc]; exact hx) (tuple_tate full h res hp hg hx hi) T hy
  refine ⟨z,hz,a,ha,?_⟩
  calc
    _ = LinearMap.trace ℂ _ (D.see e T a).val := by
      rw [D.label_row _ (.of_simple hX hs)]
      rfl
    _ = (((X.map ι.toRingHom).roots (sigmaAt s.loc t)).map phase).sum :=
      tr.trans (trace_roots hy)
    _ = _ := by rw [raw_phase full h s hp' htg hk' hX hs, sum_roots]

end

/-! ### The cyclic open subgroup and its complexification -/

section
open Langlands.WeilDegree _root_.NumberField

open _root_.Topology _root_.Subgroup

section
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (k : G)
local notation "U" => connectedComponentOfOne G

/-- The cyclic open subgroup above k. -/
def band : Subgroup G := zpowers k ⊔ U

lemma band_mem : k ∈ band k :=
  (show zpowers k ≤ band k from le_sup_left) (mem_zpowers k)

private lemma band_split {x} (hx : x ∈ band k) :
    ∃ i : ℤ, (k^i)⁻¹ * x ∈ U := by
  have : (U).Normal := normal_component
  obtain ⟨_,⟨i,rfl⟩,u,hu,rfl⟩ := mem_sup_of_normal_right.mp hx
  exact ⟨i,by simpa⟩

end

section
variable {G : Type} [Group G] [TopologicalSpace G] [IsCompactLie G]

lemma band_open (k : G) : IsOpen (band k : Set G) :=
  (band k).isOpen_of_mem_nhds (Filter.mem_of_superset
    (component_isOpen.mem_nhds (mem_connectedComponent ..))
    (show connectedComponentOfOne G ≤ band k from le_sup_right))

private lemma band_compact (k : G) : IsCompact (band k : Set G) :=
  ((band k).isClosed_of_isOpen (band_open k)).isCompact
end

open Window Langlands.LAG
open scoped RoomTopology

variable [PeriodRings] {p : ℕ} [Fact p.Prime] {ι : QpBar p ≃+* ℂ}
    {w : Window ι} {H : Subgroup w.Room} [IsCompactLie H]

abbrev rim (k : H) := (band k).map H.subtype

private lemma rim_compact (k : H) : IsCompact (rim k : Set w.Room) :=
  (band_compact k).image continuous_subtype_val

/-- The same splitting for the complexification. -/
private lemma cx_split (k : H) {z} (hz : z ∈ cx (rim k)) :
    ∃ i : ℤ, (k.val^i)⁻¹ * z ∈ cxZero w H := by
  obtain ⟨s,hs⟩ := (band_compact k).elim_finite_subcover
    (fun i : ℤ => {x | (k^i)⁻¹ * x ∈ connectedComponentOfOne H})
    (fun _ => component_isOpen.preimage (continuous_const.mul continuous_id))
    (fun _ hx => Set.mem_iUnion.mpr (band_split k hx))
  let Z (i : s) := {z : w.Room | (k.val^i.val)⁻¹ * z ∈ cxZero w H}
  have hc : ZClosed ℂ (⋃ i, Z i) :=
    zClosed_iUnion fun i => (cx_closed _).preimage (regular_const.mul regular_id)
  have : z ∈ ⋃ i, Z i := by
    apply zClosure_minimal _ hc hz
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨i,hi,hu⟩ := Set.mem_iUnion₂.mp (hs hx)
    exact Set.mem_iUnion.mpr ⟨⟨i,hi⟩,le_cx _ ⟨_,hu,rfl⟩⟩
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp this
  exact ⟨i,hi⟩

variable [CompactAPI]

private lemma via_rim (k y : H)
    {z} (hz : z ∈ cx (rim k)) (hy : z * k * z⁻¹ = y) :
    ConnectedConj y k := by
  have hk : k.val ∈ rim k := ⟨_,band_mem k,rfl⟩
  have hm : z * k * z⁻¹ ∈ rim k := by
    have c : IsCompact (H : Set w.Room) := isCompact_iff_compactSpace.mpr inferInstance
    have le : rim k ≤ H ⊓ cx (rim k) := le_inf (map_subtype_le _) (le_cx _)
    exact saturated le (rim_compact k)
      (c.inter_right (cx_closed _).isClosed) inf_le_right
      ⟨by rw [hy]; exact y.prop, mul_mem (mul_mem hz (le_cx _ hk)) ((cx (rim k)).inv_mem hz)⟩
  obtain ⟨_,⟨u,hu,rfl⟩,he⟩ := cx_controls (rim_compact k) hk hz hm
  have e : u * k * u⁻¹ = y := Subtype.ext (he.trans hy)
  obtain ⟨i,hi⟩ := band_split k (inv_mem hu)
  exact ⟨_,hi,by rw [← e]; group⟩


/-- Once we can fit x to k by a conjugator in the complexified
cyclic band, fitting x by the connected complexification is
equivalent to connected compact conjugacy with k. -/
theorem rotation_iff (k : H) {x : w.Room}
    (h : ∃ z ∈ cx (rim k), z * x * z⁻¹ = k) (y : H) :
    (∃ z ∈ cxZero w H, z * x * z⁻¹ = y) ↔ ConnectedConj y k := by
  obtain ⟨z,hz,he⟩ := h
  constructor
  · rintro ⟨u,hu,hy⟩
    have le : cxZero w H ≤ cx (rim k) :=
      zClosure_mono (show (connectedComponentOfOne H).map H.subtype ≤ rim k
        from map_mono le_sup_right)
    refine via_rim k y (mul_mem (le hu) (inv_mem hz)) ?_
    rw [← hy,← he]
    group
  · intro a
    obtain ⟨u,hu,rfl⟩ := a.symm
    obtain ⟨i,hi⟩ := cx_split k hz
    refine ⟨u.val * _, mul_mem (le_cx _ ⟨_,hu,rfl⟩) hi, ?_⟩
    change _ = u.val * k.val * u.val⁻¹
    calc
      _ = u.val * (k.val^i)⁻¹ * (z*x*z⁻¹) * k.val^i * u.val⁻¹ := by group
      _ = _ := by rw [he]; group

end

/-! ### Calibrate on the cyclic band and rotate -/

section
open Langlands.WeilDegree _root_.NumberField

open Function Langlands.LAG
open scoped RoomTopology

variable [PeriodRings] {p : ℕ} [Fact p.Prime] {ι : QpBar p ≃+* ℂ}
    {W : Type} [Group W] [TopologicalSpace W] [GalCompact W] {D : Wall ι W}
    {F : Type} [Field F] [NumberField F] {e : ClosureHom ℚ F}
    {w : Window ι}

private lemma char_conj {r : W →ₜ* w.Room} {Y : FRep ℂ (KF W e)}
    (hf : Factors r Y) (a b u : KF W e)
    (h : r u * r a * (r u)⁻¹ = r b) :
    Y.char a = Y.char b := by
  let t := u * a * u⁻¹
  have hρ : Y.ρ t = Y.ρ b := by
    have he := hf (t * b⁻¹) (by simp [t,h])
    rw [← one_mul (Y.ρ b),← he,← map_mul,inv_mul_cancel_right]
  rw [FRep.char,FRep.char,← hρ]
  dsimp only [t]
  rw [map_mul,map_mul Y.ρ,LinearMap.trace_mul_cycle, ← map_mul, inv_mul_cancel, map_one, one_mul]

variable [LocalWDData] [LocalWDTheory] [GeoAPI] [IndGeomAPI] [CompactAPI]
    {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K] [_root_.OAI.NumberTheory.Langlands.GlobalLanglandsGroup.HasLoc K]
    {v : FinPlace ℚ} {l : ClosureHom ℚ v.Comp} {g : LocalWeil v.Comp}
    {L : Source v →ₜ* W}
    {i : w.I} {x : w.Room}
    (res : Restored D) (full : Full D.label)
    (act : Actuation K ι)
    (h : Compatible ι D.label (.id W) l L)
    (hp : v.p.val ≠ p) (hg : deg g ≠ 0)
    (hi : Cyclo (w.x i)) (hx : Tuple w l g x)
include res full act h hp hg hi hx

private lemma fit_tab {k : KF W e}
    (hk : (k : W) = L (g,1)) :
    ∃ z ∈ Window.cx ((D.toDisplay.pack w).comp (KF.subtype W e)).range,
      z * x * z⁻¹ = D.toDisplay.pack w k := by
  obtain ⟨z,hz,a,ha,-⟩ := calibrate_one full h res act hi hp hg hx hk
    eligible_one.1 FRep.simple_one
  let r := D.toDisplay.pack w
  let b := r.comp (KF.subtype W e)
  let q := b.codRestrict b.range fun u => ⟨u,rfl⟩
  have hq : Surjective q := by
    rintro ⟨_,u,rfl⟩; exact ⟨u,rfl⟩
  have c : IsCompact (b.range : Set w.Room) := isCompact_range b.continuous
  have : CompactSpace b.range := isCompact_iff_compactSpace.mp c
  have conj : IsConj (q a) (q k) := by
    refine row_test r full q hq (fun _ he => Subtype.ext he) a k ?_
    intro X hX hs hf
    obtain ⟨t,ht,d,hd,tr⟩ := calibrate_one full h res act hi hp hg hx hk hX hs
    have he : (t*z⁻¹) * r a * (t*z⁻¹)⁻¹ = r d := by
      rw [ha,hd]; group
    obtain ⟨_,⟨u,rfl⟩,hu⟩ := Window.cx_controls c ⟨a,rfl⟩
      (mul_mem ht (inv_mem hz)) ⟨d,he.symm⟩
    exact (char_conj hf a d u (hu.trans he)).trans tr
  obtain ⟨u,hu⟩ := isConj_iff.mp conj
  refine ⟨u.val * z, mul_mem (Window.le_cx _ u.prop) hz, ?_⟩
  have he : u.val * r a * u.val⁻¹ = r k := congrArg Subtype.val hu
  rw [← he,ha]
  group


/-- Raw angles calibrate in the connected complexification. -/
theorem rotates_iff [ComponentArtin W] (y : Image w D) :
    Rotates w D x y ↔ ConnectedConj y (levelMap w D (L (g,1))) := by
  let q := levelMap w D
  let k := q (L (g,1))
  have : IsCompactLie (Image w D) := D.toDisplay.packLie w
  obtain ⟨F,_,_,e,he⟩ := exists_field_kf
    ((band k).comap q.toMonoidHom) ((band_open k).preimage q.continuous)
  have key (a : W) : a ∈ KF W e ↔ q a ∈ band k := by
    change a ∈ (KF W e).toSubgroup ↔ _
    rw [he]; rfl
  let u : KF W e := ⟨_,(key _).mpr (band_mem k)⟩
  obtain ⟨z,hz,hu⟩ := fit_tab (k := u) res full act h hp hg hi hx rfl
  have le : ((D.toDisplay.pack w).comp (KF.subtype W e)).range ≤ rim k := by
    rintro _ ⟨a,rfl⟩
    exact ⟨q a,(key _).mp a.prop,rfl⟩
  exact rotation_iff k ⟨z,zClosure_mono le hz,hu⟩ y

end

/-! ### Raw calibration away from the coefficient prime -/

section
open Langlands.WeilDegree _root_.NumberField

open Function
open scoped RoomTopology

variable [PeriodRings] {p : ℕ} [Fact p.Prime] {ι : QpBar p ≃+* ℂ} [LocalWDData] [LocalWDTheory]
    [GeoAPI] [IndGeomAPI] [LAG.CompactAPI]
    {W : Type} [Group W] [TopologicalSpace W] [GalCompact W] {D : Wall ι W}
    {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K] [_root_.OAI.NumberTheory.Langlands.GlobalLanglandsGroup.HasLoc K]

public theorem calibrated [ComponentArtin W] {c : Cover K W}
    (res : Restored D) (full : Full D.label)
    (act : Actuation K ι) (hp : Prolonged ι D.label c) :
    Calibrated D := by
  rintro w ⟨i,hi⟩ v away l g hg
  obtain ⟨L,h⟩ := hp.globalPair v l
  have nz : deg g ≠ 0 := by simp [hg]
  refine ⟨ordinary_iff_good full away h w, exists_tuple act w away nz,
    tuple_iff_centered full h away hg act, ?_, ?_⟩
  · intro x hx
    exact ⟨_,(rotates_iff res full act h away nz hi hx _).mpr (.refl _)⟩
  intro G _ _ _ r f hr hf ho x hx y
  have sf : Surjective f := by
    intro z
    obtain ⟨u,rfl⟩ := hr z
    exact ⟨_,hf u⟩
  have : IsCompactLie (Image w D) := D.toDisplay.packLie w
  rw [((hp.level r hr).2 v).specified l _ (h.project r) ho (g,1) hg]
  change ConnectedConj y (r (L (g,1))) ↔ _
  rw [← hf,connectedConj_projection f sf]
  exact exists_congr fun k => and_congr_left' (rotates_iff res full act h away nz hi hx k).symm

end

end OAI.NumberTheory.Langlands.BlochKato.GCC.Prolongation
