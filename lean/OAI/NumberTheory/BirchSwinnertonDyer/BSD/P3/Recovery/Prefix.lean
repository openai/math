module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Recovery.Cell
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Sheet.Spectrum
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Recovery.Block.Widen
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Critical
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.QuotConc
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PolesWidth

/-!
# Single place prefix recovery

The width prescription on a place-pin gives an isomorphism from the
wire, by critical rectangle acyclicity. Read this pin directly through
the spot-layer (CRT projection) of the Laurent jet system at the
underlying rational place.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Recovery

open _root_.CategoryTheory CategoryTheory Limits
open Stars Raw P2 P4 SharedCat FM

variable {C : Context} {F : Level} {v : Place ℚ} {B : Block C} {D : Sheet C} {M : FAb}
    {i : B.J}

section Sector

variable (w : Cell F v)

def hole : Zones v :=
  ⟨{x | x.val.res F = w.val}, (AbsPlace.isClopen_res F w.val).preimage continuous_subtype_val⟩

lemma hole_mem (x : PlaceOver v) : x ∈ hole w ↔ x.val.res F = w.val := Iff.rfl

lemma visor_eq (M : FAb) (j) : visor w j = Raw.spot M v (hole w) j := by
  classical
  unfold visor Raw.spot
  funext x
  exact if_congr (show cell F v (x j) = w ↔ _ from Subtype.ext_iff) rfl rfl

open MeasureTheory

lemma hole_width : (Pole.sector v (hole w)).width = F.mass w.val := by
  classical
  have h : (Pole.sector v (hole w) : Label → ℝ) =
      (Sum.inl '' {x : AbsPlace | x.res F = w.val}).indicator 1 := by
    ext x
    induction x using PlaceOver.lab_cases v with
    | onLab x =>
      rw [Pole.sector_lab,Set.indicator_apply]
      simp [hole_mem, PlaceOver.lab]
    | off x hx =>
      rw [Pole.sector_off _ _ hx,Set.indicator_of_notMem]
      rintro ⟨y,hy,rfl⟩
      change y.res F = w.val at hy
      exact hx ⟨_, by simpa [← hy] using w.prop, rfl⟩
  rw [Pole.width,h,integral_indicator_one
    ((AbsPlace.isClopen_res F w.val).isOpen.measurableSet.inl_image)]
  simp [measureReal_def, Label.measure, Sum.inl_injective.preimage_image,
    AbsPlace.measure_res, (F.mass_pos _).le]

end Sector

open Cabin

section Critical

variable {b : Cabin C} {a : Spokes} (h : b.Covers D a) (M : FAb)

include h

lemma full_zoom (w : Cell F v) (one : a.face = {a.root})
    {l : ℝ} (len : l = D.width a.root / F.mass w.val)
    (m : b.cover D ≤ b.zoom D a v (hole w) 0 l) :
    IsIso (b.res M m) := by
  let p := part v (hole w) l
  let q := b.stamp a p
  have sp := b.spokes_eq_nil a one
  have reg : QSlot.Reg (b.X M) q :=
    h.fits.regular_notch M p q [] (by rw [sp])
  have wp : p.val.width = D.width a.root := by
    have ll : 0 ≤ l := len ▸ (div_pos (D.width_pos _) (F.mass_pos _)).le
    simp [p, part, ll, hole_width]
    rw [len,div_mul_cancel₀ _ (F.mass_pos _).ne']
  have ac : ((RΓ (b.X M)).obj (b.rect D - q.val)).Acyclic :=
    (b.frame M).toInertia.critical_zero (b.frame M).cr
      (U := {b.axis a.root}) (V := ∅) (by simp) (by simp)
      (by simp [q,stamp,rect,Pole.mass_eq_width,b.k_axis h.fits.hub,wp,Sheet.width])
      (by simp [q,stamp,rect])
  have e : b.zoom D a v (hole w) 0 l = ⟨[q], b.rect D⟩ := by
    simp [zoom,marked,q,p,sp]
  revert m; rw [e]; intro m
  rw [res,Folio.restrict,Folio.Sends.res_of_proj]
  exact reg.iso_sections ((Γzero _ _).isZero_iff.mp (ac _).isZero_homology)
    (ac _).isZero_homology

/-- Single cell of critical mass reads the wire isomorphically. -/
lemma dial (w : Cell F v) (one : a.face = {a.root})
    {l : ℝ} (len : l = D.width a.root / F.mass w.val) :
    let X := (D.wide a M).band v
    ∃ f : D.W.obj M.obj ⟶ X.J 0,
      f ≫ X.jetι 0 = D.trigger a M ≫ (D.wide a M).expand v ∧
      IsIso (f ≫ X.jetπ 0 l ≫ h.look M v (hole w) 0 l) := by
  have t : (0 : Ceiling) ≤ Finsupp.single v (-0) := by simp
  let m := (b.cover_le_page D a).trans
    ((b.page_le_upper D a).trans (b.upper_mono D a t))
  obtain ⟨f,hf,q⟩ := h.read M v 0
  refine ⟨(h.room.rectSec M).inv ≫ b.res M m ≫ f, ?_, ?_⟩
  · rw [Category.assoc,Category.assoc,hf,← cancel_epi (h.room.rectSec M).hom,
      Iso.hom_inv_id_assoc,← Category.assoc _ (D.trigger _ _),h.seed,Covers.sendPage_def]
    rw [← h.res_send M t,Category.assoc,Folio.Sends.res_comp_assoc,
        Category.assoc,Folio.Sends.res_comp_assoc]
  rw [Category.assoc,Category.assoc,← Category.assoc f,q,Category.assoc,h.tape_look,
      Folio.Sends.res_comp,Folio.Sends.res_comp]
  rw [isIso_comp_left_iff]
  exact full_zoom h M w one len (m.trans ((b.upper_slice ..).trans (b.slice_zoom ..)))

end Critical

section CRT

lemma tap_expand (a : Wheel C (.laur v)) :
    D.tap a M = D.trigger a.val M ≫ (D.wide a.val M).expand v := by
  rw [Sheet.tap, Sheet.supply, NatTrans.comp_app, Sheet.trigger,Category.assoc]
  congr 1
  exact Node.jump_laur ..

variable {a : Wheel C (.laur v)} (w : Cell F v)

lemma spot_jet (k : ℝ) (x : PEl ((band D a M).J k)) :
    spot w (pap ((band D a M).jetι k) x) =
      pap ((band D a M).jetι k) (pap (D.shadeJ a.val M v (hole w) k) x) := by
  rw [spot,visor_eq,← pap_comp,← D.shadeJ_ι,pap_comp]

variable {b : Cabin C}

lemma shade_zero {a : Spokes} (h : b.Covers D a) (U : Zones v) (k l)
    (x : PEl (((D.wide a M).band v).B k l)) :
    pap (D.shade a M v U k l) x = 0 ↔ pap (h.look M v U k l) x = 0 := by
  constructor
  · intro e
    rw [← h.shade_look,pap_comp,e,map_zero]
  intro e
  have := h.split_look M v U k l
  rw [h.shade_eq,Covers.filter]
  rw [show prod.lift (h.look M v U k l) (0 : _ ⟶ _) =
      (h.look M v U k l) ≫ prod.lift (𝟙 _) 0 by rw [prod.comp_lift,comp_zero,Category.comp_id],
      Category.assoc,pap_comp,e,map_zero]

lemma spot_prefix (h : b.Covers D a.val) (l)
    (x : PEl ((band D a M).J 0)) :
    Deep l (spot w (pap ((band D a M).jetι 0) x)) ↔
      pap ((band D a M).jetπ 0 l ≫ h.look M v (hole w) 0 l) x = 0 := by
  rw [spot_jet]
  change Wide.Band.Dark .. ↔ _
  rw [Wide.Band.dark_jet_iff,← pap_comp,D.shadeJ_π,pap_comp,shade_zero h, ← pap_comp]

end CRT

public lemma prefix_criterion (w : Cell F v) (i : B.J) :
    (∀ y : Thread D M, Deep 0 (spot w (tap (B.vertex i) y))) ∧
    (∀ y : Thread D M, Deep (D.width i / F.mass w.val) (spot w (tap (B.vertex i) y)) → y = 0) ∧
    ∀ x : Val D (B.vertex (n:=.laur v) i) M, Deep 0 x →
      ∃ y, Deep (D.width i / F.mass w.val) (spot w (x - tap _ y)) := by
  let a := B.vertex (n:=.laur v) i
  let l := D.width i / F.mass w.val
  let X := band D a M
  obtain ⟨b,h⟩ := (eventually_covers D a.valid).exists
  obtain ⟨f,e,k⟩ := dial h M w rfl (rfl : l = _)
  let r := X.jetπ 0 l ≫ h.look M v (hole w) 0 l
  have : IsIso (f ≫ r) := k
  have t (y : Thread D M) :
      tap a y = pap (X.jetι 0) (pap f y) := by
    rw [tap,tap_expand,← e,pap_comp]
  refine ⟨?_, ?_, ?_⟩
  · intro y
    rw [t,spot_jet]
    exact Wide.Band.dark_jet _
  · intro y h'
    apply injective_pap (f ≫ r)
    rw [map_zero,pap_comp]
    rwa [t,spot_prefix w h] at h'
  · intro x hx
    obtain ⟨x,rfl⟩ := Wide.Band.dark_iff.mp hx
    obtain ⟨y,hy⟩ := surjective_pap (f ≫ r) (pap r x)
    refine ⟨y, ?_⟩
    rw [t,← map_sub,spot_prefix w h,map_sub,sub_eq_zero,← pap_comp]
    exact hy.symm

/-! ## Detection on the meromorphic vertex -/

open Common
variable {S : Finset Nat.Primes}

lemma raise_all (D : Sheet C) (i : B.J) {l : ℝ} (hl : 0 ≤ l)
    (s : Finset (Place ℚ)) :
    ∃ E, D ≤ E ∧
      (∀ j, (E j - D j).IsPin) ∧
      ∀ u ∈ s, D i + l • Pole.atBase u ≤ E i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨D,le_rfl,by simp⟩
  | insert u s _ ih =>
    obtain ⟨E,d,p,g⟩ := ih
    let r : B.Menu := fun _ => ⟨l,hl⟩
    have e := B.le_widen E u r
    refine ⟨_,d.trans e,fun j => ?_, fun z hz => ?_⟩
    · have m := B.widen_pin E u r 0 j
      rw [Block.widen_zero] at m
      simpa using m.add (p j)
    rcases Finset.mem_insert.mp hz with rfl|hz
    · rw [Block.widen_at]
      exact add_le_add_left (d i) _
    · exact (g _ hz).trans (e i)

lemma regular_detect (w : Cell F v)
    {x : Val D (B.vertex (n:=.glob S) i) M}
    (reg : ∀ u ∈ Splaces ℚ S, Deep 0 (send (Node.toLaur S u) x))
    (gone : spot w (send (Node.toLaur S v) x) = 0) :
    x = 0 := by
  simp only [send_eq,Node.jump_laur,Wide.loc,pap_comp] at gone
  simp only [send_eq,Node.jump_laur] at reg
  let a := B.vertex (n:=.laur v) i
  let X := D.wide a.val M
  have h := X.cap_reg (S:=Splaces ℚ S) inferInstance x reg
  rw [← (D.vertex_cap a.valid rfl M).2,asP_image] at h
  obtain ⟨y,e⟩ := h
  have z : y = 0 := (prefix_criterion w i).2.1 y (by
    rw [tap,tap_expand,pap_comp,e,gone]
    exact deep_zero)
  apply injective_pap (X.mero (Splaces ℚ S)).arrow
  rw [← e,z,map_zero,map_zero]

lemma grow_spot_impl {a : Wheel C (.laur v)}
    (w : Cell F v) {E} (d : D ≤ E) (x : Val D a M) :
    grow d (spot w x) = spot w (grow d x) := by
  rw [grow,spot,← pap_comp,Sheet.act_move _ _ _ (visor_label w a.val.root_mem),
      pap_comp,spot]

public lemma mero_detect (w : Cell F v)
    {x : Val D (B.vertex (n:=.glob S) i) M}
    (gone : spot w (send (Node.toLaur S v) x) = 0) :
    x = 0 := by
  let j (u : Place ℚ) := Node.jump (D.wide (Aster.single i) M) (Node.toLaur S u)
  let f := j v ≫ D.act (B.vertex (n:=.laur v) i) (visor (M:=M) w i)
  suffices Mono f by
    apply injective_pap f
    rw [map_zero,pap_comp]
    rwa [send_eq] at gone
  apply Preadditive.mono_of_cancel_zero
  intro T t et
  apply Pro.const.map_injective
  rw [Functor.map_zero]
  refine Wide.Band.zero_test_depth (Y := fun u : Splaces ℚ S =>
    band D (B.vertex (n:=.laur u) i) M) (fun u => Pro.const.map (t ≫ j u)) ?_
  intro U r l hl hr
  rw [← Functor.map_comp,← Functor.map_zero Pro.const]
  refine congrArg Pro.const.map (pap_ext fun y => ?_)
  rw [pap_zero,pap_comp]
  obtain ⟨E,d,p,g⟩ := raise_all D i hl.le (Set.toFinite (Splaces ℚ S)).toFinset
  refine grow_injective (a:=B.vertex (n:=.glob S) i) (M:=M) d p ?_
  rw [map_zero]
  apply regular_detect w
  · intro u hu
    rw [← grow_send]
    apply Deep.reg_grow _ d (g u (by simpa))
    rw [send_eq,← pap_comp]
    exact hr ⟨u,hu⟩ y
  · rw [← grow_send,← grow_spot_impl,spot,send_eq,← pap_comp,← pap_comp]
    change grow d (pap (t ≫ f) _) = _
    rw [et,pap_zero,map_zero]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Recovery
