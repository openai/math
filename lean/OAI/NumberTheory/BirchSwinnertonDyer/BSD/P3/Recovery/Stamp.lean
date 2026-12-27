module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Recovery.Song
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.Amplitude
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Recovery.Sharp
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Recovery.Cabin
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Negative

/-!
# Tuning representatives; compact monicity in degree one; finite parameters
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Recovery

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Stars Raw P2 P4 Common _root_.CategoryTheory CategoryTheory Limits _root_.HomologicalComplex HomologicalComplex SharedCat FM

attribute [local instance_reducible] Ref.canon Ref.loc Place.loc

variable {C : Context} {S : Horizon} {F E : Level} {B : Block C}
    {D : Sheet C} {M : FRep (GalS ℚ S)}

/-! ## Normalized representative of a principal cochain (degree zero) -/

section

/-- Regular vertices with one blank prefix. -/
structure Tuned (F : Level) (v₀ : PlacesOf S) (x : El ((Host D B.J M).X 0)) : Prop where
  deep (v : PlacesOf S) (i : B.J) : Deep 0 (ray v i x)
  blank (i : B.J) : Blank (cell F v₀ 1) (ray v₀ i x)

private lemma tune_vertex (F : Level) (v₀ : PlacesOf S) (i : B.J)
    (x : El ((Host D B.J M).X 0)) :
    ∃ r : Val D (B.vertex (n:=.glob S) i) M.ab,
      (∀ v : PlacesOf S, Deep 0 (ray v i x - send (Node.toLaur S v) r)) ∧
      Blank (cell F v₀ 1) (ray v₀ i x - send (Node.toLaur S v₀) r) := by
  have high : (D.wide (Aster.single i.val) M.ab).High 0 := by
    rw [D.wide_high, Wide.deg_zero]
    simpa [Ribbon.ceil,Ribbon.buffer,Ribbon.leaves,Aster.single] using (D.width_pos i).le
  obtain ⟨r,hr⟩ := Wide.approximate (S:=Splaces ℚ S) _ high (fun v => ray v i x)
  have h (v : PlacesOf S) : Deep 0 (ray v i x -
      send (a:=B.vertex i) (Node.toLaur S v) r) := by
    rw [send_eq,Node.jump_laur]
    exact hr v
  obtain ⟨y,k⟩ := exists_blank (cell F v₀ 1) (h v₀)
  change Val D (B.vertex (n:=.glob S) i) M.ab at r
  refine ⟨r + tap _ y, ?_⟩
  simp only [map_add, send_tap, ← sub_sub]
  exact ⟨fun v => (h v).sub (deep_vertex _ i y),k⟩

private lemma exists_tuned (F : Level) (v₀ : PlacesOf S)
    (a : El ((Pack D B.J M).X 0)) :
    ∃ x, Tuned (B:=B) F v₀ x ∧ ap ((quot D B.J M).f 0) x = a := by
  have e := (packSES D B.J M).f 0
  have := e.epi
  obtain ⟨x,rfl⟩ := surjective_ap ((quot D B.J M).f 0) a
  choose r h k using (fun i => tune_vertex F v₀ i x)
  obtain ⟨y,g⟩ := (QG S M).exists_vert r
  refine ⟨x - ap ((loc D B.J M).f 0) y, ⟨fun v i => ?_, fun i => ?_⟩, ?_⟩
  · rw [map_sub,ray_loc,g]; exact h i v
  · rw [map_sub,ray_loc,g]; exact k i
  · rw [map_sub, ← ap_comp,e.zero,ap_zero,sub_zero]

lemma Tuned.zero {v₀ : PlacesOf S} {x : El ((Host D B.J M).X 0)}
    (h : Tuned (B:=B) F v₀ x) (k : ap ((quot D B.J M).f 0) x = 0) :
    x = 0 := by
  obtain ⟨y,rfl⟩ := (exact_el ((packSES _ _ _).f 0)).mp k
  suffices y = 0 from by rw [this,map_zero]
  refine (QG S M).vert_ext fun i => ?_
  obtain ⟨a,g⟩ := (((stitches C).pixel i).2 ((QG S M).vert i y)).mp
    (fun w hw => ray_loc (S:=S) ⟨w,hw⟩ i y ▸ h.deep ⟨w,hw⟩ i)
  have b := h.blank i
  rw [ray_loc, ← g,send_tap] at b
  rw [← g,blank_tap _ i a b,map_zero,map_zero]

abbrev drum (D : Sheet C) (M : FRep (GalS ℚ S)) (v : PlacesOf S) (i : B.J) :
    (Host D B.J M).X 0 ⟶ Pro.const.obj (Vert D v i M.ab) :=
  ((Seats D B.J M).π v).f 0 ≫ (QL S M v).tooth D i

lemma ap_drum (v : PlacesOf S) (i : B.J) (x) :
    ap (drum D M v i) x = ray v i x := ap_comp ..

variable (D B M)

private lemma locus (F : Level) (v₀ : PlacesOf S) :
    ∃ L : Subobject ((Host D B.J M).X 0), ∀ x, x ∈ L ↔ Tuned (B:=B) F v₀ x := by
  let := Fintype.ofFinite (PlacesOf S)
  let c := cell F v₀ 1
  refine ⟨(Finset.univ.inf fun v => Finset.univ.inf fun i : B.J =>
      (⊥ : Subobject _).pull (drum D M v i ≫ Pro.const.map
        ((D.depth (B.vertex i) M.ab 0).proj))) ⊓
    (Finset.univ.inf fun i : B.J => (⊥ : Subobject _).pull (drum D M v₀ i ≫
        Pro.const.map (D.act (B.vertex i) (visor c i)) ≫
        Pro.const.map ((D.depth (B.vertex i) M.ab (D.width i / F.mass c.val)).proj))),
    fun x => ?_⟩
  simp only [mem_inf,mem_finset_inf,Finset.mem_univ,true_implies,mem_pull,mem_bot,
    ap_comp, ap_const, pap_proj_zero]
  exact ⟨fun h => ⟨h.1,h.2⟩,fun h => ⟨h.deep,h.blank⟩⟩

lemma tune (F : Level) (v₀ : PlacesOf S) :
    ∃ t : (Pack D B.J M).X 0 ⟶ (Host D B.J M).X 0, ∀ x,
      Tuned (B:=B) F v₀ (ap t x) ∧ ap ((quot D B.J M).f 0) (ap t x) = x := by
  obtain ⟨L,l⟩ := locus B D M F v₀
  let f := L.arrow ≫ (quot D B.J M).f 0
  have : IsIso f := by
    rw [isIso_iff_mono_and_epi, FM.mono_iff_injective, FM.epi_iff_surjective]
    constructor
    · refine (injective_iff_map_eq_zero _).mpr fun x k => injective_ap L.arrow ?_
      rw [map_zero]
      exact ((l _).mp (arrow_mem L x)).zero ((ap_comp ..).symm.trans k)
    · intro y
      obtain ⟨x,h,k⟩ := exists_tuned (B:=B) F v₀ y
      obtain ⟨u,rfl⟩ := (l _).mpr h
      exact ⟨u,(ap_comp ..).trans k⟩
  refine ⟨inv f ≫ L.arrow,fun x => ?_⟩
  rw [ap_comp]
  exact ⟨(l _).mp (arrow_mem L _), by
    rw [← ap_comp, ← ap_comp, IsIso.inv_hom_id f, ap_id]⟩

end

/-! ## Monicity on compact degree one by stamping the arithmetic principal representative -/

section

variable {v : Place ℚ}

private lemma supported_cycle {K : CochainComplex (ModuleCat ℤ) ℤ}
    (neg : IsZero (K.X (-1))) (fin : Finite (K.homology 0))
    {x} (hx : IsCycle (D.CW.obj K) 0 x) :
    Supported D.PW x := by
  have := isIso_homologyπ K (-1) 0 (by simp) (neg.eq_of_src _ _)
  have : Finite (K.cycles 0) := Finite.of_injective _
    ((ModuleCat.mono_iff_injective (K.homologyπ 0)).mp inferInstance)
  obtain ⟨z,rfl⟩ := hx.exists_lift
  erw [← K.mapCyclesIso_hom_iCycles D.PW,ap_comp]
  exact (supported _ _).map _

private lemma supported_pa (adm : Admissible S M.obj)
    {x} (hx : IsCycle (Pad D M) 0 x) : Supported D.PW x := by
  refine supported_cycle (K:=PA M) ?_ ?_ hx
  · have := ((arSES M).f (-1)).epi
    apply IsZero.of_epi ((aq M).f (-1))
    exact ((Listens M).map (eval _ _ (-1))).isZero_iff.mpr
      (fun w => show IsZero ((RoomAt M w).X (-1)) from CRep.ambient_isZero_neg (by decide))
  · have := M.obj.finite_Hc (rational S).ref adm (0+1)
    exact Finite.of_injective _
      ((ModuleCat.mono_iff_injective (filings M 0).inv).mp inferInstance)

attribute [local instance] Atlas.loc_quasiIso

lemma finite_room (M : FRep (GalS ℚ S)) (v : Place ℚ) (i) :
    Finite ((RoomAt M v).homology i) := by
  let N := M.obj.loc (rational S).ref v
  have : Finite (N.cochains.homology i) := CRep.finite_H_place v N i
  exact Finite.of_injective _
    ((ModuleCat.mono_iff_injective
      (homologyMap (N.ambientRes ((rational S).ref.loc v)) i)).mp inferInstance)

lemma heard_room {x} (hx : IsCycle (RoomW D M v) 0 x) : Heard 0 x :=
  supported_cycle (K:=RoomAt M v) (CRep.ambient_isZero_neg (by decide))
    (finite_room M v 0) hx

open Preadditive in
private lemma split {X Y P T : ModuleCat.{0} ℤ} {f : X ⟶ Y} {g : Y ⟶ P}
    (e : IsSES f g) (t : Y ⟶ T) (i : IsIso (f ≫ t)) :
    ∃ s : P ⟶ Y, s ≫ g = 𝟙 _ ∧ s ≫ t = 0 := by
  let k := 𝟙 Y - t ≫ inv (f ≫ t) ≫ f
  have := e.epi
  refine ⟨e.desc k (by rw [comp_sub,Category.comp_id,← Category.assoc,IsIso.hom_inv_id_assoc,
      sub_self]), ?_, ?_⟩
  · rw [← cancel_epi g, ← Category.assoc,e.g_desc, sub_comp]
    simp [e.zero]
  · rw [← cancel_epi g, ← Category.assoc,e.g_desc, sub_comp]
    simp

private abbrev signature (M : FRep (GalS ℚ S)) (v : PlacesOf S) :=
  ((Listens M).π v).f 0 ≫ glyph M v 0 ![1]

private lemma stamp (adm : Admissible S M.obj) (v₀ : PlacesOf S)
    {x} (hx : IsCycle (Pad D M) 0 x) :
    ∃ y : El ((Orchestra D M).X 0),
      (∀ v, Heard 0 (recv v y)) ∧ read 0 ![1] (recv v₀ y) = 0 ∧ ap ((wq D M).f 0) y = x := by
  obtain ⟨s,k,l⟩ := split ((arSES M).f 0) (signature M v₀)
    (by rw [signature, ← Category.assoc,← comp_f,arLoc_π]; apply isIso_place)
  refine ⟨ap (D.PW.map s) x, fun v => ?_, ?_, ?_⟩
  · exact ((supported_pa adm hx).map s).map (((Listens M).π v).f 0)
  · change ap (D.PW.map (glyph M v₀ 0 ![1])) (ap (D.PW.map (((Listens M).π v₀).f 0)) _) = 0
    rw [← ap_comp, ← D.PW.map_comp, ← ap_comp,← D.PW.map_comp,l,D.PW.map_zero,ap_zero]
  · change ap (D.PW.map ((aq M).f 0)) _ = x
    rw [← ap_comp, ← D.PW.map_comp,k,D.PW.map_id,ap_id]

private lemma stamped_zero (B : Block C) (v₀ : PlacesOf S)
    (y : El ((Orchestra D M).X 0)) (s : ∀ v, Heard 0 (recv v y))
    (k : read 0 ![1] (recv v₀ y) = 0)
    (e : ap ((quot D B.J M).f 0) (ap ((plays D B.J M).f 0) y) = 0) :
    y = 0 := by
  obtain ⟨F,h⟩ := (eventually_resolves (s v₀)).exists
  have t : Tuned (B:=B) F v₀ (ap ((plays D B.J M).f 0) y) := by
    constructor
    · intro v i
      rw [ray_plays]
      exact vertex_deep (s v) i
    · intro i
      rw [ray_plays,Blank,vertex_spot (s v₀) h]
      erw [k, map_zero, map_zero]
      exact deep_zero
  refine pickup_ext (row D M) fun v => ?_
  rw [map_zero]
  apply vertex_zero (B:=B) (s v)
  rw [← view_plays,t.zero e,map_zero]

lemma pack_neg (D : Sheet C) (B : Block C) (M : FRep (GalS ℚ S)) :
    IsZero ((Pack D B.J M).X (-1)) :=
  Station.isZeroY_neg _ _ _ (by decide)

lemma mono_compact_one (D : Sheet C) (B : Block C)
    (adm : Admissible S M.obj) :
    Mono ((rational S).alpha D B.J M 1) := by
  rw [mono_peek _ _ _ 0 1 (by decide),mono_homologyMap_iff]
  intro x hx z
  obtain ⟨y,s,k,rfl⟩ := stamp adm (SPlace.ratEquiv S none) hx
  have eq := no_boundary (pack_neg ..) z
  rw [stamped_zero B _ y s k (by rw [ap_square (plays_quot ..),eq]),map_zero]
  exact isClass_zero ..

end

/-! ## Wiring finite parameters -/

section

variable {K L : CochainComplex (ModuleCat.{0} ℤ) ℤ}
variable {A : ModuleCat.{0} ℤ} {n : ℤ}
variable (D)

abbrev sound (c : A ⟶ K.cycles n) :=
  D.PW.map (c ≫ K.iCycles n)

abbrev record (c : A ⟶ K.cycles n) :=
  D.PW.map (c ≫ K.homologyπ n) ≫ (K.mapHomologyIso D.PW n).inv

lemma sound_class (c : A ⟶ K.cycles n) (a) :
    IsClass (D.CW.obj K) n (ap (sound D c) a) (ap (record D c) a) := by
  have h := isClass_iCycles ((D.PW.mapHomologicalComplex _).obj K) n
    (ap (K.mapCyclesIso D.PW n).inv (ap (D.PW.map c) a))
  erw [← ap_comp,mapCyclesIso_inv_iCycles, ← ap_comp, ← D.PW.map_comp,
    ← ap_comp, ← mapHomologyIso_inv_π,ap_comp, ← ap_comp (D.PW.map c), ← D.PW.map_comp,
    ← ap_comp] at h
  exact h

lemma record_epi {c : A ⟶ K.cycles n} (e : Epi (c ≫ K.homologyπ n)) :
    Epi (record D c) := by unfold record; infer_instance

lemma projects (c : A ⟶ K.cycles n) (f : K ⟶ L)
    (e : Epi (c ≫ K.homologyπ n ≫ homologyMap f n)) (x) :
    ∃ a, IsClass (D.CW.obj L) n (ap ((D.CW.map f).f n) (ap (sound D c) a)) x := by
  rw [homologyπ_naturality, ← Category.assoc] at e
  have := record_epi D e
  obtain ⟨a,rfl⟩ := surjective_ap (record D (c ≫ cyclesMap f n)) x
  have h := sound_class D (c ≫ cyclesMap f n) a
  rw [sound,Category.assoc,cyclesMap_i, ← Category.assoc,D.PW.map_comp,ap_comp] at h
  exact ⟨a,h⟩

variable {D}

lemma deep_arc_tap {N : FAb} (v : Place ℚ) (a : Thread D N)
    (i j : B.J) (γ : F.G) (w) :
    Deep 0 (tap (B.localArc (v:=v) i j γ w) a) := by
  rw [← step_tap _ (ltoe ..)]
  exact (deep_of_spot F (fun _ => deep_spot_tap ..)).step _

end

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Recovery
