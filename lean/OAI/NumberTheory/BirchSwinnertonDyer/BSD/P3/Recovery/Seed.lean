module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Recovery.Joint
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Recovery.HorizonAPI
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Recovery.Unified.Basis
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Recovery.Unified.Tint

/-!
# Compact seed for trivial coefficients of prime order
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Recovery

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Stars Raw P2 P4 Common _root_.CategoryTheory CategoryTheory Limits _root_.HomologicalComplex HomologicalComplex SharedCat FM

attribute [local instance_reducible] Ref.canon Ref.loc Place.loc

variable {C : Context} {S : Horizon} {F E : Level} {B : Block C}
    {D : Sheet C} {M : FRep (GalS ℚ S)}

/-! ## Lifting the degree two generators -/

section

open Unified

/-- Local component of a cycle-valued map. -/
abbrev call {N : FAb} (c : N.obj ⟶ (Table M).cycles 1) (v : PlacesOf S) :=
  c ≫ (Table M).iCycles 1 ≫ ((Listens M).π v).f 1

abbrev register {N : FAb} (c : N.obj ⟶ (Table M).cycles 1) :=
  c ≫ (Table M).homologyπ 1 ≫ homologyMap (aq M) 1

def Colorful {v : Place ℚ} (N : FAb) (f : N.obj ⟶ (RoomAt M v).X 1) (E : Level) :=
  ∃ r : E.G → (N ⟶ M.ab), r 1 = 0 ∧
    ∀ g h, f ≫ glyph M v 1 ![g,h] = (r (color E g h)).hom

variable {N : FAb}
variable {v : Place ℚ}

private def lift (M : FRep (GalS ℚ S)) (v : Place ℚ) :
    M.obj.absGal.cochains ⟶ (M.obj.absGal.res v.loc).ambient v.loc :=
  M.obj.absGal.homogeneousIso.hom ≫ CRep.ambientMap v.loc (𝟙 _) (ContinuousMap.id _) (by intros; rfl)

private lemma down :
    lift M v ≫ (M.obj.absGal.res v.loc).ambientRes v.loc = M.obj.absGal.rest v.loc := by
  rw [lift,Category.assoc,CRep.ambientMap_ambientRes _ _ _ _ (by intros; rfl),
    CRep.ambientRes_id, Iso.hom_inv_id_assoc]; rfl

variable (c : N.obj →+ M.obj.absGal.Z1)

attribute [-instance] AddCommGroup.toIntModule
private def absHint : N.obj ⟶ M.obj.absGal.cochains.cycles 1 :=
  let t : N.obj →ₗ[ℤ] M.obj.absGal.Z1 := { c with
    map_smul' := fun n a => by
      simp
      rw [← @Int.cast_id n, Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul, map_zsmul] }
  ModuleCat.ofHom ((M.obj.absGal.cochains.cyclesEquivKer 1).symm.toLinearMap ∘ₗ
    (M.obj.absGal.to1 ∘ₗ t).codRestrict _ (fun _ => M.obj.absGal.d_to1 _))

private lemma abs_i (a : N.obj) :
    M.obj.absGal.cochains.iCycles 1 (absHint c a) = M.obj.absGal.to1 (c a) :=
  M.obj.absGal.cochains.iCycles_cyc 1 _ (M.obj.absGal.d_to1 _)

private abbrev session (v : Place ℚ) : N.obj ⟶ (RoomAt M v).cycles 1 :=
  absHint c ≫ cyclesMap (lift M v) 1

private lemma replay (a : N.obj) :
    (session c v ≫ (RoomAt M v).homologyπ 1 ≫
      homologyMap ((M.obj.loc (rational S).ref v).ambientRes _) 1) a =
      M.obj.absGal.restH v.loc 1 (M.obj.absGal.cls1 (c a)) := by
  change ((absHint c ≫ cyclesMap (lift M v) 1) ≫
    ((M.obj.absGal.res v.loc).ambient v.loc).homologyπ 1 ≫
      homologyMap ((M.obj.absGal.res v.loc).ambientRes _) 1) a = _
  rw [Category.assoc,← homologyπ_naturality_assoc,← homologyMap_comp,down]
  rfl

private lemma written (triv : ∀ g x, M.obj.ρ g x = x)
    (g h) (a : N.obj) :
    (session c v ≫ (RoomAt M v).iCycles 1 ≫ glyph M v 1 ![g,h]) a =
      c a (g * h⁻¹) := by
  unfold session
  erw [Category.assoc,cyclesMap_i_assoc]
  simp only [ConcreteCategory.comp_apply]
  rw [abs_i]
  change M.obj.ρ _ (M.obj.ρ _ (c a (g * h⁻¹))) = _
  rw [triv,triv]

private lemma colored (triv : ∀ g x, M.obj.ρ g x = x)
    (k : ∀ a, Function.FactorsThrough (c a) E.res) :
    Colorful N (session c v ≫ (RoomAt M v).iCycles 1) E := by
  choose h t using E.surjective_res
  have resp g g' h h' (e : color E g h = color E g' h') :
      session c v ≫ (RoomAt M v).iCycles 1 ≫ glyph M v 1 ![g,h] =
      session c v ≫ (RoomAt M v).iCycles 1 ≫ glyph M v 1 ![g',h'] := by
    refine ConcreteCategory.hom_ext _ _ fun a => ?_
    rw [written c triv, written c triv]
    apply k
    simpa [color, ← map_inv] using congrArg Inv.inv e
  refine ⟨fun r => ObjectProperty.homMk (session c v ≫ (RoomAt M v).iCycles 1 ≫
    glyph M v 1 ![1,h r]), ?_, ?_⟩
  · dsimp only
    rw [resp 1 1 _ 1 (by simp [color,t])]
    refine FAb.hom_ext fun a => (written c triv _ _ a).trans ?_
    change _ = 0
    simp
  · intro g h'
    rw [Category.assoc]
    exact resp _ _ _ _ (by simp [color,t])

private abbrev report (x : N.obj ⟶ (Table M).cycles 1) :=
  x ≫ (Table M).homologyπ 1 ≫ homologyMap (M.obj.ambientLocalRes (rational S).ref) 1

private lemma report_π (x : N.obj ⟶ (Table M).cycles 1) (v : PlacesOf S) :
    report x ≫ M.obj.localProj (rational S).ref v 1 =
      (x ≫ cyclesMap ((Listens M).π v) 1) ≫
        (RoomAt M v).homologyπ 1 ≫ homologyMap ((M.obj.loc (rational S).ref v).ambientRes _) 1 := by
  rw [report,CRep.localProj,Category.assoc,Category.assoc,← homologyMap_comp,
    CRep.ambientLocalRes,piComplex.map_π,homologyMap_comp,homologyπ_naturality_assoc,
    Category.assoc]
  rfl

private lemma register_iso (x : N.obj ⟶ (Table M).cycles 1)
    (h : Function.Bijective (fun a => M.obj.toCompact (rational S).ref 1 (report x a))) :
    IsIso (register x) := by
  have e : IsIso (report x ≫ M.obj.toCompact (rational S).ref 1) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr h
  have eq : (report x ≫ M.obj.toCompact (rational S).ref 1) ≫ (filings M 1).hom = register x := by
    simp only [report,Category.assoc,file_local,register]
  rw [← eq]; infer_instance

local instance : (cyclesFunctor (ModuleCat.{0} ℤ) (ComplexShape.up ℤ) 1).Additive where
  map_add := by
    intro X Y f g
    change cyclesMap (f+g) 1 = cyclesMap f 1 + cyclesMap g 1
    rw [← cancel_mono (Y.iCycles 1), Preadditive.add_comp, cyclesMap_i, cyclesMap_i, cyclesMap_i,
      add_f_apply,Preadditive.comp_add]

theorem library {ℓ : Nat.Primes}
    (hl : ℓ ∈ S) (h : three ∈ S)
    (hc : Nat.card M.obj = ℓ.val) (triv : ∀ g x, M.obj.ρ g x = x) :
    ∃ F : Level, Suitable S F ∧ ∃ (N : FAb) (x : N.obj ⟶ (Table M).cycles 1),
      IsIso (register x) ∧
      ∀ v, ∃ E, Extension F E v.val ∧ Colorful N (call x v) E := by
  obtain ⟨F,hF,A,fa,c,y,bij,p,g⟩ := spanning hl h hc triv
  let N : FAb := ⟨A,fa⟩
  let x : N.obj ⟶ (Table M).cycles 1 := ((Listens M).map (cyclesFunctor _ _ 1)).lift
    (fun v => session (N:=N) (c v) v)
  have π v : x ≫ cyclesMap ((Listens M).π v) 1 = session (N:=N) (c v) v :=
    Parts.lift_π ..
  have ry a : report x a = y a := by
    refine CRep.localH_ext _ _ fun v => ?_
    rw [← ConcreteCategory.comp_apply,report_π,π,replay]
    exact (p a v).symm
  refine ⟨F,hF,N,x,register_iso x (by simp_rw [ry]; exact bij),fun v => ?_⟩
  obtain ⟨E,e,k⟩ := g v
  refine ⟨E,e,?_⟩
  rw [call,← cyclesMap_i,← Category.assoc,π]
  exact colored _ triv k

end


section

variable {i j : B.J} {w : Window}

open Unified
variable {N : FAb} {v : Place ℚ}

private lemma Colorful.deep {f : N.obj ⟶ (RoomAt M v).X 1}
    (k : Colorful N f E) (cycle : f ≫ (RoomAt M v).d 1 2 = 0)
    (ext : Unified.Extension F E v)
    (h : Suitable S F)
    (ij : i ≠ j) (γ : F.G) (s : Span (Real.log 3) w)
    (a : Thread D N) :
    Deep 0 (strike i j γ w (ap ((sing D B.J M v).f 1) (ap (D.PW.map f) a))) := by
  rw [lyric_song f cycle ij]
  obtain ⟨r,-,eq⟩ := k
  have leaf : (B.localArc (v:=v) i j γ w).val.Leaf j.val :=
    edge_leaf.mpr ⟨rfl,different ij⟩
  have color : lyric f i j = fun p => r (E.res (p j * (p i)⁻¹)) :=
    funext fun _ => FAb.hom_ext fun _ => ConcreteCategory.congr_hom (eq ..) _
  have move := (tint h ext γ w s).maps D leaf r 0
  rw [sub_zero] at move
  rw [color,Deep,← asP_pull]
  exact asP_le.mpr (Subobject.mapsTo_iff_le_pull.mp move) (deep_arc_tap ..)

open Filter

private lemma clear (B : Block C)
    (c : N.obj ⟶ (Table M).cycles 1)
    (h : Suitable S F)
    (g : ∀ v, ∃ E, Unified.Extension F E v.val ∧ Colorful N (call c v) E) :
    ∃ E, F ≤ E ∧ ∀ a, ∃ t, Clear B F E (Real.log 3) (ap (sound D c) a) t := by
  choose L e k using g
  obtain ⟨E,f,l⟩ := ((eventually_ge_atTop F).and
    (eventually_all.mpr (fun v => eventually_ge_atTop (L v)))).exists
  refine ⟨E,f,fun a => ?_⟩
  have ac v : recv v (ap (sound D c) a) = ap (D.PW.map (call c v)) a := by
    rw [call, ← Category.assoc,D.PW.map_comp,ap_comp]
    rfl
  choose r one col using fun v => k v
  refine ⟨fun v η => ap (D.PW.map (r v (Level.restr (l v) η)).hom) a,
    (sound_class D c a).isCycle, ?_, ?_, ?_, ?_⟩
  · intro v; rw [ac]; exact (supported _ _).map _
  · intro v i j
    erw [ac v, read_make, col v i j, restr_color]
  · intro v; rw [map_one,one]
    exact (congrArg (fun f => ap f a) (D.PW.map_zero _ _)).trans (ap_zero ..)
  · intro v i j ij γ w s
    rw [ac]
    refine (k v).deep ?_ (e v) h ij γ s a
    rw [call,← cyclesMap_i]
    rw [Category.assoc,Category.assoc,iCycles_d,Limits.comp_zero,Limits.comp_zero]

private lemma seeded {L : ℝ} (rep : Repertoire B M F L) (f : F ≤ E)
    (c : N.obj ⟶ (Table M).cycles 1) (e : IsIso (register c))
    (m : ∀ a, ∃ t, Clear B F E L (ap (sound D c) a) t) :
    Mono ((rational S).alpha D B.J M 2) := by
  rw [mono_peek _ _ _ 1 2 (by decide), FM.mono_iff_injective,injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨a,ha⟩ := projects D c (aq M) (inferInstanceAs (Epi (register c))) x
  change IsClass (Pad D M) 1 (ap ((wq D M).f 1) _) x at ha
  rw [(ha.map _).zero_iff, ← ap_square (plays_quot ..), ← solves_iff] at hx
  obtain ⟨p,hp⟩ := hx
  obtain ⟨_,hy⟩ := joint ⟨_,⟨Iso.refl _⟩⟩ rep f (sound D c) m
    (SPlace.ratEquiv S none) a p hp
  exact ha.zero_iff.mpr (solves_iff.mp ⟨_,hy.solves⟩)

lemma sees (h : GalRam.subgroup ℚ S ≤ F.res.ker) :
    Sees (.glob S) F := by
  refine ⟨fun u => (isOpen_discrete u).preimage F.continuous_res,fun {a b} e => ?_⟩
  have k : F.res (a⁻¹ * b) = 1 := h e
  rwa [map_mul,map_inv,inv_mul_eq_one] at k

theorem seed (D : Sheet C) (B : Block C) (size : 4 ≤ B.J.card)
    {ℓ : Nat.Primes} (M : FRep (GalS ℚ S))
    (h₂ : (⟨2,Nat.prime_two⟩ : Nat.Primes) ∈ S) (hl : ℓ ∈ S)
    (h₃ : three ∈ S) (hc : Nat.card M.obj = ℓ.val)
    (triv : ∀ g x, M.obj.ρ g x = x) :
    Epi ((rational S).alpha D B.J M 1) ∧ Mono ((rational S).alpha D B.J M 2) := by
  obtain ⟨F,h,N,c,e,g⟩ := library hl h₃ hc triv
  obtain ⟨E,f,m⟩ := clear (D:=D) B c h g
  have span : Real.log 3 ≤ Node.reach S := by
    refine Node.le_reach fun p hp => Real.log_le_log (by norm_num) ?_
    have := p.prop.two_le
    have nz : p.val ≠ 2 := fun k => hp ((show p = ⟨2,_⟩ from Subtype.ext k).symm ▸ h₂)
    exact_mod_cast (show 3 ≤ p.val by omega)
  have th : Through M F := fun _ _ _ => FAb.hom_ext (fun x =>
    (triv _ x).trans (triv _ x).symm)
  have rep : Repertoire B M F (Real.log 3) :=
    ⟨size,sees h.visible,th,span,tone_three C F h.degree h.discr⟩
  exact ⟨rep.epi_compact_one D,seeded rep f c e m⟩

end

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Recovery
