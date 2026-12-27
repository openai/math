module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.Exhibit.Displacement
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LiftFile
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Packed
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.RigidMorphism
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Biext.BiextSmooth
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.MorphismWeil

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

open CategoryTheory MarkDivision Function FrameGrid

namespace RigidDomain

variable {R S : Type} [CommRing R] [CommRing S] {r : ℕ} {G : GS R} {P : Biext G G}

def mirror (d : RigidDomain R) (h : d.good G) (M : (P.obj (.id R)).Seat r)
    (u : P.Morphism P.flip (𝟙 G) (𝟙 G))
    (hu : ∀ i j, u.app (.id R) (M.h i j) = M.h j i)
    (f : R →+* S) [IsLocalRing S] : (P.atSeat M f).Mirror where
  whole := P.exists_pair
  swap := u.grid f
  involutive := by
    have s := (d.morphism_subsingleton h h).elim (u.trans u.flip) (.refl P)
    intro x
    exact congrArg (fun a => a.app f x) s
  diagonal := d.diag h u f
  marks i j := (u.naturality f rfl _).trans (congrArg (P.map f rfl) (hu i j))

end RigidDomain

namespace LiftFile

variable {A : AV ℚ} {r : ℕ}
variable (C : LiftFile A.toGS r)

attribute [local instance high] AlgebraicClosure.instAlgebra

abbrev bar := AlgebraicClosure ℚ
abbrev emb := algebraMap ℚ bar
abbrev sky := C.M.atSeat C.marks emb

lemma packed (n : ℕ) [NeZero n] : C.sky.Packed n A.dim := C.M.packed _ n

def mirror {S : Type} [CommRing S] [IsLocalRing S] (f : ℚ →+* S) :
    (C.M.atSeat C.marks f).Mirror :=
  (RigidDomain.av _).mirror (by exact (inferInstance : A.toGS.IsAV))
    _ C.swap C.symmetric _

abbrev skyMirror := C.mirror emb

abbrev rot (a : GalAbs ℚ) : C.sky.Arrow C.sky :=
  C.M.stepSeat C.marks a.toAlgHom.toRingHom a.toAlgHom.comp_algebraMap

variable {n : ℕ}

lemma rot_one (w : C.sky.GroupW n) : (C.rot 1).wmap n w = w := by
  obtain ⟨d,rfl⟩ := emit_onto w
  rw [Seat.Arrow.wmap, send_emit]
  refine congrArg emit (Rep.ext rfl (BlochPt.ext ?_ (funext fun _ => C.M.map_id _)))
  exact A.map_id _

lemma rot_mul (a b) (w : C.sky.GroupW n) :
    (C.rot (a*b)).wmap n w = (C.rot a).wmap n ((C.rot b).wmap n w) := by
  obtain ⟨d,rfl⟩ := emit_onto w
  simp only [Seat.Arrow.wmap, send_emit]
  symm
  refine congrArg emit (Rep.ext rfl (BlochPt.ext ?_ (funext fun _ => ?_)))
  · exact A.map_map _ b.toAlgHom.comp_algebraMap _ a.toAlgHom.comp_algebraMap _
  · exact C.M.map_map _ b.toAlgHom.comp_algebraMap _ a.toAlgHom.comp_algebraMap _

open Filter
open scoped Topology

lemma rot_near (w : C.sky.GroupW n) :
    ∀ᶠ a in 𝓝 1, (C.rot a).wmap n w = w := by
  obtain ⟨d,rfl⟩ := emit_onto w
  filter_upwards [A.gal_eventually_smul d.pt.base, eventually_all.mpr fun i =>
    C.M.space.gal_eventually_smul C.M.space.model (d.pt.frame i)] with a ha hb
  rw [Seat.Arrow.wmap,send_emit]
  exact congrArg emit (Rep.ext rfl (BlochPt.ext ha (funext hb)))

variable [NeZero n]

lemma rot_lc : IsLocallyConstant (fun a => (C.rot a).wmap n) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro a
  have := (C.packed n).finite_W
  have hn : Tendsto (fun b => a⁻¹ * b) (𝓝 a) (𝓝 1) := by
    rw [← inv_mul_cancel a]; exact tendsto_const_nhds.mul tendsto_id
  filter_upwards [hn.eventually (eventually_all.mpr (C.rot_near (n := n)))] with b hb
  exact AddMonoidHom.ext fun w =>
    calc
      _ = (C.rot (a*(a⁻¹*b))).wmap n w := by rw [mul_inv_cancel_left]
      _ = _ := by rw [C.rot_mul,hb]

def logAt (w z : C.sky.GroupW n) : ZMod n :=
  (exists_micro (C.skyMirror.pair_pow w z)).choose

lemma micro_logAt (w z : C.sky.GroupW n) :
    micro ℚ (C.logAt w z) = (C.skyMirror.pair w z).toMul :=
  (exists_micro (C.skyMirror.pair_pow w z)).choose_spec

def logPair : C.sky.GroupW n →+ C.sky.GroupW n →+ ZMod n :=
  AddMonoidHom.mk'
    (fun w => AddMonoidHom.mk' (C.logAt w) (fun x y =>
      micro_injective ℚ (by simp [micro_logAt])))
    (fun w z => AddMonoidHom.ext fun t => by
      change C.logAt (w+z) t = C.logAt w t + C.logAt z t
      apply micro_injective ℚ
      simp [micro_logAt])

lemma micro_logPair (w z : C.sky.GroupW n) :
    micro ℚ (C.logPair w z) = (C.skyMirror.pair w z).toMul :=
  C.micro_logAt w z

lemma logPair_act (a) (w z : C.sky.GroupW n) :
    C.logPair ((C.rot a).wmap n w) ((C.rot a).wmap n z) =
      (cycMod ℚ n a : ZMod n) * C.logPair w z := by
  apply micro_injective ℚ
  rw [C.micro_logPair, ← (C.rot a).map_pair C.skyMirror C.skyMirror
    (fun x => (C.swap.naturality _ a.toAlgHom.comp_algebraMap x).symm), ← C.micro_logPair]
  exact Units.ext (galois_micro ℚ _ a)

variable (n)

abbrev row : Modn n (Seat.Row r) →ₗ[ZMod n] A.ShortMW n :=
  Modn.map n C.marks.point

abbrev head : C.sky.GroupW n →+ A.ShortMW n :=
  (C.row n).toAddMonoidHom.comp leaf

structure Displays (P : Biext A.toGS A.toGS) : Prop where
  dual : P.IsDuality
  frame : Bijective (C.row n)
  matched : ∃ m : ℤ, m ≡ 1 [ZMOD n] ∧ C.Covers P C.marks.y m

variable {n}

section
omit [NeZero n]

lemma head_emit (d) : C.head n (emit d) = Modn.mk n (C.marks.point d.y) := by
  unfold head; rw [AddMonoidHom.comp_apply,leaf_emit]; rfl

lemma motion_emit (a) (d : C.sky.Raw n) :
    (C.sky.proj n ((C.rot a).motion n (emit d))).val = a • d.pt.base - d.pt.base := by
  rw [Seat.proj_val,Seat.Arrow.motion,delta_emit]
  exact map_sub (BlochPt.proj ..) _ _

lemma sky_bound (d : C.sky.Raw n) :
    n • d.pt.base = A.extend ℚ bar (C.marks.point d.y) := by
  rw [Seat.bound_base]
  exact ((C.M.moveSeat C.marks emb).g_point _).symm

end

namespace Displays

variable {C} {P : Biext A.toGS A.toGS} (D : C.Displays n P)

include D

lemma middle (x y : C.sky.H n) :
    C.logPair (incl n C.sky.u x) (incl n C.sky.u y) =
      P.eP n (C.sky.proj n x) (C.sky.proj n y) := by
  apply micro_injective ℚ
  obtain ⟨t,hl,hr⟩ := C.skyMirror.whole x.val.base y.val.base
  have hx := ntors.smul_val (C.sky.proj n x)
  have hy := ntors.smul_val (C.sky.proj n y)
  rw [C.micro_logPair,C.skyMirror.pair_middle x y t hl hr,P.micro_eP]
  obtain ⟨m,hm,-,⟨F⟩⟩ := D.matched
  refine (C.M.weil_eq (a := (C.sky.proj n x).val) (b := (C.sky.proj n y).val)
    hl hr hx hy).symm.trans ?_
  rw [← F.weil hx hy]
  have e : (m • 𝟙 A.toGS : A.toGS ⟶ A.toGS).app emb (C.sky.proj n y) =
      (C.sky.proj n y).val := by
    obtain ⟨k,hk⟩ := hm.symm.dvd
    calc
      _ = m • (C.sky.proj n y).val := by simp
      _ = _ := by rw [sub_eq_iff_eq_add.mp hk,mul_comm _ k,add_smul,mul_smul,natCast_zsmul,hy,
        smul_zero,one_smul,zero_add]
  rw [e]
  rfl

omit [NeZero n] in
lemma row_rep (x : A.ShortMW n) :
    ∃ y, Modn.mk n (C.marks.point y) = x := by
  obtain ⟨y,rfl⟩ := D.frame.surjective x
  obtain ⟨y,rfl⟩ := Modn.mk_surjective n y
  exact ⟨y,rfl⟩

lemma projects (a x v) :
    A.locMap n _ a rfl x = A.coinMk n _ v ↔
    ∃ w, C.head n w = x ∧ C.sky.proj n ((C.rot a).motion n w) = v := by
  constructor
  · obtain ⟨y,rfl⟩ := D.row_rep x
    intro he
    obtain ⟨t,ht,h⟩ := (A.locMap_eq_coinMk n a (C.marks.point y) v).mp he
    have e : n • t = (C.sky.u y).base := by
      rw [ht,Seat.u_base]
      exact (C.M.moveSeat C.marks emb).g_point _
    obtain ⟨z,rfl,k⟩ := (C.packed n).divide e
    refine ⟨emit ⟨y,z,k⟩,C.head_emit _,Subtype.ext ?_⟩
    rw [C.motion_emit]; exact h
  · rintro ⟨w,rfl,rfl⟩
    obtain ⟨d,rfl⟩ := emit_onto w
    rw [C.head_emit]
    refine (A.locMap_eq_coinMk n a (C.marks.point d.y) _).mpr ?_
    exact ⟨_,C.sky_bound d,(C.motion_emit ..).symm⟩

def exhibit : A.Exhibit P n (C.sky.GroupW n) (C.sky.H n) where
  i := incl n C.sky.u
  leaf := C.head n
  proj := C.sky.proj n
  i_inj := incl_injective ..
  leaf_surj := D.frame.surjective.comp (leaf_onto _ _ (C.packed n).surj)
  exact_leaf w := by
    change C.row n _ = 0 ↔ _
    rw [map_eq_zero_iff _ D.frame.injective]
    exact exact_incl_leaf _ _ w
  proj_surj := (C.packed n).proj_surjective
  tail_size := by
    rw [(C.packed n).card_tail, ← Nat.card_congr (Equiv.ofBijective (C.row n) D.frame),
        Seat.card_row]
  pair := C.logPair
  skew w z := micro_injective ℚ (by rw [micro_neg,C.micro_logPair,C.micro_logPair,C.skyMirror.pair_skew]; rfl)
  middle := D.middle
  middle_good := Biext.Universal.eP_nondegenerate n D.dual.1
  detect ht h := (C.packed n).tail_detected C.skyMirror ht fun w => Additive.toMul.injective
    (by rw [← C.micro_logPair,h,micro_zero]; rfl)
  act a := (C.rot a).wmap n
  act_one := C.rot_one
  act_mul := C.rot_mul
  multiplier := C.logPair_act
  continuous_act := C.rot_lc
  d a := (C.rot a).motion n
  i_d := fun a w => incl_delta _ _ _ _
  projects := D.projects
  translates a w := by
    obtain ⟨d,rfl⟩ := emit_onto w
    apply Subtype.ext
    rw [C.motion_emit, C.head_emit]
    exact (A.translation_mk n a (C.sky_bound d)).symm

abbrev profile : A.LiftProfile P n := D.exhibit.profile

lemma perfect (w : C.sky.GroupW n) (hw : ∀ z, C.skyMirror.pair w z = 0) : w = 0 := by
  apply D.exhibit.perfect
  ext z
  change C.logPair w z = C.logPair 0 z
  rw [map_zero]
  exact micro_injective ℚ (by rw [C.micro_logPair,hw,AddMonoidHom.zero_apply,micro_zero]; rfl)

end Displays
end LiftFile
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
