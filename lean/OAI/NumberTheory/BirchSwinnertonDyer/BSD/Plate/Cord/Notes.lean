module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Cord.Core
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Cord.UnitExt
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.ExtQ.Flare
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Cord.Honest

/-!
# Reading columns of extensions
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Cord
open ExtQ
open scoped TensorProduct ComplexConjugate

variable {V : Cord meshQ}

theorem Negative.fly_F (hv : V.Negative) {x} (hx : V.fly (.loop (v := ()) .F) x = x) : x = 0 := by
  have : x ∈ V.hodge.I 0 0 := by
    rw [hv.mh.good.mem_piece_iff Hodge.signal_injective, show Hodge.signal 0 0 = 1 by
      simp [Hodge.signal], one_smul]
    change (V.hodge.pulse .F) x = x
    rw [← hv.mh.loop]; exact hx
  have h : x ∈ V.hodge.F 0 := this.2.1
  rwa [hv.van, Submodule.mem_bot] at h

/-- Pushing along an injection into a negative cord detects extension classes
out of the unit. Indeed `fly F - 1` is nonsingular. -/
theorem Negative.push_injective (hv : V.Negative) {W : Cord meshQ} {f : W.space →ₗ[ℚ] V.space}
    (hf : W.HomQ V f) (hi : Function.Injective f) :
    Function.Injective (hf.push (X := unit meshQ)) := by
  have hi' := (BC.injective_bc ℂ).mpr hi
  let e : meshQ.E () () := .loop .F
  let T (X : Cord meshQ) := (X.fly e).toLinearMap - LinearMap.id
  have comm (x) : (T V) (f.baseChange ℂ x) = f.baseChange ℂ ((T W) x) := by
    change V.fly e _ - f.baseChange ℂ x = f.baseChange ℂ (W.fly e x - x)
    rw [map_sub, hf.comm]
  have hvt : Function.Injective (T V) := (injective_iff_map_eq_zero _).mpr fun x hx =>
    hv.fly_F (sub_eq_zero.mp hx)
  have hwt : Function.Surjective (T W) :=
    LinearMap.injective_iff_surjective.mp fun x y h =>
      hi' (hvt (by rw [comm, comm, h]))
  rw [injective_iff_map_eq_zero]
  intro c
  obtain ⟨r,rfl⟩ := Ext.mk_surj _ _ c
  rw [hf.push_mk_unit_zero, Ext.mk_unit_zero]
  rintro ⟨y,hy⟩
  have : y () ∈ LinearMap.range f := by
    obtain ⟨u,hu⟩ := hwt (Edge.note r e)
    rw [← emb_mem ℂ, BC.bc_range]
    refine ⟨u, hvt ?_⟩
    rw [comm, hu]
    exact (hy e).symm
  obtain ⟨x,hx⟩ := this
  refine ⟨fun _ => x, fun {v w} d => hi' ?_⟩
  cases v; cases w
  rw [map_sub, hf.comm, baseChange_emb, hx]
  exact hy d

/-! ## Chips on honest extensions -/
variable {U : Cord meshQ}

namespace Hom
variable {p : U.space →ₗ[ℚ] ℚ} (hp : U.HomQ (unit meshQ) p)
include hp

theorem aug_fly (e : meshQ.E () ()) (x) :
    p.baseChange ℂ (U.fly e x) = p.baseChange ℂ x := hp.comm e x

theorem aug_real_bc (hu : U.Honest) (x) :
    p.baseChange ℂ (U.real.baseChange ℂ x) = p.baseChange ℂ x := by
  rw [← hu.fly_conj default x, hp.aug_fly]

theorem aug_real (hu : U.Honest) (x) : p (U.real x) = p x := by
  apply emb_injective ℂ
  simpa using hp.aug_real_bc hu (emb ℂ x)

theorem aug_gal (hu : U.Honest) (ℓ g x) :
    p.baseChange _ (U.gal ℓ g x) = p.baseChange _ x := by
  apply changeV_injective (padArch ℓ)
  rw [changeV_baseChange, ← changeL_changeV, ← (hu.flight ℓ g).gal, changeV_baseChange]
  exact hp.aug_fly ..

end Hom

namespace SeqQ
variable {i : V.space →ₗ[ℚ] U.space} {p : U.space →ₗ[ℚ] ℚ}
variable (h : V.SeqQ U (unit meshQ) i p)
include h

theorem exists_real_lift (hu : U.Honest) :
    ∃ x, p x = 1 ∧ U.real x = x := by
  obtain ⟨x,hx⟩ := h.surj () (1 : ℚ)
  change p x = 1 at hx
  refine ⟨(2 : ℚ)⁻¹ • (x + U.real x), ?_, ?_⟩
  · rw [map_smul, map_add, h.right.aug_real hu, hx]
    norm_num
  · rw [map_smul, map_add, hu.real_inv, add_comm]

theorem exists_F_lift (hu : U.Honest) :
    ∃ x ∈ U.hodge.F 0, p.baseChange ℂ x = emb ℂ (1 : ℚ) := by
  obtain ⟨y,hy⟩ := h.bc_surj ℂ () (emb ℂ (1 : ℚ))
  have h1 : (unit meshQ).Honest := hu.of_surjective h.right (h.surj ())
  have hi : p.baseChange ℂ y ∈ (unit meshQ).hodge.I 0 0 := by
    rw [h1.good.mem_piece_iff Hodge.signal_injective, show Hodge.signal 0 0 = 1 by
      simp [Hodge.signal], one_smul]
    exact (h1.mh.loop_apply .F _).symm
  obtain ⟨x,hx,hxy⟩ :=
    ((h.right.filteredQ hu h1).strict hu.good h1.good).lifts_f 0 y hi.2.1
  exact ⟨x,hx,hxy.trans hy⟩

theorem F_ext (hv : V.Negative) (hu : U.Honest) {x y}
    (hx : x ∈ U.hodge.F 0) (hy : y ∈ U.hodge.F 0)
    (e : p.baseChange ℂ x = p.baseChange ℂ y) : x = y := by
  obtain ⟨v,he⟩ := (h.bc_ex ℂ () (x-y)).mp (by erw [map_sub, e, sub_self])
  have ht := (h.left.filteredQ hv.toHonest hu).reflects hv.good hu.good (h.bc_inj ℂ ())
  change i.baseChange ℂ v = _ at he
  have h0 := (ht.f 0 v).mp (he.symm ▸ Submodule.sub_mem _ hx hy)
  rw [hv.van, Submodule.mem_bot] at h0
  rw [← sub_eq_zero, ← he, h0, map_zero]

theorem chip_col (hu : U.Honest)
    (v : U.space) (hv : p v = 1) :
    ∃ c : V.Letter, (emb ℂ v - i.baseChange ℂ c.arch ∈ U.hodge.F 0) ∧
      ∀ ℓ g, U.gal ℓ g (emb _ v) - emb _ v = i.baseChange _ (c.z ℓ g) := by
  obtain ⟨f,hf,hpf⟩ := h.exists_F_lift hu
  obtain ⟨a,ha⟩ := (h.bc_ex ℂ () (emb ℂ v - f)).mp (by
    erw [map_sub, baseChange_emb, hv, hpf, sub_self])
  have this (ℓ g) : ∃ z, U.gal ℓ g (emb _ v) - emb _ v = i.baseChange _ z := by
    obtain ⟨z,hz⟩ := (h.bc_ex _ () (U.gal ℓ g (emb _ v) - emb _ v)).mp
      (by erw [map_sub, h.right.aug_gal hu, sub_self])
    exact ⟨_,hz.symm⟩
  choose z hz using this
  refine ⟨⟨a,z⟩, ?_, hz⟩
  change emb ℂ v - i.baseChange ℂ a ∈ U.hodge.F 0
  rwa [ha, sub_sub_cancel]

theorem exists_chip (hv : V.Negative) (hu : U.Honest) :
    ∃ C : V.Chip, C.cls = h.cls := by
  obtain ⟨v,hv1,hvr⟩ := h.exists_real_lift hu
  obtain ⟨c,hc,hz⟩ := h.chip_col hu v hv1
  exact ⟨⟨U,i,p,h,hv,hu,v,hv1,hvr,c,hc,hz⟩,rfl⟩

end SeqQ

namespace Chip
variable (C : V.Chip)

/-- Filtered lift of one. -/
def fil : ℂ ⊗[ℚ] C.U.space := emb ℂ C.lift - C.i.baseChange ℂ C.col.arch

theorem fil_mem : C.fil ∈ C.U.hodge.F 0 := C.arch

theorem p_fil : C.p.baseChange ℂ C.fil = emb ℂ (1 : ℚ) := by
  erw [fil, map_sub, baseChange_emb, p_lift, C.seq.bc_zero ℂ (), sub_zero]

theorem row_fil : BC.row C.p C.fil = 1 := by simp [BC.row, p_fil]

theorem fil_eq {x} (hx : x ∈ C.U.hodge.F 0) (e : BC.row C.p x = 1) : C.fil = x :=
  C.seq.F_ext C.neg C.honest C.fil_mem hx
    ((aug ℂ).injective (C.row_fil.trans e.symm))

theorem fil_line {x} (hx : x ∈ C.U.hodge.F 0) :
    BC.row C.p x • C.fil = x := by
  apply C.seq.F_ext C.neg C.honest (Submodule.smul_mem _ _ C.fil_mem) hx
  apply (aug ℂ).injective
  change BC.row C.p _ = BC.row C.p x
  rw [map_smul, row_fil, smul_eq_mul, mul_one]

theorem real_fil :
    C.U.real.baseChange ℂ C.fil = changeV conj C.fil := by
  have e : C.U.real.baseChange ℂ (changeV conj C.fil) = C.fil :=
    C.seq.F_ext C.neg C.honest (C.honest.real.filtration _ C.fil_mem) C.fil_mem (by
      rw [C.seq.right.aug_real_bc C.honest, ← changeV_baseChange, p_fil, changeV_emb])
  conv_lhs => rw [← e]
  rw [← Module.End.mul_apply, ← LinearMap.baseChange_mul,
    C.honest.real_sq, LinearMap.baseChange_one, Module.End.one_apply]

theorem real_arch :
    V.real.baseChange ℂ C.col.arch = changeV conj C.col.arch := by
  apply C.seq.bc_inj ℂ ()
  have h := C.real_fil
  rw [fil, map_sub, baseChange_emb, C.real_lift, map_sub, changeV_emb,
    sub_right_inj, changeV_baseChange] at h
  rw [← h, ← C.neg.toHonest.fly_conj default, ← C.honest.fly_conj default, C.seq.left.comm]

theorem z_conj (ℓ) : C.col.z ℓ qbarConj = 0 := by
  apply C.seq.bc_inj _ ()
  rw [← C.gal, ← C.honest.real.gal, baseChange_emb, C.real_lift, sub_self, map_zero]

theorem good : C.col.Good where
  real := C.real_arch
  cocycle ℓ := by
    constructor
    · intro g h
      apply C.seq.bc_inj _ ()
      rw [← C.gal, map_add, C.seq.left.gal C.neg.toHonest C.honest,
        ← C.gal, ← C.gal, C.honest.mul, Module.End.mul_apply, map_sub]
      abel
    · intro e
      let e' := e ∘ₗ (C.seq.r ()).baseChange _
      refine ((C.honest.cont ℓ (emb _ C.lift) e').sub
        (continuous_const (y := e' (emb _ C.lift)))).congr ?_
      intro g
      simp only [Pi.sub_apply]
      rw [← map_sub, C.gal]
      dsimp [e']
      rw [C.seq.bc_ri _ ()]

theorem imag_fil : imag C.fil = -C.i.baseChange ℂ (imag C.col.arch) := by
  rw [fil, imag_sub, imag_emb, zero_sub, baseChange_imag]

theorem imag_arch_eq {x y} (hx : x ∈ C.U.hodge.F 0) (hp : BC.row C.p x = 1)
    (hi : imag x = C.i.baseChange ℂ y) : imag C.col.arch = -y := by
  apply C.seq.bc_inj ℂ ()
  rw [map_neg, ← hi, ← C.fil_eq hx hp, C.imag_fil, neg_neg]

theorem compare_lift (ℓ : Nat.Primes)
    {w : ℚ_[ℓ.val] ⊗[ℚ] C.U.space} (hw : BC.row C.p w = 1)
    {z : GalAbs ℚ → _} (hz : ∀ g, C.U.gal ℓ g w - w = C.i.baseChange _ (z g)) :
    ∃ v, ∀ g, C.col.z ℓ g - z g = V.gal ℓ g v - v := by
  obtain ⟨v,hv⟩ := (C.seq.bc_ex _ () (emb _ C.lift - w)).mp (by
    rw [map_sub, sub_eq_zero]
    apply (aug _).injective
    change BC.row C.p (emb _ C.lift) = BC.row C.p w
    rw [row_emb, C.p_lift, hw, Rat.cast_one])
  refine ⟨v,fun g => C.seq.bc_inj _ () ?_⟩
  rw [map_sub, ← hz, ← C.gal, map_sub, C.seq.left.gal C.neg.toHonest C.honest, hv, map_sub]
  abel

/-- Projection onto kernel reading zero on the chosen lift. -/
@[no_expose] def clip : C.U.space →ₗ[ℚ] V.space :=
  C.seq.r () - C.p.smulRight (C.seq.r () C.lift)

theorem clip_lift : C.clip C.lift = 0 := by simp [clip, C.p_lift]

theorem i_clip (x) :
    C.i (C.clip x) = x - C.p x • C.lift := by
  have h : C.p (x - C.p x • C.lift) = 0 := by simp [C.p_lift]
  simpa [clip] using C.seq.ir () _ h

variable {K : Type} [Field K] [CharZero K]

theorem i_clip_bc (x) :
    C.i.baseChange K (C.clip.baseChange K x) = x - BC.row C.p x • emb _ C.lift := by
  induction x using induction_emb with
  | emb x =>
    rw [baseChange_emb, baseChange_emb, C.i_clip, map_sub, row_emb, Rat.cast_smul_eq_qsmul, map_smul]
  | add => simp [*, add_smul]; abel
  | smul => simp [*, smul_sub, mul_smul]

theorem clip_fil (x) (hx : x ∈ C.U.hodge.F 0) :
    C.clip.baseChange ℂ x + BC.row C.p x • C.col.arch = 0 := by
  apply C.seq.bc_inj ℂ ()
  rw [map_add, C.i_clip_bc, map_smul, map_zero, sub_add, sub_eq_zero, ← smul_sub]
  exact (C.fil_line hx).symm

theorem clip_gal (ℓ g x) :
    C.clip.baseChange _ (C.U.gal ℓ g x) =
      V.gal ℓ g (C.clip.baseChange _ x) + BC.row C.p x • C.col.z ℓ g := by
  have h : BC.row C.p (C.U.gal ℓ g x) = BC.row C.p x :=
    congrArg (aug _) (C.seq.right.aug_gal C.honest ℓ g x)
  apply C.seq.bc_inj _ ()
  rw [map_add, C.i_clip_bc, h, C.seq.left.gal C.neg.toHonest C.honest, C.i_clip_bc, map_smul,
    ← C.gal, map_sub, map_smul, smul_sub]
  abel

end Chip

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Cord
