module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Core
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.GF.Forms

/-!
# Packet field for a full-level modular curve

`Pond D` is the field of weight-zero packets: a meromorphic modular
function for each marking, with covariance for the modular group
and Galois acting on q-expansions.
`Shore D` is its subring where the functions are holomorphic on ℍ.
These will serve as function field and coordinate ring of the affine
curve over ℚ.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Y

open BSD.Modular GF Auto
open scoped UpperHalfPlane

variable (D : ℕ) [NeZero D]

private def packets : Subring (Label D → Mer) where
  carrier := {f | Weight D 0 (fun A => f A.gl)}
  zero_mem' := Weight.zero
  add_mem' := Weight.add
  neg_mem' := Weight.neg
  one_mem' := Weight.one
  mul_mem' := Weight.mul

public def Pond : Type := packets D

private lemma spread {f : GL2 (ZMod D) → Mer} (h : Weight D 0 f)
    (a b) (ha : f a = 0) : f b = 0 := by
  obtain ⟨γ,σ,e⟩ := exists_red_dmat D (a⁻¹ * b)
  obtain ⟨s,p,q⟩ := h.q (a * GF.red D γ) σ
  rw [mul_assoc,e,mul_inv_cancel_left] at q
  rw [q.zero_iff,map_eq_zero,← p.zero_iff]
  simpa [ha] using (h.slash a γ).symm

private lemma pondField : IsField (packets D) := by
  refine ⟨exists_pair_ne _,mul_comm,?_⟩
  rintro ⟨f,h⟩ hf
  change Weight D 0 _ at h
  refine ⟨⟨fun M => (f M)⁻¹,h.inv⟩,Subtype.ext (funext fun M => mul_inv_cancel₀ ?_)⟩
  intro he
  exact hf (Subtype.ext (funext fun N =>
    spread D h (GL2.gl.symm M) (GL2.gl.symm N) he))

public section

namespace Pond

@[no_expose] instance : Field (Pond D) := (pondField D).toField

variable {D}

/-- Entry at a marking, into meromorphic functions on ℍ. -/
def mer (M : Label D) : Pond D →+* Mer where
  toFun f := (show (packets D) from f).val M
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

lemma mer_injective (M : Label D) : Function.Injective (mer M) := (mer M).injective

lemma weight (f : Pond D) : Weight D 0 (fun A => mer A.gl f) :=
  (show (packets D) from f).property

instance : CharZero (Pond D) := (mer (D := D) 1).charZero

def mk (f : Label D → Mer) (h : Weight D 0 (fun A => f A.gl)) : Pond D :=
  (⟨f,h⟩ : packets D)

lemma mer_mk (f : Label D → Mer) (h) (M) : mer M (mk f h) = f M := by rfl

private def val (M : Label D) (f : Pond D) : F :=
  f.weight.toF (GL2.gl.symm M)

private lemma mer_val (M : Label D) (f : Pond D) : F.mer (val M f) = mer M f :=
  f.weight.mer_toF (GL2.gl.symm M)

/-- Entry at a marking, as modular function. -/
def entry (M : Label D) : Pond D →+* F where
  toFun := val M
  map_one' := F.ext (by simp [mer_val])
  map_zero' := F.ext (by simp [mer_val])
  map_add' _ _ := F.ext (by simp [mer_val])
  map_mul' _ _ := F.ext (by simp [mer_val])

lemma mer_entry (M : Label D) (f : Pond D) : F.mer (entry M f) = mer M f := mer_val ..

lemma level (M : Label D) (f : Pond D) : (entry M f).Level D :=
  f.weight.level (GL2.gl.symm M)

lemma slash (f : Pond D) (γ : Mob) (M) :
    F.slash (GQ.int γ) (entry M f) = entry (M * incl D (Esis.red D γ)) f :=
  f.weight.slash_toF (GL2.gl.symm M) γ

lemma hasQ (f : Pond D) (M) :
    (mer M f).HasQ D (F.qexp D (entry M f)) := by
  rw [← mer_entry]
  exact (level M f).hasQ (NeZero.pos D)

private def relabel (g : Label D) (f : Pond D) : Pond D :=
  mk (fun M => mer (g*M) f) (f.weight.left (GL2.gl.symm g))

private lemma mer_relabel (g M : Label D) (f : Pond D) :
    mer M (relabel g f) = mer (g*M) f := mer_mk ..

/-- Deck operation pulling functions by the left marking change. -/
def pull (g : Label D) : Pond D →+* Pond D where
  toFun := relabel g
  map_one' := (mer_injective 1) (by simp [mer_relabel])
  map_zero' := (mer_injective 1) (by simp [mer_relabel])
  map_add' _ _ := (mer_injective 1) (by simp [mer_relabel])
  map_mul' _ _ := (mer_injective 1) (by simp [mer_relabel])

lemma mer_pull (g M : Label D) (f : Pond D) :
    mer M (pull g f) = mer (g*M) f := mer_relabel ..

lemma entry_pull (g M : Label D) (f : Pond D) :
    entry M (pull g f) = entry (g*M) f :=
  F.ext (by rw [mer_entry,mer_pull,mer_entry])

lemma pull_one (f : Pond D) : pull 1 f = f :=
  (mer_injective 1) (by rw [mer_pull,one_mul])

lemma pull_mul (g h : Label D) (f : Pond D) :
    pull (g*h) f = pull h (pull g f) :=
  (mer_injective 1) (by simp [mer_pull])

def hol (D : ℕ) [NeZero D] : Subalgebra ℚ (Pond D) where
  carrier := {f | ∀ M, (mer M f).Hol}
  add_mem' h k M := by rw [map_add]; exact (h M).add (k M)
  mul_mem' h k M := by rw [map_mul]; exact (h M).mul (k M)
  algebraMap_mem' r M := by
    rw [eq_ratCast, map_ratCast]
    exact map_ratCast (algebraMap ℂ Mer) r ▸ Mer.hol_const _

end Pond

def Shore : Type := Pond.hol D

namespace Shore

@[no_expose] instance : CommRing (Shore D) := inferInstanceAs (CommRing (Pond.hol D))

@[no_expose] instance : Algebra ℚ (Shore D) := inferInstanceAs (Algebra ℚ (Pond.hol D))

@[no_expose] instance : Algebra (Shore D) (Pond D) :=
  (Pond.hol D).val.toRingHom.toAlgebra

variable {D}

/-- View a regular function in the field. -/
@[expose] def cast : Shore D →+* Pond D := algebraMap _ _

lemma injective : Function.Injective (cast (D := D)) := Subtype.val_injective

instance : IsDomain (Shore D) := injective.isDomain _

instance : CharZero (Shore D) := cast.charZero

@[expose] def mer (M : Label D) : Shore D →+* Mer := (Pond.mer M).comp cast

@[expose] def entry (M : Label D) : Shore D →+* F := (Pond.entry M).comp cast

lemma mer_entry (M : Label D) (f : Shore D) : F.mer (entry M f) = mer M f :=
  Pond.mer_entry ..

lemma weight (f : Shore D) : Weight D 0 (fun A => mer A.gl f) := Pond.weight _

lemma hol (f : Shore D) (M) : (mer M f).Hol :=
  (show Pond.hol D from f).property M

lemma mer_injective (M : Label D) : Function.Injective (mer M) :=
  (Pond.mer M).injective.comp injective

/-- Make a regular function. -/
def mk (f : Label D → Mer) (h : Weight D 0 (fun A => f A.gl)) (r : ∀ M, (f M).Hol) :
    Shore D :=
  (⟨Pond.mk f h,r⟩ : Pond.hol D)

lemma mer_mk (f : Label D → Mer) (h r) (M) : mer M (mk f h r) = f M := by rfl

lemma of_hol (f : Pond D) (h : ∀ M, (Pond.mer M f).Hol) :
    ∃ a : Shore D, cast a = f :=
  ⟨(⟨f,h⟩ : Pond.hol D),rfl⟩

/-- Evaluation on the upper half-plane. -/
def eval (M : Label D) (z : ℂ) : Shore D →+* ℂ where
  toFun f := mer M f (UpperHalfPlane.ofComplex z)
  map_one' := by rw [map_one, Mer.one_apply]
  map_zero' := by rw [map_zero, Mer.zero_apply]
  map_add' f g := by rw [map_add]; exact (hol f M _).add_apply (hol g M _)
  map_mul' f g := by rw [map_mul]; exact (hol f M _).mul_apply (hol g M _)

lemma eval_eq (M : Label D) (z : ℂ) (f : Shore D) :
    eval M z f = mer M f (UpperHalfPlane.ofComplex z) := by rfl

lemma eval_coe (M : Label D) (z : ℍ) (f : Shore D) : eval M z f = mer M f z := by
  rw [eval_eq, UpperHalfPlane.ofComplex_apply]

lemma analytic (M) (f : Shore D) {z : ℂ} (hz : 0 < z.im) :
    AnalyticAt ℂ (fun w => eval M w f) z :=
  hol f M ⟨z,hz⟩

lemma eval_inj (M : Label D) {f g : Shore D}
    (h : ∀ z : ℂ, 0 < z.im → eval M z f = eval M z g) : f = g :=
  mer_injective M (Mer.ext fun z => by rw [← eval_coe,← eval_coe,h z z.im_pos])

lemma eval_switch (γ : Mob) (M : Label D) {z : ℂ} (hz : 0 < z.im) :
    eval (tag γ M) (mz γ z) = eval M z := by
  let w : ℍ := ⟨z,hz⟩
  ext f
  rw [mz_smul γ w,eval_coe,eval_coe M w]
  have e := f.weight.slash_apply (fun _ => hol f _) (GL2.gl.symm (tag γ M)) γ w
  rw [zpow_zero,one_mul] at e
  exact e.trans (show mer (tag γ M * incl D (Esis.red D γ)) f w = _ by simp [tag])

/-- Deck operation. -/
def pull (g : Label D) : Shore D →+* Shore D :=
  (Pond.pull g).restrict (Pond.hol D) (Pond.hol D) (fun _ hf M => by rw [Pond.mer_pull]; exact hf _)

lemma cast_pull (g : Label D) (f : Shore D) :
    cast (pull g f) = Pond.pull g (cast f) := by rfl

lemma mer_pull (g M : Label D) (f : Shore D) :
    mer M (pull g f) = mer (g*M) f :=
  Pond.mer_pull ..

lemma eval_pull (g M : Label D) (z : ℂ) (f : Shore D) :
    eval M z (pull g f) = eval (g*M) z f := by rw [eval_eq,eval_eq,mer_pull]

lemma pull_one (f : Shore D) : pull 1 f = f :=
  injective (Pond.pull_one _)

lemma pull_mul (g h : Label D) (f : Shore D) :
    pull (g*h) f = pull h (pull g f) :=
  injective (Pond.pull_mul ..)

lemma unit_of_eval {f : Shore D}
    (h : ∀ M (z : ℂ), 0 < z.im → eval M z f ≠ 0) : IsUnit f := by
  obtain ⟨g,e⟩ := of_hol (cast f)⁻¹ fun M => by
    rw [map_inv₀]
    exact Mer.hol_inv (fun z => eval_coe M z f ▸ h M z z.im_pos)
  refine isUnit_iff_exists_inv.mpr ⟨g,injective ?_⟩
  have hf : f ≠ 0 := fun he => h 1 Complex.I (by simp) (by rw [he,map_zero])
  rw [map_mul,e,mul_inv_cancel₀ ((map_ne_zero_iff _ injective).mpr hf),map_one]

/-- j-invariant. -/
def j (D : ℕ) [NeZero D] : Shore D :=
  mk (fun _ => F.j.mer) (F.wt_j.lift_const D) (fun _ => F.hol_j)

lemma mer_j (M : Label D) : mer M (j D) = F.j.mer := mer_mk ..

lemma entry_j (M : Label D) : entry M (j D) = F.j :=
  F.ext (by rw [mer_entry,mer_j])

lemma eval_j (M : Label D) (z : ℍ) : eval M z (j D) = F.j.mer z := by rw [eval_coe,mer_j]

lemma pull_j (g : Label D) : pull g (j D) = j D :=
  mer_injective 1 (by rw [mer_pull,mer_j,mer_j])

/-- Root of unity recording the determinant. -/
def spoke (D : ℕ) [NeZero D] : Shore D := by
  refine mk (fun M => algebraMap ℂ Mer (root D (Matrix.GeneralLinearGroup.det M).val)) ?_
    (fun _ => Mer.hol_const _)
  change Weight D 0 (fun A => algebraMap ℂ Mer (root D A.det.val))
  refine Weight.of_apply (fun _ => Mer.hol_const _) ?_ (fun A σ => ?_)
  · intros; simp
  · refine ⟨_, Mer.q_const (NeZero.pos _) _, ?_⟩
    rw [map_mul,det_dmat,Units.val_mul,← map_root]
    rw [coeffMap_algebraMap]
    exact Mer.q_const (NeZero.pos _) _

lemma mer_spoke (M : Label D) :
    mer M (spoke D) = algebraMap ℂ Mer (root D (Matrix.GeneralLinearGroup.det M).val) :=
  mer_mk ..

lemma eval_spoke (M : Label D) (z : ℂ) :
    eval M z (spoke D) = root D (Matrix.GeneralLinearGroup.det M).val := by
  rw [eval_eq,mer_spoke,Mer.algebraMap_apply]

end Shore
end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Y
