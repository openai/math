module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Input
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobCBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobRCKAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPD
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.ProfileAPI

/-!
# Basic API for variation spaces

`Feed.Bound` for upper bounds (real or complex perturbations);
packing regular real perturbations as Psy (profile), Force, etc.
In particular parameterize all regular real perturbations with
periodic forcing, using `Dose` for rates, profile, force together:
`Dose.send` is linear; `Dose.bound`, `Dose.reg`, `Dose.periodic`
on its image; and use `Feed.dose` to pack under the corresponding
hypotheses.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false
public section
noncomputable section

namespace Aug

open Set
open Source (Config Profile)

variable {c : Config} {B B' : Set (X 3)} {L r r' : ℝ} {h h' : ℕ}

theorem Box.empty : Box ∅ :=
  ⟨isCompact_empty, fun _ => False.elim⟩

theorem Box.union (hB : Box B) (hB' : Box B') : Box (B ∪ B') :=
  ⟨hB.compact.union hB'.compact, fun x => Or.rec (hB.off x) (hB'.off x)⟩

theorem Box.tsupp {φ : Profile} (hφ : Source.Valid φ) : Box (tsupport φ) :=
  Box.of_axis hφ.compact hφ.offAxis

section

variable {E F ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem normCK {v : CKSpace h (univ : Set E) F} (hv : CBd h v.val r) :
    ‖v‖ ≤ r := by
  obtain ⟨w, hw, he⟩ := hv.ckBd univ
  rwa [v.ext (he.mono subset_closure)]

private theorem mkCK {f : E → F} (hf : CBd h f r) :
    ∃ v : CKSpace h univ F, v.val = f := by
  obtain ⟨v, _, he⟩ := hf.ckBd univ
  rw [interior_univ, closure_univ] at he
  exact ⟨v, funext (fun x => (he (mem_univ x)).symm)⟩

end

namespace Force

theorem cBd (f : Force h) : CBd h f.val ‖f‖ :=
  ckBd_univ_iff.mp f.ckBd

variable {f : Tensor ℝ}

theorem val_pack (hf : CBd h f r) : (Force.pack h f).val = f :=
  Classical.epsilon_spec (p := fun v : Force h => v.val = f) (mkCK hf)

theorem norm_pack (hf : CBd h f r) : ‖Force.pack h f‖ ≤ r :=
  normCK (by rw [val_pack hf]; exact hf)

end Force

namespace PerForce

theorem cBd (f : PerForce c L) : CBd (forceReg c) f.val.val ‖f‖ :=
  Force.cBd f.val

theorem periodic (f : PerForce c L) : Cyl.Periodic f.val.val L :=
  Submodule.span_induction (p := fun (f : Force _) _ => Cyl.Periodic f.val L)
    (fun _ h => h) (fun _ => rfl)
    (fun _ _ _ _ h j x => congrArg₂ (· + ·) (h x) (j x))
    (fun a _ _ h x => congrArg (a • ·) (h x)) f.prop

variable {f : Tensor ℝ} (hf : CBd (forceReg c) f r) (hp : Cyl.Periodic f L)
include hf hp

theorem val_pack : (pack c L f).val.val = f := by
  apply Classical.epsilon_spec (p := fun v : PerForce c L => v.val.val = f)
  obtain ⟨v, e⟩ := mkCK hf
  have : Cyl.Periodic v.val L := e.symm ▸ hp
  exact ⟨⟨v, Submodule.subset_span this⟩, e⟩

theorem norm_pack : ‖pack c L f‖ ≤ r :=
  normCK (v := (pack c L f).val) (by rw [val_pack hf hp]; exact hf)

end PerForce

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Valid.cBd {f : Profile} (hf : Source.Valid f) (n : ℕ) :
    ∃ r, CBd n f r :=
  CBd.exists_of_compact hf.compact <| contDiff_iff_contDiffAt.mpr fun x =>
    (hf.smooth x (mem_univ x)).lower (l := ↑n) le_top

private theorem ts0 {E : Type} [Zero E] : tsupport (0 : X 3 → E) ⊆ B := by
  rw [tsupport_zero]
  exact empty_subset _

namespace Psy

theorem ext {x y : Psy c B} (h : x.funOf = y.funOf) : x = y :=
  Subtype.ext (CKSpace.ext (fun z _ => congrFun h z))

variable (x : Psy c B)

theorem cBd : CBd (profileReg c) x.funOf ‖x‖ :=
  ckBd_univ_iff.mp x.val.ckBd

theorem valid : Source.Valid x.funOf :=
  Submodule.span_induction
    (p := fun (v : CKSpace (profileReg c) univ (X 2)) _ => Source.Valid v.val)
    (fun _ h => h.1) Source.Valid.zero (fun _ _ _ _ => Source.Valid.add)
    (fun a _ _ h => Source.Valid.smul h a) x.prop

theorem support : tsupport x.funOf ⊆ B :=
  Submodule.span_induction (R := ℝ)
    (p := fun (v : CKSpace (profileReg c) univ (X 2)) _ => tsupport v.val ⊆ B)
    (fun _ h => h.2) ts0 (fun v w _ _ h j => (tsupport_add v.val w.val).trans (union_subset h j))
    (fun a v _ h => (tsupport_smul_subset_right (fun _ => a) v.val).trans h) x.prop

variable {φ : Profile} (hφ : Source.Valid φ) (hs : tsupport φ ⊆ B)
include hφ hs

theorem fun_pack (c : Config) : (pack c B φ).funOf = φ := by
  apply Classical.epsilon_spec (p := fun x : Psy c B => x.funOf = φ)
  obtain ⟨r, hr⟩ := hφ.cBd (profileReg c)
  obtain ⟨v, e⟩ := mkCK hr
  exact ⟨⟨v, Submodule.subset_span ⟨e.symm ▸ hφ, e.symm ▸ hs⟩⟩, e⟩

theorem norm_pack (hv : CBd (profileReg c) φ r) : ‖pack c B φ‖ ≤ r :=
  normCK (v := (pack c B φ).val) (show CBd _ (pack c B φ).funOf _ by
    rwa [fun_pack hφ hs c])

end Psy

namespace Feed.Bound

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {u v : Feed E}

theorem zero : Bound c B h 0 (0 : Feed E) :=
  ⟨norm_zero.le, ts0, CBd.zero, CBd.zero⟩

variable (hu : Bound c B h r u)
include hu

theorem nonneg : 0 ≤ r := hu.force.nonneg

theorem mono (hr : r ≤ r') : Bound c B h r' u :=
  ⟨hu.speed.trans hr, hu.support, hu.profile.mono hr, hu.force.mono hr⟩

theorem widen (hB : B ⊆ B') : Bound c B' h r u :=
  {hu with support := hu.support.trans hB}

theorem lower (hh : h' ≤ h) : Bound c B h' r u :=
  {hu with force := hu.force.lower hh}

theorem add (hv : Bound c B h r' v) : Bound c B h (r+r') (u+v) :=
  ⟨(norm_add_le ..).trans (add_le_add hu.speed hv.speed),
    (tsupport_add ..).trans (union_subset hu.support hv.support),
    hu.profile.add hv.profile, hu.force.add hv.force⟩

theorem smul {𝕜 : Type} [NormedField 𝕜] [NormedSpace 𝕜 E] [SMulCommClass ℝ 𝕜 E]
    (a : 𝕜) : Bound c B h (‖a‖ * r) (a • u) :=
  ⟨(norm_smul_le ..).trans (mul_le_mul_of_nonneg_left hu.speed (norm_nonneg _)),
    (tsupport_smul_subset_right (fun _ => a) _).trans hu.support,
    hu.profile.const_smul a, hu.force.const_smul a⟩

theorem neg : Bound c B h r (-u) := by
  simpa only [norm_neg, norm_one, one_mul, neg_smul, one_smul] using hu.smul (-1 : ℝ)

theorem sub (hv : Bound c B h r' v) : Bound c B h (r+r') (u-v) := by
  rw [sub_eq_add_neg]
  exact hu.add hv.neg

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem map (A : E →L[ℝ] F) (hA : ∀ x, ‖A x‖ ≤ ‖x‖) :
    Bound c B h r (u.map A) := by
  have ha := A.opNorm_le_bound zero_le_one (fun x => (hA x).trans (one_mul _).symm.le)
  have hr := (mul_le_mul_of_nonneg_right ha hu.nonneg).trans (one_mul _).le
  refine ⟨(pi_norm_le_iff_of_nonneg hu.nonneg).mpr (fun i => (hA _).trans ?_),
    (tsupport_comp_subset (g := fun v : Fin 2 → E => A ∘ v) (funext fun _ => A.map_zero) _).trans
      hu.support,
    CBd.pi_iff.mpr ⟨hu.nonneg, fun i => (((CBd.pi_iff.mp hu.profile).2 i).clm A).mono hr⟩,
    CBd.pi_iff.mpr ⟨hu.nonneg, fun i => (((CBd.pi_iff.mp hu.force).2 i).clm A).mono hr⟩⟩
  exact (norm_le_pi_norm u.speed i).trans hu.speed

omit hu

theorem ofReal {u : Feed ℝ} (hu : Bound c B h r u) : Bound c B h r u.ofReal :=
  hu.map Complex.ofRealCLM (fun x => (Complex.norm_real x).le)

theorem re {u : Feed ℂ} (hu : Bound c B h r u) : Bound c B h r u.re :=
  hu.map Complex.reCLM Complex.abs_re_le_norm

theorem im {u : Feed ℂ} (hu : Bound c B h r u) : Bound c B h r u.im :=
  hu.map Complex.imCLM Complex.abs_im_le_norm

end Feed.Bound

namespace Feed.Reg

theorem zero : Reg h 0 :=
  ⟨Source.Valid.zero, _, CBd.zero⟩

variable {u v : Feed ℝ} (hu : Reg h u)
include hu

theorem lower (hh : h' ≤ h) : Reg h' u :=
  let ⟨_, hf⟩ := hu.force
  ⟨hu.profile, _, hf.lower hh⟩

theorem add (hv : Reg h v) : Reg h (u+v) :=
  let ⟨_, hf⟩ := hu.force
  let ⟨_, hg⟩ := hv.force
  ⟨Source.Valid.add hu.profile hv.profile, _, hf.add hg⟩

theorem smul (a : ℝ) : Reg h (a • u) :=
  let ⟨_, hf⟩ := hu.force
  ⟨Source.Valid.smul hu.profile a, _, hf.const_smul a⟩

theorem neg : Reg h (-u) := by
  simpa only [neg_smul, one_smul] using hu.smul (-1)

theorem sub (hv : Reg h v) : Reg h (u-v) := by
  rw [sub_eq_add_neg]
  exact hu.add hv.neg

theorem bounded (c : Config) : ∃ (B : Set (X 3)) (r : ℝ), Box B ∧ Bound c B h r u :=
  let ⟨_, hf⟩ := hu.force
  let ⟨_, hp⟩ := hu.profile.cBd (profileReg c)
  ⟨_, _, Box.tsupp hu.profile, le_max_left .., Subset.rfl,
    hp.mono ((le_max_left ..).trans (le_max_right ..)),
    hf.mono ((le_max_right ..).trans (le_max_right ..))⟩

end Feed.Reg

namespace Dose

variable (d e : Dose c B L)

theorem send_zero (move : Bool) : send move (0 : Dose c B L) = 0 := by
  cases move <;> rfl

theorem send_add (move : Bool) : (d+e).send move = d.send move + e.send move := by
  cases move
  · exact Prod.ext (add_zero _).symm rfl
  rfl

theorem send_smul (a : ℝ) (move : Bool) : (a • d).send move = a • d.send move := by
  cases move
  · exact Prod.ext (smul_zero a).symm rfl
  rfl

theorem periodic (move : Bool) : Cyl.Periodic (d.send move).force L :=
  PerForce.periodic d.2.2

theorem bound (move : Bool) : Feed.Bound c B (forceReg c) ‖d‖ (d.send move) := by
  refine ⟨?_, d.2.1.support,
    d.2.1.cBd.mono ((le_max_left ..).trans (le_max_right ..)),
    d.2.2.cBd.mono ((le_max_right ..).trans (le_max_right ..))⟩
  cases move
  · exact norm_zero.le.trans (norm_nonneg _)
  · exact le_max_left ..

theorem reg (move : Bool) : Feed.Reg (forceReg c) (d.send move) :=
  ⟨d.2.1.valid, _, d.2.2.cBd⟩

end Dose

namespace Feed.Bound

variable {u : Feed ℝ} (hu : Bound c B (forceReg c) r u)
    (hv : Source.Valid u.profile) (hp : Cyl.Periodic u.force L)
include hu hv hp

theorem norm_dose : ‖u.dose c B L‖ ≤ r :=
  max_le hu.speed (max_le (Psy.norm_pack hv hu.support hu.profile) (PerForce.norm_pack hu.force hp))

theorem send_dose {move : Bool} (hm : move = false → u.speed = 0) :
    (u.dose c B L).send move = u := by
  refine Prod.ext ?_ (Prod.ext (Psy.fun_pack hv hu.support c) (PerForce.val_pack hu.force hp))
  cases move
  · exact (hm rfl).symm
  rfl

end Feed.Bound
end Aug

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
