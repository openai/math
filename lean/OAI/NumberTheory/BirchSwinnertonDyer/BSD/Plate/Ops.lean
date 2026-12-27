module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.KahlerBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage.DR

/-!
# Algebra on smooth forms

Locality, compact supports. Reversal and τ. Global Lefschetz sl₂.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

open Filter
open Module (End)
open scoped Topology ComplexConjugate

variable {X : Type} [TopologicalSpace X]

namespace Stage
variable (M : Stage X)

@[expose] def tint : Tint M.dR := M.smoothTotal

@[expose] def de : End ℂ M.dR := M.smoothD

lemma tint_deg {a} {k} : M.tint.Deg k a ↔ M.dR.Deg k a := .rfl

lemma tint_part (k a) : M.tint.part k a = M.dR.part k a := rfl

lemma de_eq (a) : M.de a = M.dR.d a := rfl

lemma dR_odd_of_deg {a} {k} (ha : M.dR.Deg k a) :
    M.dR.odd a = (-1 : ℂ)^k • a := by
  apply M.dR_ext
  rw [M.dR_odd_val, M.dR_smul_val, M.odd_of_deg (M.dR_deg.mp ha)]

end Stage
namespace VK
variable {M : Stage X}

/-- Compactly supported. -/
@[expose] def Test (a : M.dR) : Prop := IsCompact (M.supp a.val)

namespace Test
variable {a b : M.dR}

lemma of_supp {K : Set X} (hK : IsCompact K) (ha : M.supp a.val ⊆ K) : Test a :=
  hK.of_isClosed_subset (M.isClosed_supp _) ha

lemma zero : Test (0 : M.dR) := by
  change IsCompact (M.supp 0)
  rw [M.supp_zero]
  exact isCompact_empty

lemma add (ha : Test a) (hb : Test b) : Test (a+b) :=
  of_supp (ha.union hb) (M.supp_add ..)

lemma neg (ha : Test a) : Test (-a) :=
  of_supp ha (M.supp_neg _).subset

lemma sub (ha : Test a) (hb : Test b) : Test (a-b) :=
  of_supp (ha.union hb) (M.supp_sub ..)

lemma smul (ha : Test a) (z : ℂ) : Test (z • a) :=
  of_supp ha (M.supp_smul ..)

lemma mul (ha : Test a) (b) : Test (a*b) :=
  of_supp ha (M.supp_mul_left ..)

lemma mul' (ha : Test a) (b) : Test (b*a) :=
  of_supp ha (M.supp_mul_right ..)

lemma odd (ha : Test a) : Test (M.dR.odd a) :=
  of_supp ha (by rw [M.dR_odd_val,M.supp_odd])

lemma bar (ha : Test a) : Test (M.dRBar a) :=
  of_supp ha (M.supp_bar _).subset

lemma compact [CompactSpace X] (a : M.dR) : Test a :=
  (M.isClosed_supp _).isCompact

end Test

@[expose] def tests (M : Stage X) : Submodule ℂ M.dR where
  carrier := {a | Test a}
  zero_mem' := Test.zero
  add_mem' := Test.add
  smul_mem' z _ h := Test.smul h z

@[expose] def supported (M : Stage X) (K : Set X) : Submodule ℂ M.dR where
  carrier := {a | M.supp a.val ⊆ K}
  zero_mem' := by change M.supp 0 ⊆ _; rw [M.supp_zero]; exact Set.empty_subset _
  add_mem' ha hb := (M.supp_add ..).trans (Set.union_subset ha hb)
  smul_mem' _ _ ha := (M.supp_smul ..).trans ha

/-- Support-preserving operator. -/
@[expose] def Short (F : End ℂ M.dR) : Prop :=
  ∀ a, M.supp (F a).val ⊆ M.supp a.val

namespace Short

variable {F G : End ℂ M.dR}

lemma of_point (h : ∀ a x, a.val x = 0 → (F a).val x = 0) : Short F :=
  fun a ↦ M.supp_mono (h a)

lemma one : Short (1 : End ℂ M.dR) := fun _ ↦ Set.Subset.rfl

lemma mul (hf : Short F) (hg : Short G) : Short (F*G) :=
  fun a ↦ (hf (G a)).trans (hg a)

lemma pow (hf : Short F) (n : ℕ) : Short (F ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact one
  | succ n ih => rw [pow_succ]; exact ih.mul hf

lemma add (hf : Short F) (hg : Short G) : Short (F+G) :=
  fun a ↦ (M.supp_add ..).trans (Set.union_subset (hf a) (hg a))

lemma sub (hf : Short F) (hg : Short G) : Short (F-G) :=
  fun a ↦ (M.supp_sub ..).trans (Set.union_subset (hf a) (hg a))

lemma smul (hf : Short F) (z : ℂ) : Short (z • F) :=
  fun a ↦ (M.supp_smul ..).trans (hf a)

lemma mulLeft (a : M.dR) : Short (LinearMap.mulLeft ℂ a) :=
  fun _ ↦ M.supp_mul_right ..

lemma de : Short M.de := fun _ ↦ M.supp_d _

lemma part (k) : Short (M.tint.part k) := fun _ ↦ M.supp_part ..

lemma test (hf : Short F) {a} (ha : Test a) : Test (F a) := Test.of_supp ha (hf a)

lemma agree (hf : Short F) {x : X} {a b : M.dR} (h : M.Agree x a.val b.val) :
    M.Agree x (F a).val (F b).val := by
  have e : x ∉ M.supp (a-b).val :=
    M.notMem_supp.mpr (h.mono fun _ hx ↦ sub_eq_zero.mpr hx)
  have en := mt (@hf (a-b) x) e
  rw [M.notMem_supp,map_sub] at en
  exact en.mono fun _ hx ↦ sub_eq_zero.mp hx

end Short
end VK

open VK

namespace Stage
variable (M : Stage X)

def dREval (x : X) : M.dR →ₐ[ℂ] Blade (M.Tx x) :=
  (Pi.evalAlgHom ℂ _ x).comp M.dRVal

lemma dREval_apply (x a) : M.dREval x a = a.val x := by rfl

lemma dR_deg_iff {a} {k} :
    M.dR.Deg k a ↔ ∀ x, Blade.Deg k (a.val x) := by
  rw [M.dR_deg,M.deg_iff_forall]

def rev : End ℂ M.dR := M.tint.mix revSign

lemma rev_apply (a x) : (M.rev a).val x = Blade.rev (a.val x) :=
  M.tint.map_mix _ _ (M.dREval x).toLinearMap (fun _ _ ↦ rfl) a

lemma rev_rev (a) : M.rev (M.rev a) = a := by
  apply Subtype.ext; funext x; rw [rev_apply,rev_apply,Blade.rev_sq]

lemma short_rev : Short M.rev := .of_point fun _ _ h ↦ by rw [rev_apply,h,map_zero]

lemma rev_deg {a} {k} (ha : M.dR.Deg k a) :
    M.rev a = revSign k • a := (M.tint_deg.mpr ha).mix _

lemma rev_shift (F : End ℂ M.dR)
    (h : ∀ k a, M.dR.Deg k a → M.dR.Deg (k+1) (F a)) (a) :
    M.rev (F a) = F (M.dR.odd (M.rev a)) := by
  induction a using M.tint.induction with
  | add a b ha hb => simp only [map_add,ha,hb]
  | deg k a ha =>
    rw [M.rev_deg (h k a ha), M.rev_deg ha, M.dR.odd_smul, M.dR_odd_of_deg ha,
      map_smul,map_smul,smul_smul,revSign_succ,mul_comm (revSign _)]

end Stage

namespace Scene
variable (C : Scene X)

lemma good_tau {x} {a} (ha : C.Good a x) :
    C.Good (fun y ↦ (C.J y).tau (a y)) x := by
  let E := Fin (C.cdim x) → ℂ
  obtain ⟨q,f,h,-⟩ := C.exists_chart x
  apply h.toLocalIso.good_inv_iff.mp
  let b := (Room E).pull C f a
  have hb : (Room E).Good b (q x) := h.toLocalIso.good_inv_iff.mpr ha
  have hg : (Room E).Good (fun z ↦ (Turn.std E).tau (b z)) (q x) :=
    Stage.good_room_iff.mpr (hb.smooth.linear (Turn.tau _).toLinearMap)
  exact hg.congr (h.hol_inv.eventually.mono fun _ hz ↦ (hz.respects.pull_tau _).symm)

def tau : C.dR →+* C.dR where
  toFun a := ⟨fun x ↦ (C.J x).tau (a.val x), fun x ↦ C.good_tau (a.2 x)⟩
  map_zero' := Subtype.ext (funext fun _ ↦ map_zero _)
  map_add' _ _ := Subtype.ext (funext fun _ ↦ map_add ..)
  map_one' := Subtype.ext (funext fun _ ↦ map_one _)
  map_mul' _ _ := Subtype.ext (funext fun _ ↦ map_mul ..)

lemma tau_apply (a x) : (C.tau a).val x = (C.J x).tau (a.val x) := by rfl

lemma tau_smul (z : ℂ) (a) : C.tau (z • a) = conj z • C.tau a :=
  Subtype.ext (funext fun x ↦ (C.J x).tau_smul ..)

lemma tau_tau (a) : C.tau (C.tau a) = C.dR.odd a :=
  by apply C.dR_ext; rw [C.dR_odd_val]; exact funext fun x ↦ (C.J x).tau_tau _

lemma supp_tau (a) : C.supp (C.tau a).val = C.supp a.val := by
  apply Set.Subset.antisymm
  · exact C.supp_mono fun _ h ↦ by rw [tau_apply,h,map_zero]
  · apply C.supp_mono
    intro x h
    rw [tau_apply] at h
    exact (C.J x).tau_injective (h.trans (map_zero _).symm)

end Scene

variable {C : Scene X}

lemma VK.Test.tau {a : C.dR} (ha : Test a) : Test (C.tau a) :=
  Test.of_supp ha (C.supp_tau _).subset

namespace Kahler

variable (g : Kahler C)

/-- Metric form as a smooth form. -/
@[expose] def form : C.dR := ⟨g.ω,g.good⟩

def L : End ℂ C.dR := LinearMap.mulLeft ℂ g.form

def lam : End ℂ C.dR where
  toFun a := ⟨fun x ↦ (g.herm x).lam (a.val x), fun x ↦ g.good_lam (a.2 x)⟩
  map_add' _ _ := Subtype.ext (funext fun _ ↦ map_add ..)
  map_smul' _ _ := Subtype.ext (funext fun _ ↦ map_smul ..)

def level : End ℂ C.dR := g.L * g.lam - g.lam * g.L

lemma L_def (a) : g.L a = g.form * a := by rfl

lemma form_comm (a) : g.form * a = a * g.form :=
  Subtype.ext (funext fun x ↦ (g.herm x).omega_comm _)

lemma odd_form : C.dR.odd g.form = g.form := by
  apply C.dR_ext
  rw [C.dR_odd_val]
  exact g.odd_omega

lemma de_form : C.de g.form = 0 := Subtype.ext g.closed

lemma L_apply (a x) : (g.L a).val x = (g.herm x).L (a.val x) := by
  rw [Herm.L_apply]; rfl

lemma lam_apply (a x) : (g.lam a).val x = (g.herm x).lam (a.val x) := by rfl

lemma short_L : Short g.L := .mulLeft _

lemma short_lam : Short g.lam :=
  .of_point fun _ _ h ↦ by rw [lam_apply,h,map_zero]

lemma level_apply (a x) : (g.level a).val x = Blade.level (a.val x) := by
  change (g.L _).val _ - (g.lam _).val _ = _
  rw [L_apply,lam_apply,lam_apply,L_apply,← (g.herm x).triple.ef]; rfl

variable {a : C.dR} {k : ℤ}

lemma level_deg (ha : C.dR.Deg k a) (x) :
    (g.level a).val x = (k - (C.cdim x : ℂ)) • a.val x := by
  rw [level_apply]
  exact Blade.level_deg (C.dR_deg_iff.mp ha x)

lemma deg_L (ha : C.dR.Deg k a) :
    C.dR.Deg (k+2) (g.L a) := by
  refine C.dR_deg_iff.mpr fun x ↦ ?_
  rw [L_apply]
  exact (g.herm x).deg_L (C.dR_deg_iff.mp ha x)

lemma deg_lam (ha : C.dR.Deg k a) :
    C.dR.Deg (k-2) (g.lam a) :=
  C.dR_deg_iff.mpr fun x ↦ (g.herm x).deg_lam (C.dR_deg_iff.mp ha x)

lemma L_part (k a) :
    g.L (C.dR.part k a) = C.dR.part (k+2) (g.L a) :=
  C.tint.map_part_shift C.tint g.L 2 (fun _ _ ↦ g.deg_L) _ _

lemma lam_part (k a) :
    g.lam (C.dR.part k a) = C.dR.part (k-2) (g.lam a) :=
  C.tint.map_part_shift C.tint g.lam (-2) (fun _ _ ↦ g.deg_lam) _ _

lemma comm_level (F : End ℂ C.dR) (hf : Short F) (i : ℤ)
    (hd : ∀ k a, C.dR.Deg k a → C.dR.Deg (k+i) (F a)) :
    g.level * F - F * g.level = (i:ℂ) • F := by
  apply LinearMap.ext
  intro a
  induction a using C.tint.induction with
  | add a b ha hb => rw [map_add,ha,hb,map_add]
  | deg k a ha =>
    apply Subtype.ext
    funext x
    change (g.level (F a)).val x - (F (g.level a)).val x = (i:ℂ) • (F a).val x
    let a' := (k - (C.cdim x : ℂ)) • a
    have e : C.Agree x (g.level a).val a'.val := by
      filter_upwards [C.eventually_cdim x] with y hy
      rw [g.level_deg ha, hy]
      rfl
    rw [(hf.agree e).eq, g.level_deg (hd k a ha)]
    unfold a'
    rw [map_smul]
    change _ - (_ : ℂ) • (F a).val x = _
    rw [← sub_smul,Int.cast_add,sub_sub_sub_cancel_right,add_sub_cancel_left]

theorem triple : Triple g.L g.lam g.level := by
  obtain ⟨n,hn⟩ := C.cdim_bound
  have hb : C.tint.Bound (Finset.Icc 0 (2 * (n:ℤ))) := fun k hk a ↦
    Subtype.ext (C.total_bound (fun x ↦ by have := C.two_cdim x; specialize hn x; omega) k hk _)
  exact {
    ef := rfl
    he := by simpa using g.comm_level _ g.short_L 2 (fun _ _ ↦ g.deg_L)
    hf := by simpa using g.comm_level _ g.short_lam (-2) (fun _ _ ↦ g.deg_lam)
    nil_e := ⟨_, Tint.nil_shift n hb _ 2 (.inl rfl) (fun _ _ ↦ g.deg_L)⟩
    nil_f := ⟨_, Tint.nil_shift n hb _ (-2) (.inr rfl) (fun _ _ ↦ g.deg_lam)⟩
  }

@[expose] def W := weyl g.L g.lam

lemma W_apply (a x) : (g.W a).val x = (g.herm x).W (a.val x) :=
  natural_weyl g.triple.nil_e g.triple.nil_f
    (g.herm x).triple.nil_e (g.herm x).triple.nil_f (C.dREval x)
    (fun _ ↦ g.L_apply _ _) (fun _ ↦ g.lam_apply _ _) a

lemma short_W : Short g.W :=
  .of_point fun _ _ h ↦ by rw [W_apply,h,map_zero]

lemma supp_W (a) : C.supp (g.W a).val = C.supp a.val := by
  refine (g.short_W a).antisymm (C.supp_mono fun x h ↦ ?_)
  rw [W_apply] at h
  rw [← (g.herm x).Wi_W (a.val x),h,map_zero]

lemma exists_W_tau (b) : ∃ a, g.W (C.tau a) = b := by
  have hw : g.W * weyl (-g.L) (-g.lam) = 1 := by
    have h : weyl (- -g.L) (- -g.lam) * weyl (-g.L) (-g.lam) = 1 := g.triple.neg.weyl_inv
    rw [neg_neg g.L,neg_neg g.lam] at h
    exact h
  exact ⟨C.tau (C.dR.odd (weyl (-g.L) (-g.lam) b)), by
    rw [C.tau_tau,C.dR.odd_odd, ← Module.End.mul_apply,hw,Module.End.one_apply]⟩

lemma through_injective : Function.Injective (fun a ↦ g.W (C.tau a)) := by
  intro a b h
  apply Subtype.ext; funext x
  apply (g.herm x).through_injective
  have hx := congrFun (congrArg Subtype.val h) x
  simpa only [W_apply,Scene.tau_apply] using hx

lemma pair_eq (a b : C.dR) (x) :
    g.pair a.val b.val x =
      Blade.part (C.dim x) ((C.rev a * g.W (C.tau b)).val x) := by
  change _ = Blade.part _ ((C.rev a).val x * (g.W _).val x)
  rw [Stage.rev_apply,W_apply,C.tau_apply]
  rfl

lemma tau_lam (a) : C.tau (g.lam a) = g.lam (C.tau a) :=
  Subtype.ext (funext fun x ↦ (g.herm x).tau_lam _)

section Trick
variable (F : End ℂ C.dR)
    (hf : Short F)
    (hd : ∀ k a, C.dR.Deg k a → C.dR.Deg (k+1) (F a))
    (hc : g.L * F = F * g.L)
include hf hd hc

lemma trick (a) :
    F (g.W a) = g.W ((g.lam * F - F * g.lam) a) :=
  DFunLike.congr_fun (g.triple.trick F hc (by simpa using g.comm_level F hf 1 hd)) a

lemma comm_sq (hs : F * F = 0) :
    (g.lam * F - F * g.lam) * (g.lam * F - F * g.lam) = 0 := by
  apply LinearMap.ext
  intro a
  apply (Function.LeftInverse.injective
    (show Function.LeftInverse (weyl (-g.L) (-g.lam)) g.W from DFunLike.congr_fun g.triple.weyl_inv))
  rw [Module.End.mul_apply, ← g.trick F hf hd hc, ← g.trick F hf hd hc,
      ← Module.End.mul_apply, hs]
  simp

lemma move_through (G : End ℂ C.dR) (z : ℂ) (hz : conj z * z = 1)
    (hG : ∀ a, C.tau (G a) = z • F (C.tau a)) (a) :
    F (g.W (C.tau a)) =
      -g.W (C.tau ((-z • (g.lam * G - G * g.lam)) a)) := by
  rw [g.trick F hf hd hc,LinearMap.smul_apply,C.tau_smul,map_neg,neg_smul,map_neg,neg_neg]
  congr 1
  simp only [LinearMap.sub_apply,Module.End.mul_apply]
  rw [map_sub,tau_lam,hG,hG,tau_lam,map_smul,← smul_sub,smul_smul,hz,one_smul]

end Trick

end Kahler
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
