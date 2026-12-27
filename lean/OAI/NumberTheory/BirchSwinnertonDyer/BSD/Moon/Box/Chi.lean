module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.ExtractRoots
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Vm
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.FrDer

/-! Supertrace of Frobenius on extracted stalks. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box

open CategoryTheory Plate

variable (p : Nat.Primes)

section

variable {X Y : Land} (x : X.Pt) {A B C : Box X}
variable {f : A ⟶ B} {g : B ⟶ C} {h : C ⟶ A}
variable {a : A ⟶ A} {b : B ⟶ B} {c : C ⟶ C} {i j n : ℤ}

theorem vm_pow (a : End A) (n : ℕ) :
    vm p x (a ^ n) = (vm p x a : Module.End _ _) ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; exact vm_id ..
  | succ n ih =>
    rw [pow_succ,pow_succ,End.mul_def,vm_comp,ih]
    rfl

theorem vm_square (q : f ≫ b = a ≫ f) (z) :
    vm p x f (vm p x a z) = vm p x b (vm p x f z) := by
  rw [← vm_comp_apply,← vm_comp_apply,q]

/-- Stalk supertrace. -/
def schi : (A ⟶ A) →+ ℚ_[p] :=
  ((V p x A).supertrace ℚ_[p]).toAddMonoidHom.comp (vm p x)

theorem schi_eq (a : A ⟶ A) : schi p x a = (V p x A).supertrace ℚ_[p] (vm p x a) := rfl

theorem schi_pb (s : Y ⟶ X) (y : Y.Pt) (a : A ⟶ A) :
    schi p y (pb s a) = schi p (s y) a := by
  rw [schi_eq,vm_pb]; rfl

theorem schi_vfly {y} (t : Jet x y) (ht : Function.Bijective (vfly p t A)) (a : A ⟶ A) :
    schi p x a = schi p y a :=
  DG.supertrace_iso (vfly_graded ..) ht (vfly_vm p t a)

theorem schi_iso_tw (df : Deg i f) [IsIso f] (q : f ≫ b = a ≫ f) :
    schi p x a = tw i (schi p x b) :=
  DG.supertrace_iso_tw (df.vm ..) (vm_bijective ..) (vm_square p x q)

theorem schi_iso (df : Deg 0 f) [IsIso f] (q : f ≫ b = a ≫ f) :
    schi p x a = schi p x b := schi_iso_tw p x df q

variable {p x} (ha : Cofin p (A.stalk x).H) (hb : Cofin p (B.stalk x).H) (hc : Cofin p (C.stalk x).H)
include ha

theorem schi_slice (da : Deg 0 a) :
    schi p x a = ∑ᶠ i, tw i (LinearMap.trace ℚ_[p] _ ((da.vm_graded p x).slice i)) :=
  have := ha.v_finite
  DG.supertrace_slice (da.vm_graded ..)

include hb

theorem schi_cycle (df : Deg i f) (v : B ⟶ A) :
    schi p x (f ≫ v) = tw i (schi p x (v ≫ f)) := by
  have := ha.v_finite
  have := hb.v_finite
  rw [schi_eq,schi_eq,vm_comp,vm_comp,DG.supertrace_cycle (df.vm p x)]

include hc

theorem LES.schi (s : LES f g h) (df : Deg i f) (dg : Deg j g) (dh : Deg n h)
    (pi : Even i) (pj : Even j) (pn : Odd n)
    (q : f ≫ b = a ≫ f) (r : g ≫ c = b ≫ g) (t : h ≫ a = c ≫ h) :
    schi p x b = schi p x a + schi p x c :=
  have := ha.v_finite
  have := hb.v_finite
  have := hc.v_finite
  DG.supertrace_triangle (df.vm p x) (dg.vm p x) (dh.vm p x) pi pj pn
    (s.middle.vm p x df ha) (s.right.vm p x dg hb) (s.left.vm p x dh hc)
    (vm_square p x q) (vm_square p x r) (vm_square p x t)

theorem Triangle.schi (s : Triangle f g h)
    (q : f ≫ b = a ≫ f) (r : g ≫ c = b ≫ g) (t : h ≫ a = c ≫ h) :
    schi p x b = schi p x a + schi p x c :=
  s.les.schi ha hb hc s.df s.dg s.dh Even.zero Even.zero odd_one q r t

end

variable {k L : Type} [Field k] [Field L]

theorem schi_pt [Countable k] {A : Box (spec k)} (x y) (a : A ⟶ A) :
    schi p x a = schi p y a := by
  obtain ⟨s,rfl⟩ := Pin.pt_surj x
  obtain ⟨t,rfl⟩ := Pin.pt_surj y
  exact schi_vfly p _ (s.jet t 1) (vfly_pin_bijective ..) a

variable [Finite k] [Finite L] (x : (spec k).Pt) {A B C : Box (spec k)}

theorem phi_eq (A : Box (spec k)) :
    phi p x A = vm p x (frEnd A) := by
  obtain ⟨s,rfl⟩ := Pin.pt_surj x
  have g : ((closed_frEndRaw A).hom s.pt) = A.gal s (fr k) :=
    DFunLike.ext _ _ (frEndRaw_apply A s)
  rw [frEnd,(closed_frEndRaw A).vm_dcl,g,phi_gal]; rfl

theorem phi_vm (f : A ⟶ B) (z) :
    phi p x B (vm p x f z) = vm p x f (phi p x A z) :=
  vgal_vm ..

theorem vfly_phi {y} (t : Jet x y) (z) :
    vfly p t A (phi p x A z) = phi p y A (vfly p t A z) := by
  rw [phi_eq,phi_eq,vfly_vm]

theorem roots_iso [Algebra ℚ_[p] ℂ] {f : A ⟶ B} {i} (df : Deg i f) [IsIso f] (j) :
    roots p x A j = roots p x B (j+i) :=
  let e := LinearEquiv.ofBijective _ ((df.vm p x).slice_bijective (vm_bijective ..) j _ rfl)
  evals.inter e (fun _ => Subtype.ext (phi_vm p x f _).symm)

/-- Supertrace against geometric Frobenius. -/
def chi : (A ⟶ A) →+ ℚ_[p] :=
  (schi p (pt k)).comp (post (frEnd A))

theorem chi_schi (a : A ⟶ A) :
    chi p a = schi p x (a ≫ frEnd A) :=
  schi_pt ..

theorem chi_eq (a : A ⟶ A) :
    chi p a = (V p x A).supertrace ℚ_[p] (phi p x A ∘ₗ vm p x a) := by
  rw [chi_schi p x,schi_eq,vm_comp,phi_eq]

theorem chi_id (A : Box (spec k)) :
    chi p (𝟙 A) = (V p x A).supertrace ℚ_[p] (phi p x A) := by rw [chi_eq p x,vm_id,LinearMap.comp_id]

theorem chi_pb (s : spec L ⟶ spec k) (n : ℕ) (h : Nat.card L = Nat.card k ^ n) (a : A ⟶ A) :
    chi p (pb s a) = schi p x (a ≫ (show End A from frEnd A) ^ n) := by
  rw [chi_schi p (pt L),frEnd_pull s A n h, ← pb_comp,schi_pb]
  exact schi_pt ..

theorem chi_pull (s : spec L ⟶ spec k) (n : ℕ) (h : Nat.card L = Nat.card k ^ n) (a : A ⟶ A) :
    chi p (pb s a) = (V p x A).supertrace ℚ_[p] ((phi p x A ^ n) ∘ₗ vm p x a) := by
  rw [chi_pb p x s n h,schi_eq,vm_comp,vm_pow,phi_eq]

theorem chi_pull_id (s : spec L ⟶ spec k) (n : ℕ) (h : Nat.card L = Nat.card k ^ n) (A : Box (spec k)) :
    chi p (𝟙 (pull s A)) = (V p x A).supertrace ℚ_[p] (phi p x A ^ n) := by
  rw [← pb_id,chi_pull p x s n h,vm_id,LinearMap.comp_id]

theorem chi_pull_pow [Algebra ℚ_[p] ℂ] (ha : Cofin p (A.stalk x).H)
    (s : spec L ⟶ spec k) (n : ℕ) (h : Nat.card L = Nat.card k ^ n) :
    algebraMap ℚ_[p] ℂ (chi p (𝟙 (pull s A))) =
      ∑ᶠ i : ℤ, (-1 : ℂ)^i * ((roots p x A i).map (· ^ n)).sum := by
  rw [chi_pull_id p x s n h,roots_supertrace_pow p x A ha]

variable {f : A ⟶ B} {g : B ⟶ C} {h : C ⟶ A}
variable {a : A ⟶ A} {b : B ⟶ B} {c : C ⟶ C} {i j n : ℤ}

private theorem fr_square (q : f ≫ b = a ≫ f) :
    f ≫ b ≫ frEnd B = (a ≫ frEnd A) ≫ f := by
  rw [← Category.assoc,q,Category.assoc,Category.assoc,frEnd_nat]

theorem chi_iso_tw (df : Deg i f) [IsIso f] (q : f ≫ b = a ≫ f) :
    chi p a = tw i (chi p b) :=
  schi_iso_tw p (pt k) df (fr_square q)

theorem chi_iso (df : Deg 0 f) [IsIso f] (q : f ≫ b = a ≫ f) :
    chi p a = chi p b := chi_iso_tw p df q

variable {p x} (ha : Cofin p (A.stalk x).H) (hb : Cofin p (B.stalk x).H) (hc : Cofin p (C.stalk x).H)
include ha

theorem chi_pull_endo_pow (s : spec L ⟶ spec k) (n : ℕ) (hn : Nat.card L = Nat.card k ^ n)
    (da : Deg 0 a) :
    chi p (pb s a) = ∑ᶠ i, tw i (LinearMap.trace ℚ_[p] _
      ((phiN p x A i ^ n) ∘ₗ (da.vm_graded p x).slice i)) := by
  have t : DG.Graded _ _ (phi p x A ^ n : Module.End _ _) := by
    clear hn
    induction n with
    | zero => rw [pow_zero]; exact fun _ _ h => h
    | succ n ih => rw [pow_succ']; exact fun _ _ h => phi_graded p x A (ih h)
  have d : DG.Graded _ _ ((phi p x A ^ n) ∘ₗ vm p x a) :=
    fun _ _ h => t (da.vm_graded p x h)
  have := ha.v_finite
  rw [chi_pull p x s n hn,DG.supertrace_slice d]
  refine finsum_congr fun i => ?_
  congr 2
  exact DFunLike.ext _ _ fun z =>
    Subtype.ext (coe_phiN_pow p x A i n ((da.vm_graded p x).slice i z)).symm

theorem chi_slice (da : Deg 0 a) :
    chi p a = ∑ᶠ i, tw i (LinearMap.trace ℚ_[p] _
      ((phiN p x A i) ∘ₗ (da.vm_graded p x).slice i)) := by
  simpa only [id_pb,pow_one] using! chi_pull_endo_pow ha (𝟙 _) 1 (pow_one _).symm da

include hb

theorem chi_cycle (df : Deg i f) (v : B ⟶ A) :
    chi p (f ≫ v) = tw i (chi p (v ≫ f)) := by
  rw [chi_schi p x,chi_schi p x,Category.assoc, schi_cycle ha hb df,
    Category.assoc,frEnd_nat,Category.assoc]

include hc

theorem LES.chi (s : LES f g h) (df : Deg i f) (dg : Deg j g) (dh : Deg n h)
    (pi : Even i) (pj : Even j) (pn : Odd n)
    (q : f ≫ b = a ≫ f) (r : g ≫ c = b ≫ g) (t : h ≫ a = c ≫ h) :
    chi p b = chi p a + chi p c := by
  rw [chi_schi p x,chi_schi p x,chi_schi p x]
  exact s.schi ha hb hc df dg dh pi pj pn (fr_square q) (fr_square r) (fr_square t)

theorem Triangle.chi (s : Triangle f g h)
    (q : f ≫ b = a ≫ f) (r : g ≫ c = b ≫ g) (t : h ≫ a = c ≫ h) :
    chi p b = chi p a + chi p c :=
  s.les.chi ha hb hc s.df s.dg s.dh Even.zero Even.zero odd_one q r t

theorem Triangle.chi_id (s : Triangle f g h) :
    Box.chi p (𝟙 B) = Box.chi p (𝟙 A) + Box.chi p (𝟙 C) :=
  s.chi ha hb hc (by simp) (by simp) (by simp)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box
