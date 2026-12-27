module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.VolBan


@[expose] public section
noncomputable section

universe u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits
open scoped ENNReal

namespace BSD.P3.Vol

open Probe Probe.RAb

/-- Lattice: a real Banach object of finite rank, equipped with a
discrete group embedded as a lattice. -/
structure Lat (P : Probe.{u}) where
  disc : P.RAb
  arch : Ban ℝ P
  incl : disc ⟶ arch.obj
  isLatticeMap : IsLatticeMap incl

namespace Lat

variable {P : Probe.{u}} (X Y Z : Lat P)

instance : Mono X.incl := X.isLatticeMap.mono

theorem isForm : IsForm X.incl := X.isLatticeMap.isForm
theorem discrete : LCDiscrete X.disc := X.isForm.src
theorem finite : X.arch.Finite := X.isForm.tgt
protected abbrev dim : ℝ := X.arch.dim

/-- Underlying subset of the lattice. -/
def L : X.arch.obj.Part := Part.image ⊤ X.incl

/-- Rational span of the lattice. -/
def QL : X.arch.obj.Part :=
  Part.localize (fun x ↦ ∃ n : ℕ, 0 < n ∧ X.L (n • x)) ⟨1, Nat.one_pos, by simp⟩

/-- Denominator cost: testing on lattice inputs. -/
def D (f : X.arch ⟶ Y.arch) : ℝ≥0∞ :=
  h X.L (Y.L.preimage f.hom)

/-- Rationality criterion. -/
structure Rational (f : X.arch ⟶ Y.arch) : Prop where
  ne_top : D X Y f ≠ ⊤
  maps : X.L ≤ Y.QL.preimage f.hom

variable {X Y Z} {U : P.C}

section L

variable {x y : X.arch.obj U}

theorem L_iff : X.L x ↔ Loc (fun g ↦ ∃ z, X.incl z = X.arch.obj.res g x) := by
  simp [L, Part.image_apply]

theorem incl_mem (z : X.disc U) : X.L (X.incl z) :=
  Part.mem_image X.incl (Part.top_apply z)

theorem L_add (hx : X.L x) (hy : X.L y) : X.L (x + y) := by
  rw [L_iff] at *
  apply (hx.and hy).mono
  rintro V g ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
  exact ⟨a + b, by simp [ha, hb]⟩

theorem L_neg (hx : X.L x) : X.L (-x) := by
  rw [L_iff] at *
  refine hx.mono ?_
  rintro V g ⟨z, hz⟩
  exact ⟨-z, by simp [hz]⟩

theorem L_nsmul (n : ℕ) (hx : X.L x) : X.L (n • x) := by
  induction n with
  | zero => simp
  | succ n ih => rw [succ_nsmul]; exact L_add ih hx

theorem QL_iff : X.QL x ↔
    Loc (fun g ↦ ∃ n : ℕ, 0 < n ∧ X.L (n • X.arch.obj.res g x)) := Iff.rfl

theorem L_le_QL (X) : (X : Lat P).L ≤ X.QL := by
  intro U x hx
  rw [QL_iff]
  exact .pure fun g ↦ ⟨1, Nat.one_pos, by simpa using X.L.res g hx⟩

theorem QL_add (hx : X.QL x) (hy : X.QL y) : X.QL (x + y) := by
  rw [QL_iff] at *
  apply (hx.and hy).mono
  rintro V g ⟨⟨m, hm, hx⟩, ⟨n, hn, hy⟩⟩
  refine ⟨m * n, Nat.mul_pos hm hn, ?_⟩
  rw [PreAb.res_add, smul_add]
  apply L_add
  · rw [Nat.mul_comm, mul_smul]
    exact L_nsmul _ hx
  · rw [mul_smul]
    exact L_nsmul _ hy

theorem QL_of_nsmul {n : ℕ} (hn : 0 < n) (hx : X.QL (n • x)) : X.QL x := by
  rw [QL_iff] at hx ⊢
  apply hx.mono
  rintro V g ⟨m, hm, h⟩
  exact ⟨m * n, Nat.mul_pos hm hn, by simpa [mul_smul] using h⟩

theorem Rational.maps_QL {f : X.arch ⟶ Y.arch} (hf : Rational X Y f)
    (hx : X.QL x) : Y.QL (f.hom x) := by
  apply Y.QL.of_loc
  apply (QL_iff.mp hx).mono
  rintro V g ⟨m, hm, hg⟩
  apply QL_of_nsmul hm
  rw [PreAb.Hom.natural, ← PreAb.Hom.app_nsmul]
  exact hf.maps hg

end L

theorem cost_le_D {x : X.arch.obj U} (f : X.arch ⟶ Y.arch) (hx : X.L x) :
    cost (fun g ↦ Y.L (f.hom (X.arch.obj.res g x))) ≤ D X Y f :=
  le_iSup_of_le _ (le_iSup_of_le _ (le_iSup_of_le hx le_rfl))

theorem D_le {f : X.arch ⟶ Y.arch} {b : ℝ≥0∞}
    (h : ∀ {U} (x : X.arch.obj U), X.L x →
      cost (fun g ↦ Y.L (f.hom (X.arch.obj.res g x))) ≤ b) :
    D X Y f ≤ b :=
  iSup_le fun _ ↦ iSup_le fun x ↦ iSup_le (h x)

theorem D_eq_zero {f : X.arch ⟶ Y.arch} (hf : X.L ≤ Y.L.preimage f.hom) : D X Y f = 0 :=
  nonpos_iff_eq_zero.mp (D_le fun _ hx ↦
    (Loc.pure (fun g ↦ hf (X.L.res g hx))).cost_zero.le)

theorem rational_of_le {f : X.arch ⟶ Y.arch} (hf : X.L ≤ Y.L.preimage f.hom) :
    Rational X Y f where
  ne_top := by rw [D_eq_zero hf]; exact ENNReal.zero_ne_top
  maps _ _ hx := Y.L_le_QL (hf hx)

variable (X Y Z)

theorem D_comp (f : X.arch ⟶ Y.arch) (g : Y.arch ⟶ Z.arch) :
    D X Z (f ≫ g) ≤ D X Y f + D Y Z g := by
  refine D_le fun x hx ↦ le_trans ?_ (add_le_add (cost_le_D f hx) le_rfl)
  apply cost_bind
  intro V a ha
  simpa using cost_le_D g ha

theorem D_add (f g : X.arch ⟶ Y.arch) :
    D X Y (f + g) ≤ D X Y f + D X Y g := by
  refine D_le fun x hx ↦ le_trans ?_ (add_le_add (cost_le_D f hx) le_rfl)
  apply cost_bind
  intro V a ha
  refine le_trans (cost_mono ?_) (cost_le_D g (X.L.res a hx))
  intro W b hb
  simpa using L_add (Y.L.res b ha) hb

def HasDisc (f : X.arch ⟶ Y.arch) (g : X.disc ⟶ Y.disc) : Prop :=
  g ≫ Y.incl = X.incl ≫ f.hom

theorem hasDisc_id : HasDisc X X (𝟙 _) (𝟙 _) := by simp [HasDisc]

theorem hasDisc_zero : HasDisc X Y 0 0 := by simp [HasDisc]

section
variable {X Y Z} {f g : X.arch ⟶ Y.arch} {f' g' : X.disc ⟶ Y.disc}

theorem HasDisc.le (hf : HasDisc X Y f f') : X.L ≤ Y.L.preimage f.hom := by
  rw [L, Part.image_le_iff_le_preimage]
  intro U x _
  change Y.L ((X.incl ≫ f.hom) x)
  rw [← hf]
  exact incl_mem _

theorem HasDisc.rational (hf : HasDisc X Y f f') : Rational X Y f :=
  rational_of_le hf.le

theorem HasDisc.add (hf : HasDisc X Y f f') (hg : HasDisc X Y g g') :
    HasDisc X Y (f + g) (f' + g') := by
  unfold HasDisc
  rw [Preadditive.add_comp, hf, hg, Ban.add_hom, Preadditive.comp_add]

theorem HasDisc.neg (hf : HasDisc X Y f f') : HasDisc X Y (-f) (-f') := by
  unfold HasDisc
  rw [Preadditive.neg_comp, hf, Ban.neg_hom, Preadditive.comp_neg]

theorem HasDisc.comp {k : Y.arch ⟶ Z.arch} {k' : Y.disc ⟶ Z.disc}
    (hf : HasDisc X Y f f') (hk : HasDisc Y Z k k') :
    HasDisc X Z (f ≫ k) (f' ≫ k') := by
  unfold HasDisc
  rw [Category.assoc, hk, ← Category.assoc, hf, Category.assoc, Ban.comp_hom]

theorem Rational.comp {k : Y.arch ⟶ Z.arch}
    (hf : Rational X Y f) (hk : Rational Y Z k) : Rational X Z (f ≫ k) where
  ne_top := ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hf.ne_top, hk.ne_top⟩) (D_comp ..)
  maps _ _ hx := hk.maps_QL (hf.maps hx)

theorem Rational.add (hf : Rational X Y f) (hg : Rational X Y g) : Rational X Y (f + g) where
  ne_top := ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hf.ne_top, hg.ne_top⟩) (D_add ..)
  maps _ _ hx := QL_add (hf.maps hx) (hg.maps hx)

theorem Rational.neg (hf : Rational X Y f) : Rational X Y (-f) := by
  simpa using hf.comp (hasDisc_id Y).neg.rational

end

def rationalAddSubgroup : AddSubgroup (X.arch ⟶ Y.arch) where
  carrier := { f | Rational X Y f }
  add_mem' := Rational.add
  neg_mem' := Rational.neg
  zero_mem' := (hasDisc_zero X Y).rational

/-! ### Category of lattices -/

structure Hom (X Y : Lat P) where
  arch : X.arch ⟶ Y.arch
  rational : Rational X Y arch

variable {X Y Z}

theorem Hom.inj {f g : Hom X Y} (h : f.arch = g.arch) : f = g := by
  cases f; cases g; cases h; rfl

instance : Category (Lat P) where
  Hom := Hom
  id X := ⟨𝟙 _, (hasDisc_id X).rational⟩
  comp f g := ⟨_, f.rational.comp g.rational⟩
  id_comp _ := Hom.inj (Category.id_comp _)
  comp_id _ := Hom.inj (Category.comp_id _)
  assoc f g h := Hom.inj (Category.assoc f.arch g.arch h.arch)

@[ext] theorem hom_ext {f g : X ⟶ Y} (h : f.arch = g.arch) : f = g := Hom.inj h

@[simp] theorem id_arch : Hom.arch (𝟙 X) = 𝟙 X.arch := rfl
@[simp] theorem comp_arch (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).arch = f.arch ≫ g.arch := rfl

@[simp] theorem mk_arch (f : X.arch ⟶ Y.arch) (hf) : (Hom.mk f hf).arch = f := rfl

instance : Preadditive (Lat P) where
  homGroup X Y :=
    letI : Zero (X ⟶ Y) := ⟨⟨_, (hasDisc_zero X Y).rational⟩⟩
    letI : Add (X ⟶ Y) := ⟨fun f g ↦ ⟨_, f.rational.add g.rational⟩⟩
    letI : Neg (X ⟶ Y) := ⟨fun f ↦ ⟨_, f.rational.neg⟩⟩
    letI : Sub (X ⟶ Y) := ⟨fun f g ↦
      ⟨f.arch - g.arch, (rationalAddSubgroup X Y).sub_mem f.rational g.rational⟩⟩
    letI : SMul ℕ (X ⟶ Y) := ⟨fun n f ↦
      ⟨n • f.arch, (rationalAddSubgroup X Y).nsmul_mem f.rational n⟩⟩
    letI : SMul ℤ (X ⟶ Y) := ⟨fun n f ↦
      ⟨n • f.arch, (rationalAddSubgroup X Y).zsmul_mem f.rational n⟩⟩
    Function.Injective.addCommGroup (fun f ↦ f.arch) (fun _ _ ↦ hom_ext)
      rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  add_comp _ _ _ f g h := hom_ext (Preadditive.add_comp _ _ _ f.arch g.arch h.arch)
  comp_add _ _ _ f g h := hom_ext (Preadditive.comp_add _ _ _ f.arch g.arch h.arch)

/-- Archimedean realization. -/
@[instance_reducible] def archFunctor (P : Probe.{u}) : Lat P ⥤ Ban ℝ P where
  obj := Lat.arch
  map f := f.arch

instance : (archFunctor P).Faithful where
  map_injective h := hom_ext h

instance : (archFunctor P).Additive where

@[simp] theorem archFunctor_obj (X : Lat P) : (archFunctor P).obj X = X.arch := rfl
@[simp] theorem archFunctor_map (f : X ⟶ Y) : (archFunctor P).map f = f.arch := rfl

@[simp] theorem zero_arch : (0 : X ⟶ Y).arch = 0 := rfl
@[simp] theorem add_arch (f g : X ⟶ Y) : (f + g).arch = f.arch + g.arch := rfl
@[simp] theorem neg_arch (f : X ⟶ Y) : (-f).arch = -f.arch := rfl
@[simp] theorem sub_arch (f g : X ⟶ Y) : (f - g).arch = f.arch - g.arch := rfl
@[simp] theorem nsmul_arch (f : X ⟶ Y) (n : ℕ) : (n • f).arch = n • f.arch := rfl
@[simp] theorem zsmul_arch (f : X ⟶ Y) (n : ℤ) : (n • f).arch = n • f.arch := rfl

@[simp] theorem sum_arch {ι : Type*} (s : Finset ι) (f : ι → (X ⟶ Y)) :
    (∑ i ∈ s, f i).arch = ∑ i ∈ s, (f i).arch :=
  (archFunctor P).map_sum f s

instance (f : X ⟶ Y) [IsIso f] : IsIso f.arch :=
  inferInstanceAs (IsIso ((archFunctor P).map f))

@[simp] theorem inv_arch (f : X ⟶ Y) [IsIso f] : (inv f).arch = inv f.arch :=
  (archFunctor P).map_inv f

@[simp] theorem eqToHom_arch (e : X = Y) :
    (eqToHom e).arch = eqToHom (congrArg Lat.arch e) := by
  subst e
  simp

namespace Hom

/-- Denominator cost. -/
def denom (f : X ⟶ Y) : ℝ≥0∞ := D X Y f.arch

theorem denom_ne_top (f : X ⟶ Y) : f.denom ≠ ⊤ := f.rational.ne_top

/-- The map restricts to a map of lattices. -/
def Integral (f : X ⟶ Y) : Prop := ∃ g, HasDisc X Y f.arch g

/-- Restriction to lattices. -/
def disc (f : X ⟶ Y) (hf : f.Integral) : X.disc ⟶ Y.disc := hf.choose

variable {f g : X ⟶ Y}

theorem hasDisc (hf : f.Integral) : HasDisc X Y f.arch (f.disc hf) := hf.choose_spec

@[reassoc (attr := simp)]
theorem disc_incl (hf : f.Integral) :
    f.disc hf ≫ Y.incl = X.incl ≫ f.arch.hom := hasDisc hf

theorem disc_eq (hf : f.Integral) {g : X.disc ⟶ Y.disc}
    (h : g ≫ Y.incl = X.incl ≫ f.arch.hom) : f.disc hf = g :=
  (cancel_mono Y.incl).mp ((disc_incl hf).trans h.symm)

theorem Integral.maps (hf : f.Integral) : X.L ≤ Y.L.preimage f.arch.hom :=
  (hasDisc hf).le

theorem Integral.denom_eq_zero (hf : f.Integral) : f.denom = 0 :=
  D_eq_zero hf.maps

theorem Integral.add (hf : f.Integral) (hg : g.Integral) : (f + g).Integral :=
  ⟨_, (hasDisc hf).add (hasDisc hg)⟩

theorem Integral.neg (hf : f.Integral) : (-f).Integral := ⟨_, (hasDisc hf).neg⟩

theorem Integral.sub (hf : f.Integral) (hg : g.Integral) : (f - g).Integral := by
  rw [sub_eq_add_neg]; exact hf.add hg.neg

theorem Integral.comp {k : Y ⟶ Z} (hf : f.Integral) (hk : k.Integral) : (f ≫ k).Integral :=
  ⟨_, (hasDisc hf).comp (hasDisc hk)⟩

end Hom

@[simp] theorem integral_zero (X Y : Lat P) : (0 : X ⟶ Y).Integral :=
  ⟨_, hasDisc_zero _ _⟩

@[simp] theorem integral_id (X : Lat P) : Hom.Integral (𝟙 X) := ⟨_, hasDisc_id _⟩

def integralAddSubgroup (X Y : Lat P) : AddSubgroup (X ⟶ Y) :=
  { carrier := { f | f.Integral }
    add_mem' := Hom.Integral.add
    neg_mem' := Hom.Integral.neg
    zero_mem' := integral_zero X Y }

/-- Constructor for integral arrows. -/
def ofDisc (X Y : Lat P) (f : X.arch ⟶ Y.arch) (g : X.disc ⟶ Y.disc)
    (h : g ≫ Y.incl = X.incl ≫ f.hom) : X ⟶ Y :=
  ⟨f, (show HasDisc X Y f g from h).rational⟩

section
variable (f : X.arch ⟶ Y.arch) (g : X.disc ⟶ Y.disc) (h : g ≫ Y.incl = X.incl ≫ f.hom)

@[simp] theorem ofDisc_arch : (ofDisc X Y f g h).arch = f := rfl
@[simp] theorem integral_ofDisc : (ofDisc X Y f g h).Integral := ⟨g, h⟩
@[simp] theorem ofDisc_disc : (ofDisc X Y f g h).disc (integral_ofDisc ..) = g :=
  Hom.disc_eq _ h
end

variable {f g : X ⟶ Y} {k : Y ⟶ Z}

theorem Hom.Integral.nsmul (hf : f.Integral) (n : ℕ) : (n • f).Integral :=
  (integralAddSubgroup X Y).nsmul_mem hf n

theorem Hom.Integral.zsmul (hf : f.Integral) (n : ℤ) : (n • f).Integral :=
  (integralAddSubgroup X Y).zsmul_mem hf n

theorem integral_sum {ι : Type*} {s : Finset ι} {f : ι → (X ⟶ Y)}
    (h : ∀ i ∈ s, (f i).Integral) : (∑ i ∈ s, f i).Integral :=
  (integralAddSubgroup X Y).sum_mem h

@[simp] theorem integral_eqToHom (e : X = Y) : (eqToHom e).Integral := by subst e; simp

@[simp] theorem zero_disc : (0 : X ⟶ Y).disc (integral_zero _ _) = 0 :=
  Hom.disc_eq _ (hasDisc_zero ..)

@[simp] theorem id_disc : Hom.disc (𝟙 X) (integral_id _) = 𝟙 _ :=
  Hom.disc_eq _ (hasDisc_id _)

theorem comp_disc (hf : f.Integral) (hk : k.Integral) :
    (f ≫ k).disc (hf.comp hk) = f.disc hf ≫ k.disc hk :=
  Hom.disc_eq _ ((Hom.hasDisc hf).comp (Hom.hasDisc hk))

theorem add_disc (hf : f.Integral) (hg : g.Integral) :
    (f + g).disc (hf.add hg) = f.disc hf + g.disc hg :=
  Hom.disc_eq _ ((Hom.hasDisc hf).add (Hom.hasDisc hg))

theorem neg_disc (hf : f.Integral) :
    (-f).disc hf.neg = -f.disc hf :=
  Hom.disc_eq _ (Hom.hasDisc hf).neg

theorem sub_disc (hf : f.Integral) (hg : g.Integral) :
    (f - g).disc (hf.sub hg) = f.disc hf - g.disc hg :=
  Hom.disc_eq _ (by simp)

theorem nsmul_disc (hf : f.Integral) (n : ℕ) :
    (n • f).disc (hf.nsmul n) = n • f.disc hf :=
  Hom.disc_eq _ (by simp)

theorem zsmul_disc (hf : f.Integral) (n : ℤ) :
    (n • f).disc (hf.zsmul n) = n • f.disc hf :=
  Hom.disc_eq _ (by simp)

theorem sum_disc {ι : Type*} (s : Finset ι) (f : ι → (X ⟶ Y)) (hf : ∀ i, (f i).Integral) :
    (∑ i ∈ s, f i).disc (integral_sum fun i _ ↦ hf i) = ∑ i ∈ s, (f i).disc (hf i) :=
  Hom.disc_eq _ (by simp [Preadditive.sum_comp, Preadditive.comp_sum])

@[simp] theorem eqToHom_disc (e : X = Y) :
    (eqToHom e).disc (integral_eqToHom _) = eqToHom (congrArg Lat.disc e) := by subst e; simp

variable (f g k)

theorem denom_comp : (f ≫ k).denom ≤ f.denom + k.denom := D_comp ..
theorem denom_add : (f + g).denom ≤ f.denom + g.denom := D_add ..

@[simp] theorem denom_zero : (0 : X ⟶ Y).denom = 0 := (integral_zero X Y).denom_eq_zero
@[simp] theorem denom_id : Hom.denom (𝟙 X) = 0 := (integral_id X).denom_eq_zero

theorem denom_comp_le_left {k : Y ⟶ Z} (hk : k.Integral) : (f ≫ k).denom ≤ f.denom := by
  simpa [hk.denom_eq_zero] using denom_comp f k

theorem denom_comp_le_right {f : X ⟶ Y} (hf : f.Integral) : (f ≫ k).denom ≤ k.denom := by
  simpa [hf.denom_eq_zero] using denom_comp f k

@[simp] theorem denom_neg : (-f).denom = f.denom := by
  apply le_antisymm
  · simpa using denom_comp_le_left f (integral_id Y).neg
  · simpa using denom_comp_le_left (-f) (integral_id Y).neg

theorem denom_sub : (f - g).denom ≤ f.denom + g.denom := by
  simpa [sub_eq_add_neg] using denom_add f (-g)

theorem denom_nsmul (n : ℕ) : (n • f).denom ≤ f.denom := by
  simpa using denom_comp_le_left f ((integral_id Y).nsmul n)

theorem denom_zsmul (n : ℤ) : (n • f).denom ≤ f.denom := by
  simpa using denom_comp_le_left f ((integral_id Y).zsmul n)

theorem denom_sum {ι : Type*} (s : Finset ι) (f : ι → (X ⟶ Y)) :
    (∑ i ∈ s, f i).denom ≤ ∑ i ∈ s, (f i).denom := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (denom_add ..).trans (add_le_add le_rfl ih)

end Lat
end BSD.P3.Vol

end OAI.NumberTheory.BirchSwinnertonDyer
