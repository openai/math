module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ArithBasic

/-!
# Generic fiber map on arrows

See `ArithBasic`. Lemmas for `A.map B`: injectivity, functoriality, compatibility with
`reframe`, `bip`, `tensor`. Integrality calculus.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle

open scoped Ac

variable {R : Arith} (A B C D : R.Bundle)

@[simp]
theorem map_aid : A.map A (aid _) = aid _ := by
  simp [map]

/-- Supply the intermediate bundle when rewriting forwards. -/
theorem map_seq (f : Mor A.obj B.obj) (g : Mor B.obj C.obj) :
    A.map C (f ≫ₐ g) = A.map B f ≫ₐ B.map C g := by
  simp [map]

theorem map_seq_map (f : Mor A.obj B.obj) (g : Mor B.obj C.obj) :
    A.map B f ≫ₐ B.map C g = A.map C (f ≫ₐ g) :=
  (map_seq A B C f g).symm

theorem map_seq_map_seq (f : Mor A.obj B.obj) (g : Mor B.obj C.obj) {P : R.G}
    (h : Mor C.gen P) :
    A.map B f ≫ₐ B.map C g ≫ₐ h = A.map C (f ≫ₐ g) ≫ₐ h := by
  rw [← Mor.seq_assoc, map_seq_map]

@[simp] theorem map_zero : A.map B 0 = 0 := by simp [map]

@[simp] theorem map_neg (f : Mor A.obj B.obj) : A.map B (-f) = -A.map B f := by simp [map]

@[simp] theorem map_add (f g : Mor A.obj B.obj) :
    A.map B (f + g) = A.map B f + A.map B g := by
  simp [map, Mor.add_seq, Mor.seq_add]

@[simp] theorem map_sub (f g : Mor A.obj B.obj) :
    A.map B (f - g) = A.map B f - A.map B g := by simp [sub_eq_add_neg]

theorem map_injective : Function.Injective (A.map B) := by
  intro f g h
  rw [map, map, A.iso.inv_isIso.cancel_left, B.iso.hom_isIso.cancel_right] at h
  apply sub_eq_zero.mp
  exact IsBundle.detect (by rw [AF.map_sub, h, sub_self])

@[simp]
theorem map_inj {f g : Mor A.obj B.obj} : A.map B f = A.map B g ↔ f = g :=
  (A.map_injective B).eq_iff

@[simp]
theorem map_eq_zero {f : Mor A.obj B.obj} : A.map B f = 0 ↔ f = 0 :=
  (iff_of_eq (congrArg (A.map B f = ·) (A.map_zero B).symm)).trans (map_inj A B)

/-- Image of a bundle isomorphism. -/
def mapIso (e : IsoA A.obj B.obj) : IsoA A.gen B.gen where
  hom := A.map B e.hom
  inv := B.map A e.inv
  hom_inv := by rw [map_seq_map, IsoA.hom_inv, map_aid]
  inv_hom := by rw [map_seq_map, IsoA.inv_hom, map_aid]

@[simp] theorem mapIso_hom (e : IsoA A.obj B.obj) : (A.mapIso B e).hom = A.map B e.hom := rfl

@[simp] theorem mapIso_inv (e : IsoA A.obj B.obj) : (A.mapIso B e).inv = B.map A e.inv := rfl

theorem map_isIso {f : Mor A.obj B.obj} (hf : f.IsIso) : (A.map B f).IsIso :=
  (A.mapIso B hf.iso).hom_isIso

theorem map_from_reframe {P : R.G} (e : IsoA A.gen P) (f : Mor A.obj B.obj) :
    (A.reframe e).map B f = e.inv ≫ₐ A.map B f := by
  simp [reframe, map]

theorem map_to_reframe {Q : R.G} (e : IsoA B.gen Q) (f : Mor A.obj B.obj) :
    A.map (B.reframe e) f = A.map B f ≫ₐ e.hom := by
  simp [reframe, map]

theorem map_reframe {P Q : R.G} (e : IsoA A.gen P) (e' : IsoA B.gen Q) (f : Mor A.obj B.obj) :
    (A.reframe e).map (B.reframe e') f = e.inv ≫ₐ A.map B f ≫ₐ e'.hom := by
  rw [map_from_reframe, map_to_reframe]

theorem map_of {X Y : R.C} [IsBundle X] [IsBundle Y] (f : Mor X Y) :
    (of X).map (of Y) f = R.η.map f := by simp [of, map]

@[simp] theorem map_inl : A.map (A.bip B) bip.inl = bip.inl := by
  simp [bip, map, bip.iso]

@[simp] theorem map_inr : B.map (A.bip B) bip.inr = bip.inr := by
  simp [bip, map, bip.iso]

@[simp] theorem map_fst : (A.bip B).map A bip.fst = bip.fst := by
  simp [bip, map, bip.iso]

@[simp] theorem map_snd : (A.bip B).map B bip.snd = bip.snd := by
  simp [bip, map, bip.iso]

@[simp]
theorem map_lift (f : Mor A.obj B.obj) (g : Mor A.obj C.obj) :
    A.map (B.bip C) (bip.lift f g) = bip.lift (A.map B f) (A.map C g) := by
  rw [bip.lift, map_add, map_seq A B, map_seq A C _ g, map_inl, map_inr]
  rfl

@[simp]
theorem map_desc (f : Mor A.obj C.obj) (g : Mor B.obj C.obj) :
    (A.bip B).map C (bip.desc f g) = bip.desc (A.map C f) (B.map C g) := by
  rw [bip.desc, map_add, map_seq _ A, map_seq _ B C _ g, map_fst, map_snd]
  rfl

@[simp]
theorem map_bip_map (f : Mor A.obj C.obj) (g : Mor B.obj D.obj) :
    (A.bip B).map (C.bip D) (bip.map f g) = bip.map (A.map C f) (B.map D g) := by
  rw [bip.map, map_lift, map_seq _ A, map_seq _ B D _ g, map_fst, map_snd]
  rfl

theorem map_eq_iff {f : Mor A.obj B.obj} {g : Mor A.gen B.gen} :
    A.map B f = g ↔ R.η.map f ≫ₐ B.iso.hom = A.iso.hom ≫ₐ g := by
  rw [map, ← A.iso.hom_isIso.cancel_left, IsoA.hom_inv_seq]

theorem iso_seq_map (f : Mor A.obj B.obj) :
    A.iso.hom ≫ₐ A.map B f = R.η.map f ≫ₐ B.iso.hom := (A.map_eq_iff B |>.mp rfl).symm

theorem mul_iso_tensor :
    (R.ηT.mul A.obj B.obj).hom ≫ₐ (A.tensor B).iso.hom = A.iso.hom ⊗ₐ B.iso.hom := by
  change _ ≫ₐ (R.ηT.mul ..).inv ≫ₐ (A.iso.hom ⊗ₐ B.iso.hom) = _
  rw [IsoA.hom_inv_seq]

@[simp]
theorem map_tensor (f : Mor A.obj C.obj) (g : Mor B.obj D.obj) :
    (A.tensor B).map (C.tensor D) (f ⊗ₐ g) = (A.map C f) ⊗ₐ (B.map D g) := by
  rw [map_eq_iff]
  apply (R.ηT.mul A.obj B.obj).hom_isIso.cancel_left.mp
  rw [← Mor.seq_assoc, ← R.ηT.mul_nat, Mor.seq_assoc, mul_iso_tensor,
    ← Mor.seq_assoc _ (A.tensor B).iso.hom, mul_iso_tensor]
  simp only [tMap_seq_tMap, iso_seq_map]

theorem integral_map (f : Mor A.obj B.obj) : A.Integral B (A.map B f) := ⟨_, rfl⟩
theorem integral_aid : A.Integral A (aid _) := ⟨_, map_aid A⟩
theorem integral_zero : A.Integral B 0 := ⟨_, map_zero A B⟩

namespace Integral
variable {A B C D} {f : Mor A.gen B.gen}

theorem seq {g : Mor B.gen C.gen} (hf : A.Integral B f) (hg : B.Integral C g) :
    A.Integral C (f ≫ₐ g) := by
  obtain ⟨f, rfl⟩ := hf
  obtain ⟨g, rfl⟩ := hg
  exact ⟨_, map_seq ..⟩

theorem tensor {g : Mor C.gen D.gen} (hf : A.Integral B f) (hg : C.Integral D g) :
    (A.tensor C).Integral (B.tensor D) (f ⊗ₐ g) := by
  obtain ⟨f, rfl⟩ := hf
  obtain ⟨g, rfl⟩ := hg
  exact ⟨_, map_tensor ..⟩

theorem bip {g : Mor C.gen D.gen} (hf : A.Integral B f) (hg : C.Integral D g) :
    (A.bip C).Integral (B.bip D) (bip.map f g) := by
  obtain ⟨f, rfl⟩ := hf
  obtain ⟨g, rfl⟩ := hg
  exact ⟨_, map_bip_map ..⟩

def lift (hf : A.Integral B f) : Mor A.obj B.obj := hf.choose

@[simp] theorem map_lift (hf : A.Integral B f) : A.map B hf.lift = f := hf.choose_spec

def liftIso {e : IsoA A.gen B.gen} (hh : A.Integral B e.hom) (hi : B.Integral A e.inv) :
    IsoA A.obj B.obj where
  hom := hh.lift
  inv := hi.lift
  hom_inv := A.map_injective A (by rw [map_seq _ B]; simp)
  inv_hom := B.map_injective B (by rw [map_seq _ A]; simp)

@[simp] theorem map_liftIso_hom {e : IsoA A.gen B.gen}
    (hh : A.Integral B e.hom) (hi : B.Integral A e.inv) :
    A.map B (hh.liftIso hi).hom = e.hom := hh.map_lift

@[simp] theorem map_liftIso_inv {e : IsoA A.gen B.gen}
    (hh : A.Integral B e.hom) (hi : B.Integral A e.inv) :
    B.map A (hh.liftIso hi).inv = e.inv := hi.map_lift

end Integral

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle
