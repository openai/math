module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Echo.Norm
public import Mathlib.Topology.LocallyConstant.Basic

/-!
Model the lisse heart algebraically: cofinite discrete representations.
An exact functor E with an endomorphism φ. Some elementary exactness
tools including passage to torsion layers.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Echo
open Function Common

/-- Discrete torsion. Include inertia constraints. -/
structure Air (p : Nat.Primes) {G : Type} [Group G] [TopologicalSpace G] (i : G → Prop) where
  carrier : Type
  [add : AddCommGroup carrier]
  fin : Cofin p carrier
  r : G →* AddMonoid.End carrier
  lc (x) : IsLocallyConstant (fun g => r g x)
  inertia ⦃g⦄ : i g → ∀ x, r g x = x

variable {p : Nat.Primes} {G : Type} [Group G] [TopologicalSpace G] {i : G → Prop}

instance : CoeSort (Air p i) Type := ⟨Air.carrier⟩
attribute [instance] Air.add

def Equivar (A B : Air p i) (f : A →+ B) : Prop :=
  ∀ g x, f (A.r g x) = B.r g (f x)

namespace Equivar
variable {A B C : Air p i} {f g : A →+ B}

theorem id : Equivar A A (AddMonoidHom.id _) := fun _ _ => rfl

theorem comp {g : B →+ C} (hg : Equivar B C g) (hf : Equivar A B f) :
    Equivar A C (g.comp f) := by
  intro a x
  rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, hf, hg]

theorem zero : Equivar A B 0 := fun _ _ => (map_zero _).symm

theorem add (hf : Equivar A B f) (hg : Equivar A B g) :
    Equivar A B (f+g) := by
  intro a x
  rw [AddMonoidHom.add_apply, AddMonoidHom.add_apply, hf, hg, map_add]

theorem nsmul (hf : Equivar A B f) (m : ℕ) :
    Equivar A B (m • f) := by
  intro a x
  change m • f _ = B.r _ (m • _)
  rw [hf, map_nsmul]

theorem sum {ι : Type} (s : Finset ι) {f : ι → A →+ B} (hf : ∀ j, Equivar A B (f j)) :
    Equivar A B (∑ j ∈ s, f j) := by
  intro a x
  rw [AddMonoidHom.finsetSum_apply, AddMonoidHom.finsetSum_apply, map_sum]
  exact Finset.sum_congr rfl fun j _ => hf j a x

theorem scalar (A : Air p i) (m : ℕ) : Equivar A A (nsmulAddMonoidHom m) :=
  id.nsmul m

end Equivar

namespace Air
variable (A : Air p i) (S : AddSubgroup A)

/-- Stable subgroup. -/
def stable : Prop := ∀ g : G, ∀ x ∈ S, A.r g x ∈ S

variable (h : A.stable S)

@[instance_reducible]
def sub (h : A.stable S) : Air p i where
  carrier := S
  fin := A.fin.subgroup _
  r := {
    toFun := fun g => ((A.r g).domRestrict S).codRestrict S (fun x => h _ _ x.prop)
    map_one' := DFunLike.ext _ _ fun x =>
      Subtype.ext (show A.r 1 _ = _ by rw [map_one]; rfl)
    map_mul' := fun _ _ => DFunLike.ext _ _ fun _ => Subtype.ext (acts ..).symm }

  lc x := by
    rw [IsLocallyConstant.iff_exists_open]
    intro g
    obtain ⟨U, a, b, c⟩ := (IsLocallyConstant.iff_exists_open _).mp (A.lc x.1) g
    exact ⟨U, a, b, fun y hy => Subtype.ext (c y hy)⟩
  inertia _ h x := Subtype.ext (A.inertia h x.1)

theorem subtype : Equivar (A.sub S h) A S.subtype := fun _ _ => rfl

@[instance_reducible]
def quot (h : A.stable S) : Air p i where
  carrier := A ⧸ S
  fin := A.fin.of_surjective (QuotientAddGroup.mk'_surjective _)
  r := {
    toFun := fun g => QuotientAddGroup.map S S (A.r g) (h g)
    map_one' := DFunLike.ext _ _ fun x => by
      obtain ⟨y, rfl⟩ := QuotientAddGroup.mk'_surjective S x
      exact congrArg (QuotientAddGroup.mk' S) (show A.r 1 y = y by rw [map_one]; rfl)
    map_mul' := fun _ _ => DFunLike.ext _ _ fun x => by
      obtain ⟨y, rfl⟩ := QuotientAddGroup.mk'_surjective S x
      exact congrArg (QuotientAddGroup.mk' S) (acts ..).symm }
  lc x := by
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk'_surjective S x
    exact (A.lc y).comp (QuotientAddGroup.mk' S)
  inertia _ e x := by
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk'_surjective S x
    exact congrArg (QuotientAddGroup.mk' S) (A.inertia e y)

theorem project : Equivar A (A.quot S h) (QuotientAddGroup.mk' S) := fun _ _ => rfl

theorem stable_range {B : Air p i} {f : B →+ A} (hf : Equivar B A f) :
    A.stable f.range := by
  rintro g _ ⟨x, rfl⟩
  exact ⟨_, hf _ _⟩

theorem stable_ker {B : Air p i} {f : A →+ B} (hf : Equivar A B f) :
    A.stable f.ker := by
  intro g x hx
  change f _ = 0
  rw [hf, show f _ = 0 from hx, map_zero]

@[instance_reducible]
def tor (k : ℕ) := A.sub _ (A.stable_ker (.scalar A k))

theorem incl (k) : Equivar (A.tor k) A (ntors A k).subtype := fun _ _ => rfl

abbrev layer (n : ℕ) := A.tor (p.val ^ n)

end Air

variable {A B C : Air p i}

theorem Equivar.restrict {f : A →+ B} (hf : Equivar A B f) (k : ℕ) :
    Equivar (A.tor k) (B.tor k) (ntors.map k f) := by
  intro g x
  exact Subtype.ext (hf g _)

/-- Exact functor with endomorphism. The morphism function is constrained
only for equivariant maps. -/
structure Sound (p : Nat.Primes) (i : G → Prop) where
  E (A : Air p i) : Type
  [group (A : Air p i) : AddCommGroup (E A)]
  fin (A : Air p i) : Cofin p (E A)
  φ (A : Air p i) : E A →+ E A
  m (A B : Air p i) (f : A →+ B) : E A →+ E B
  nat {A B : Air p i} {f} : Equivar A B f →
    (m A B f).comp (φ A) = (φ B).comp (m A B f)
  id (A : Air p i) : m A A (AddMonoidHom.id _) = AddMonoidHom.id _

  comp {A B C : Air p i} {g f} : Equivar B C g → Equivar A B f →
    m A C (g.comp f) = (m B C g).comp (m A B f)
  add {A B : Air p i} {f g} : Equivar A B f → Equivar A B g →
    m A B (f+g) = m A B f + m A B g
  ses {A B C : Air p i} {f g} : Equivar A B f → Equivar B C g →
    Injective f → Exact f g → Surjective g →
    Injective (m A B f) ∧ Exact (m A B f) (m B C g) ∧ Surjective (m B C g)

attribute [instance] Sound.group

namespace Sound
variable (s : Sound p i)

theorem zero : s.m A B 0 = 0 :=
  left_eq_add.mp ((congrArg (s.m A B) (zero_add 0)).symm.trans (s.add .zero .zero))

theorem nsmul {f} (hf : Equivar A B f) (k : ℕ) : s.m A B (k • f) = k • s.m A B f := by
  induction k with
  | zero => rw [zero_smul, zero_smul, s.zero]
  | succ k ih => rw [succ_nsmul, s.add (hf.nsmul k) hf, ih, succ_nsmul]

theorem scalar (A) (k) : s.m A A (nsmulAddMonoidHom k) = nsmulAddMonoidHom k :=
  (s.nsmul .id k).trans (by rw [s.id]; rfl)

theorem sum {ι : Type} (t : Finset ι) {f : ι → A →+ B} (hf : ∀ j, Equivar A B (f j)) :
    s.m A B (∑ j ∈ t, f j) = ∑ j ∈ t, s.m A B (f j) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [zero]
  | insert _ _ h ih => rw [Finset.sum_insert h, s.add (hf _) (.sum _ hf), ih, Finset.sum_insert h]

theorem inj {f} (hf : Equivar A B f) (h : Injective f) :
    Injective (s.m A B f) :=
  (s.ses hf (B.project _ (B.stable_range hf)) h
    (fun y => QuotientAddGroup.eq_zero_iff y) (QuotientAddGroup.mk'_surjective _)).1

theorem surj {f} (hf : Equivar A B f) (h : Surjective f) :
    Surjective (s.m A B f) :=
  (s.ses (A.subtype _ (A.stable_ker hf)) hf Subtype.val_injective (fun _ =>
    ⟨fun h => ⟨⟨_, h⟩, rfl⟩, by rintro ⟨x, rfl⟩; exact x.prop⟩) h).2.2

private theorem exact_inj {f g} (hf : Equivar A B f) (hg : Equivar B C g)
    (injf : Injective f) (h : Exact f g) :
    Exact (s.m A B f) (s.m B C g) := by
  let R := C.sub _ (C.stable_range hg)
  have q : Equivar B R g.rangeRestrict := fun _ _ => Subtype.ext (hg ..)
  have j : Equivar R C g.range.subtype := fun _ _ => rfl
  have e := (s.ses hf q injf
    (fun y => Subtype.ext_iff.trans (h y)) g.rangeRestrict_surjective).2.1
  intro y
  rw [show s.m B C g = _ from s.comp j q, AddMonoidHom.comp_apply,
    map_eq_zero_iff _ (s.inj j Subtype.val_injective)]
  exact e y

theorem exact {f g} (hf : Equivar A B f) (hg : Equivar B C g)
    (h : Exact f g) : Exact (s.m A B f) (s.m B C g) := by
  let R := B.sub _ (B.stable_range hf)
  have q : Equivar A R f.rangeRestrict := fun _ _ => Subtype.ext (hf ..)
  have j : Equivar R B f.range.subtype := fun _ _ => rfl
  have e := s.exact_inj j hg Subtype.val_injective (fun y => (h y).trans
    ⟨fun a => ⟨⟨y, a⟩, rfl⟩, by rintro ⟨x, rfl⟩; exact x.prop⟩)
  intro y
  rw [e y, show s.m A B f = _ from s.comp j q, AddMonoidHom.coe_comp,
    (s.surj q f.rangeRestrict_surjective).range_comp]

private theorem joint_fin {ι : Type} {f : A →+ B} {g : ι → B →+ C}
    (hf : Equivar A B f) (hg : ∀ j, Equivar B C (g j)) (t : Finset ι)
    (h : ∀ x, (∀ j ∈ t, g j x = 0) ↔ x ∈ Set.range f)
    (x : s.E B) (hx : ∀ j ∈ t, s.m B C (g j) x = 0) :
    x ∈ Set.range (s.m A B f) := by
  classical
  induction t using Finset.induction_on generalizing B with
  | empty => exact s.surj hf (fun x => (h x).mp (by simp)) x
  | insert j t _ ih =>
    simp only [Finset.forall_mem_insert] at h hx
    let S := (g j).ker
    let D := B.sub S (B.stable_ker (hg j))
    let a := f.codRestrict S (fun y => ((h _).mpr ⟨y, rfl⟩).1)
    have q : Equivar D B S.subtype := fun _ _ => rfl
    have ha : Equivar A D a := fun _ _ => Subtype.ext (hf ..)
    obtain ⟨y, rfl⟩ := (s.exact q (hg j)
      (fun _ => ⟨fun h => ⟨⟨_, h⟩, rfl⟩, by rintro ⟨x, rfl⟩; exact x.prop⟩) x).mp hx.1
    rw [show s.m A B f = _ from s.comp q ha]
    suffices hy : y ∈ Set.range (s.m A D a) by
      obtain ⟨z, rfl⟩ := hy; exact ⟨z, rfl⟩
    refine ih ha (fun j => (hg j).comp q) ?_ y ?_
    · intro w
      constructor
      · intro e
        obtain ⟨z, hz⟩ := (h w.val).mp ⟨w.prop, e⟩
        exact ⟨z, Subtype.ext hz⟩
      · rintro ⟨z, rfl⟩
        exact ((h _).mpr ⟨z, rfl⟩).2
    · intro l hl
      rw [s.comp (hg l) q]
      exact hx.2 l hl

/-- Transfer exactness against a family of outgoing arrows. -/
theorem joint {ι : Type} {f : A →+ B} {g : ι → B →+ C}
    (hf : Equivar A B f) (hg : ∀ j, Equivar B C (g j))
    (h : ∀ x, (∀ j, g j x = 0) ↔ x ∈ Set.range f)
    (x : s.E B) (hx : ∀ j, s.m B C (g j) x = 0) :
    x ∈ Set.range (s.m A B f) := by
  have := B.fin.artinian
  obtain ⟨t, ht⟩ := Finset.exists_inf_le (fun j => (g j).toIntLinearMap.ker)
  refine s.joint_fin hf hg t (fun y => Iff.trans ?_ (h y)) x (fun j _ => hx j)
  exact ⟨fun a j => ht j (Submodule.mem_finsetInf.mpr a), fun a j _ => a j⟩

theorem divisible (d : Divisible A) : Divisible (s.E A) := by
  intro n hn
  change Surjective (nsmulAddMonoidHom n)
  rw [← s.scalar]
  exact s.surj (.scalar A n) (d n hn)

section
variable (A) (k : ℕ)

/-- Exact functor on torsion is torsion of the exact functor. -/
def enter : s.E (A.tor k) →+ s.E A := s.m _ _ (ntors A k).subtype

theorem inj_enter : Injective (s.enter A k) := s.inj (A.incl k) Subtype.val_injective

theorem enter_image (x) : k • x = 0 ↔ x ∈ Set.range (s.enter A k) := by
  have h := s.exact (A.incl k) (.scalar A k) (fun _ =>
    ⟨fun h => ⟨⟨_, h⟩, rfl⟩, by rintro ⟨y, rfl⟩; exact y.prop⟩)
  rw [s.scalar] at h
  exact h _

def crest : s.E (A.tor k) ≃+ ntors (s.E A) k :=
  AddEquiv.ofBijective ((s.enter A k).codRestrict _ (fun x =>
    (s.enter_image ..).mpr ⟨x, rfl⟩)) ⟨
    fun _ _ e => s.inj_enter _ _ (congrArg Subtype.val e),
    fun y => by
      obtain ⟨x, hx⟩ := (s.enter_image ..).mp y.prop
      exact ⟨x, Subtype.ext hx⟩⟩

theorem crest_val (x) : (s.crest A k x).val = s.enter A k x := rfl

theorem enter_phi (x) : s.enter A k (s.φ (A.tor k) x) = s.φ A (s.enter A k x) :=
  DFunLike.congr_fun (s.nat (A.incl k)) x

def band (f : s.E A →+ s.E A) : s.E (A.tor k) →+ s.E (A.tor k) :=
  (s.crest A k).symm.toAddMonoidHom.comp
    ((ntors.map k f).comp (s.crest A k).toAddMonoidHom)

theorem enter_band (f x) :
    s.enter A k (s.band A k f x) = f (s.enter A k x) :=
  congrArg Subtype.val ((s.crest A k).apply_symm_apply _)

variable {A}

theorem enter_map {f} (hf : Equivar A B f) (x) :
    s.enter B k (s.m (A.tor k) (B.tor k) (ntors.map k f) x) =
      s.m A B f (s.enter A k x) := by
  have h := (s.comp (B.incl k) (hf.restrict k)).symm.trans (s.comp hf (A.incl k))
  exact DFunLike.congr_fun h x

def conj : (s.E (A.tor k) →+ s.E (B.tor k)) →+
    (ntors (s.E A) k →+ ntors (s.E B) k) :=
  AddMonoidHom.mk' (fun f => (s.crest B k).toAddMonoidHom.comp
    (f.comp (s.crest A k).symm.toAddMonoidHom))
    (fun _ _ => DFunLike.ext _ _ fun _ => map_add (s.crest B k) ..)

theorem conj_comp (f : s.E (A.tor k) →+ s.E (B.tor k))
    (g : s.E (B.tor k) →+ s.E (C.tor k)) :
    s.conj k (g.comp f) = (s.conj k g).comp (s.conj k f) := by
  refine DFunLike.ext _ _ fun _ => ?_
  change _ = s.crest C k (g ((s.crest B k).symm (s.crest B k (f _))))
  rw [AddEquiv.symm_apply_apply]
  rfl

end

variable (n : ℕ)

def dye (d : Divisible A) : (s.E (A.layer n) →+ s.E (A.layer n)) →+ ZMod (p.val ^ n) :=
  (wax p n (s.divisible d)).comp (s.conj _)

theorem dye_swap (da : Divisible A) (db : Divisible B)
    (g : s.E (B.layer n) →+ s.E (A.layer n))
    (f : s.E (A.layer n) →+ s.E (B.layer n)) :
    s.dye n da (g.comp f) = s.dye n db (f.comp g) := by
  rw [dye, dye, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply,
    s.conj_comp, s.conj_comp]
  exact wax_swap (s.fin _) (s.fin _) _ _ _ _

theorem dye_read (d : Divisible A) (f : s.E (A.layer n) →+ s.E (A.layer n))
    (F : s.E A →+ s.E A)
    (h : ∀ x, s.enter _ _ (f x) = F (s.enter _ _ x)) :
    s.dye n d f = PadicInt.toZModPow n (ink p F) := by
  rw [dye, AddMonoidHom.comp_apply, ← wax_lev n (s.divisible d)]
  congr 1
  refine DFunLike.ext _ _ fun x => Subtype.ext ?_
  change s.enter _ _ (f ((s.crest _ _).symm x)) = F x.val
  rw [h, ← s.crest_val, AddEquiv.apply_symm_apply]

end Sound
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Echo
