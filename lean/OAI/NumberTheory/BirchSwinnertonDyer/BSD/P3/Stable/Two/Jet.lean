module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable.Two.Thin
import OAI.NumberTheory.BirchSwinnertonDyer.Constants
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Sheet.Quote

/-!
# Quotient by a finite-depth jet

Every probe from a pro-object into this ind-pro quotient factors
through a band. To see the band, pull the quotient epimorphism
back along the probe; the pullback is itself pro by extension.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable.Two

open _root_.CategoryTheory CategoryTheory Limits SharedCat Stars
open Common P4 Raw Formal
open scoped Formal.Lengths
open Push Beach

variable {C : Context} {S : Finset Nat.Primes}
variable (D : Sheet C) (M : FRep (GalS ℚ S))

lemma pull {A : Type*} [Category* A] [Abelian A]
    {X Y Z T : A} {f : X ⟶ Y} {g : Y ⟶ Z} (s : IsSES f g) (a : T ⟶ Z) :
    ∃ (U : A) (i : X ⟶ U) (p : U ⟶ T) (b : U ⟶ Y),
      IsSES i p ∧ i ≫ b = f ∧ p ≫ a = b ≫ g := by
  have := s.epi
  let p := pullback.fst a g
  let b := pullback.snd a g
  obtain ⟨i,z,h⟩ := pullback.lift' (f := a) (g := g) (0 : X ⟶ T) f (by rw [zero_comp, s.zero])
  refine ⟨_,i,p,b,?_,h,pullback.condition⟩
  have := s.mono
  have zero {W} (k : W ⟶ pullback a g) (e : k ≫ pullback.fst a g = 0) :
      (k ≫ pullback.snd a g) ≫ g = 0 := by
    rw [Category.assoc, ← pullback.condition, ← Category.assoc, e, zero_comp]
  refine ⟨.of_isKernel z (KernelFork.IsLimit.ofι _ _ (fun k e => s.lift _ (zero k e)) ?_ ?_),
    mono_of_mono_fac h, inferInstanceAs (Epi (pullback.fst a g))⟩
  · intro _ k e
    exact pullback.hom_ext (by rw [Category.assoc,z,e,comp_zero])
      (by rw [Category.assoc,h,s.lift_f])
  · intro _ k e m me
    apply (cancel_mono f).mp
    rw [s.lift_f, ← h, ← Category.assoc, me]

lemma bridge {A : Type*} [Category* A] [Abelian A]
    {X Y Z U V T B : A} {f : X ⟶ Y} {g : Y ⟶ Z} {i : X ⟶ U} {p : U ⟶ T}
    {j : X ⟶ V} {q : V ⟶ B} {k : V ⟶ Y} [Mono k]
    {c : U ⟶ V} {a : T ⟶ Z}
    (s : IsSES f g) (u : IsSES i p) (r : IsSES j q)
    (h : j ≫ k = f) (e : i ≫ c ≫ k = f) (d : c ≫ k ≫ g = p ≫ a) :
    ∃ (b : T ⟶ B) (m : B ⟶ Z), b ≫ m = a := by
  have := u.epi
  have e' : i ≫ c = j := (cancel_mono k).mp (by rw [Category.assoc,e,h])
  refine ⟨u.desc (c ≫ q) (by rw [← Category.assoc,e',r.zero]),
    r.desc (k ≫ g) (by rw [← Category.assoc,h,s.zero]), (cancel_epi p).mp ?_⟩
  rw [u.g_desc_assoc, Category.assoc, r.g_desc, d]

variable (v : Place ℚ) (a : Sky C S)
local notation "B" => band D M v a
local notation "k" => Push.lift D M v a
local notation "r" => FTag.ba (localTag D M v a)

lemma lift_over (d) : k d ≫ r = (incl C).map ((B).jetι d) :=
  (existsJetLift D M v a d).choose_spec

local instance (d : ℝ) : Mono (k d) :=
  mono_of_mono_fac (lift_over D M v a d)

lemma lift_inc {e d} (le : e ≤ d) : (incl C).map ((B).jetInc le) ≫ k e = k d := by
  apply (cancel_mono r).mp
  erw [Category.assoc,lift_over,lift_over,← Functor.map_comp,(B).jetInc_ι]

lemma finite_jet (d : ℝ) : (flimsy C).essImage (cokernel (k d)) := by
  refine flimsy_of_fac ?_
  intro T f
  have s := IsSES.cokernel (k d)
  obtain ⟨U,i,p,b,u,h,h'⟩ := pull s f
  obtain ⟨U',⟨z⟩⟩ := Ind.yoneda.essImage.prop_X₂_of_shortExact u.shortExact
    ⟨_,⟨.refl _⟩⟩ ⟨_,⟨.refl _⟩⟩
  change Ind.yoneda.obj U' ≅ U at z
  obtain ⟨t,l,w⟩ := (((desk C).per (X D M a)).laur_b v ((z.hom ≫ b) ≫ r)).mp ⟨_,rfl⟩
  have via : (z.inv ≫ l) ≫ k t = b := by
    apply (cancel_mono r).mp
    erw [Category.assoc, lift_over, Category.assoc, w, Category.assoc, Iso.inv_hom_id_assoc]
  let e := min t d
  let c := (z.inv ≫ l) ≫ (incl C).map ((B).jetInc (show e ≤ t from min_le_left ..))
  have hit : c ≫ k e = b := by unfold c; erw [Category.assoc,lift_inc,via]
  have le : e ≤ d := min_le_right ..
  have band_seq : IsSES ((B).jetInc le) ((B).jetπ e d) :=
    ⟨⟨_, (B).jet_exact le⟩,inferInstance,inferInstance⟩
  exact ⟨_,D.finite_B M.ab v e d (up v a).valid, bridge (c := c) s u (band_seq.map (incl C))
    (lift_inc D M v a le) (by erw [hit]; exact h)
    (by erw [← Category.assoc,hit]; exact h'.symm)⟩

public lemma thin_jet (d : WithTop ℝ) (hd : d ≠ ⊤) :
    Thin (cokernel ((tide D M v).J a d).arrow) := by
  induction d with
  | top => exact (hd rfl).elim
  | coe d =>
    let i : Pro.const.obj (cokernel (k d)) ≅ cokernel ((tide D M v).J a d).arrow :=
      PreservesCokernel.iso Pro.const (k d) ≪≫
        cokernel.mapIso _ _ (jetIso D M v a d) (.refl _)
          ((jetIso_arrow D M v a d).trans (Category.comp_id _).symm).symm
    exact (flimsyOut C).essImage.prop_of_iso i (thin_ip (finite_jet D M v a d))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable.Two
