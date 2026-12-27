module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.EdgeProfile.System
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.PComp


public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.EdgeProfile

open Common.Hodge

variable {p : Nat.Primes} (h k l : EdgeProfile p) (g : WeilGroup p)

@[expose] section

/-- The local ring of a thickened edge. This is the ring R(h)
with thickness limit from below. -/
abbrev R := (system p).R h

def x : AInf p →ₐ[ℤ_[p]] h.R := (system p).x h
def y : AInf p →ₐ[ℤ_[p]] h.R := (system p).y h
def X : h.R := h.x (AInf.z p)
def Y : h.R := h.y (AInf.z p)

def res (le : k ≤ h) : h.R →ₐ[ℤ_[p]] k.R := (system p).res h k le

/-- Align by changing y coordinates via a twisted Weil element.
Push labels by right multiplication by g. -/
def alignEquiv : h.R ≃ₐ[ℤ_[p]] (h.align g).R := (system p).alignEquiv h g

end

@[simp] lemma res_x (le) (a) : h.res k le (h.x a) = k.x a := RingData.res_x ..
@[simp] lemma res_y (le) (a) : h.res k le (h.y a) = k.y a := RingData.res_y ..
@[simp] lemma res_X (le) : h.res k le h.X = k.X := res_x ..
@[simp] lemma res_Y (le) : h.res k le h.Y = k.Y := res_y ..
@[simp] lemma res_self (a) : h.res h le_rfl a = a := RingData.res_self ..
@[simp] lemma res_res (hk kl a) :
    k.res l kl (h.res k hk a) = h.res l (kl.trans hk) a := RingData.res_res ..

@[simp] lemma alignEquiv_x (a) :
    h.alignEquiv g (h.x a) = (h.align g).x a := RingData.alignEquiv_x ..
@[simp] lemma alignEquiv_X :
    h.alignEquiv g h.X = (h.align g).X := alignEquiv_x ..
@[simp] lemma alignEquiv_y (a) :
    h.alignEquiv g (h.y a) = (h.align g).y (g.hat.symm a) := RingData.alignEquiv_y ..

lemma res_alignEquiv (le) (a) :
    (h.align g).res _ (align_mono le g) (h.alignEquiv g a) = k.alignEquiv g (h.res k le a) :=
  RingData.res_alignEquiv ..

/-- Punctured ring (an opaque wrapper around Localization.Away h.X). -/
def Punct := Localization.Away h.X

@[no_expose] instance : CommRing h.Punct :=
  inferInstanceAs (CommRing (Localization.Away h.X))

@[no_expose] instance : Algebra h.R h.Punct :=
  inferInstanceAs (Algebra h.R (Localization.Away h.X))

@[no_expose] instance : Algebra ℤ_[p] h.Punct :=
  inferInstanceAs (Algebra ℤ_[p] (Localization.Away h.X))

instance : IsScalarTower ℤ_[p] h.R h.Punct :=
  inferInstanceAs (IsScalarTower ℤ_[p] h.R (Localization.Away h.X))

instance : IsLocalization.Away h.X h.Punct :=
  inferInstanceAs (IsLocalization.Away h.X (Localization.Away h.X))

@[expose] def toPunct : h.R →ₐ[ℤ_[p]] h.Punct := IsScalarTower.toAlgHom ..

lemma isUnit_X : IsUnit (h.toPunct h.X) := IsLocalization.Away.algebraMap_isUnit _

/-- Laurent ring. -/
abbrev Laurent := PComp p h.Punct

@[expose] def toLaurent : h.R →ₐ[ℤ_[p]] h.Laurent := (PComp.ofₐ p).comp h.toPunct

lemma of_toPunct (a : h.R) : PComp.of p (h.toPunct a) = h.toLaurent a := rfl

lemma isUnit_toLaurent_X : IsUnit (h.toLaurent h.X) := h.isUnit_X.map (PComp.of p)

@[expose] def HasPoleBound (D : ℝ) (a : h.Laurent) : Prop :=
  ∀ s : ℚ≥0, D < (s : ℝ) → h.toLaurent (h.x (AInf.zPow p s)) * a ∈ Set.range h.toLaurent

section
variable {S : Type*} [CommRing S] [Algebra ℤ_[p] S]

def liftP (f : h.R →ₐ[ℤ_[p]] S) (hf : IsUnit (f h.X)) : h.Punct →ₐ[ℤ_[p]] S :=
  { IsLocalization.Away.lift h.X (g := f.toRingHom) hf with
    commutes' := fun a ↦ by
      rw [IsScalarTower.algebraMap_apply ℤ_[p] h.R h.Punct]
      exact (IsLocalization.Away.lift_eq h.X (g := f.toRingHom) hf _).trans (f.commutes _) }

@[simp] lemma liftP_toPunct (f : h.R →ₐ[ℤ_[p]] S) (hf) (a) :
    h.liftP f hf (h.toPunct a) = f a :=
  IsLocalization.Away.lift_eq h.X (g := f.toRingHom) hf _

lemma punct_ext (f g : h.Punct →ₐ[ℤ_[p]] S)
    (H : ∀ a, f (h.toPunct a) = g (h.toPunct a)) : f = g :=
  IsLocalization.algHom_ext (Submonoid.powers h.X) (AlgHom.ext H)

lemma laurent_ext [IsHausdorff (pIdeal p S) S] (f g : h.Laurent →ₐ[ℤ_[p]] S)
    (H : ∀ a, f (h.toLaurent a) = g (h.toLaurent a)) : f = g := by
  have e := h.punct_ext (f.comp (PComp.ofₐ p)) (g.comp (PComp.ofₐ p)) H
  exact PComp.algHom_ext p f g (DFunLike.congr_fun e)

end

def resP (le : k ≤ h) : h.Punct →ₐ[ℤ_[p]] k.Punct :=
  h.liftP (k.toPunct.comp (h.res k le)) (by simpa using k.isUnit_X)

@[simp] lemma resP_toPunct (le) (a) :
    h.resP k le (h.toPunct a) = k.toPunct (h.res k le a) := by simp [resP]

@[simp] lemma resP_self (a) : h.resP h le_rfl a = a := by
  have e := h.punct_ext (h.resP h le_rfl) (AlgHom.id _ _) (by simp)
  rw [e]; rfl

@[simp] lemma resP_resP (hk kl a) :
    k.resP l kl (h.resP k hk a) = h.resP l (kl.trans hk) a := by
  have e := h.punct_ext ((k.resP l kl).comp (h.resP k hk)) (h.resP l (kl.trans hk)) (by simp)
  rw [← e]; rfl

def resL (le : k ≤ h) : h.Laurent →ₐ[ℤ_[p]] k.Laurent :=
  PComp.map p (h.resP k le)

@[simp] lemma resL_of (le) (a : h.Punct) :
    h.resL k le (PComp.of p a) = PComp.of p (h.resP k le a) :=
  PComp.map_of ..

@[simp] lemma resL_toLaurent (le) (a) :
    h.resL k le (h.toLaurent a) = k.toLaurent (h.res k le a) := by
  simp [← of_toPunct]

@[simp] lemma resL_self (a) : h.resL h le_rfl a = a := by
  have e := h.laurent_ext (h.resL h le_rfl) (AlgHom.id _ _) (by simp)
  rw [e]; rfl

@[simp] lemma resL_resL (hk kl a) :
    k.resL l kl (h.resL k hk a) = h.resL l (kl.trans hk) a := by
  have e := h.laurent_ext ((k.resL l kl).comp (h.resL k hk)) (h.resL l (kl.trans hk)) (by simp)
  rw [← e]; rfl

@[simp] lemma alignEquiv_symm_X : (h.alignEquiv g).symm (h.align g).X = h.X := by
  rw [← alignEquiv_X, AlgEquiv.symm_apply_apply]

def alignEquivP : h.Punct ≃ₐ[ℤ_[p]] (h.align g).Punct :=
  AlgEquiv.ofAlgHom
    (h.liftP ((h.align g).toPunct.comp (h.alignEquiv g)) (by simpa using (h.align g).isUnit_X))
    ((h.align g).liftP (h.toPunct.comp (h.alignEquiv g).symm) (by simpa using h.isUnit_X))
    ((h.align g).punct_ext _ _ (by simp)) (h.punct_ext _ _ (by simp))

@[simp] lemma alignEquivP_toPunct (a) :
    h.alignEquivP g (h.toPunct a) = (h.align g).toPunct (h.alignEquiv g a) := by
  simp [alignEquivP]

lemma resP_alignEquivP (le) (a) :
    (h.align g).resP _ (align_mono le g) (h.alignEquivP g a) = k.alignEquivP g (h.resP k le a) := by
  have e := h.punct_ext (((h.align g).resP _ (align_mono le g)).comp (h.alignEquivP g))
    ((k.alignEquivP g).toAlgHom.comp (h.resP k le)) (by simp [res_alignEquiv h k g le])
  exact DFunLike.congr_fun e a

def alignEquivL : h.Laurent ≃ₐ[ℤ_[p]] (h.align g).Laurent :=
  PComp.congr p (h.alignEquivP g)

@[simp] lemma alignEquivL_of (a : h.Punct) :
    h.alignEquivL g (PComp.of p a) = PComp.of p (h.alignEquivP g a) :=
  PComp.congr_of ..

@[simp] lemma alignEquivL_toLaurent (a) :
    h.alignEquivL g (h.toLaurent a) = (h.align g).toLaurent (h.alignEquiv g a) := by
  simp [← of_toPunct]

lemma resL_alignEquivL (le) (a) :
    (h.align g).resL _ (align_mono le g) (h.alignEquivL g a) = k.alignEquivL g (h.resL k le a) := by
  have e := h.laurent_ext (((h.align g).resL _ (align_mono le g)).comp (h.alignEquivL g))
    ((k.alignEquivL g).toAlgHom.comp (h.resL k le)) (by simp [res_alignEquiv h k g le])
  exact DFunLike.congr_fun e a

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.EdgeProfile
