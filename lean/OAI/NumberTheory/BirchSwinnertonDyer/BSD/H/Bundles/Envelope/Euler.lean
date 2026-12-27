module

public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
import OAI.NumberTheory.BirchSwinnertonDyer.FMExact
import OAI.NumberTheory.BirchSwinnertonDyer.Limits


@[expose] public section

noncomputable section

universe u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory CategoryTheory.Limits

namespace BSD.H.Bundles

namespace Envelope

variable {C : Type*} [Category* C] [Abelian C]

namespace EulerAux

open SharedCat SharedCat.FM

def Extension (X Y Z : C) : Prop :=
  ∃ f : X ⟶ Y, ∃ g : Y ⟶ Z, ∃ h, (ShortComplex.mk f g h).ShortExact

variable {P Q : C}

lemma horseshoe {s : ShortComplex C} (hs : s.ShortExact) (u : P ⟶ s.X₁)
    (v : Q ⟶ s.X₃) [Epi u] [Epi v] [Projective Q] :
    ∃ e : P ⊞ Q ⟶ s.X₂, Epi e ∧ Extension (kernel u) (kernel e) (kernel v) := by
  have := hs.mono_f
  have := hs.epi_g
  obtain ⟨l, hl⟩ := Projective.factors v s.g
  let e := biprod.desc (u ≫ s.f) l
  have sq : biprod.snd ≫ v = e ≫ s.g := by ext <;> simp [e, hl]
  have solve (y : El s.X₂) (q : El Q) (h : ap v q = ap s.g y) :
      ∃ w, ap e w = y ∧ ap biprod.snd w = q := by
    have hy : ap s.g (y - ap l q) = 0 := by rw [map_sub, ← ap_comp, hl, h, sub_self]
    obtain ⟨x, hx⟩ := hs.exact.ex_ap _ hy
    obtain ⟨p, hp⟩ := surjective_ap u x
    exact ⟨biPair p q, by simp [e, hp, hx], by simp⟩
  refine ⟨e, (FM.epi_iff_surjective _).mpr (fun y => ?_), ?_⟩
  · obtain ⟨q, hq⟩ := surjective_ap v (ap s.g y)
    obtain ⟨w, hw, -⟩ := solve y q hq
    exact ⟨w, hw⟩
  let i := kernel.lift e (kernel.ι u ≫ biprod.inl) (by simp [e])
  let j := kernel.lift v (kernel.ι e ≫ biprod.snd) (by rw [Category.assoc, sq]; simp)
  have h : i ≫ j = 0 := by rw [← cancel_mono (kernel.ι v)]; simp [i,j]
  refine ⟨i, j, h, (shortExact_mk_iff ..).mpr ⟨?_, ?_, ?_⟩⟩
  · intro x y hxy
    apply injective_ap (kernel.ι u)
    apply injective_ap (biprod.inl : P ⟶ P ⊞ Q)
    simpa [i] using congrArg (ap (kernel.ι e)) hxy
  · intro y hy
    let w := ap (kernel.ι e) y
    have hsnd : ap biprod.snd w = 0 := by
      simpa [w,j] using congrArg (ap (kernel.ι v)) hy
    let p := ap biprod.fst w
    have hp : ap biprod.inl p = w := by apply biprod_ext <;> simp [p, hsnd]
    have hp' : ap u p = 0 := by
      apply injective_ap s.f
      rw [map_zero, ← ap_comp,
        show u ≫ s.f = biprod.inl ≫ e by simp [e], ap_comp, hp]
      exact ap_kernel_ι e y
    obtain ⟨x, hx⟩ := (kernel_iff ..).mp hp'
    refine ⟨x, injective_ap (kernel.ι e) ?_⟩
    simpa [i,hx] using hp
  · intro z
    obtain ⟨w, hw, hz⟩ := solve 0 (ap (kernel.ι v) z) (by simp)
    obtain ⟨y, hy⟩ := (kernel_iff ..).mp hw
    exact ⟨y, injective_ap (kernel.ι v) (by simp [j,hy,hz])⟩

lemma pull_extension {X Y : C} {i : X ⟶ P} {j : X ⟶ Q} {f : P ⟶ Y} {g : Q ⟶ Y}
    (h : IsPullback i j f g) [Epi j] :
    Extension (kernel f) X Q := by
  obtain ⟨l, hl, he⟩ := h.exists_lift (kernel.ι f) 0 (by simp)
  refine ⟨l, j, he, (shortExact_mk_iff ..).mpr ⟨?_, ?_, surjective_ap _⟩⟩
  · intro x y e
    apply injective_ap (kernel.ι f)
    rw [← hl, ap_comp, ap_comp, e]
  · intro x hx
    have : ap f (ap i x) = 0 := by rw [← ap_comp, h.w, ap_comp, hx, map_zero]
    obtain ⟨y, hy⟩ := (kernel_iff ..).mp this
    refine ⟨y, h.el_ext ?_ ?_⟩
    · rw [← ap_comp, hl, hy]
    · rw [← ap_comp, he, hx]; simp

end EulerAux

variable {E : Type*} [Category* E] [Preadditive E] [HasBinaryBiproducts E] {M : Type*} [AddCommGroup M]
    (j : E ⥤ C) (w : E → M)

/-- Inputs needed for Euler calculation. -/
structure Euler : Prop where
  full : j.Full
  faithful : j.Faithful
  additive : j.Additive
  leftExact : PreservesFiniteLimits j
  projective (X : E) : Projective (j.obj X)
  generate (Y : C) : ∃ (X : E) (f : j.obj X ⟶ Y), Epi f
  iso {X Y} : (X ≅ Y) → w X = w Y
  add (X Y) : w (X ⊞ Y) = w X + w Y

namespace Euler

open EulerAux

variable {j w} (L : Euler j w)

/-- Weighted projectives from E. -/
def Free (_L : Euler j w) (X : C) (d : M) : Prop :=
  ∃ P : E, Nonempty (X ≅ j.obj P) ∧ w P = d

theorem free (P) : L.Free (j.obj P) (w P) := ⟨P, ⟨Iso.refl _⟩, rfl⟩

variable {L} {X Y : C} {a b : M}

theorem Free.projective (h : L.Free X a) : Projective X := by
  obtain ⟨P, ⟨i⟩, -⟩ := h
  exact Projective.of_iso i.symm (L.projective _)

theorem Free.unique (h : L.Free X a) (k : L.Free X b) : a = b := by
  have := L.full
  have := L.faithful
  obtain ⟨P, ⟨i⟩, rfl⟩ := h
  obtain ⟨Q, ⟨i'⟩, rfl⟩ := k
  exact L.iso (j.preimageIso (i.symm ≪≫ i'))

theorem Free.of_iso (h : L.Free X a) (e : Y ≅ X) : L.Free Y a := by
  obtain ⟨P, ⟨i⟩, rfl⟩ := h
  exact ⟨P, ⟨e ≪≫ i⟩, rfl⟩

attribute [local instance] preservesBinaryBiproduct_of_preservesBiproduct in
theorem Free.add (h : L.Free X a) (k : L.Free Y b) :
    L.Free (X ⊞ Y) (a + b) := by
  have := L.additive
  obtain ⟨P, ⟨i⟩, rfl⟩ := h
  obtain ⟨Q, ⟨i'⟩, rfl⟩ := k
  exact ⟨_, ⟨biprod.mapIso i i' ≪≫ (j.mapBiprod _ _).symm⟩, L.add ..⟩

variable (L)

open scoped ZeroObject

lemma zero_free [HasZeroObject E] : L.Free 0 0 := by
  have := L.additive
  have h : IsZero ((0:E) ⊞ 0) := by
    rw [IsZero.iff_id_eq_zero]
    ext
  refine ⟨0, ⟨(isZero_zero C).iso (j.map_isZero (isZero_zero E))⟩, ?_⟩
  apply add_left_cancel (a := w 0)
  rw [← L.add, add_zero]
  exact L.iso (h.iso (isZero_zero E))

/-- Euler sum via a free resolution of length n. -/
def Val : ℕ → C → M → Prop
  | 0 => L.Free
  | n+1 => fun X d =>
    ∃ (P : C) (p : P ⟶ X) (a b : M), Epi p ∧ L.Free P a ∧ Val n (kernel p) b ∧ d = a-b

variable {L}

theorem Free.val [HasZeroObject E] (h : L.Free X a) (n : ℕ) : L.Val n X a := by
  induction n generalizing X a with
  | zero => rwa [Val]
  | succ n ih =>
    rw [Val]
    exact ⟨_, 𝟙 X, _, 0, inferInstance, h, ih (L.zero_free.of_iso (kernel.ofMono _)), by simp⟩

variable {n : ℕ}

theorem horse {s : ShortComplex C} (hs : s.ShortExact)
    (h : L.Val n s.X₁ a) (k : L.Val n s.X₃ b) :
    L.Val n s.X₂ (a+b) := by
  induction n generalizing s a b with
  | zero =>
    rw [Val] at *
    have := k.projective
    exact (h.add k).of_iso hs.splittingOfProjective.isoBinaryBiproduct
  | succ n ih =>
    rw [Val] at h k ⊢
    obtain ⟨P, p, r, u, ep, fp, vp, rfl⟩ := h
    obtain ⟨Q, q, t, v, eq', fq, vq, rfl⟩ := k
    have := fq.projective
    obtain ⟨e, he, f, g, z, ex⟩ := horseshoe hs p q
    exact ⟨_, e, _, _, he, fp.add fq, ih ex vp vq, by abel⟩

variable [HasZeroObject E]

theorem unique (h : L.Val n X a) (k : L.Val n X b) : a = b := by
  induction n generalizing X a b with
  | zero => rw [Val] at h k; exact h.unique k
  | succ n ih =>
    rw [Val] at h k
    obtain ⟨P, p, r, u, ep, fp, vp, rfl⟩ := h
    obtain ⟨Q, q, t, v, eq', fq, vq, rfl⟩ := k
    obtain ⟨_, _, _, ex⟩ := pull_extension (IsPullback.of_hasPullback p q)
    obtain ⟨_, _, _, ex'⟩ := pull_extension (IsPullback.of_hasPullback p q).flip
    have e := ih (X := pullback p q) (horse ex vp (fq.val _)) (horse ex' vq (fp.val _))
    rw [sub_eq_sub_iff_add_eq_add, add_comm, ← e, add_comm]

variable (L) [HasKernels E]

omit [HasZeroObject E] in
theorem exists_val (X : C) : ∃ d, L.Val 2 X d := by
  have := L.full
  have := L.additive
  have := L.leftExact
  obtain ⟨P, p, ep⟩ := L.generate X
  obtain ⟨Q, q, eq'⟩ := L.generate (kernel p)
  obtain ⟨f, hf⟩ := j.map_surjective (q ≫ kernel.ι p)
  refine ⟨w P - (w Q - w (kernel f)), ?_⟩
  rw [Val]
  refine ⟨_, p, _, _, ep, L.free _, ?_, rfl⟩
  rw [Val]
  refine ⟨_, q, _, _, eq', L.free _, ?_, rfl⟩
  rw [Val]
  exact (L.free _).of_iso ((kernelCompMono _ (kernel.ι p)).symm ≪≫
    kernel.mapIso _ (j.map f) (Iso.refl _) (Iso.refl _) (by simp [hf]) ≪≫
    (PreservesKernel.iso j f).symm)

/-- Euler sum on the presented category, independent of presentation. -/
def value (X : C) : M := (L.exists_val X).choose

theorem value_obj (P : E) : L.value (j.obj P) = w P :=
  unique (L.exists_val _).choose_spec ((L.free P).val _)

theorem value_exact {s : ShortComplex C} (hs : s.ShortExact) :
    L.value s.X₂ = L.value s.X₁ + L.value s.X₃ :=
  unique (L.exists_val _).choose_spec
    (horse hs (L.exists_val _).choose_spec (L.exists_val _).choose_spec)

end Euler

end Envelope
end BSD.H.Bundles

end OAI.NumberTheory.BirchSwinnertonDyer
