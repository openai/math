module

public import OAI.NumberTheory.Transcendence.MixedTate.AV.CoverageFpqc
public import OAI.NumberTheory.Transcendence.MixedTate.AV.Limits
public import Mathlib.CategoryTheory.Limits.Shapes.Kernels

/-!
# Kernels in AGp

A kernel is characterized on points (`AGp.IsKernel`).
Use `CategoryTheory.Limits.kernel f` as preferred kernel.
`isKernel_ι f` : the point criterion holds for `kernel.ι f`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits _root_.AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.AGp

variable {S T : Scheme.{0}} {K G H : AGp S}

/-- Kernel, via points. -/
abbrev IsKernel (i : K ⟶ G) (f : G ⟶ H) : Prop :=
  FF.LeftExact i f

variable {i : K ⟶ G} {f : G ⟶ H}

lemma IsKernel.comp (h : IsKernel i f) : i ≫ f = 0 :=
  Hom.ext fun s x => (h.exact s _).mpr ⟨x,rfl⟩

lemma IsKernel.mono (h : IsKernel i f) : Mono i := mono_of_pt_injective i h.inj

lemma IsKernel.isPullback (h : IsKernel i f) :
    IsPullback i (0 : K ⟶ trivialGp S) f 0 := by
  refine PtPullback.isPullback ⟨by rw [comp_zero, h.comp], fun e _ => h.inj _ e, ?_⟩
  intro R _ s x y w
  obtain ⟨z,hz⟩ := (h.exact _ x).mp w
  exact ⟨z, hz, Subsingleton.elim ..⟩

lemma IsKernel.pb (h : IsKernel i f) :
    IsPullback i.alg.hom K.alg.π f.alg.hom H.zeroHom.hom := by
  suffices IsPullback i.alg K.alg.toBase f.alg H.zeroHom from SFT.isPullback_hom this
  have e₁ : (0 : K ⟶ trivialGp S).alg = K.alg.toBase := (SFT.isTerminal S).hom_ext _ _
  have e₂ : (0 : trivialGp S ⟶ H).alg = H.zeroHom := by rw [zero_alg]; exact Category.id_comp _
  exact e₁ ▸ e₂ ▸ isPullback_alg h.isPullback

def IsKernel.lift {A : AGp S} (h : IsKernel i f) (x : A ⟶ G) (w : x ≫ f = 0) : A ⟶ K :=
  h.isPullback.lift x 0 (w.trans comp_zero.symm)

@[reassoc (attr := simp)]
lemma IsKernel.lift_ι {A : AGp S} (h : IsKernel i f) (x : A ⟶ G) (w : x ≫ f = 0) :
    h.lift x w ≫ i = x :=
  h.isPullback.lift_fst ..

lemma isKernel_ι (f : G ⟶ H) : IsKernel (kernel.ι f) f where
  inj s := pt_injective _ s
  exact s x := by
    constructor
    · have pb : IsPullback (kernel.ι f) (0 : kernel f ⟶ trivialGp S) f 0 := by
        refine .mk' (by rw [comp_zero, kernel.condition]) ?_ ?_
        · intro _ _ _ e _; exact (cancel_mono (kernel.ι f)).mp e
        · intro T a b w
          rw [comp_zero] at w
          exact ⟨kernel.lift f a w, kernel.lift_ι .., Subsingleton.elim ..⟩
      intro e
      obtain ⟨z,hz,-⟩ := (ptPullback pb).surj x 0 e
      exact ⟨z,hz⟩
    · rintro ⟨y,rfl⟩
      exact congr_pt (kernel.condition f) y

lemma closed_zeroHom (H : AGp S) : IsClosedImmersion H.zeroHom.hom := by
  have : IsClosedImmersion (H.zeroHom.hom ≫ H.alg.π) := by
    rw [H.zeroHom.over]
    change IsClosedImmersion (𝟙 S)
    infer_instance
  exact .of_comp _ H.alg.π

lemma IsKernel.closed (h : IsKernel i f) : IsClosedImmersion i.alg.hom :=
  MorphismProperty.of_isPullback h.pb.flip (closed_zeroHom H)

lemma IsKernel.iso {L : AGp S} {j : L ⟶ G} (h : IsKernel i f) (k : IsKernel j f) :
    ∃ e : K ≅ L, e.hom ≫ j = i := by
  have := h.mono
  have := k.mono
  exact ⟨⟨k.lift i h.comp, h.lift j k.comp,
    by rw [← cancel_mono i]; simp,
    by rw [← cancel_mono j]; simp⟩, k.lift_ι _ h.comp⟩

section Cart

variable {K' G' H' : AGp T} {u : T ⟶ S} {a : Cart u K' K}
  {b : Cart u G' G} {c : Cart u H' H} {i' : K' ⟶ G'} {f' : G' ⟶ H'}

lemma IsKernel.of_cart (h : IsKernel i f)
    (e : a.Comm b i' i) (j : b.Comm c f' f) : IsKernel i' f' where
  inj t x y w := (a.pt rfl).injective (h.inj _ (by rw [← e.pt, ← e.pt, w]))
  exact t x := by
    rw [← (c.pt rfl).injective.eq_iff, j.pt, map_zero, h.exact]
    constructor
    · rintro ⟨y,hy⟩
      obtain ⟨z,rfl⟩ := (a.pt (s := t) rfl).surjective y
      exact ⟨z,(b.pt rfl).injective ((e.pt ..).trans hy)⟩
    · rintro ⟨y,rfl⟩
      exact ⟨_,(e.pt ..).symm⟩

lemma IsKernel.cart (h : IsKernel i f) (h' : IsKernel i' f') (j : b.Comm c f' f) :
    ∃ a : Cart u K' K, a.Comm b i' i := by
  have hw := (K.cart u).comm_liftMap b i
  obtain ⟨e,he⟩ := h'.iso (h.of_cart hw j)
  refine ⟨((Cart.ofIso e).comp (K.cart u)).cast (Category.id_comp _), Cart.comm_of_pt ?_⟩
  intro R _ t x
  rw [Cart.cast_pt, Cart.comp_pt _ _ (t := t) (by simp) rfl, Cart.ofIso_pt, ← hw.pt]
  exact congrArg _ (congr_pt he x).symm

end Cart
end OAI.NumberTheory.Transcendence.AGp
