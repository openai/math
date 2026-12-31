module

public import OAI.NumberTheory.Langlands.AEB.Defs

/-! Lemmata on simplicity and intertwiners, internal to the HC dictionary proof. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.AEB

set_option autoImplicit false

variable {I E E' E'' : Type}
  [AddCommGroup E] [Module ℂ E] [AddCommGroup E'] [Module ℂ E']
  [AddCommGroup E''] [Module ℂ E'']
variable {a : I → E → E} {b : I → E' → E'} {c : I → E'' → E''}
  {W : Submodule ℂ E} {V : Submodule ℂ E'} {U : Submodule ℂ E''}

/-! ### Intertwining -/

def Stable.op (s : Stable a W) (i : I) (x : W) : W := ⟨a i x.val, s i x.property⟩

lemma Respects.comm {f : W → V} (h : Respects a b f)
    (s : Stable a W) (t : Stable b V) (i : I) (x : W) :
    f (s.op i x) = t.op i (f x) :=
  Subtype.ext (h i x (s.op i x) rfl).symm

lemma Respects.symm {e : W ≃ₗ[ℂ] V} (h : Respects a b e) (s : Stable a W) :
    Respects b a e.symm := by
  intro i x y hxy
  obtain ⟨x, rfl⟩ := e.surjective x
  have : y = e (s.op i x) := Subtype.ext (hxy.symm.trans (h i x _ rfl))
  rw [this, e.symm_apply_apply, e.symm_apply_apply]
  rfl

lemma Iso.symm (h : Iso a b W V) (s : Stable a W) : Iso b a V W :=
  let ⟨_, he⟩ := h; ⟨_, he.symm s⟩

lemma Iso.trans (h : Iso a b W V) (k : Iso b c V U) : Iso a c W U :=
  let ⟨e, he⟩ := h
  let ⟨f, hf⟩ := k
  ⟨e.trans f, fun i x y h => hf i _ _ (he i x y h)⟩

lemma Iso.map {T : E →ₗ[ℂ] E'} (inj : Function.Injective T)
    (h : ∀ i x, x ∈ W → T (a i x) = b i (T x)) : Iso a b W (W.map T) :=
  ⟨W.equivMapOfInjective T inj, fun i x _ e => (h i _ x.property).symm.trans (congrArg T e)⟩

/-! ### Simplicity -/

lemma nonzero {x : E} (hx : x ∈ W) (hne : x ≠ 0) : W ≠ ⊥ := by rintro rfl; exact hne hx

namespace Simple

variable (g : Simple a W)
include g

lemma nontrivial : Nontrivial W :=
  Submodule.nontrivial_iff_ne_bot.mpr g.ne

lemma eq {W' : Submodule ℂ E} (g' : Simple a W')
    {x : E} (hx : x ∈ W) (hx' : x ∈ W') (hne : x ≠ 0) : W = W' :=
  have s : Stable a (W ⊓ W') := fun i _ h => ⟨g.stable i h.1, g'.stable i h.2⟩
  have n := nonzero (W := W ⊓ W') ⟨hx, hx'⟩ hne
  (g.eq_of inf_le_left s n).symm.trans (g'.eq_of inf_le_right s n)

lemma top {S : Submodule ℂ W} (s : Stable g.stable.op S) (hne : S ≠ ⊥) :
    S = ⊤ := by
  have : S.map W.subtype = W := by
    obtain ⟨x, hx, hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    apply g.eq_of
    · rintro _ ⟨y, _, rfl⟩
      exact y.property
    · rintro i _ ⟨y, hy, rfl⟩
      exact ⟨_, s i hy, rfl⟩
    · exact nonzero (x := x.val) ⟨x, hx, rfl⟩ (fun h => hn (Subtype.ext h))
  refine top_unique fun x _ => ?_
  obtain ⟨y, hy, he⟩ := this.symm.le x.property
  exact (Subtype.ext he : y = x) ▸ hy

lemma bijective (t : Simple b V) (hz : ∀ i, b i 0 = 0) {T : W →ₗ[ℂ] V}
    (h : Respects a b T) (hne : T ≠ 0) : Function.Bijective T := by
  constructor
  · rw [← LinearMap.ker_eq_bot]
    by_contra hk
    apply hne
    rw [← LinearMap.ker_eq_top]
    refine g.top (fun i x (hx : T x = 0) => ?_) hk
    rw [LinearMap.mem_ker, h.comm g.stable t.stable, hx]
    exact Subtype.ext (hz i)
  · rw [← LinearMap.range_eq_top]
    refine t.top ?_ (mt LinearMap.range_eq_bot.mp hne)
    rintro i _ ⟨x, rfl⟩
    exact ⟨_, h.comm g.stable t.stable i x⟩

lemma iso (h : Iso a b W V) : Simple b V := by
  obtain ⟨e, he⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · intro i y hy
    obtain ⟨x, hx⟩ := e.surjective ⟨y, hy⟩
    have h : b i (e x).val ∈ V := by rw [he i x (g.stable.op i x) rfl]; exact (e _).property
    rwa [hx] at h
  · have := g.nontrivial
    exact Submodule.nontrivial_iff_ne_bot.mp (e.injective.nontrivial)
  · intro S hs s hne
    let M := (S.comap V.subtype).comap e.toLinearMap
    have f : M = ⊤ := by
      apply g.top
      · intro i x (hx : (e x).val ∈ S)
        change (e (g.stable.op i x)).val ∈ S
        exact (he i x (g.stable.op i x) rfl) ▸ s i hx
      · obtain ⟨y, hy, hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
        obtain ⟨x, hx⟩ := e.surjective ⟨y, hs hy⟩
        have : (e x).val ∈ S := by rwa [hx]
        refine nonzero (x := x) this ?_
        rintro rfl
        rw [map_zero] at hx
        exact hn (congrArg Subtype.val hx.symm)
    refine hs.antisymm fun y hy => ?_
    obtain ⟨x, hx⟩ := e.surjective ⟨y, hy⟩
    have : (e x).val ∈ S := show x ∈ M from f.ge trivial
    rwa [hx] at this

end Simple

/-! ### Affine shifts (for twisting) -/

def shift (a : I → E → E) (p q : I → ℂ) (i : I) (x : E) : E :=
  p i • a i x + q i • x

lemma Simple.shift (g : Simple a W) {p : I → ℂ} (hn : ∀ i, p i ≠ 0) (q : I → ℂ) :
    Simple (shift a p q) W where
  stable i _ hx := W.add_mem (W.smul_mem _ (g.stable i hx)) (W.smul_mem _ hx)
  ne := g.ne
  eq_of {S} le st := g.eq_of le fun i x hx => by
    have := S.sub_mem (st i hx) (S.smul_mem (q i) hx)
    rw [AEB.shift, add_sub_cancel_right] at this
    simpa only [inv_smul_smul₀ (hn i)] using S.smul_mem (p i)⁻¹ this

lemma Iso.shift (h : Iso a b W V) (s : Stable a W) (p q : I → ℂ) :
    Iso (shift a p q) (shift b p q) W V := by
  obtain ⟨e, he⟩ := h
  refine ⟨e, fun i x y hxy => ?_⟩
  have : y = p i • s.op i x + q i • x := Subtype.ext hxy.symm
  rw [this, map_add, map_smul, map_smul, AEB.shift, he i x (s.op i x) rfl]
  rfl

end OAI.NumberTheory.Langlands.AEB
