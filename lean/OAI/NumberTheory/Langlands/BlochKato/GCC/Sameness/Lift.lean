module

public import OAI.NumberTheory.Langlands.BlochKato.GCC.Seed

/-!
# Projective lift by Tate splitting
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.GCC.Sameness


namespace Lift

variable {K A : Type} [Group K] [Group A]

def Compat {N : Subgroup K} (m : N →* A) (g : K) (a : A) :=
  ∀ x y : N, g * x = y * g → a * m x = m y * a

private theorem draft (N : Subgroup K) (m : N →* A)
    (hc : ∀ g : K, ∃ a, Compat m g a) :
    ∃ t : K → A, (∀ g, Compat m g (t g)) ∧
      ∀ g (x : N), t (g*x) = t g * m x := by
  choose b hb using hc
  let s (g : K) : K := (g : K ⧸ N).out
  have hs (g : K) : (s g : K ⧸ N) = (g : K ⧸ N) := Quotient.out_eq _
  let u g : N := ⟨(s g)⁻¹ * g, QuotientGroup.eq.mp (hs g)⟩
  let t g := b (s g) * m (u g)
  refine ⟨t, ?_, ?_⟩
  · intro g x y h
    let z := u g * x * (u g)⁻¹
    have hz : s g * z = y * s g := by
      change s g * ((s g)⁻¹ * g * x * ((s g)⁻¹ * g)⁻¹) = _
      simp [mul_assoc, show (x : K) = g⁻¹ * (y*g) by rw [← h, inv_mul_cancel_left]]
    dsimp [t]
    rw [mul_assoc, ← map_mul, show u g * x = z * u g by simp [z], map_mul,
      ← mul_assoc, hb _ z y hz, mul_assoc]

  · intro g x
    have h : s (g*x) = s g := by
      have he : (g : K ⧸ N) = ((g*x : K) : K ⧸ N) :=
        QuotientGroup.eq.mpr (by simp)
      exact congrArg Quotient.out he.symm
    have h' : u (g*x) = u g * x := Subtype.ext (by simp [u,h,mul_assoc])
    dsimp [t]
    rw [h,h',map_mul,mul_assoc]

private lemma turn (N : Subgroup K) [hn : N.Normal] (g : K) (x : N) :
    ∃ y : N, g*x = y*g :=
  ⟨⟨_, hn.conj_mem _ x.property g⟩, by simp⟩

private theorem multiplier
    (N : Subgroup K) [N.Normal] (m : N →* A)
    (s : Circle →* A)
    (hz : ∀ a : A, (∀ x : N, a * m x = m x * a) → a ∈ Set.range s)
    (hs : ∀ z a, s z * a = a * s z)
    (inj : Function.Injective s)
    (t : K → A) (ht : ∀ g, Compat m g (t g))
    (law : ∀ g (x : N), t (g*x) = t g * m x) :
    ∃ c : K → K → Circle,
      (∀ g h, t g * t h = t (g*h) * s (c g h)) ∧
      (∀ g h k, c g h * c (g*h) k = c h k * c g (h*k)) ∧
      ∀ g h (x y : N), c (g*x) (h*y) = c g h := by
  have ex (g h : K) : ∃ z, t g * t h = t (g*h) * s z := by
    suffices (t (g*h))⁻¹ * (t g * t h) ∈ Set.range s by
      obtain ⟨z,e⟩ := this
      exact ⟨z, by rw [e, mul_inv_cancel_left]⟩
    apply hz
    intro x
    obtain ⟨y, e⟩ := turn N h x
    obtain ⟨z, e'⟩ := turn N g y
    have e'' : g*h*x = z*(g*h) := by rw [mul_assoc,e,← mul_assoc,e',mul_assoc]

    apply mul_left_cancel (a := t (g*h))
    rw [← mul_assoc, mul_inv_cancel_left, mul_assoc, ht h x y e, ← mul_assoc,
      ht g y z e', mul_assoc, ← mul_assoc (t (g*h)), ht _ x z e'', mul_assoc,
      mul_inv_cancel_left]
  choose c hc using ex
  refine ⟨c, hc, ?_, ?_⟩
  · intro g h k
    apply inj
    have h0 := mul_assoc (t g) (t h) (t k)
    rw [hc g h, mul_assoc, hs, ← mul_assoc, hc (g*h) k, mul_assoc,
      hs _ (s (c g h)),
      hc h k, ← mul_assoc (t g), hc g (h*k), mul_assoc (t (g*(h*k))), hs _ (s (c h k)),
      mul_assoc g] at h0
    simpa using h0
  · intro g h x y
    obtain ⟨z,e⟩ := turn N h⁻¹ x
    have e' : h*z = x*h := by
      rw [← mul_right_cancel_iff (a := h⁻¹)]
      simp [mul_assoc, ← e]
    have e'' : g*x*(h*y) = g*h*(↑(z*y) : K) := by
      simp only [Subgroup.coe_mul]
      rw [← mul_assoc, mul_assoc g, ← e', ← mul_assoc g, mul_assoc]
    apply inj
    apply mul_left_cancel (a := t (g*x*(h*y)))
    rw [← hc, law, law, e'', law, map_mul, mul_assoc (t (g*h)), ← hs, ← mul_assoc (t (g*h)),
      ← hc]
    rw [mul_assoc, ← mul_assoc (m x), ← ht h z x e']
    simp [mul_assoc]

variable [TopologicalSpace K] [IsTopologicalGroup K]
    [TopologicalSpace A] [IsTopologicalGroup A]

private theorem continuity (N : Subgroup K) (hn : IsOpen (N : Set K)) (m : N →* A)
    (cm : Continuous m) (t : K → A)
    (law : ∀ g (x : N), t (g*x) = t g * m x) : Continuous t := by
  refine continuous_iff_continuousAt.mpr fun g => ?_
  let S := {x | g⁻¹ * x ∈ N}
  have h : IsOpen S := hn.preimage (continuous_const.mul continuous_id')
  suffices ContinuousOn t S from h.continuousOn_iff.mp this (by simp [S])
  rw [continuousOn_iff_continuous_domRestrict]
  let f (x : S) : N := ⟨_, x.property⟩
  have cf : Continuous f :=
    (continuous_const.mul continuous_subtype_val).subtype_mk _
  have he : S.domRestrict t = fun x => t g * m (f x) :=
    funext fun x => by rw [← law]; simp [f]
  rw [he]
  exact continuous_const.mul (cm.comp cf)

variable [CompactSpace K] {Γ : Type} [Group Γ] [TopologicalSpace Γ] [T2Space Γ]

variable {U : Type} [Group U] [TopologicalSpace U] [T2Space U]

private theorem descend
    (π : K →* U) (cp : Continuous π) (surj : Function.Surjective π)
    (N : Subgroup K) (hn : IsOpen (N : Set K)) (hker : π.ker ≤ N)
    (c : K → K → Circle)
    (coc : ∀ g h k, c g h * c (g*h) k = c h k * c g (h*k))
    (loc : ∀ g h (x y : N), c (g*x) (h*y) = c g h) :
    ∃ d : U → U → Circle, IsLocallyConstant (Function.uncurry d) ∧
      (∀ g h k, d g h * d (g*h) k = d h k * d g (h*k)) ∧
      (∀ g h, d (π g) (π h) = c g h) := by
  have hc (g h x y : K) (hx : g⁻¹*x ∈ N) (hy : h⁻¹*y ∈ N) : c x y = c g h := by
    simpa using loc g h ⟨_,hx⟩ ⟨_,hy⟩
  choose v hv using (fun x => surj x)
  let d x y := c (v x) (v y)
  have hd g h : d (π g) (π h) = c g h := by
    apply hc <;> apply hker <;> simp [hv]
  have loc' : IsLocallyConstant (Function.uncurry d) := by
    intro S
    have cq := cp.prodMap cp
    have hq := cq.isClosedMap.isQuotientMap cq (surj.prodMap surj)
    apply hq.isOpen_preimage.mp
    change IsOpen {p : K × K | d (π p.1) (π p.2) ∈ S}
    simp only [hd]
    rw [isOpen_iff_forall_mem_open]
    rintro ⟨g,h⟩ hm

    refine ⟨{x | g⁻¹*x ∈ N} ×ˢ {y | h⁻¹*y ∈ N}, ?_, ?_, by simp⟩
    · rintro ⟨x,y⟩ ⟨hx,hy⟩
      change c x y ∈ S
      rw [hc g h x y hx hy]
      exact hm
    exact (hn.preimage (continuous_const.mul continuous_id')).prod
      (hn.preimage (continuous_const.mul continuous_id'))
  have coc' (x y z : U) : d x y * d (x*y) z = d y z * d x (y*z) := by
    obtain ⟨g,rfl⟩ := surj x
    obtain ⟨h,rfl⟩ := surj y
    obtain ⟨k,rfl⟩ := surj z
    simp only [← map_mul, hd]
    exact coc g h k
  exact ⟨d, loc', coc', hd⟩

/-- Relative extension: a first extension m on N, equivariant up to
isomorphism and Schur. Extend over D in a homomorphic square, assuming
Tate splitting for the lower map. -/
theorem extendOver
    {S D : Type} [Group S] [Group D] [TopologicalSpace S] [TopologicalSpace D]
    (π : K →* U) (cp : Continuous π) (surj : Function.Surjective π)
    (N : Subgroup K) [N.Normal] (hn : IsOpen (N : Set K)) (hker : π.ker ≤ N)
    (m : N →* A) (cm : Continuous m)
    (compat : ∀ g : K, ∃ a, Compat m g a)
    (s : Circle →* A) (cs : Continuous s) (inj : Function.Injective s)
    (hs : ∀ z a, s z * a = a * s z)
    (hz : ∀ a : A, (∀ x : N, a * m x = m x * a) → a ∈ Set.range s)
    (i : S →* U)
    (split : ∀ c : U → U → Circle, IsLocallyConstant (Function.uncurry c) →
      (∀ g h k, c g h * c (g*h) k = c h k * c g (h*k)) →
      ∃ b : S → Circle, Continuous b ∧ ∀ g h, b g * b h = c (i g) (i h) * b (g*h))
    (j : D →* K) (cj : Continuous j) (f : D →* S) (cf : Continuous f)
    (comm : ∀ x, π (j x) = i (f x)) :
    ∃ M : D →* A, Continuous M ∧
      ∀ x, f x = 1 → ∀ y : N, j x = y → M x = m y := by
  obtain ⟨t,ht,law⟩ := draft N m compat
  obtain ⟨c,hc,coc,loc⟩ := multiplier N m s hz hs inj t ht law
  obtain ⟨d, ld, coc', hd⟩ := descend π cp surj N hn hker c coc loc
  obtain ⟨b,cb,hb⟩ := split d ld coc'
  let w (g : D) := s ((b (f g))⁻¹) * t (j g)
  have hw g h : w (g*h) = w g * w h := by
    dsimp only [w]
    symm
    rw [mul_assoc, ← mul_assoc (t (j g)), ← hs, mul_assoc _ (t (j g)), hc,
      ← hs (c (j g) (j h)), ← mul_assoc _ (s (c (j g) (j h))), ← mul_assoc,
      ← map_mul, ← map_mul, ← mul_assoc, ← mul_inv, hb, ← comm, ← comm, hd, mul_inv_rev,
      mul_assoc _ (c (j g) (j h))⁻¹]
    simp
  have w1 : w 1 = 1 := by simpa using hw 1 1
  exact ⟨⟨⟨w,w1⟩,hw⟩,
    show Continuous w from
      (cs.comp (cb.comp cf).inv).mul ((continuity N hn m cm t law).comp cj),
    fun x hx y hxy => by
      have e := law 1 y
      rw [one_mul] at e
      change w x = _
      simpa only [w, hxy, e, hx, map_one, ← mul_assoc] using
        (show w 1 * m y = m y by rw [w1, one_mul])⟩

/-- Lift a representation from kernel to whole group. Input a first
extension over an open normal subgroup, stable under conjugation and
with Schur centralizer. The output need only agree over the kernel. -/
theorem extend
    (tate : Tate Γ) (U : Subgroup Γ) (hu : IsOpen (U : Set Γ))
    (π : K →* U) (cp : Continuous π) (surj : Function.Surjective π)
    (N : Subgroup K) [N.Normal] (hn : IsOpen (N : Set K)) (hker : π.ker ≤ N)
    (m : N →* A) (cm : Continuous m)
    (compat : ∀ g : K, ∃ a, Compat m g a)
    (s : Circle →* A) (cs : Continuous s) (inj : Function.Injective s)
    (hs : ∀ z a, s z * a = a * s z)
    (hz : ∀ a : A, (∀ x : N, a * m x = m x * a) → a ∈ Set.range s) :
    ∃ M : K →* A, Continuous M ∧ ∀ x : N, π x = 1 → M x = m x := by
  obtain ⟨M,h,x⟩ := extendOver π cp surj N hn hker m cm compat s cs inj hs hz
    (.id U) (tate U hu) (.id K) continuous_id π cp (fun _ => rfl)
  exact ⟨M,h,fun a ha => x a ha a rfl⟩

end Lift

end OAI.NumberTheory.Langlands.BlochKato.GCC.Sameness
