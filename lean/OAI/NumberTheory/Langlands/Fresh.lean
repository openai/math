module

public import OAI.NumberTheory.Langlands.Change
public import OAI.NumberTheory.Langlands.PerfModuleExtension
public import OAI.NumberTheory.Langlands.IsBCExact
public import OAI.NumberTheory.Langlands.IsBC.Ker

/-!
# Base change without Tor in degree one
-/

@[expose] public section

noncomputable section



namespace OAI.NumberTheory.Langlands

open Function LinearMap

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
variable {L M N P : Type} [AddCommGroup L] [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]
  [Module R L] [Module R M] [Module R N] [Module R P]
variable {i : L →ₗ[R] M} {q : M →ₗ[R] N}

variable (φ : R →+* S)

namespace Change

def hom (i : L →ₗ[R] M) : Change φ L →ₗ[S] Change φ M :=
  (isBC_toChange _ _).lift ((toChange _ _).comp i)

@[simp] lemma hom_toChange (i : L →ₗ[R] M) (x : L) :
    hom φ i (toChange _ _ x) = toChange _ _ (i x) :=
  (isBC_toChange _ _).lift_apply _ x

lemma commute {h : L →ₗ[R] N} (e : ∀ x, q (i x) = h x) (x) :
    hom φ q (hom φ i x) = hom φ h x :=
  DFunLike.congr_fun (show (hom φ q).comp (hom φ i) = hom φ h from
    (isBC_toChange _ _).ext fun _ => by simp [e]) x

lemma left (s : LeftSplit i) : LeftSplit (hom φ i) := by
  obtain ⟨q,h⟩ := s
  have e : (hom φ q).comp (hom φ i) = LinearMap.id :=
    (isBC_toChange _ _).ext fun _ => by simp [h]
  exact ⟨_,DFunLike.ext_iff.mp e⟩

lemma surj (h : Surjective q) : Surjective (hom φ q) :=
  (isBC_toChange _ _).surjective_of_square (hom_toChange _ _) h

lemma right (h : Exact i q) (s : Surjective q) :
    Exact (hom φ i) (hom φ q) :=
  (isBC_toChange _ _).preserves_exact (isBC_toChange _ _) (isBC_toChange _ _)
    (fun _ => (hom_toChange ..).symm) (fun _ => (hom_toChange ..).symm) h (.inr s)

lemma comp_zero (e : ∀ x, q (i x) = 0) (x) : hom φ q (hom φ i x) = 0 :=
  DFunLike.congr_fun (show (hom φ q).comp (hom φ i) = 0 from
    (isBC_toChange _ _).ext fun _ => by simp [e]) x

variable {φ}
variable {L' M' : Type} [AddCommGroup L'] [AddCommGroup M'] [Module S L'] [Module S M']
  {a : L →ₛₗ[φ] L'} {b : M →ₛₗ[φ] M'} {j : L' →ₗ[S] M'}

lemma lift_natural (e : ∀ x, j (a x) = b (i x)) (x) :
    j ((isBC_toChange _ _).lift a x) =
      (isBC_toChange _ _).lift b (hom φ i x) :=
  DFunLike.congr_fun (show j.comp _ = LinearMap.comp _ _ from
    (isBC_toChange _ _).ext fun _ => by simp [e]) x

lemma injective_iff (ha : IsBC a) (hb : IsBC b) (e : ∀ x, j (a x) = b (i x)) :
    Injective (hom φ i) ↔ Injective j := by
  constructor
  · intro h x y g
    obtain ⟨_,rfl⟩ := ((isBC_toChange _ _).bijective_lift ha).2 x
    obtain ⟨_,rfl⟩ := ((isBC_toChange _ _).bijective_lift ha).2 y
    rw [lift_natural e,lift_natural e] at g
    exact congrArg _ (h (((isBC_toChange _ _).bijective_lift hb).1 g))
  · intro h x y g
    exact ((isBC_toChange _ _).bijective_lift ha).1
      (h (by rw [lift_natural e,lift_natural e,g]))

end Change

open Change

/-- Base change preserves short exact sequences ending in N. -/
def Fresh (N : Type) [AddCommGroup N] [Module R N] : Prop :=
  ∀ ⦃L M : Type⦄ [AddCommGroup L] [AddCommGroup M] [Module R L] [Module R M]
    {i : L →ₗ[R] M} {q : M →ₗ[R] N}, ShortSeq i q → Injective (Change.hom φ i)

namespace Fresh

lemma proj (h : FiniteProjective R N) : Fresh φ N :=
  have := h.projective
  fun _ _ _ _ _ _ _ _ s => (left _ s.leftSplit).injective

lemma flat (h : φ.Flat) : Fresh φ N :=
  fun _ _ _ _ _ _ _ _ s => (isBC_toChange _ _).injective_of_flat (isBC_toChange _ _)
    (fun _ => (hom_toChange ..).symm) h s.inj

variable {φ}

lemma equiv {N' : Type} [AddCommGroup N'] [Module R N'] (h : Fresh φ N)
    (e : N ≃ₗ[R] N') : Fresh φ N' := by
  intro _ _ _ _ _ _ i q s
  refine h (q := e.symm.toLinearMap.comp q) ⟨s.inj, fun x => ?_,e.symm.surjective.comp s.surj⟩
  simpa using s.exact x

lemma seq (h : Fresh φ N) (s : ShortSeq i q) : ShortSeq (hom φ i) (hom φ q) :=
  ⟨h s,right _ s.exact s.surj,surj _ s.surj⟩

variable {F : Type} [AddCommGroup F] [Module R F]
  {j : P →ₗ[R] F} {p : F →ₗ[R] N}

lemma test (t : ShortSeq j p) [Module.Projective R F]
    (hj : Injective (hom φ j)) : Fresh φ N := by
  intro L M _ _ _ _ i q s
  let H := ker (p.coprod (-q))
  have mem (x) : x ∈ H ↔ p x.1 = q x.2 := by
    simp [H, ← sub_eq_add_neg, sub_eq_zero]
  let a := (j.prod (0 : P →ₗ[R] M)).codRestrict H (fun x =>
    (mem _).mpr (((t.exact _).mpr ⟨x,rfl⟩).trans (map_zero q).symm))
  let b := ((0 : L →ₗ[R] F).prod i).codRestrict H (fun x =>
    (mem _).mpr ((map_zero p).trans ((s.exact _).mpr ⟨x,rfl⟩).symm))
  let u := (fst ..).comp H.subtype
  let v := (snd ..).comp H.subtype
  have g (x : H) : p (u x) = q (v x) := (mem _).mp x.prop
  have av : Exact a v := by
    intro x
    constructor
    · intro e
      obtain ⟨y,h⟩ := (t.exact (u x)).mp (by rw [g,e,map_zero])
      exact ⟨y,Subtype.ext (Prod.ext h e.symm)⟩
    · rintro ⟨_,rfl⟩; rfl
  have sv : Surjective v := by
    intro x
    obtain ⟨y,e⟩ := t.surj (q x)
    exact ⟨⟨(y,x),(mem _).mpr e⟩,rfl⟩
  have bu : ShortSeq b u := by
    refine ⟨fun _ _ e => s.inj (congrArg v e),?_,?_⟩
    · intro x
      constructor
      · intro e
        obtain ⟨y,h⟩ := (s.exact (v x)).mp (by rw [← g,e,map_zero])
        exact ⟨y,Subtype.ext (Prod.ext e.symm h)⟩
      · rintro ⟨_,rfl⟩; rfl
    · intro x
      obtain ⟨y,e⟩ := s.surj (p x)
      exact ⟨⟨(x,y),(mem _).mpr e.symm⟩,rfl⟩
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain ⟨y,e⟩ := (right φ av sv (hom φ b x)).mp
    ((commute φ (i := b) (q := v) (h := i) (fun _ => rfl) x).trans hx)
  have hy : y = 0 := hj (by
    rw [map_zero, ← commute φ (i := a) (q := u) (fun _ => rfl),e]
    exact comp_zero φ (i := b) (q := u) (fun _ => rfl) _)
  exact (left φ bu.leftSplit).injective (by rw [← e,hy,map_zero,map_zero])

variable {L' M' N' : Type} [AddCommGroup L'] [AddCommGroup M'] [AddCommGroup N']
  [Module S L'] [Module S M'] [Module S N']
  {i' : L' →ₗ[S] M'} {q' : M' →ₗ[S] N'}
  {a : L →ₛₗ[φ] L'} {b : M →ₛₗ[φ] M'} {c : N →ₛₗ[φ] N'}

lemma injective (h : Fresh φ N) (s : ShortSeq i q) (ha : IsBC a) (hb : IsBC b)
    (e : ∀ x, i' (a x) = b (i x)) : Injective i' :=
  (Change.injective_iff ha hb e).mp (h s)

/-- Base change of kernels along a fresh map. -/
lemma ker (h : Fresh φ N) (s : ShortSeq i q) (t : ShortSeq i' q')
    (hb : IsBC b) (hc : IsBC c) (e : ∀ x, i' (a x) = b (i x))
    (g : ∀ x, q' (b x) = c (q x)) : IsBC a := by
  refine (isBC_toChange φ L).iff_bijective_lift.mpr ⟨?_,?_⟩
  · intro x y f
    apply h s
    apply ((isBC_toChange _ _).bijective_lift hb).1
    rw [← lift_natural e, ← lift_natural e, f]
  · intro x
    obtain ⟨y,hy⟩ := ((isBC_toChange _ _).bijective_lift hb).2 (i' x)
    obtain ⟨z,rfl⟩ := ((h.seq s).exact y).mp (((isBC_toChange _ _).bijective_lift hc).1 (by
      rw [← lift_natural g, hy,map_zero]
      exact (t.exact _).mpr ⟨x,rfl⟩))
    exact ⟨z,t.inj (by rw [lift_natural e,hy])⟩

lemma one (h : Fresh φ N) (hn : PerfLength R 1 N) (hc : IsBC c) :
    PerfLength S 1 N' := by
  obtain ⟨_,_,_,_,_,_,_,_,s,l,m⟩ := PerfLength.one_iff.mp hn
  refine PerfLength.congr ?_ ((isBC_toChange _ _).compare hc)
  exact PerfLength.one_iff.mpr ⟨_,_,_,_,_,_,_,_, h.seq s, l.baseChange (isBC_toChange ..),
    m.baseChange (isBC_toChange ..)⟩

lemma comp {ψ : S →+* T} (h : Fresh φ N) (hc : IsBC c) (g : Fresh ψ N') :
    Fresh (ψ.comp φ) N := by
  have g : Fresh ψ (Change φ N) := g.equiv (hc.compare (isBC_toChange _ _))
  intro _ _ _ _ _ _ i q s
  have : RingHomCompTriple φ ψ (ψ.comp φ) := ⟨rfl⟩
  refine (Change.injective_iff
    ((isBC_toChange ψ _).comp (isBC_toChange φ _))
    ((isBC_toChange ψ _).comp (isBC_toChange φ _)) ?_).mpr (g (h.seq s))
  simp

lemma dual (m : FiniteProjective R M) (x : M)
    (h : ∀ l : M →ₗ[R] R, l x = 0) : x = 0 := by
  cases m
  obtain ⟨n,p,hp⟩ := Module.Finite.exists_fin' R M
  obtain ⟨a,e⟩ := Module.projective_lifting_property p LinearMap.id hp
  have u : a x = 0 := by
    ext i
    exact h ((LinearMap.proj i).comp a)
  simpa [u] using (DFunLike.congr_fun e x).symm

/-- For pd-1 modules, detect freshness by a jointly injective family. -/
lemma detect (hn : PerfLength R 1 N)
    (d : ∀ x : S, (∀ (T : Type) [CommRing T] (ψ : S →+* T),
      Fresh (ψ.comp φ) N → ψ x = 0) → x = 0) : Fresh φ N := by
  obtain ⟨_,_,_,_,_,_,j,_,s,l,f⟩ := PerfLength.one_iff.mp hn
  have := f.projective
  apply test s
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  apply dual (l.baseChange (isBC_toChange _ _))
  intro a
  apply d
  intro T _ ψ g
  have : RingHomCompTriple φ ψ (ψ.comp φ) := ⟨rfl⟩
  have h : Injective (hom ψ (hom φ j)) :=
    g.injective s
      ((isBC_toChange ψ _).comp (isBC_toChange φ _))
      ((isBC_toChange ψ _).comp (isBC_toChange φ _)) (by simp)
  have e : toChange ψ _ x = 0 := h (by rw [hom_toChange,hx,map_zero,map_zero])
  exact ((isBC_toChange ψ _).lift_apply (ψ.toSemilinearMap.comp a) x).symm.trans
    (by rw [e,map_zero])

end Fresh
end OAI.NumberTheory.Langlands
