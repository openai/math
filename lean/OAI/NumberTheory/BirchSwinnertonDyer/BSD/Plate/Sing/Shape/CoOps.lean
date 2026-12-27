module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Co

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing

/-! Pullbacks, products, coefficients on cochains modulo locally zero.
General shapes. -/

open Topology Filter
namespace Shape

variable {X Y Z : Type} {n : ℕ}
variable {S : Shape X} {T : Shape Y} {U : Shape Z} {f : X → Y} {g : Y → Z}
variable {M N L : Type} [AddCommGroup M] [AddCommGroup N] [AddCommGroup L]
variable {R R' : Type} [CommRing R] [CommRing R']
variable [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

def cPull (hf : S.CMap T f) (M : Type) [AddCommGroup M] : (T.co M).Hom (S.co M) :=
  (T.cq M).desc ((S.cq M).comp (rPull hf.map M)) (T.cq_surjective M)
    (fun _ e => cq_eq_zero.mpr fun _ => (cq_eq_zero.mp e _).pull hf)

@[simp] theorem cPull_cq (hf : S.CMap T f) (a : T.raw M) :
    cPull hf M (cq T M a) = cq S M (rPull hf.map M a) := by simp [cPull]

def cCoeff (S : Shape X) (u : M →+ N) : (S.co M).Hom (S.co N) :=
  (S.cq M).desc ((S.cq N).comp (S.rCoeff u)) (S.cq_surjective M)
    (fun _ e => cq_eq_zero.mpr fun _ => (cq_eq_zero.mp e _).coeff u)

@[simp] theorem cCoeff_cq (u : M →+ N) (a : S.raw M) :
    cCoeff S u (cq S M a) = cq S N (rCoeff S u a) := by simp [cCoeff]

def cCnst (S : Shape X) (M : Type) [AddCommGroup M] : M →+ S.co M :=
  (S.cq M).toAddMonoidHom.comp (S.rCnst M)

@[simp] theorem cq_rCnst (S : Shape X) (m : M) :
    cq S M (rCnst S M m) = cCnst S M m := rfl

def cCupWith (S : Shape X) (p : M →+ N →+ L) :
    DG.Pair (S.co M) (S.co N) (S.co L) :=
  ((S.rCupWith p).post (S.cq L)).desc
    (S.cq M) (S.cq N) (S.cq_surjective M) (S.cq_surjective N)
    (fun _ _ e => cq_eq_zero.mpr fun _ => (cq_eq_zero.mp e _).cupWith_left p _)
    (fun _ _ e => cq_eq_zero.mpr fun _ => (cq_eq_zero.mp e _).cupWith_right p _)

@[simp] theorem cCupWith_cq (p : M →+ N →+ L) (a : S.raw M) (b : S.raw N) :
    cCupWith S p (cq S M a) (cq S N b) = cq S L (rCupWith S p a b) := by simp [cCupWith]

/-! Functoriality, products, constants. -/

@[simp] theorem cPull_id (S : Shape X) (M : Type) [AddCommGroup M] :
    cPull .id M = (S.co M).id := by
  ext a
  induction a using co_induction
  simp [rPull_id]

theorem cPull_cPull (hf : S.CMap T f) (hg : T.CMap U g) (a : U.co M) :
    cPull hf M (cPull hg M a) = cPull (hg.comp hf) M a := by
  induction a using co_induction
  simp [rPull_rPull]

theorem cPull_comp (hg : T.CMap U g) (hf : S.CMap T f) (M : Type) [AddCommGroup M] :
    cPull (hg.comp hf) M = (cPull hf M).comp (cPull hg M) :=
  DFunLike.ext _ _ fun _ => (cPull_cPull hf hg _).symm

theorem cPull_congr {f' : X → Y} (hf : S.CMap T f) (hf' : S.CMap T f')
    (M : Type) [AddCommGroup M] (e : ∀ x, f x = f' x) :
    cPull hf M = cPull hf' M := by cases funext e; rfl

theorem cPull_linear (hf : S.CMap T f) (M R : Type) [AddCommGroup M] [CommRing R] [Module R M] :
    (cPull hf M).Linear R := by
  intro r a
  induction a using co_induction
  rw [← cq_smul,cPull_cq,cPull_cq,(rPull_linear hf.map M R).map_smul,cq_smul]
  rfl

@[simp] theorem cCoeff_id (S : Shape X) (M : Type) [AddCommGroup M] :
    cCoeff S (.id M) = (S.co M).id := by
  ext a
  induction a using co_induction
  simp [rCoeff_id]

theorem cCoeff_cCoeff (u : N →+ L) (v : M →+ N) (a : S.co M) :
    cCoeff S u (cCoeff S v a) = cCoeff S (u.comp v) a := by
  induction a using co_induction
  simp [rCoeff_rCoeff]

@[simp] theorem cCoeff_zero (S : Shape X) :
    cCoeff S (0 : M →+ N) = 0 := by
  ext a
  induction a using co_induction
  simp [rCoeff_zero]

theorem cCoeff_add (S : Shape X) (u v : M →+ N) :
    cCoeff S (u+v) = cCoeff S u + cCoeff S v := by
  ext a
  induction a using co_induction
  simp [rCoeff_add]

theorem cCoeff_scale [Module R M] (r : R) (a : S.co M) :
    cCoeff S (AddMonoidHom.smul r) a = r • a := by
  induction a using co_induction
  rw [cCoeff_cq,rCoeff_scale,cq_smul]

theorem cCoeff_semilinear [Module R M] [Module R' N] (S : Shape X) (u : M →+ N) (σ : R →+* R')
    (h : ∀ (r : R) x, u (r • x) = σ r • u x) :
    (cCoeff S u).Semilinear σ := by
  intro r a
  induction a using co_induction
  rw [← cq_smul,cCoeff_cq,cCoeff_cq,(rCoeff_semilinear S u σ h).map_smul,cq_smul]

theorem cCoeff_linear (S : Shape X) (u : M →+ N) (R : Type) [CommRing R]
    [Module R M] [Module R N] (h : ∀ (r : R) x, u (r • x) = r • u x) :
    (cCoeff S u).Linear R :=
  cCoeff_semilinear S u _ h

theorem cPull_cCoeff (hf : S.CMap T f) (u : M →+ N) (a : T.co M) :
    cPull hf N (cCoeff T u a) = cCoeff S u (cPull hf M a) := by
  induction a using co_induction
  simp [rPull_rCoeff]

@[simp] theorem cPull_cCnst (hf : S.CMap T f) (m : M) :
    cPull hf M (cCnst T M m) = cCnst S M m := by
  rw [← cq_rCnst,cPull_cq,rPull_rCnst,cq_rCnst]

@[simp] theorem cCoeff_cCnst (S : Shape X) (u : M →+ N) (m : M) :
    cCoeff S u (cCnst S M m) = cCnst S N (u m) := by
  rw [← cq_rCnst,cCoeff_cq,rCoeff_rCnst,cq_rCnst]

@[simp] theorem deg_cCnst (S : Shape X) (m : M) :
    (S.co M).Deg 0 (cCnst S M m) :=
  (S.cq M).deg₀ (deg_rCnst S m)

@[simp] theorem cycle_cCnst (S : Shape X) (m : M) :
    (S.co M).Cycle (cCnst S M m) :=
  (S.cq M).cycle (cycle_rCnst S m)

theorem cPull_cCupWith (hf : S.CMap T f) (p : M →+ N →+ L) (a : T.co M) (b : T.co N) :
    cPull hf L (cCupWith T p a b) = cCupWith S p (cPull hf M a) (cPull hf N b) := by
  induction a using co_induction
  induction b using co_induction
  simp [rPull_rCupWith]

theorem cCupWith_cCnst_left (p : M →+ N →+ L) (m : M) (b : S.co N) :
    cCupWith S p (cCnst S M m) b = cCoeff S (p m) b := by
  induction b using co_induction
  rw [← cq_rCnst]
  simp [rCupWith_rCnst_left, -cq_rCnst]

theorem cCupWith_cCnst_right (p : M →+ N →+ L) (a : S.co M) (t : N) :
    cCupWith S p a (cCnst S N t) = cCoeff S (p.flip t) a := by
  induction a using co_induction
  rw [← cq_rCnst]
  simp [rCupWith_rCnst_right, -cq_rCnst]

variable {M' N' L' : Type} [AddCommGroup M'] [AddCommGroup N'] [AddCommGroup L']

theorem cCoeff_cCupWith (p : M →+ N →+ L) (p' : M' →+ N' →+ L')
    (u : M →+ M') (v : N →+ N') (w : L →+ L')
    (h : ∀ a b, w (p a b) = p' (u a) (v b))
    (a : S.co M) (b : S.co N) :
    cCoeff S w (cCupWith S p a b) =
      cCupWith S p' (cCoeff S u a) (cCoeff S v b) := by
  induction a using co_induction
  induction b using co_induction
  simp [rCoeff_rCupWith p p' u v w h]

theorem cCupWith_assoc (p : M →+ N →+ M') (r : M' →+ L →+ L')
    (s : N →+ L →+ N') (t : M →+ N' →+ L')
    (h : ∀ a b c, r (p a b) c = t a (s b c))
    (a : S.co M) (b : S.co N) (c : S.co L) :
    cCupWith S r (cCupWith S p a b) c = cCupWith S t a (cCupWith S s b c) := by
  induction a using co_induction
  induction b using co_induction
  induction c using co_induction
  simp [rCupWith_assoc p r s t h]

/-! Derived identities. -/

theorem cCnst_smul [Module R M] (S : Shape X) (r : R) (m : M) :
    cCnst S M (r • m) = r • cCnst S M m := by
  rw [← cCoeff_scale, cCoeff_cCnst]; rfl

theorem cCupWith_cCnst (S : Shape X) (p : M →+ N →+ L) (m : M) (t : N) :
    cCupWith S p (cCnst S M m) (cCnst S N t) = cCnst S L (p m t) := by
  rw [cCupWith_cCnst_left,cCoeff_cCnst]

theorem cCupWith_bilinear (S : Shape X) (p : M →+ N →+ L) (R : Type) [CommRing R]
    [Module R M] [Module R N] [Module R L]
    (hl : ∀ (r : R) a b, p (r • a) b = r • p a b)
    (hr : ∀ (r : R) a b, p a (r • b) = r • p a b) :
    (cCupWith S p).Bilinear R := by
  constructor
  · intro r a b
    rw [← cCoeff_scale, ← cCoeff_scale _ (cCupWith _ _ _ _),
        cCoeff_cCupWith p p (.smul r) (.id N) _ (fun _ _ => (hl r ..).symm),
        cCoeff_id, DG.id_apply]
  · intro r a b
    rw [← cCoeff_scale, ← cCoeff_scale _ (cCupWith _ _ _ _),
        cCoeff_cCupWith p p (.id M) (.smul r) _ (fun _ _ => (hr r ..).symm),
        cCoeff_id, DG.id_apply]

theorem cPull_surjective (hf : S.CMap T f) (M : Type) [AddCommGroup M]
    (hi : Function.Injective f) :
    Function.Surjective (cPull hf M) := by
  intro a
  obtain ⟨b,rfl⟩ := S.cq_surjective M a
  obtain ⟨c,rfl⟩ := rPull_surjective hf.map M hi b
  exact ⟨_,cPull_cq hf c⟩

/-! Locality. -/

variable {x : X}

theorem cZeroNear.pull (hf : S.CMap T f) {a : T.co M} (ha : cZeroNear (f x) a) :
    cZeroNear x (cPull hf M a) := by
  obtain ⟨_,rfl,h⟩ := ha
  rw [cPull_cq,cZeroNear_cq]
  exact h.pull hf

theorem cZeroNear.coeff {a : S.co M} (ha : cZeroNear x a) (u : M →+ N) :
    cZeroNear x (cCoeff S u a) := by
  obtain ⟨_,rfl,h⟩ := ha
  rw [cCoeff_cq,cZeroNear_cq]
  exact h.coeff u

theorem cZeroNear.cupWith_left {a : S.co M} (ha : cZeroNear x a)
    (p : M →+ N →+ L) (b) :
    cZeroNear x (cCupWith S p a b) := by
  obtain ⟨_,rfl,h⟩ := ha
  induction b using co_induction
  rw [cCupWith_cq,cZeroNear_cq]
  exact h.cupWith_left p _

theorem cZeroNear.cupWith_right {a : S.co M} (ha : cZeroNear x a)
    (p : N →+ M →+ L) (b) :
    cZeroNear x (cCupWith S p b a) := by
  obtain ⟨_,rfl,h⟩ := ha
  induction b using co_induction
  rw [cCupWith_cq,cZeroNear_cq]
  exact h.cupWith_right p _

theorem cZeroNear_cPull_sub {f' : X → Y} (hf : S.CMap T f) (hf' : S.CMap T f')
    (h : f =ᶠ[𝓝 x] f') (a : T.co M) :
    cZeroNear x (cPull hf M a - cPull hf' M a) := by
  induction a using co_induction
  rw [cPull_cq,cPull_cq,← map_sub,cZeroNear_cq]
  refine ⟨_,h,rZeroOn_iff.mpr fun n c hc => ?_⟩
  have e : c.map hf.map = c.map hf'.map := Cube.ext fun t => hc (Set.mem_range_self t)
  simp [e]

/-- Local lifting criterion on cubes. -/
def CubeLiftAt (hf : S.CMap T f) (x : X) : Prop :=
  ∀ v ∈ 𝓝 x, ∃ w ∈ 𝓝 (f x), ∀ n (c : T.Cube n), Set.range c ⊆ w →
    ∃ b : S.Cube n, Set.range b ⊆ v ∧ b.map hf.map = c

theorem cZeroNear_cPull (hf : S.CMap T f) (h : CubeLiftAt hf x) {a : T.co M} :
    cZeroNear x (cPull hf M a) ↔ cZeroNear (f x) a := by
  refine ⟨?_,fun e => e.pull hf⟩
  induction a using co_induction
  rw [cPull_cq,cZeroNear_cq,cZeroNear_cq]
  rintro ⟨v,hv,k⟩
  obtain ⟨w,hw,l⟩ := h v hv
  refine ⟨w,hw,rZeroOn_iff.mpr fun n c hc => ?_⟩
  obtain ⟨b,hb,rfl⟩ := l n c hc
  simpa using k.gen b hb

theorem Reflects.cubeLiftAt (hf : S.CMap T f) (h : S.Reflects T f)
    (hv : ∀ v ∈ 𝓝 x, f '' v ∈ 𝓝 (f x)) : CubeLiftAt hf x := by
  intro v hx
  refine ⟨f '' v, hv v hx, fun n c hc => ?_⟩
  choose b hb e using fun t => hc (Set.mem_range_self t)
  have he : f ∘ b = c := funext e
  refine ⟨⟨b, h (he.symm ▸ c.good)⟩, ?_, Cube.ext e⟩
  rintro _ ⟨t,rfl⟩
  exact hb t

theorem cPull_eq_zero (hf : S.CMap T f) (h : ∀ x, CubeLiftAt hf x) {a : T.co M} :
    cPull hf M a = 0 ↔ ∀ x, cZeroNear (f x) a := by
  rw [← forall_cZeroNear]
  exact forall_congr' fun x => cZeroNear_cPull hf (h x)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Shape
