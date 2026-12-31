module

public import OAI.NumberTheory.Langlands.AG.Grass.Lift

/-!
# Grassmannians of quotients
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.AG.Grass

open Algebra.Langlands
open CategoryTheory QC

variable {k : Type} [CommRing k] {X Y : Space k} {M N P : QC X}
variable {A : CommAlgCat.{0} k} {r : ℕ}

section

variable {f : M ⟶ N}

/-- Precomposition by a surjection embeds the smaller Grassmannian. -/
def pre (r : ℕ) (hf : Surjective f) : Grass N r ⟶ Grass M r :=
  lift (π N r) M (hasRank_Q N r) ((QC.pull _).map f ≫ q N r)
    ((hf.pull _).comp (surjective_q N r))

@[reassoc (attr := simp)]
lemma pre_π (hf : Surjective f) : pre r hf ≫ π M r = π N r := rfl

lemma kernel_pre_app (hf : Surjective f) (x : Grass N r A) :
    ((pre r hf).app x).pt.kernel = x.pt.kernel.comap (f.appL x.base) := by
  ext v
  change (q N r).app x (f.app x.base v) = 0 ↔ f.app x.base v ∈ x.pt.kernel
  rw [← ker_q]; rfl

/-- Identification of tautological quotients. -/
def preIso (r : ℕ) (hf : Surjective f) :
    (QC.pull (pre r hf)).obj (Q M r) ≅ Q N r :=
  liftIso ..

lemma preIso_hom (hf : Surjective f) :
    (QC.pull (pre r hf)).map (q M r) ≫ (preIso r hf).hom =
      (QC.pull (π N r)).map f ≫ q N r :=
  liftIso_hom ..
lemma lift_pre (hf : Surjective f) (a : Y ⟶ X) {R : QC Y} (hR : R.HasRank r)
    (p : (QC.pull a).obj N ⟶ R) (hp : Surjective p) :
    lift a N hR p hp ≫ pre r hf =
      lift a M hR ((QC.pull a).map f ≫ p) ((hf.pull a).comp hp) := by
  apply Space.hom_ext
  intro A y
  apply congrArg (Point.mk (a.app y))
  apply QuotientPoint.ext
  exact kernel_pre_app hf _

lemma pre_comp {g : N ⟶ P} (hf : Surjective f) (hg : Surjective g) :
    pre r (hf.comp hg) = pre r hg ≫ pre r hf :=
  (lift_pre hf (π P r) (hasRank_Q P r) _ ((hg.pull _).comp (surjective_q P r))).symm

lemma pre_id : pre r (Surjective.of_isIso (𝟙 M)) = 𝟙 _ :=
  lift_pull (𝟙 (Grass M r))

/-- Isomorphism induced by an isomorphism (covariant convention). -/
def congr (r : ℕ) (e : M ≅ N) : Grass M r ≅ Grass N r where
  hom := pre r (Surjective.of_isIso e.inv)
  inv := pre r (Surjective.of_isIso e.hom)
  hom_inv_id := by
    rw [← pre_comp, ← pre_id]
    congr 1
    exact e.hom_inv_id
  inv_hom_id := by
    rw [← pre_comp, ← pre_id]
    congr 1
    exact e.inv_hom_id

lemma pre_injective (hf : Surjective f) :
    Function.Injective ((pre r hf).app : Grass N r A → _) := by
  rintro ⟨x,s⟩ ⟨y,t⟩ h
  obtain rfl : x = y := congrArg Point.base h
  apply congrArg (Point.mk x)
  apply QuotientPoint.ext
  have aux (u : QuotientPoint A (N.obj x) r) :
      ∃ v : QuotientPoint A (M.obj x) r, (pre r hf).app ⟨x,u⟩ = ⟨x,v⟩ ∧
        v.kernel = u.kernel.comap (f.appL x) :=
    ⟨((pre r hf).app ⟨x,u⟩).pt, rfl, kernel_pre_app hf ⟨x,u⟩⟩
  obtain ⟨s',hs,ks⟩ := aux s
  obtain ⟨t',ht,kt⟩ := aux t
  rw [hs,ht] at h
  obtain rfl := eq_of_heq (Point.mk.inj h).2
  exact Submodule.comap_injective_of_surjective (show Function.Surjective (f.appL x) from hf x)
    (ks.symm.trans kt)

instance (hf : Surjective f) : Mono (pre r hf) :=
  ⟨fun _ _ eq => Space.hom_ext fun _ y =>
    pre_injective hf (congrArg (·.app y) eq)⟩

lemma mem_range_pre (hf : Surjective f) (x : Grass M r A) :
    x ∈ Set.range (pre r hf).app ↔ (f.appL x.base).ker ≤ x.pt.kernel := by
  constructor
  · rintro ⟨y,rfl⟩
    rw [kernel_pre_app]
    change (f.appL y.base).ker ≤ y.pt.kernel.comap (f.appL y.base)
    exact fun v (hv : f.appL y.base v = 0) =>
      Submodule.mem_comap.mpr (hv.symm ▸ zero_mem y.pt.kernel)
  · rw [← ker_q]
    intro h
    let p := descLinear (p := f.appL x.base) (hf _) ((q M r).appL x) h
    have e (v) : p (f.appL x.base v) = (q M r).appL x v :=
      descLinear_apply ..
    have sur : Function.Surjective p := fun z => by
      obtain ⟨v,hv⟩ := surjective_q M r x z
      exact ⟨_,(e v).trans hv⟩
    let y : Grass N r A := ⟨x.base,p.ker,
      (hasRank_Q M r x).equiv (p.quotKerEquivOfSurjective sur).symm⟩
    refine ⟨y, congrArg (Point.mk x.base) (QuotientPoint.ext ?_)⟩
    refine (kernel_pre_app hf y).trans ?_
    change p.ker.comap (f.appL x.base) = x.pt.kernel
    refine Eq.trans ?_ (ker_q x)
    ext v
    change p (f.appL x.base v) = 0 ↔ (q M r).appL x v = 0
    rw [e]

end
end OAI.NumberTheory.Langlands.AG.Grass
