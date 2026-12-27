module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Normal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Rep
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.LisseGalois
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.LandGalois

/-!
# Discrete coinvariants
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon

open CategoryTheory

namespace Passage

open Function

section Additive

variable {G H M N : Type} [Group G] [Group H] [AddCommGroup M] [AddCommGroup N]

/-- Relations for the quotient by the kernel action. -/
def relations (r : G →* H) (a : G →* AddMonoid.End M) : AddSubgroup M :=
  AddSubgroup.closure {y | ∃ σ : G, r σ = 1 ∧ ∃ x, a σ x - x = y}

/-- The possibly implicit kernel-coinvariant quotient. -/
structure Projects (r : G →* H) (a : G →* AddMonoid.End M)
    (b : H →* AddMonoid.End N) (u : M →+ N) : Prop where
  equiv : ∀ σ x, u (a σ x) = b (r σ) (u x)
  onto : Surjective u
  rel : u.ker ≤ relations r a

variable [TopologicalSpace G] [CompactSpace G] [TopologicalSpace H] [T2Space H]

private theorem of_universal {r : G →* H} {a : G →* AddMonoid.End M}
    {b : H →* AddMonoid.End N} {u : M →+ N}
    (rc : Continuous r) (rs : Surjective r)
    (lc : ∀ x, IsLocallyConstant (fun σ => a σ x))
    (hu : ∀ σ x, u (a σ x) = b (r σ) (u x))
    (desc : ∀ (Q : Type) [AddCommGroup Q] (c : H →* AddMonoid.End Q),
      (∀ x, IsLocallyConstant (fun τ => c τ x)) →
      ∀ v : M →+ Q, (∀ σ x, v (a σ x) = c (r σ) (v x)) →
        ∃ w : N →+ Q, (∀ τ y, w (b τ y) = c τ (w y)) ∧ ∀ x, w (u x) = v x)
    (uniq : ∀ w : N →+ N, (∀ τ y, w (b τ y) = b τ (w y)) →
      (∀ x, w (u x) = u x) → ∀ y, w y = y) :
    Projects r a b u := by
  let R := relations r a
  let Q := M ⧸ R
  let v : M →+ Q := QuotientAddGroup.mk' R
  have vs : Surjective v := QuotientAddGroup.mk'_surjective _
  have action σ τ x : a (σ*τ) x = a σ (a τ x) := by rw [map_mul]; rfl
  have stable (σ : G) : R ≤ R.comap (a σ) := by
    apply (AddSubgroup.closure_le _).mpr
    rintro _ ⟨g,hg,x,rfl⟩
    change a σ _ ∈ R
    rw [map_sub]
    refine AddSubgroup.subset_closure ⟨σ * g * σ⁻¹, by simp [hg], a σ x, ?_⟩
    congr 1
    rw [← action, inv_mul_cancel_right, map_mul]
    rfl
  have rs' := rs
  choose s hs using rs'
  let c' (τ : H) : Q →+ Q := QuotientAddGroup.map R R (a (s τ)) (stable _)
  have hv σ x : v (a σ x) = c' (r σ) (v x) := by
    change v _ = v (a (s (r σ)) x)
    rw [← sub_eq_zero, ← map_sub]
    refine (QuotientAddGroup.eq_zero_iff _).mpr ?_
    refine AddSubgroup.subset_closure ⟨σ * (s (r σ))⁻¹, by simp [hs], a (s (r σ)) x, ?_⟩
    rw [← action, inv_mul_cancel_right]
  let c : H →* AddMonoid.End Q := {
    toFun := c'
    map_one' := AddMonoidHom.ext <| by
      intro y
      obtain ⟨x,rfl⟩ := vs y
      simpa using! (hv 1 x).symm
    map_mul' := by
      intro τ τ'
      obtain ⟨σ,rfl⟩ := rs τ
      obtain ⟨σ',rfl⟩ := rs τ'
      apply AddMonoidHom.ext
      intro y
      obtain ⟨x,rfl⟩ := vs y
      change _ = c' (r σ) (c' (r σ') (v x))
      rw [← map_mul, ← hv, ← hv, ← hv, map_mul]
      rfl
  }
  have loc y : IsLocallyConstant (fun τ => c τ y) := by
    have q := rc.isClosedMap.isQuotientMap rc rs
    obtain ⟨x,rfl⟩ := vs y
    have k : IsLocallyConstant (fun σ => c' (r σ) (v x)) := by
      simp only [← hv]
      exact (lc x).comp v
    intro S
    rw [q.eq_coinduced]
    exact k S
  obtain ⟨w,he,hw⟩ := desc Q c loc v hv
  have relU : R ≤ u.ker := by
    apply (AddSubgroup.closure_le _).mpr
    rintro _ ⟨σ,hσ,x,rfl⟩
    change u _ = 0
    rw [map_sub, hu, hσ, map_one]; exact sub_self _
  let g := QuotientAddGroup.lift R u relU
  have eg τ y : g (c τ y) = b τ (g y) := by
    obtain ⟨x,rfl⟩ := vs y
    obtain ⟨σ,rfl⟩ := rs τ
    change g (c' _ _) = _
    rw [← hv]
    exact hu _ _
  have gw := uniq (g.comp w)
    (fun τ y => (congrArg g (he τ y)).trans (eg τ (w y)))
    (fun x => by rw [AddMonoidHom.comp_apply, hw]; rfl)
  refine ⟨hu, fun y => ?_, fun x h => ?_⟩
  · obtain ⟨x,hx⟩ := vs (w y)
    exact ⟨x, (congrArg g hx).trans (gw y)⟩
  · apply (QuotientAddGroup.eq_zero_iff _).mp
    exact (hw x).symm.trans (by rw [show u x = 0 from h,map_zero])

end Additive

open Box Plate BSDSpec.Moon

private def single {A B : DG} (a : A.Single 0) (b : B.Single 0)
    (u : A →+ B) : A.iHom B :=
  DG.iHom.ofDeg (k := 0) u (by
    intro i x dx
    by_cases e : i = 0
    · rw [e]; exact b _
    · rw [a.vanishes e dx, map_zero]
      exact DG.deg_zero ..)

variable {X : Land} {k K : Type} [Field k] [Countable k] [Field K] [Countable K]
  {η : spec k ⟶ X} {f : X ⟶ spec K}
  {A : Box X} {B : Box (spec K)}

/-- The sheaf-level universal property at the generic point
is an actual coinvariant quotient. -/
theorem discrete (n : NormalGeneric η.scm)
    (j : AlgebraicClosure K →+* AlgebraicClosure k)
    (hj : j.comp (algebraMap _ _) = (algebraMap _ _).comp (η ≫ f).ring)
    (r : Gabs k →* Gabs K) (hr : ∀ σ x, σ (j x) = j (r σ x))
    (rc : Continuous r) (rs : Surjective r)
    (s : Pin k)
    (a : A.RawSingle 0) (b : B.RawSingle 0)
    (u : A.raw (pull f B))
    (h : ∀ D : Box (spec K), D.RawSingle 0 →
      Bijective (fun v : B.raw D => (rp f v).comp u)) :
    Projects r ((pull η A).galEnd s) (B.galEnd (s.map (η ≫ f) j hj))
      (u (η s.pt)).val := by
  let x := η s.pt
  let t := s.map (η ≫ f) j hj
  have pullGal (D : Box (spec K)) σ :
      (pull η (pull f D)).gal s σ = D.gal t (r σ) :=
    D.gal_pull (η ≫ f) j hj s _ σ (hr σ)
  have := compact_galois k (AlgebraicClosure k)
  have : T2Space (Gabs K) := krullTopology_t2
  refine of_universal rc rs ((pull η A).gal_lc s) ?_ ?_ ?_
  · intro σ z
    change u x _ = B.gal t _ _
    rw [← pullGal]
    exact ((rp η u).fly (s.jet s σ) z).symm
  · intro Q inst c lc v hv
    obtain ⟨D,d,e,he⟩ := field_rep t c lc
    let z : A.homAt (pull f D) x :=
      single (a x) (d t.pt) (e.symm.toAddMonoidHom.comp v)
    have ez y : e (z y) = v y := e.apply_symm_apply _
    obtain ⟨g,hg⟩ := normal_full' n s (D.lives_field.pull f) z (by
      intro σ y
      apply e.injective
      erw [pullGal, he, ez, ez]
      exact (hv σ y).symm)
    obtain ⟨w,rfl⟩ := (h D d).surjective g
    refine ⟨e.toAddMonoidHom.comp (w t.pt).val, ?_, ?_⟩
    · intro τ y
      change e (w t.pt (B.gal t _ _)) = c τ (e _)
      rw [← he]
      exact congrArg e (w.fly (t.jet t τ) y).symm
    · intro y
      exact (congrArg e (DFunLike.congr_fun hg y)).trans (ez y)
  · intro w hw hu y
    let z : B.homAt B t.pt := single (b _) (b _) w
    obtain ⟨g,hg⟩ := field_full t z (fun σ y => (hw σ y).symm)
    have : g = rid B := by
      apply (h B b).injective
      apply (normal_focus n s.pt).detects (B.lives_field.pull f)
      apply DFunLike.ext _ _
      intro m
      exact (DFunLike.congr_fun hg _).trans (hu m)
    subst g
    exact (DFunLike.congr_fun hg y).symm

end Passage

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon
