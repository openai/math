module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.LeadingCoefficient.Score
import OAI.NumberTheory.Transcendence.PeriodRelations.PoitouTate.FiniteGroups
import OAI.NumberTheory.Transcendence.Geo.Cx.Cart
import OAI.NumberTheory.Transcendence.Geo.Cx.ModCone

/-!
# Reading twisted lengths on geometric cohomology

Noncanonical set-theoretic bijections suffice.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Index

open Function OAI.NumberTheory.Transcendence Cx Sel

private lemma fiber_set {X Y : Cx} (f : X ⟶ₖ Y) {i j : ℤ} (h : i+1=j) :
    Nonempty ((fiber f).H j ≃ (Y.H i ⧸ (f.H i).range) × (f.H j).ker) := by
  have les := fiber.les f
  refine ⟨(OAI.NumberTheory.Transcendence.PeriodRelations.PoitouTate.exactEquiv (les.left h)).trans (Equiv.prodCongr ?_ ?_)⟩
  · rw [← show (fiber.δ f h).ker = (f.H i).range from SetLike.ext (les.right h)]
    exact (QuotientAddGroup.quotientKerEquivRange _).symm.toEquiv
  · exact Equiv.subtypeEquivRight (fun x => (les.mid j x).symm)

private lemma run_set (F : Frame) (ℓ m k : ℕ) {i j : ℤ} (h : i+1=j) :
    Nonempty ((runCx F ℓ m k).H j ≃
      ((T F (ℓ^k)).H i ⧸ (twist F (ℓ^k) (probe ℓ m) i).range) ×
        (twist F (ℓ^k) (probe ℓ m) j).ker) := by
  let t := Hom.id _ - probe ℓ m • F.Φ
  let l := (ℓ^k) • Hom.id F.geo
  have sq : t.comp l = l.comp t := by simp [l, Hom.comp_nsmul, Hom.nsmul_comp]
  let g := Hom.id _ - probe ℓ m • TΦ F (ℓ^k)
  let e : (runCx F ℓ m k).H j ≃ (fiber g).H j :=
    ((fiber.qiso_swap sq).equiv j).toEquiv
  have gh r : g.H r = twist F (ℓ^k) (probe ℓ m) r := by
    rw [Hom.sub_H,Hom.nsmul_H,Hom.id_H]; rfl
  rw [← gh, ← gh]
  exact (fiber_set g h).map e.trans

variable {F : Frame} {ℓ m k : ℕ}

/-- Interface to a different geometric model (shifted by one). -/
lemma run_shift {S : Cx} {φ : S ⟶ₖ S}
    (eq : ∀ i, ∃ e : (T F (ℓ^k)).H i ≃+ S.H (i-1),
      ∀ x, e ((TΦ F (ℓ^k)).H i x) = φ.H (i-1) (e x)) (j : ℤ) :
    Nonempty ((runCx F ℓ m k).H j ≃ (fiber (Hom.id _ - probe ℓ m • φ)).H (j-1)) := by
  choose e he using eq
  have comm i x : (e i) (twist F (ℓ^k) (probe ℓ m) i x) =
      (Hom.id _ - probe ℓ m • φ).H (i-1) (e i x) := by
    simp [Hom.nsmul_H,twist,he]
  obtain ⟨a⟩ := run_set F ℓ m k (sub_add_cancel j 1)
  obtain ⟨b⟩ := fiber_set (Hom.id _ - probe ℓ m • φ) (sub_add_cancel (j-1) 1)
  refine ⟨a.trans ((Equiv.prodCongr (QuotientAddGroup.congr _ _ (e _) ?_).toEquiv
    ((e _).toEquiv.subtypeEquiv ?_)).trans b.symm)⟩
  · ext
    constructor
    · rintro ⟨_,⟨x,rfl⟩,rfl⟩
      exact ⟨_, (comm _ x).symm⟩
    · rintro ⟨y,rfl⟩
      obtain ⟨x,rfl⟩ := (e _).surjective y
      exact ⟨_,⟨x,rfl⟩,comm _ x⟩
  · intro x
    simp [-Hom.sub_H, ← comm]

private lemma tame_profile (m : ℕ) [Fact ℓ.Prime] (t : Tame F ℓ) (hk : 0 < k) :
    Profile ℓ (runCx F ℓ m k) ∧
    net ℓ (runCx F ℓ m k) = len ℓ (twist F (ℓ^k) (probe ℓ m) 1).ker -
      len ℓ (twist F (ℓ^k) (probe ℓ m) 2).ker := by
  have := t.fin k hk
  let g := twist F (ℓ^k) (probe ℓ m)
  have lenH {i j} (h : i+1=j) :
      len ℓ ((runCx F ℓ m k).H j) = len ℓ (g i).ker + len ℓ (g j).ker := by
    obtain ⟨e⟩ := run_set F ℓ m k h
    rw [len_congr ℓ e, len_prod]
    congr 1
    exact add_right_cancel ((len_subgroup ℓ (g i).range).symm.trans (len_ker_add_range ℓ (g i)))
  have zero j (h : j=0 ∨ j=4) : Subsingleton ((runCx F ℓ m k).H j) := by
    have := t.outside k hk j (by omega) (by omega)
    have := t.outside k hk (j-1) (by omega) (by omega)
    obtain ⟨e⟩ := run_set F ℓ m k (sub_add_cancel j 1)
    have : Subsingleton (_ ⧸ (g (j-1)).range) :=
      (QuotientAddGroup.mk'_surjective _).subsingleton
    exact e.injective.subsingleton
  have := t.outside k hk 0 (by decide) (by decide)
  have := t.outside k hk 3 (by decide) (by decide)
  have one := lenH (show 0+1=1 from rfl)
  have three := lenH (show 2+1=3 from rfl)
  rw [len_subsingleton _ (g 0).ker,zero_add] at one
  rw [len_subsingleton _ (g 3).ker,add_zero] at three
  refine ⟨⟨fun i => ?_,zero _ (.inl rfl),zero _ (.inr rfl),?_⟩,?_⟩
  · obtain ⟨e⟩ := run_set F ℓ m k (sub_add_cancel i 1)
    exact Finite.of_injective _ e.injective
  · rw [one,three,lenH (show 1+1=2 from rfl)]
  · rw [net,one,three]

lemma tame_score [Fact ℓ.Prime] {w : ℤ}
    (t : Tame F ℓ) (hm : 0 < m) (p : pass F ℓ m w) : Score F ℓ m w where
  profile _ hk _ := (tame_profile m t hk).1
  value := (tame_profile m t (pow_pos hm _)).2.trans p

end OAI.AlgebraicGeometry.FunctionFieldBSD.Index
