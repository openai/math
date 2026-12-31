module

public import OAI.NumberTheory.Langlands.AG.Orbit.Probe
public import OAI.NumberTheory.Langlands.AG.Groupoid

/-!
# A fork of weak K-groups
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

namespace Orbit

open Space

variable {k : Type} [Field k] {B : Space k} {G : GD B}

variable {S T X Y Z : Nest G}
variable {s : Set S.space.Pt} {t : Set T.space.Pt}
variable {u : Set X.space.Pt} {v : Set Y.space.Pt}

abbrev K (X : Nest G) (u : Set X.space.Pt) := WK u X.gd.steps

structure Fits (f : X ⟶ Y) (u : Set X.space.Pt) (v : Set Y.space.Pt) : Prop where
  eq : ptMap f.obj ⁻¹' v = u

variable {f : S ⟶ X} {g : S ⟶ Y} {a : X ⟶ T} {b : Y ⟶ T}

lemma Fits.mem (h : Fits f s u) (x) : ptMap f.obj x ∈ u ↔ x ∈ s :=
  Set.ext_iff.mp h.eq x

lemma Fits.trans (hf : Fits f s u) (ha : Fits a u t) : Fits (f ≫ a) s t :=
  ⟨Set.ext fun x => by rw [Set.mem_preimage, Nest.comp_obj, ptMap_comp, ha.mem, hf.mem]⟩

lemma Fits.of_trans (h : Fits (f ≫ a) s t) (ha : Fits a u t) : Fits f s u :=
  ⟨Set.ext fun x => by rw [Set.mem_preimage, ← ha.mem, ← ptMap_comp, ← Nest.comp_obj, h.mem]⟩

lemma fits_id (u : Set X.space.Pt) : Fits (𝟙 X) u u :=
  ⟨Set.ext fun x => by simp⟩

abbrev Fits.wk (h : Fits f s u) : K X u →ₗ[ℚ] K S s := WK.pullG f.map h.eq.subset

lemma Fits.k_triangle {c : S ⟶ T} (hf : Fits f s u) (ha : Fits a u t) (hc : Fits c s t)
    (e : f ≫ a = c) (x) : hf.wk (ha.wk x) = hc.wk x := by
  subst c
  exact (WK.pullG_trans f.map a.map _ _ _ _).symm

lemma Fits.k_square (hf : Fits f s u) (ha : Fits a u t) (hg : Fits g s v) (hb : Fits b v t)
    (e : f ≫ a = g ≫ b) (x) : hf.wk (ha.wk x) = hg.wk (hb.wk x) := by
  rw [hf.k_triangle ha (hg.trans hb) e, hg.k_triangle hb (hg.trans hb) rfl]

lemma Fits.k_split {a : X ⟶ S} (hf : Fits f s u) (ha : Fits a u s)
    (e : f ≫ a = 𝟙 S) (x) : hf.wk (ha.wk x) = x :=
  (hf.k_triangle ha (fits_id _) e x).trans (WK.pullG_refl _ _)

/-- The injectivity and lifting parts of Čech exactness. -/
structure Equalizes {M N R : Type*} (p : M → N) (a b : N → R) : Prop where
  injective : Function.Injective p
  lift (y : N) : a y = b y → ∃ x, p x = y

lemma Equalizes.iso {M N R M' N' R' : Type*}
    {p : M → N} {a b : N → R} {p' : M' → N'} {a' b' : N' → R'}
    (m : M ≃ M') (n : N ≃ N') (r : R ≃ R')
    (ep : ∀ x, n (p x) = p' (m x))
    (ea : ∀ x, r (a x) = a' (n x)) (eb : ∀ x, r (b x) = b' (n x)) :
    Equalizes p a b ↔ Equalizes p' a' b' := by
  constructor
  · intro h
    constructor
    · intro x y e
      obtain ⟨x, rfl⟩ := m.surjective x
      obtain ⟨y, rfl⟩ := m.surjective y
      exact congrArg _ (h.injective (n.injective (by rw [ep, ep, e])))
    · intro y e
      obtain ⟨y, rfl⟩ := n.surjective y
      obtain ⟨x, rfl⟩ := h.lift y (r.injective (by rw [ea, eb, e]))
      exact ⟨_, (ep x).symm⟩
  · intro h
    constructor
    · intro x y e
      exact m.injective (h.injective (by rw [← ep, ← ep, e]))
    · intro y e
      obtain ⟨x', d⟩ := h.lift (n y) (by rw [← ea, ← eb, e])
      obtain ⟨x, rfl⟩ := m.surjective x'
      exact ⟨x, n.injective (by rw [ep, d])⟩

namespace Probe

variable (P : Probe G)

abbrev shade (X : Nest G) (u : Set X.space.Pt) := ptMap (P.proj X).obj ⁻¹' u

lemma fits (X : Nest G) (u) : Fits (P.proj X) (P.shade X u) u := ⟨rfl⟩

lemma fits_map (h : Fits f s u) : Fits (P.map f) (P.shade S s) (P.shade X u) :=
  Fits.of_trans (by rw [P.map_proj]; exact (P.fits ..).trans h) (P.fits ..)

lemma left (X : Nest G) (u) :
    Fits (P.first X) (P.shade _ (P.shade X u)) (P.shade X u) := P.fits ..

lemma right (X : Nest G) (u) :
    Fits (P.second X) (P.shade _ (P.shade X u)) (P.shade X u) :=
  P.fits_map (P.fits ..)

abbrev ExactK (X : Nest G) (u) :=
  Equalizes (P.fits X u).wk (P.left X u).wk (P.right X u).wk

lemma exactK_of_probe (b : X ⟶ P.self) (u) : P.ExactK X u := by
  let h := P.fits X u
  let c := P.pair b (𝟙 X)
  have e : c ≫ P.proj X = 𝟙 X := rfl
  have i : Fits c u (P.shade X u) := Fits.of_trans (by rw [e]; exact fits_id _) h
  constructor
  · exact Function.LeftInverse.injective (i.k_split h e)
  · intro y d
    have j := P.fits_map i
    have q : P.map c ≫ P.second X = 𝟙 _ :=
      P.ext (by simp [second]) (by rw [Category.assoc, ← P.face, first, P.map_proj_assoc, e]; simp)
    refine ⟨i.wk y, ?_⟩
    rw [← j.k_square (P.left X u) h i (P.map_proj c), d, j.k_split (P.right X u) q]

end Probe
end Orbit
end OAI.NumberTheory.Langlands.AG
