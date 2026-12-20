module
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Diag.Induction
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Cut.Defs
import OAI.NumberTheory.BSD.RADCOM.Pencil.Koszul
import OAI.NumberTheory.BSD.RADCOM.Pencil.MapAdd

/-! Check naturality and stability on the axes of a grid. -/

public section

namespace OAI.NumberTheory.BSD.RADCOM.Pen

open Sheet HMat

variable {T : Tower} [T.Laws] {C : Sheet} [C.Linear KB] {F G : Pen T C}
variable {S : Finset ℕ} {D : Set (HMat ℕ)} (hg : Grid S D)

include hg

/-- Check naturality on positive single-coordinate steps. Assumes D is diagonal. -/
theorem Grid.homOn {a : HMat ℕ → C.Arr} (hd : ∀ ⦃u⦄, u ∈ D → u.Diagonal)
    (hf : F.Act) (hfl : F.Linear) (hF : D ⊆ F.dom)
    (hk : G.Act) (hkl : G.Linear) (hG : D ⊆ G.dom)
    (ha : ∀ ⦃u⦄, u ∈ D → a u :ₒ F.obj u ⟶ G.obj u)
    (axis : ∀ ⦃u i⦄ ⦃q : ℚ⦄ ⦃s⦄, u ∈ D → i ∈ S → 0 < q →
      s ∈ T.H (q • diagId {i}) → G.map u (u + q • diagId {i}) s ⊚ a u =
        a (u + q • diagId {i}) ⊚ F.map u (u + q • diagId {i}) s) :
    F.HomOn G a D where
  on hu := ha hu
  natural hu hv hs := by
    refine hg.induction_sections
      (fun u v s => G.map u v s ⊚ a u = a v ⊚ F.map u v s)
      ?_ ?_ axis ?_ ?_ hu hv ((hd hv).sub (hd hu)) hs
    · intro u v hu hv
      rw [hf.map_zero (hF hu) (hF hv), hk.map_zero (hG hu) (hG hv),
        Arr.zero_comp, Arr.comp_zero, (ha hu).src, (ha hv).tgt]
    · intro u hu x
      rw [hfl.map_sca (hF hu), hkl.map_sca (hG hu),
        Arr.sca_comp _ (ha hu).tgt, Arr.comp_sca _ (ha hu).src]
    · intro u v s t hu hv hs ht h1 h2
      rwₒ [hf.map_add (hF hu) (hF hv) hs ht, hk.map_add (hG hu) (hG hv) hs ht,
        Arr.add_comp, Arr.comp_add, h1, h2]
    · intro u v w s t hu hv hw hs ht h1 h2
      rw [← hf.map_comp (hF hu) (hF hv) (hF hw) hs ht, ← hk.map_comp (hG hu) (hG hv) (hG hw) hs ht,
        Arr.comp_assoc, h1, ← Arr.comp_assoc, h2, Arr.comp_assoc]

/-- Check equality on positive single-coordinate steps. -/
theorem Grid.eqOn (hd : ∀ ⦃u⦄, u ∈ D → u.Diagonal)
    (hf : F.Act) (hfl : F.Linear) (hF : D ⊆ F.dom)
    (hk : G.Act) (hkl : G.Linear) (hG : D ⊆ G.dom)
    (obj : ∀ ⦃u⦄, u ∈ D → F.obj u = G.obj u)
    (axis : ∀ ⦃u i⦄ ⦃q : ℚ⦄ ⦃s⦄, u ∈ D → i ∈ S → 0 < q →
      s ∈ T.H (q • diagId {i}) → F.map u (u + q • diagId {i}) s =
        G.map u (u + q • diagId {i}) s) :
    F.EqOn G D where
  obj hu := obj hu
  map hu hv hs := by
    refine hg.induction_sections (fun u v s => F.map u v s = G.map u v s)
      ?_ ?_ axis ?_ ?_ hu hv ((hd hv).sub (hd hu)) hs
    · intro u v hu hv
      rw [hf.map_zero (hF hu) (hF hv), hk.map_zero (hG hu) (hG hv), obj hu, obj hv]
    · intro u hu x
      rw [hfl.map_sca (hF hu), hkl.map_sca (hG hu), obj hu]
    · intro u v s t hu hv hs ht h1 h2
      rw [hf.map_add (hF hu) (hF hv) hs ht, hk.map_add (hG hu) (hG hv) hs ht, h1, h2]
    · intro u v w s t hu hv hw hs ht h1 h2
      rw [← hf.map_comp (hF hu) (hF hv) (hF hw) hs ht, h1, h2,
        hk.map_comp (hG hu) (hG hv) (hG hw) hs ht]

/-- Check stability on positive single-coordinate steps. -/
theorem Grid.stable {X : HMat ℕ → C.Cut} (hd : ∀ ⦃u⦄, u ∈ D → u.Diagonal)
    (hf : F.Act) (hfl : F.Linear) (hF : D ⊆ F.dom)
    (le : ∀ ⦃u⦄, u ∈ D → X u ≤ (F.obj u).full)
    (axis : ∀ ⦃u i⦄ ⦃q : ℚ⦄ ⦃s⦄, u ∈ D → i ∈ S → 0 < q →
      s ∈ T.H (q • diagId {i}) → (F.map u (u + q • diagId {i}) s).map (X u) ≤
        X (u + q • diagId {i})) :
    (F.over D).Stable X where
  le hu := le hu
  action hu hv hs := by
    refine hg.induction_sections (fun u v s => (F.map u v s).map (X u) ≤ X v)
      ?_ ?_ axis ?_ ?_ hu hv ((hd hv).sub (hd hu)) hs
    · intro u v hu hv
      rw [hf.map_zero (hF hu) (hF hv), Arr.map_le_iff]
      exact fun _ _ => (X v).zero_mem
    · intro u hu x
      rw [hfl.map_sca (hF hu), Arr.map_le_iff]
      exact fun _ => Ob.sca_mem (le hu) x
    · intro u v s t hu hv hs ht h1 h2
      rw [hf.map_add (hF hu) (hF hv) hs ht, Arr.map_le_iff]
      intro x hx
      rwₒ [Arr.add_apply]
      exact Cut.add_mem _ (Arr.map_le_iff.mp h1 x hx) (Arr.map_le_iff.mp h2 x hx)
    · intro u v w s t hu hv hw hs ht h1 h2
      rw [← hf.map_comp (hF hu) (hF hv) (hF hw) hs ht, Arr.map_comp]
      exact (Arr.map_mono _ h1).trans h2

end OAI.NumberTheory.BSD.RADCOM.Pen
