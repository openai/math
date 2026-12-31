module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Ketch.Load
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Ketch.Lengthwise

/-!
# Composition of wear loads
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Ketch

open _root_.CategoryTheory DG LatticeModifications Emission PIT Filter
open scoped Ac

variable {K : Ac.{0}} [Tensor K] {I J L : Type}

variable {E : Costumer K} {S : Theme I} {T : Theme J} {R : Theme L}
variable {U : UFrame I} {V : UFrame J} {W : UFrame L}

variable {x : Deck E S U} {y : Deck E T V} {z : Deck E R W}
variable {b : U.Branch V} {b' : V.Branch W}
variable {F : Supply.Face} {σ : Seal.Mode}

namespace Helix

variable {k : Helix x b y} {k' : Helix y b' z}

/-- Comparing labels across two nested branches
(cf. `double_slice` in `LatticeModifications.Emission.Chain`). -/
private theorem twice (X : I → L → Type) [∀ i l, Nonempty (X i l)]
    (s : ∀ l, X (b.base (b'.base l)) l) (j : J) :
    ∀ᶠ l in (b'.over j).f,
      b'.slice (fun j => X (b.base j)) s j l =
        (b.trans b').slice X s (b.base j) l := by
  filter_upwards [b'.back j] with l h
  subst j
  exact (b'.slice_base ..).trans ((b.trans b').slice_base X s l).symm

theorem Loads.trans (hk : k.Valid) (hk' : k'.Valid)
    {c d p f q g r h} (hf : k.Loads c d p f q g)
    (hg : k'.Loads (c ∘ b.base) (d ∘ b.base) q g r h) :
    (k.trans k').Loads c d p f r h := by
  filter_upwards [hf, hk.trays, b.eventually_iff.mp hg, b.eventually_iff.mp hk'.blow]
    with i hi ht hj hv
  apply WireSys.Junction.rel_branch (b'.intoAfter (b.over i)) hi
  filter_upwards [b.back i, ht, hj, hv] with j he t u v
  subst i
  rw [b.slice_base, b.slice_base, t]
  apply v.congr u
  let P (i : I) (l : L) := (z.rod l).peg (c i)
  let Q (i : I) (l : L) := (z.rod l).entry (c i) (d i)
  filter_upwards [twice (b := b) P r j, twice (b := b) Q h j] with l hp hq
  exact congrArg₂ _ hp hq

variable [Serre.Available.{0}]

theorem Floats.trans {G : (x.venue σ F).C ⟶ (y.venue σ F).C}
    {G' : (y.venue σ F).C ⟶ (z.venue σ F).C}
    (h : k.Floats σ F G) (h' : k'.Pulls σ F G') :
    (k.trans k').Floats σ F (G ≫ G') where
  valid := h.valid.trans h'.valid
  wears := by
    obtain ⟨r⟩ := h.wears
    obtain ⟨s⟩ := h'.tacks
    refine ⟨((r.post G'.h).left ((x.key σ F).postIso (G.hComp G'))).comp s ?_⟩
    intro _ _ _ _ _ _ _ _
    exact Loads.trans h.valid h'.valid

end Helix

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Ketch
