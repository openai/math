module

public import OAI.NumberTheory.Langlands.Junction

/-!
# Focus on a single year before applying annual lemmas

The bare incoming comparison is made over an individual old year, with all inventories
(trays, axis sizes, matrix stakes, old cuts...) fixed. The chronology is staged along a
branch `b`; on `b.over i` almost all samples `j` had original year `i`, and varying-year
inputs can be identified with the fixed ones. It is convenient to use an a.e.-identity
reindexing under which this holds everywhere. Here is the corresponding lemma for
junctions, also for an arbitrary reindexing.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus

open Filter WireSys
open scoped Ac

variable {K : Ac} [Tensor K] {I J : Type} {U : UFrame I} {V : UFrame J}

namespace Focus

variable {S : WireSys K} {T : I → WireSys K}

def strict (θ : S.Junction T) (r : J → I) : S.Junction (T ∘ r) where
  rel x y := ∃ z, θ.rel x z ∧ y = fun j => z (r j)

def aim (θ : S.Junction T) (r : V.Reindex U) : S.Junction (T ∘ r) :=
  (strict θ r).saturate V

variable {θ : S.Junction T} {X : K} {p : S.pred X} {x : ∀ i, (T i).pred X}

lemma aimed (r : V.Reindex U) (h : θ.rel p x) :
    (aim θ r).rel p (fun j => x (r j)) :=
  Junction.saturate_rel (g := strict θ r) ⟨x,h,rfl⟩

lemma valid (r : V.Reindex U) (h : θ.Valid U) : (aim θ r).Valid V := by
  apply Junction.Raw.saturate
  constructor
  · intro X p
    obtain ⟨x,hx⟩ := h.lifts p
    exact ⟨_,_,hx,rfl⟩
  · intro X; exact ⟨_,h.top,rfl⟩
  · intro X; exact ⟨_,h.bot,rfl⟩
  · rintro X p q x y ⟨_,hx,rfl⟩ ⟨_,hy,rfl⟩
    exact ⟨_,h.sup hx hy,rfl⟩
  · rintro X p q x y ⟨_,hx,rfl⟩ ⟨_,hy,rfl⟩
    exact ⟨_,h.inf hx hy,rfl⟩
  · rintro X Y f p x ⟨_,hx,rfl⟩
    exact ⟨_,h.map f hx,rfl⟩
  · rintro X Y f p x ⟨_,hx,rfl⟩
    exact ⟨_,h.pre f hx,rfl⟩
  · rintro Y X p x ⟨_,hx,rfl⟩
    exact ⟨_,h.cyl Y hx,rfl⟩
  · rintro X p x ⟨_,hx,rfl⟩
    exact (h.rank hx).comp r.tendsto

lemma rel_iff (r : V.Reindex U) (h : θ.Valid U) :
    (aim θ r).rel p (fun j => x (r j)) ↔ θ.rel p x := by
  refine ⟨?_, aimed r⟩
  rintro ⟨_, ⟨y,hy,rfl⟩, k⟩
  apply h.close hy
  rw [← r.map_eq, tendsto_map'_iff]
  exact k

end Focus

/-- Look on a row, changing null-set samples to all have original year `i`. -/
def row (b : U.Branch V) (i : I) : (b.over i).Reindex (b.over i) where
  toFun := by classical exact fun j => if b.base j = i then j else (b.back i).exists.choose
  tendsto' := by
    apply tendsto_id.congr'
    filter_upwards [b.back i] with j hj
    exact (ite_eq_left hj).symm

namespace row

variable (b : U.Branch V) (i : I)

theorem base (j : J) : b.base (row b i j) = i := by
  classical
  change b.base (if b.base j = i then j else _) = i
  split
  · assumption
  · exact (b.back i).exists.choose_spec

theorem at_base (j : J) : row b (b.base j) j = j :=
  ite_eq_left rfl

lemma eventually_iff {P : (i : I) → (j : J) → (b.base j = i) → Prop} :
    (∀ᶠ i in U.f, ∀ᶠ j in (b.over i).f, P i _ (base b i j)) ↔
    (∀ᶠ j in V.f, P (b.base j) j rfl) := by
  rw [b.eventually_iff]
  apply eventually_congr
  exact Eventually.of_forall fun i => calc
    _ ↔ (∀ᶠ j in (b.over i).f, P _ (row b i j) rfl) := by
      apply eventually_congr
      refine Eventually.of_forall fun j => ?_
      generalize base b i j = h
      generalize row b i j = k at *
      subst i; rfl
    _ ↔ _ := (row b i).eventually_iff (P := fun j => P _ j rfl)

end row

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus
