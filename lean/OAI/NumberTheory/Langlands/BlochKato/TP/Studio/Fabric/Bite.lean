module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Vertical

/-!
# Pieces and bites of a fabric

For ambient subcomplexes `p q`, `piece q` has ambient `q.cx`;
`bite p q` has ambient `p.interval q`. At each twist, take the
intersection with `q` and then its image in the corresponding ambient complex.

* `pieceIncl`, `pieceInclusion`, `biteCut`, `bitePush` are fabric arrows.
* `pieceVertical`: for `p ≤ q`, `piece p → piece q → bite p q`.
* `biteVertical`: for `p ≤ q ≤ r`, `bite p q → bite p r → bite q r`.
* Slot injectivity of `pieceIncl`, guard inheritance, given regularity on
  bite to an upper bound covering all twists.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric

open DC Function

variable {R D : Type} [Ring R] [PartialOrder D] (F : Fabric R D)
variable {p q r : F.A.Sub}

/-- Restriction to an ambient subcomplex. -/
def piece (p : F.A.Sub) : Fabric R D where
  A := p.cx
  w d := (F.w d).inside p
  mono := fun _ _ h _ hx ↦ F.mono h hx

/-- Image of the restriction to `q`, modulo `p`. -/
def bite (p q : F.A.Sub) : Fabric R D where
  A := p.interval q
  w d := ((F.w d).inside q).map (p.cut q)
  mono := fun _ _ h _ ⟨x,hx,e⟩ ↦ ⟨x,F.mono h hx,e⟩

theorem pieceIncl (p : F.A.Sub) : (F.piece p).Goes F p.incl := fun _ _ h ↦ h

theorem pieceInclusion (pq : p ≤ q) :
    (F.piece p).Goes (F.piece q) (DC.Sub.inclusion pq) :=
  fun _ _ h ↦ h

theorem biteCut (p q : F.A.Sub) :
    (F.piece q).Goes (F.bite p q) (p.cut q) :=
  fun _ x hx ↦ ⟨x,hx,rfl⟩

theorem biteCut_surj (p q : F.A.Sub) (d) :
    Surjective ((F.biteCut p q).atW d).f := by
  rintro ⟨_,x,hx,rfl⟩
  exact ⟨⟨x,hx⟩,rfl⟩

theorem bitePush {p' q' : F.A.Sub} (pp : p ≤ p') (qq : q ≤ q') :
    (F.bite p q).Goes (F.bite p' q') (DC.Sub.push pp qq) := by
  rintro d _ ⟨x,hx,rfl⟩
  exact ⟨⟨_,qq x.2⟩,hx,rfl⟩

theorem pieceVertical (pq : p ≤ q) :
    (F.piece p).Vertical (F.piece q) (F.bite p q) (DC.Sub.inclusion pq) (p.cut q) where
  left := F.pieceInclusion pq
  right := F.biteCut p q
  ses d := by
    refine ⟨?_,?_,F.biteCut_surj p q d⟩
    · intro x y e
      exact Subtype.ext ((DC.Sub.cut_ses pq).inj (congrArg Subtype.val e))
    · intro x
      constructor
      · intro h
        have h := (p.cut_zero q _).mp (congrArg Subtype.val h)
        exact ⟨⟨⟨x.1.1,h⟩,x.2⟩,rfl⟩
      · rintro ⟨x,rfl⟩
        exact Subtype.ext ((DC.Sub.cut_ses pq).zero x.1)

theorem biteVertical (pq : p ≤ q) (qr : q ≤ r) :
    (F.bite p q).Vertical (F.bite p r) (F.bite q r)
      (DC.Sub.push le_rfl qr) (DC.Sub.push pq le_rfl) where
  left := F.bitePush le_rfl qr
  right := F.bitePush pq le_rfl
  ses d := by
    constructor
    · intro x y e
      exact Subtype.ext ((DC.Sub.push_ses pq qr).inj (congrArg Subtype.val e))
    · intro x
      constructor
      · obtain ⟨x,rfl⟩ := F.biteCut_surj p r d x
        intro h
        have h := (q.cut_zero r x.1).mp (congrArg Subtype.val h)
        exact ⟨((F.biteCut p q).atW d).f ⟨⟨x.1.1,h⟩,x.2⟩,rfl⟩
      · rintro ⟨x,rfl⟩
        exact Subtype.ext ((DC.Sub.push_ses pq qr).zero x.1)
    · intro y
      obtain ⟨y,rfl⟩ := F.biteCut_surj q r d y
      exact ⟨((F.biteCut p r).atW d).f y,rfl⟩

variable [AddCommGroup D] [IsOrderedAddMonoid D]
variable {K : Set D}

omit [IsOrderedAddMonoid D] in
theorem pieceIncl_bijective (all : ∀ d, F.w d ≤ p) (K d) :
    Bijective ((F.pieceIncl p).map K d).f := by
  have surj d : Surjective ((F.pieceIncl p).atW d).f :=
    fun x ↦ ⟨⟨⟨_,all d x.2⟩,x.2⟩,rfl⟩
  refine ⟨?_,(F.pieceIncl p).map_surj K (surj d)⟩
  rw [injective_iff_map_eq_zero]
  intro x
  obtain ⟨x,rfl⟩ := (F.piece p).rf_surj K d x
  erw [Goes.map_rf,F.rf_zero,(F.piece p).rf_zero,←(F.pieceIncl p).den_map surj]
  rintro ⟨y,hy,e⟩
  rwa [← show y = x.1 from Subtype.ext e]

theorem pieceIncl_inj (pq : p ≤ q) (all : ∀ d, F.w d ≤ q)
    (reg : (F.bite p q).Reg K) (d) :
    Injective ((F.pieceIncl p).map K d).f := by
  intro x y e
  apply (F.pieceVertical pq).inj reg d
  apply F.pieceIncl_bijective all K d |>.1
  erw [← Goes.map_comp,← Goes.map_comp]
  exact e

theorem piece_den (pq : p ≤ q) (all : ∀ d, F.w d ≤ q)
    (reg : (F.bite p q).Reg K) (d) :
    (F.piece p).den K d = (F.den K d).inside p := by
  refine le_antisymm ((F.pieceIncl p).den K d) ?_
  intro x hx
  have hw : x ∈ ((F.piece p).w d).space := F.den_le_w K d hx
  apply ((F.piece p).rf_zero K d ⟨x,hw⟩).mp
  apply F.pieceIncl_inj pq all reg
  erw [map_zero,Goes.map_rf,F.rf_zero]
  exact hx

theorem piece_guard (pq : p ≤ q) (all : ∀ d, F.w d ≤ q)
    (reg : (F.bite p q).Reg K) {c : D} (h : F.Guard K c) :
    (F.piece p).Guard K c where
  nonneg := h.nonneg
  le d := by rw [F.piece_den pq all reg]; exact fun _ hx ↦ h.le d hx

theorem bite_guard (pq : p ≤ q) (qr : q ≤ r) (all : ∀ d, F.w d ≤ r)
    (reg : (F.bite q r).Reg K) {c : D} (h : F.Guard K c) :
    (F.bite p q).Guard K c :=
  (F.pieceVertical pq).guard_right (F.piece_guard qr all reg h)

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric
