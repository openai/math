module

public import OAI.AlgebraicGeometry.ZilberPink.AG.Dimension
public import OAI.AlgebraicGeometry.ZilberPink.Optimal

/-!
# Optima API
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink
open AG Set

variable {S : Type} [Var S]
variable {a : Set S → ℕ} {Y Z W : Set S}

/-- Amplitude does not depend on open conditions. -/
def ClosureInvariant (a : Set S → ℕ) : Prop := ∀ Z, a (zcl Z) = a Z

lemma ClosureInvariant.congr (ha : ClosureInvariant a) (e : zcl Z = zcl W) : a Z = a W := by
  rw [← ha, ← ha W, e]

lemma ClosureInvariant.defect (ha : ClosureInvariant a) (e : zcl Z = zcl W) :
    (a Z : ℤ) - dimZ Z = (a W : ℤ) - dimZ W := by
  rw [ha.congr e, ← dimZ_zcl, e, dimZ_zcl]

lemma zcl_rel (h : Z ⊆ Y) : zcl (zcl Z ∩ Y) = zcl Z :=
  (zcl_minimal inter_subset_left zc_zcl).antisymm (zcl_mono (subset_inter subset_zcl h))

lemma OptimalFor.subset (h : OptimalFor a Y Z) : Z ⊆ Y := by rw [← h.closed]; exact inter_subset_right
lemma OptimalFor.nonempty (h : OptimalFor a Y Z) : Z.Nonempty := h.irr.nonempty

namespace OptimalFor

lemma zc (h : OptimalFor a Y Z) (hY : ZC Y) : ZC Z := by rw [← h.closed]; exact zc_zcl.inter hY

lemma zlc (h : OptimalFor a Y Z) (hY : ZLC Y) : ZLC Z := by rw [← h.closed]; exact zc_zcl.zlc.inter hY

/-- Any competing irreducible set of at most the same defect whose relative
closure contains the optimum has exactly that relative closure. -/
lemma best (h : OptimalFor a Y Z) (ha : ClosureInvariant a) (hW : ZI W) (hWY : W ⊆ Y)
    (hZW : Z ⊆ zcl W) (hle : (a W : ℤ) - dimZ W ≤ (a Z : ℤ) - dimZ Z) :
    zcl W ∩ Y = Z := by
  have sub := subset_inter hZW h.subset
  refine Subset.antisymm ?_ sub
  intro x hx
  by_contra hx'
  have e := zcl_rel hWY
  exact (h.lt _ (hW.of_zcl_eq e) (by rw [e]) ⟨sub, fun k => hx' (k hx)⟩).not_ge
    ((ha.defect e).le.trans hle)

lemma min (h : OptimalFor a Y Z) (ha : ClosureInvariant a) (hW : ZI W) (hWY : W ⊆ Y)
    (hZW : Z ⊆ zcl W) : (a Z : ℤ) - dimZ Z ≤ (a W : ℤ) - dimZ W := by
  rcases le_total ((a Z : ℤ) - dimZ Z) ((a W : ℤ) - dimZ W) with k|k
  · exact k
  rw [← h.best ha hW hWY hZW k, ha.defect (zcl_rel hWY)]

lemma lt_of_ssubset (h : OptimalFor a Y Z) (ha : ClosureInvariant a) (hW : ZI W) (hWY : W ⊆ Y)
    (hZW : Z ⊂ W) : (a Z : ℤ) - dimZ Z < (a W : ℤ) - dimZ W := by
  by_contra! k
  apply hZW.2
  rw [← h.best ha hW hWY (hZW.1.trans subset_zcl) k]
  exact subset_inter subset_zcl hWY

/-- Criterion without closedness. -/
lemma iff_all (ha : ClosureInvariant a) :
    OptimalFor a Y Z ↔ ZI Z ∧ Z ⊆ Y ∧
      ∀ W, ZI W → W ⊆ Y → Z ⊂ W → (a Z : ℤ) - dimZ Z < (a W : ℤ) - dimZ W := by
  refine ⟨fun h => ⟨h.irr, h.subset, fun _ => h.lt_of_ssubset ha⟩, ?_⟩
  rintro ⟨hi, hs, hl⟩
  refine ⟨hi, ?_, fun W hW hc => hl W hW (by rw [← hc]; exact inter_subset_right)⟩
  have sub := subset_inter subset_zcl hs
  refine Subset.antisymm ?_ sub
  intro x hx
  by_contra hx'
  have e := zcl_rel hs
  exact (hl _ (hi.of_zcl_eq e) inter_subset_right ⟨sub, fun k => hx' (k hx)⟩).ne'
    (ha.defect e)

lemma mono (h : OptimalFor a Y Z) (ha : ClosureInvariant a)
    (h₁ : Z ⊆ W) (h₂ : W ⊆ Y) : OptimalFor a W Z :=
  (iff_all ha).mpr ⟨h.irr, h₁, fun _ hi hs => h.lt_of_ssubset ha hi (hs.trans h₂)⟩

lemma restrict_of_dense (h : OptimalFor a Y Z) (ha : ClosureInvariant a) {u : Set S}
    (e : zcl (Z ∩ u) = zcl Z) : OptimalFor a (Y ∩ u) (Z ∩ u) := by
  refine (iff_all ha).mpr ⟨h.irr.of_zcl_eq e, inter_subset_inter h.subset subset_rfl, ?_⟩
  intro W hi hs hl
  rw [ha.defect e]
  by_contra! k
  have hWY := hs.trans inter_subset_left
  have hZW : Z ⊆ zcl W := subset_zcl.trans (e ▸ zcl_mono hl.1)
  apply hl.2
  rw [← h.best ha hi hWY hZW k, inter_assoc]
  exact subset_inter subset_zcl hs

lemma restrict (h : OptimalFor a Y Z) (ha : ClosureInvariant a) {u : Set S}
    (hu : ZO u) (hn : (Z ∩ u).Nonempty) : OptimalFor a (Y ∩ u) (Z ∩ u) :=
  h.restrict_of_dense ha (h.irr.zcl_inter hu hn)

/-- Extension from an open. -/
lemma extend {u : Set S} (h : OptimalFor a (Y ∩ u) Z) (ha : ClosureInvariant a)
    (hu : ZO u) : OptimalFor a Y (zcl Z ∩ Y) := by
  have sub := subset_inter subset_zcl (h.subset.trans inter_subset_left)
  have e := zcl_rel (h.subset.trans inter_subset_left)
  refine (iff_all ha).mpr ⟨h.irr.of_zcl_eq e, inter_subset_right, ?_⟩
  intro W hi hs hl
  have z := subset_inter (sub.trans hl.1) (h.subset.trans inter_subset_right)
  have ef := hi.zcl_inter hu (h.nonempty.mono z)

  rw [ha.defect e, ← ha.defect ef]
  apply h.lt_of_ssubset ha (hi.of_zcl_eq ef) (inter_subset_inter hs subset_rfl)
  refine ⟨z, fun k => hl.2 (subset_inter (subset_zcl.trans ?_) hs)⟩
  rw [← ef]
  exact zcl_mono k

lemma extend_closed {u : Set S} (h : OptimalFor a (Y ∩ u) Z) (ha : ClosureInvariant a)
    (hu : ZO u) (hY : ZC Y) : OptimalFor a Y (zcl Z) := by
  simpa only [inter_eq_left.mpr (zcl_minimal (h.subset.trans inter_subset_left) hY)] using
    h.extend ha hu

end OptimalFor

lemma exists_optimalFor_min (ha : ClosureInvariant a) (hZ : ZI Z) (hZY : Z ⊆ Y) :
    ∃ W, OptimalFor a Y W ∧ Z ⊆ W ∧
      ∀ U, ZI U → Z ⊆ U → U ⊆ Y →
        (a W : ℤ) - dimZ W ≤ (a U : ℤ) - dimZ U := by
  let P (W : Set S) := ZI W ∧ Z ⊆ W ∧ W ⊆ Y
  let d (W : Set S) : ℤ := a W - (dimZ W : ℤ)
  obtain ⟨l, ⟨V,hV,rfl⟩, hlo⟩ := Int.exists_least_of_bdd
    (P := fun l => ∃ W, P W ∧ l = d W)
    (by
      refine ⟨-(dimZ Y : ℤ), ?_⟩
      rintro _ ⟨W,⟨-, -, h⟩,rfl⟩
      have := dimZ_mono h
      unfold d; omega)
    ⟨_,Z,⟨hZ,subset_rfl,hZY⟩,rfl⟩
  obtain ⟨k, ⟨W, ⟨hW,hZW,hWY⟩, heW, rfl⟩, hhi⟩ := Int.exists_greatest_of_bdd
    (P := fun k => ∃ W, P W ∧ d W = d V ∧ k = dimZ W)
    (by
      refine ⟨dimZ Y, ?_⟩
      rintro _ ⟨W,⟨-, -, h⟩,-,rfl⟩
      exact_mod_cast dimZ_mono h)
    ⟨_,V,hV,rfl,rfl⟩

  have sub := subset_inter subset_zcl hWY
  have e := zcl_rel hWY
  have he : d (zcl W ∩ Y) = d V := (ha.defect e).trans heW
  refine ⟨_,(OptimalFor.iff_all ha).mpr ⟨hW.of_zcl_eq e, inter_subset_right, ?_⟩,
    hZW.trans sub, fun U h₁ h₂ h₃ => he.le.trans (hlo _ ⟨U, ⟨h₁,h₂,h₃⟩, rfl⟩)⟩
  intro U hU hUY hWU
  have h₁ := sub.trans hWU.1
  have pu : P U := ⟨hU,hZW.trans h₁,hUY⟩
  by_contra! hle
  have heu : d U = d V := le_antisymm (hle.trans he.le) (hlo _ ⟨U,pu,rfl⟩)
  have hd : dimZ U ≤ dimZ W := by exact_mod_cast hhi _ ⟨U,pu,heu,rfl⟩
  have e' := hU.zcl_eq_zcl_of_dimZ hW.nonempty (h₁.trans subset_zcl) hd
  apply hWU.2
  rw [e']
  exact subset_inter subset_zcl hUY

lemma exists_optimalFor (ha : ClosureInvariant a) (hZ : ZI Z) (hZY : Z ⊆ Y) :
    ∃ W, OptimalFor a Y W ∧ Z ⊆ W ∧ (a W : ℤ) - dimZ W ≤ (a Z : ℤ) - dimZ Z := by
  obtain ⟨W,h,k,l⟩ := exists_optimalFor_min ha hZ hZY
  exact ⟨W,h,k,l Z hZ subset_rfl hZY⟩

lemma AG.Comp.optimalFor (h : Comp Y Z) (a : Set S → ℕ) : OptimalFor a Y Z := by
  refine ⟨h.zi, by rw [inter_comm, h.inter_zcl], ?_⟩
  intro W hW hc hl
  exact (hl.2 (h.maximal hW hl.1 (by rw [← hc]; exact inter_subset_right)).ge).elim

/-! ## Special closure -/

variable (special : Set S → Prop)

@[simp] lemma specialClosure_zcl : specialClosure special (zcl Z) = specialClosure special Z :=
  by simp only [specialClosure,zcl_zcl]

lemma amplitude_stable : ClosureInvariant (amplitude special) :=
  fun _ => congrArg dimZ (specialClosure_zcl special)

@[simp] lemma amplitude_zcl : amplitude special (zcl Z) = amplitude special Z :=
  amplitude_stable special Z

@[simp] lemma defect_zcl : defect special (zcl Z) = defect special Z :=
  by rw [defect, amplitude_zcl, dimZ_zcl]; rfl

lemma zcl_subset_specialClosure : zcl Z ⊆ specialClosure special Z := by
  unfold specialClosure
  exact subset_iInter fun _ => subset_iInter fun _ => subset_iInter fun h => h

lemma subset_specialClosure : Z ⊆ specialClosure special Z :=
  subset_zcl.trans (zcl_subset_specialClosure special)

lemma dimZ_le_amplitude : dimZ Z ≤ amplitude special Z :=
  dimZ_mono (subset_specialClosure special)

lemma defect_cast : (defect special Z : ℤ) = amplitude special Z - (dimZ Z : ℤ) :=
  Nat.cast_sub (dimZ_le_amplitude special)

lemma specialClosure_min_zcl (hW : special W) (h : zcl Z ⊆ W) : specialClosure special Z ⊆ W :=
  fun _ hx => mem_iInter.mp (mem_iInter.mp (mem_iInter.mp hx W) hW) h

lemma specialClosure_mono (h : Z ⊆ W) :
    specialClosure special Z ⊆ specialClosure special W :=
  subset_iInter fun _ => subset_iInter fun hU => subset_iInter fun k =>
    specialClosure_min_zcl special hU ((zcl_mono h).trans k)

lemma amplitude_mono (h : Z ⊆ W) : amplitude special Z ≤ amplitude special W :=
  dimZ_mono (specialClosure_mono special h)

variable {special}

namespace SpecialSpec

lemma sp (hs : SpecialSpec special) (hZ : ZI Z) : special (specialClosure special Z) :=
  (hs.least Z hZ).1.1

lemma minimal (hs : SpecialSpec special) (hW : special W) (h : Z ⊆ W) :
    specialClosure special Z ⊆ W :=
  specialClosure_min_zcl special hW (zcl_minimal h (hs.closed W hW))

lemma eq_specialClosure_iff (hs : SpecialSpec special) (hW : special W) (hZ : ZI Z) (h : Z ⊆ W) :
    W = specialClosure special Z ↔ dimZ W ≤ amplitude special Z :=
  ⟨fun e => (congrArg dimZ e).le, fun k =>
    let s := hs.sp hZ
    ((hs.irr W hW).eq_of_dimZ (hs.irr _ s).nonempty (hs.closed _ s) (hs.minimal hW h) k).symm⟩

end SpecialSpec

lemma optimal_iff :
    Optimal special Y Z ↔ ZI Z ∧ zcl Z ∩ Y = Z ∧
      ∀ W, ZI W → zcl W ∩ Y = W → Z ⊂ W → defect special Z < defect special W := by
  have cmp (U : Set S) : defect special Z < defect special U ↔
      (amplitude special Z : ℤ) - dimZ Z < (amplitude special U : ℤ) - dimZ U := by
    rw [← defect_cast, ← defect_cast]; exact Int.ofNat_lt.symm
  simp_rw [cmp]
  exact ⟨fun h => ⟨h.irr,h.closed,h.lt⟩, fun ⟨i,c,l⟩ => ⟨i,c,l⟩⟩

lemma Optimal.comp (h : Optimal special Y Z) (hs : SpecialSpec special) :
    Comp (Y ∩ specialClosure special Z) Z := by
  have k := hs.sp h.irr
  refine ⟨h.irr, subset_inter h.subset (subset_specialClosure _), ?_⟩
  intro U hU hZU hU'
  by_contra hne
  have hlt := h.lt_of_ssubset (amplitude_stable _) hU (hU'.trans inter_subset_left)
    ⟨hZU,fun a => hne (hZU.antisymm a)⟩
  have h₁ := dimZ_mono hZU
  have h₂ : amplitude special U ≤ amplitude special Z :=
    dimZ_mono (hs.minimal k (hU'.trans inter_subset_right))
  omega

end OAI.AlgebraicGeometry.ZilberPink
