module

public import OAI.ArithmeticGeometry.Langlands.Marker.Tag
public import OAI.ArithmeticGeometry.Langlands.Word.RedLC
import OAI.ArithmeticGeometry.Langlands.Word.RedLin

/-!
# Marker reduction properties
-/

@[expose] public section
namespace OAI.ArithmeticGeometry.Langlands.Marker

open NumberTheory.Langlands

variable {ι R : Type}

namespace Tag

variable [AddCommGroup R] {u v t : Tag ι R}

lemma Cross.symm (h : u.Cross v) : v.Cross u := ⟨h.2, h.1⟩

lemma Covers.refl (u : Tag ι R) : u.Covers u := ⟨le_rfl, le_rfl⟩

lemma Covers.trans (h : u.Covers v) (h' : v.Covers t) : u.Covers t :=
  ⟨h'.1.trans h.1, h.2.trans h'.2⟩

lemma Valid.cross (h : u.Valid) : u.Cross u := ⟨h, h⟩

lemma Covers.cross (h : u.Covers v) (ht : u.Cross t) : v.Cross t :=
  ⟨h.1.trans ht.1, ht.2.trans h.2⟩

lemma Covers.valid (h : u.Covers v) (hu : u.Valid) : v.Valid :=
  h.1.trans (le_trans hu h.2)

lemma Unit.small (h : u.Unit) : u.Small 1 := by
  simp [Small, h.card, h.index]

end Tag

section

variable [CommRing R] [Fintype ι]

lemma toTag_S_le_T (m m' : Marker ι R) :
    m.toTag.S ≤ m'.toTag.T ↔ m'.hot ⬝ᵥ m.cold = 0 := by
  change (Submodule.span R {m.cold} ≤ LinearMap.ker (dotProductBilin R R m'.hot)) ↔ _
  rw [Submodule.span_le, Set.singleton_subset_iff]
  rfl

lemma cross_toTag (m m' : Marker ι R) :
    m.toTag.Cross m'.toTag ↔ m.Cross m' := by
  rw [Tag.Cross, toTag_S_le_T, toTag_S_le_T]
  exact ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩

lemma card_toTag_S (m : Marker ι R) (hc : ∃ v, m.cold ⬝ᵥ v = 1) :
    Nat.card m.toTag.S = Nat.card R := by
  obtain ⟨v, hv⟩ := hc
  let f (a : R) : m.toTag.S :=
    ⟨a • m.cold, Submodule.mem_span_singleton.mpr ⟨a, rfl⟩⟩
  have h (a : R) : (f a).val ⬝ᵥ v = a := by
    simp [f, smul_dotProduct, hv]
  have hf : Function.Bijective f := by
    constructor
    · intro a b he
      rw [← h a, ← h b, he]
    · rintro ⟨x, hx⟩
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
      exact ⟨a, rfl⟩
  exact (Nat.card_congr (Equiv.ofBijective _ hf)).symm

lemma index_toTag_T (m : Marker ι R)
    (hh : Function.Surjective (fun v => m.hot ⬝ᵥ v)) :
    m.toTag.T.index = Nat.card R := by
  let f := (dotProductBilin R R m.hot).toAddMonoidHom
  change f.ker.index = _
  rw [AddSubgroup.index_ker, f.range_eq_top.mpr hh, AddSubgroup.card_top]

end

variable {L : Type} [NontriviallyNormedField L] [LocalFld L] [IsUltrametricDist L]

lemma isLocallyConstant_sig {X : Type*} [TopologicalSpace X] [Finite ι]
    {f : X → Marker ι L} (hc : Continuous (fun x => (f x).cold))
    (hh : Continuous (fun x => (f x).hot)) (B : ℕ) :
    IsLocallyConstant (fun x => (f x).sig B) :=
  let hr := Word.isLocallyConstant_redVec L ι B
  ((hr.comp_continuous hc).prodMk (hr.comp_continuous hh)).comp (fun v => mk v.1 v.2)

variable [Fintype ι] {m m' : Marker ι L}

lemma Valid.cold_red (h : m.Valid) (B : ℕ) : Word.RedVec m.cold (m.sig B).cold :=
  Word.redVec_self h.cold_unit.le

lemma Valid.hot_red (h : m.Valid) (B : ℕ) : Word.RedVec m.hot (m.sig B).hot :=
  Word.redVec_self h.hot_unit.le

lemma Cross.sig (hc : m.Cross m') (h : m.Valid) (h' : m'.Valid) (B : ℕ) :
    (m.sig B).Cross (m'.sig B) := by
  have h₁ := (h.hot_red B).dot (h'.cold_red B)
  have h₂ := (h'.hot_red B).dot (h.cold_red B)
  rw [hc.dot] at h₁
  rw [hc.rev] at h₂
  exact ⟨h₁.unique .zero, h₂.unique .zero⟩

lemma Cross.tag (hc : m.Cross m') (h : m.Valid) (h' : m'.Valid) (B : ℕ) :
    (m.tag B).Cross (m'.tag B) :=
  (cross_toTag ..).mpr (hc.sig h h' B)

lemma Valid.tag (h : m.Valid) (B : ℕ) : (m.tag B).Valid :=
  (h.cross.tag h h B).1

lemma Valid.unit (h : m.Valid) (B : ℕ) : (m.tag B).Unit where
  valid := h.tag B
  card := card_toTag_S _ ((h.cold_red B).exists_dot_one h.cold_unit)
  index := index_toTag_T _ ((h.hot_red B).dot_surjective h.hot_unit)

end OAI.ArithmeticGeometry.Langlands.Marker
