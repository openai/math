module
public import OAI.NumberTheory.BSD.RADCOM.C11.Interp.Axis.Tuple
public import OAI.NumberTheory.BSD.RADCOM.Cat.Length
import OAI.NumberTheory.BSD.RADCOM.Selector.Length

/-!
# Directed finite systems of tuple spaces

Length constancy and detection on cofinally many finite sets
give actual global tuples.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C11.XY
open Sheet OAI.NumberTheory.HeckeWeil.AR
open scoped Classical

variable {I J Λ : Type} {D : Sheet} {W : D.Ob}


def FinSep (sel : Selector W.End Λ) (K : Finset I → D.Cut) (t : Λ)
    (S T : Finset I) : Prop :=
  ∀ ⦃f⦄, Here sel K t T f → (∀ i ∈ S, f i = 0) → ∀ i ∈ T, f i = 0

variable {sel : Selector W.End Λ} {K : Finset I → D.Cut}
variable {t : Λ} {f g : I → D.El} {S T : Finset I}

lemma FinSep.ext (h : FinSep sel K t S T)
    (hf : Here sel K t T f) (hg : Here sel K t T g) (he : ∀ i ∈ S, f i = g i) :
    ∀ i ∈ T, f i = g i :=
  fun i hi => sub_eq_zero.mp (h (hf.sub hg) (fun j hj => sub_eq_zero.mpr (he j hj)) i hi)

lemma FinSep.ker (h : FinSep sel K t S T) (a : S ⊆ T) :
    piece sel K t T ⊓ (W.colsRes a).ker = ⊥ := by
  refine bot_unique fun x hx => ?_
  obtain ⟨f, hf, rfl⟩ := piece_unpack hx.1
  have hz : W.colsRes a (pack W T f) = 0 := hx.2.2
  rw [res_pack] at hz
  exact (pack_congr (g := 0) (h hf (pack_ext_zero hf.full hz))).trans (pack_zero W T)

variable [D.Length]

lemma FinSep.len (h : FinSep sel K t S T) (a : S ⊆ T) :
    len ((W.colsRes a).map (piece sel K t T)) = len (piece sel K t T) := by
  have e := (W.colsRes a).len_map_add (piece_le sel K t T)
  rwa [h.ker a, Cut.len_bot, add_zero] at e

lemma len_eq [D.Ranked] {U V : D.Cut} (h : U ≤ V) (e : len U = len V) :
    U = V := by
  by_contra ne
  exact (strictMono_len (h.lt_of_ne ne)).ne e

variable [Fintype Λ]

/-- Consistent system, with total length given by label costs. -/
structure Coherent (sel : Selector W.End Λ) (K : Finset I → D.Cut)
    (Big : Finset I → Prop) (cost : Λ → ℤ) : Prop where
  cofinal (S : Finset I) : ∃ T, S ⊆ T ∧ Big T
  stable (S : Finset I) : (sel.cols S).Stable (K S)
  res {S T : Finset I} (a : S ⊆ T) : (W.colsRes a).map (K T) ≤ K S
  detect (t : Λ) {S T : Finset I} : Big S → Big T → S ⊆ T → FinSep sel K t S T
  total {S : Finset I} : Big S → len (K S) = ∑ t, cost t * len (sel.cut {t})

namespace Coherent
variable {Big : Finset I → Prop} {cost : Λ → ℤ}
variable (h : Coherent sel K Big cost)
include h

lemma restrict (hf : Here sel K t T f) (a : S ⊆ T) : Here sel K t S f :=
  ⟨hf.fixed, h.res a (Arr.mem_map.mpr ⟨_,hf.mem,res_pack _ _ _⟩)⟩

lemma res_piece (t : Λ) (a : S ⊆ T) :
    (W.colsRes a).map (piece sel K t T) ≤ piece sel K t S := by
  intro y hy
  obtain ⟨x, hx, rfl⟩ := Arr.mem_map.mp hy
  obtain ⟨f,hf,rfl⟩ := piece_unpack hx
  rw [res_pack]
  exact (h.restrict hf a).piece_mem

lemma sum_len (hS : Big S) :
    ∑ t, len (piece sel K t S) = ∑ t, cost t * len (sel.cut {t}) :=
  (h.stable S).sum_len_inf.trans (h.total hS)

lemma same_len (t : Λ) (hS : Big S) (hT : Big T) (a : S ⊆ T) :
    len (piece sel K t T) = len (piece sel K t S) := by
  refine (Finset.sum_eq_sum_iff_of_le ?_).mp
    ((h.sum_len hT).trans (h.sum_len hS).symm) t (Finset.mem_univ _)
  intro t _
  rw [← (h.detect t hS hT a).len a]
  exact len_mono (h.res_piece t a)

variable [D.Ranked]

lemma res_piece_eq (t : Λ) (hS : Big S) (hT : Big T) (a : S ⊆ T) :
    (W.colsRes a).map (piece sel K t T) = piece sel K t S :=
  len_eq (h.res_piece t a)
    (((h.detect t hS hT a).len a).trans (h.same_len t hS hT a))

lemma lift_finite (hS : Big S) (hT : Big T) (a : S ⊆ T) (hf : Here sel K t S f) :
    ∃ g, Here sel K t T g ∧ ∀ i ∈ S, g i = f i := by
  have hp := hf.piece_mem
  rw [← h.res_piece_eq t hS hT a] at hp
  obtain ⟨x,hx,he⟩ := Arr.mem_map.mp hp
  obtain ⟨g,hg,rfl⟩ := piece_unpack hx
  rw [res_pack] at he
  exact ⟨g,hg,pack_ext hg.full hf.full he⟩

/-- Extend to a global tuple. -/
lemma lift_tuple (hS : Big S) (hf : Here sel K t S f) :
    ∃ g, Tuple sel K t g ∧ ∀ i ∈ S, g i = f i := by
  have ex (i : I) : ∃ T, i ∈ T ∧ S ⊆ T ∧ Big T := by
    obtain ⟨T,a,hT⟩ := h.cofinal (insert i S)
    exact ⟨T, a (Finset.mem_insert_self ..),
      (Finset.subset_insert ..).trans a, hT⟩
  choose T hi ha hb using ex
  choose g hg he using fun i => h.lift_finite hS (hb i) (ha i) hf
  refine ⟨fun i => g i i, fun U => ⟨fun i => (hg i).fixed _, ?_⟩, fun i => he i i⟩
  -- enlarge all T_i for i ∈ U simultaneously
  obtain ⟨V,a,hV⟩ := h.cofinal (S ∪ U.biUnion T)
  have b (i) (hi : i ∈ U) : T i ⊆ V :=
    fun _ hx => a (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨_,hi,hx⟩))
  obtain ⟨k,hk,hke⟩ := h.lift_finite hS hV (Finset.subset_union_left.trans a) hf
  rw [pack_congr (g := k)]
  · exact (h.restrict hk (fun i hU => b i hU (hi i))).mem
  · intro i hU
    exact (h.detect t hS (hb i) (ha i)).ext (hg i) (h.restrict hk (b i hU))
      (fun j hj => (he i j hj).trans (hke j hj).symm) i (hi i)

lemma finSep (hs : Separates sel K t S) (hT : Big T) (a : S ⊆ T) :
    FinSep sel K t S T := by
  intro f hf hz
  obtain ⟨g,hg,e⟩ := h.lift_tuple hT hf
  intro i hi
  rw [← e i hi]
  exact hs hg (fun j hj => (e j (a hj)).trans (hz j hj)) _

end Coherent
end OAI.NumberTheory.BSD.RADCOM.C11.XY
