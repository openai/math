module
public import OAI.NumberTheory.BSD.RADCOM.C05.Geom.Chain
public import OAI.NumberTheory.BSD.RADCOM.Cat.Length.ProductDefs
public import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Rectangle
public import Mathlib.Data.Sigma.Order
import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Basic

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.FChain
open Sheet Set

variable {C : Sheet} [C.Tensor] [C.Rectangle]
variable {X Y Z : C.Ob}
variable (a : FChain (Iic X.full)) (b : a.ι → FChain (Iic Y.full))
variable {w : C.Arr} (hw : w :ₒ X * Y ⟶ Z)

namespace Append

def parent (u : Iic X.full) : Iic Z.full :=
  ⟨w.map (u.val * Y.full), by rw [←hw.tgt]; exact w.map_le_full _⟩

def endpoint (i : a.ι) (v : Iic Y.full) : Iic Z.full :=
  ⟨w.map ((a.lo i).val * Y.full ⊔ (a.hi i).val * v.val),
    by rw [←hw.tgt]; exact w.map_le_full _⟩

theorem mono (i : a.ι) : Monotone (endpoint a hw i) :=
  fun u v h => w.map_mono (sup_le_sup_left (mul_le_mul' le_rfl (show u.val ≤ v.val from h)) _)

theorem start (i : a.ι) : endpoint a hw i ⊥ = parent hw (a.lo i) := by
  simp [endpoint, parent]

theorem stop (i : a.ι) : endpoint a hw i ⊤ = parent hw (a.hi i) := by
  simp [endpoint, parent, sup_of_le_right
    (mul_le_mul' (show (a.lo i).val ≤ _ from a.le i) (le_refl Y.full))]

theorem sep {i i' : a.ι} (h : i < i') (v v' : Iic Y.full) :
    endpoint a hw i v ≤ endpoint a hw i' v' := by
  refine (mono a hw i le_top).trans (le_trans ?_ (mono a hw i' bot_le))
  rw [start, stop]
  exact w.map_mono (mul_le_mul' (show (a.hi i).val ≤ (a.lo i').val from a.disjoint h) le_rfl)

theorem parent_bot : parent hw ⊥ = ⊥ := by
  apply Subtype.ext
  simp [parent]

theorem parent_top (e : w.Epi) : parent hw ⊤ = ⊤ := by
  apply Subtype.ext
  change w.map (X.full * Y.full) = Z.full
  rw [← Ob.full_mul, ← hw.src, ← hw.tgt]
  exact e

end Append
open OAI.NumberTheory.BSD.RADCOM.FChain.Append

/-- Lexicographic chain on a tensor (mapped along an epimorphism). -/
def append (Z : C.Ob) (w : C.Arr) (hw : w :ₒ X * Y ⟶ Z) (e : w.Epi) :
    FChain (Iic Z.full) where
  ι := Σₗ i, (b i).ι
  lo k := endpoint a hw k.1 ((b k.1).lo k.2)
  hi k := endpoint a hw k.1 ((b k.1).hi k.2)
  le k := Append.mono a hw _ ((b _).le _)
  disjoint := by
    rintro ⟨i,j⟩ ⟨i',j'⟩ h
    rcases Sigma.Lex.lt_def.mp h with h | ⟨h, h'⟩
    · exact sep a hw h _ _
    · change i = i' at h
      subst i'
      exact Append.mono a hw _ ((b _).disjoint h')
  telesc f := by
    rw [← Equiv.sum_comp toLex, Fintype.sum_sigma,
        ← parent_top hw e, ← parent_bot hw, ← a.telesc (fun u => f (parent hw u))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← stop a hw, ← start a hw]
    exact (b i).telesc (fun v => f (endpoint a hw i v))

/-- Lower endpoint of an appended chain cell. -/
theorem append_lo (e : w.Epi) (k : Σₗ i, (b i).ι) :
    ((a.append b Z w hw e).lo k).val =
      w.map ((a.lo k.1).val * Y.full ⊔ (a.hi k.1).val * ((b k.1).lo k.2).val) := rfl

/-- Upper endpoint of an appended chain cell. -/
theorem append_hi (e : w.Epi) (k : Σₗ i, (b i).ι) :
    ((a.append b Z w hw e).hi k).val =
      w.map ((a.lo k.1).val * Y.full ⊔ (a.hi k.1).val * ((b k.1).hi k.2).val) := rfl

/-- Sum as iterated sum (avoids elaboration issues rewriting through the index type). -/
theorem append_sum (e : w.Epi) {M : Type*} [AddCommMonoid M]
    (f : (a.append b Z w hw e).ι → M) : ∑ k, f k = ∑ i, ∑ j, f ⟨i,j⟩ := by
  change ∑ k : Σₗ i, (b i).ι, f k = _
  rw [← Equiv.sum_comp toLex, Fintype.sum_sigma]
  rfl

open OAI.NumberTheory.HeckeWeil.AR
variable [C.PureRects] [C.Length] [C.ProductLength]

/-- Length at any lexicographic endpoint. -/
theorem len_lex_endpoint {u u' v : C.Cut} (hu : u ≤ u') (hu' : u' ≤ X.full) (hv : v ≤ Y.full)
    (h : w.src = X * Y) (m : w.Mono) :
    len (w.map (u * Y.full ⊔ u' * v)) = len u * Y.rk + (len u' - len u) * len v := by
  rw [m.len_map (by
    rw [h]
    exact sup_le (Cut.mul_le_full (hu.trans hu') le_rfl) (Cut.mul_le_full hu' hv))]
  have e := len_val (u * Y.full) (u' * v)
  rw [Cut.mul_inf_mul_cut (hu.trans hu') hu' le_rfl hv, inf_of_le_left hu, inf_of_le_right hv,
    ProductLength.len_mul (hu.trans hu') hv, ProductLength.len_mul (hu.trans hu') le_rfl,
    ProductLength.len_mul hu' hv, Ob.len_full] at e
  rw [sub_mul, ← add_sub_assoc, eq_sub_iff_add_eq, add_comm]
  exact e

/-- Rank of an appended chain cell. -/
theorem mass_append [C.Complete] (m : w.Iso) (k : Σₗ i, (b i).ι) :
    (a.append b Z w hw m.epi).mass k = a.mass k.1 * (b k.1).mass k.2 := by
  have h : (a.lo k.1).val ≤ (a.hi k.1).val := a.le k.1
  unfold mass
  change len ((a.append b Z w hw m.epi).hi k).val - len ((a.append b Z w hw m.epi).lo k).val = _
  rw [append_hi, append_lo,
    len_lex_endpoint h (a.hi _).property ((b _).hi _).property hw.src m.mono,
    len_lex_endpoint h (a.hi _).property ((b _).lo _).property hw.src m.mono,
    add_sub_add_left_eq_sub, ← mul_sub]
  rfl

end OAI.NumberTheory.BSD.RADCOM.FChain
