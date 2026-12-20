module
public import OAI.NumberTheory.BSD.RADCOM.C07.C.Unary.Slot
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.TotalTensor
public import OAI.NumberTheory.BSD.RADCOM.Pencil.ProdDefs
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Push
import OAI.NumberTheory.BSD.RADCOM.Pencil.Tens
import OAI.NumberTheory.BSD.RADCOM.Pencil.Cut.Multi

/-!
# Local comparison equation for the rotation link
-/

public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Rot

open Sheet Pen Filter Topology
open OAI.NumberTheory.HeckeWeil.AR

set_option maxHeartbeats 60000


variable {T : Tower} {C D : Sheet} [C.Tensor]

/-- The comparison at one width d, in terms of:
* X: the old value at d;
* H: joint with the test, with A denoting the test part at sep;
* P, U: normalizing spectators;
* e: embedding of copies of A*P in U. -/
structure Comparison (s : Slot) (d : HMat ℕ) (X : C.Ob) (H : Pen T C)
    (A P U : C.Ob) (e : Fin s.count → C.Arr) (χ : C.Arr) : Prop where
  good : s.Good
  hi : s.hi d ∈ H.dom
  lo : s.lo d ∈ H.dom
  sep : s.sep d ∈ H.dom
  obj : H.obj (s.sep d) = X * A
  row : StackRow (H.obj (s.lo d)) (H.obj (s.hi d))
    (fun i => H.map (s.lo d) (s.hi d) (s.rho T i))
  emb : SubRow (A * P) U e
  on : χ :ₒ H.obj (s.hi d) * P ⟶ X * U
  eq (i) : χ ⊚ (H.map (s.lo d) (s.hi d) (s.rho T i) * P.id) =
    (X.id * e i) ⊚ (H.map (s.lo d) (s.sep d) (s.tau T i) * P.id)

namespace Comparison

variable {s : Slot} {d : HMat ℕ} {X Y A P U : C.Ob} {F H K : Pen T C}
  {e : Fin s.count → C.Arr} {χ ψ : C.Arr}

theorem exists_of_pair [T.Laws] [Steps] {ℓ : C.LocLen} [ℓ.Strict]
    (hp : s.L.Pair F H ℓ) (hs : s.Good) (hd : s.old d ∈ F.dom)
    (hsep : s.sep d ∈ H.dom) (hobj : H.obj (s.sep d) = X * A) (he : SubRow (A * P) U e) :
    ∃ a, Comparison s d X H A P U e a := by
  have hr := hs.rho_row hp hd
  have hg (i) : (X.id * e i) ⊚ (H.map (s.lo d) (s.sep d) (s.tau T i) * P.id) :ₒ
      H.obj (s.lo d) * P ⟶ X * U := by
    have := he.on i
    wt
  obtain ⟨a,ha,hag⟩ := (hr.mul_right P).desc hg
  exact ⟨a,hs,hs.hi_mem hp hd,hs.lo_mem hp hd,hsep,hobj,hr,he,ha,hag⟩

variable (h : Comparison s d X H A P U e χ)
include h

theorem small_ker [T.Laws] [C.Length] [C.Biexact] (hl : H.Lex) :
    len χ.ker ≤ (H.obj (s.lo d) * P).rk := by
  have hh := (hl.tensR P.flat).toSeparated
  have hd := (hl.width h.sep).on.sub (hl.width h.lo).on
  have hb := hh.sum_ker_le_univ (ℓ := Length.loc C) hd (h.good.sep_step d)
    h.lo trivial (h.good.tau_pairwise T d)
  rw [add_sub_cancel] at hb
  have he : SubRow (H.obj (s.sep d) * P) (X * U) (fun i => X.id * e i) := by
    rw [h.obj, mul_assoc]
    exact h.emb.mul_left X
  rw [(h.row.mul_right P).ker_length he (fun i => by wt) h.on h.eq]
  exact hb

theorem ker_le [T.Laws] [C.Length] [C.Biexact] (hl : H.Lex) :
    len χ.ker ≤ χ.src.rk / s.count := by
  have hc : 0 < (s.count : ℝ) := by unfold Slot.count Geo.Plan.count; positivity
  rw [h.on.src, (h.row.mul_right P).rk, Nat.card_fin, mul_div_cancel_left₀ _ hc.ne']
  exact h.small_ker hl

/-- Naturality of comparison: if β extends α across the test, the diagram
with α at the old value and β at the shifted value commutes. -/
theorem natural [T.Laws] [Steps] (k : Comparison s d Y K A P U e ψ)
    {α : C.Arr} (ha : α :ₒ X ⟶ Y) {β : HMat ℕ → C.Arr} (hb : H.Hom K β)
    (hs : β (s.sep d) = α * A.id) :
    ψ ⊚ (β (s.hi d) * P.id) = (α * U.id) ⊚ χ := by
  have h1 := h.on
  have h2 := k.on
  have h3 := hb.on ⟨h.hi,k.hi⟩
  refine (h.row.mul_right P).cancel (Z := Y * U) (by wt) (by wt) fun i => ?_
  have hb' := hb.tensR (show P.id :ₒ P ⟶ P by wt)
  have hρ := hb'.natural ⟨h.lo,k.lo⟩ ⟨h.hi,k.hi⟩ (h.good.rho_mem T d i)
  have hτ := hb'.natural ⟨h.lo,k.lo⟩ ⟨h.sep,k.sep⟩ (h.good.tau_mem T d i)
  rw [tensR_map, tensR_map] at hρ hτ
  have := h.emb.on i
  rwₒ [Arr.comp_assoc, ← hρ, ← Arr.comp_assoc, k.eq, Arr.comp_assoc, hτ,
    Arr.comp_assoc _ χ, h.eq, ← Arr.comp_assoc, ← Arr.comp_assoc (α * _),
    hs, mul_assoc α, ← Ob.id_mul A, ← Arr.comp_mul_comp, ← Arr.comp_mul_comp (f := α)]
  rwₒ [Arr.id_comp, Arr.comp_id, Arr.comp_id, Arr.id_comp]

/-- Tensoring with passive factor. -/
theorem joint [T.Laws] [Steps] (hf : F.Act) (hj : K.Joint F H)
    {u} (hu : u ∈ F.dom) :
    Comparison s (u+d) (F.obj u * X) K A P U e ((F.obj u).id * χ) := by
  have hm {v a} (hv : v ∈ H.dom) (ha : a ∈ T.H (v - s.lo d)) :
      K.map (u + s.lo d) (u + v) a = (F.obj u).id * H.map (s.lo d) v a := by
    simpa only [one_mul,hf.map_one hu] using hj.map hu hu h.lo hv (T.one_at u) ha
  refine ⟨h.good,?_,?_,?_,?_,?_,h.emb,?_,?_⟩ <;>
    simp only [Slot.hi_add, Slot.lo_add, Slot.sep_add, hj.obj hu h.hi, hj.obj hu h.lo]
  · exact hj.mem hu h.hi
  · exact hj.mem hu h.lo
  · exact hj.mem hu h.sep
  · rw [hj.obj hu h.sep, h.obj, mul_assoc]
  · simp_rw [hm h.hi (h.good.rho_mem T d _)]
    exact h.row.mul_left _
  · have := h.on
    wt
  · intro i
    have := h.on
    have h1 := h.obj
    have h2 := h.emb.on i
    rwₒ [hm h.hi (h.good.rho_mem ..), hm h.sep (h.good.tau_mem ..), Ob.id_mul]
    simp only [mul_assoc]
    rwₒ [← Arr.comp_mul_comp, ← Arr.comp_mul_comp, h.eq]

theorem push [D.Tensor] (η : C.Map D) [η.Total] [η.MidExact] [η.Sym] [η.StrictMul] :
    Comparison s d (η.ob X) (H.push η) (η.ob A) (η.ob P) (η.ob U)
      (fun i => η.arr (e i)) (η.arr χ) where
  good := h.good
  hi := h.hi
  lo := h.lo
  sep := h.sep
  obj := by rw [push_obj, h.obj, η.ob_mulT]
  row := h.row.map η
  emb := by rw [← η.ob_mulT]; exact h.emb.map η
  on := by have := h.on; wt
  eq i := by
    have := h.on
    have h1 := h.obj
    have h2 := h.emb.on i
    rwₒ [push_map, push_map, ← η.arr_idT, ← η.arr_idT, ← η.arr_mulT,
      ← η.arr_mulT, ← η.arr_mulT, ← η.arr_compT, ← η.arr_compT, h.eq]

end Comparison
end OAI.NumberTheory.BSD.RADCOM.Rot
