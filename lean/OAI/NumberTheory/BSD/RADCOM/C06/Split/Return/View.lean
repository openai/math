module
public import OAI.NumberTheory.BSD.RADCOM.C06.Split.Return.Tail
public import OAI.NumberTheory.BSD.RADCOM.C03.Carpet.Standard
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Saturation
import OAI.NumberTheory.BSD.RADCOM.C03.Carpet.Block
import OAI.NumberTheory.BSD.RADCOM.Hub.Expr.API

/-!
# Properties of a shared tail carpet

Given a view identifying a carpet with a lattice system with shared tail.
Cylinder, rank and degree formulas. Every wire is integral and sums are
split. Indeed, for any regular cut, wire images are regular, with degree at
least original minus degree on intersection with kernel (old axiom applied
to evaluated and whiskered wire). Thus split injections preserve degree
exactly; this gives integrality on testing graph inclusion. Degree of a
block is now bounded above by sum via projection, bounded below by
supermodularity.

This verifies the sum/structural requirements for readiness. Grid is a
separate issue.
-/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Split.Tail.View
open Sheet Coh OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.BSD.RADCOM.Log

variable {I : Type 1} {W : Coh}
variable {A : W.Anchors I} {B : W.C.Ob} {s : System A B}
local notation "S" => studio I

variable [W.Strict] {P : Carpet (studio I)} (v : View s P) {x y : Expr I} {q : P.Cut x}

theorem bound (q : P.Cut x) : v.cut q ≤ (target A B x).full :=
  s.ms.le (v.mem q)

theorem regular (h : P.Reg q) : W.Reg (A.bun x * B) (v.cut q) :=
  s.reg ((v.reg _).mp h)

theorem cut_isometry (x : Expr I) : Isometry (fun q : P.Cut x => v.cut q) := by
  apply Isometry.of_dist_eq
  intro q r
  rw [Cut.dist_eq, dist_eq_d1, d1_eq_sub, d1_eq_sub, ← v.sup, ← v.inf,
    v.len_cut, v.len_cut]

theorem inj : Function.Injective (fun q : P.Cut x => v.cut q) :=
  (v.cut_isometry x).injective

theorem surj_reg {u} (h : u ∈ s.N x) :
    ∃ q : P.Cut x, P.Reg q ∧ v.cut q = u := by
  obtain ⟨q, rfl⟩ := v.surj (s.sub h)
  exact ⟨q, (v.reg q).mpr h, rfl⟩

theorem left (x : Expr I) (q : P.Cut y) :
    v.cut (P.left x q) = A.top x * v.cut q := by
  rw [Carpet.left, v.map, arrow_braid, v.right]
  exact map_swap_cyl (v.bound q) _

theorem box (q : P.Cut x) (r : P.Cut y) :
    v.cut (P.box q r) = Tail.right A B x (v.cut q) y ⊓ A.top x * v.cut r := by
  rw [Carpet.box, v.inf, v.right, v.left]

include v

theorem dense (x : Expr I) (d : s.M x ⊆ closure (s.N x)) :
    Dense {q : P.Cut x | P.Reg q} := by
  intro q
  rw [(v.cut_isometry x).isEmbedding.isInducing.closure_eq_preimage_closure_image]
  exact closure_mono (fun _ h => v.surj_reg h) (d (v.mem q))

theorem rk (x) : P.rk x = (A.host x).rk := by
  rw [Carpet.rk, ← v.len_cut, v.top, target, Ob.len_full, Ob.rk_mul, s.rk, mul_one]

theorem reg_map (f : (S).Hom x y) (h : P.Reg q) : P.Reg (P.map f q) := by
  rw [v.reg, v.map]
  exact s.ns.map f ((v.reg q).mp h)

/-- Degree supermodularity for wire images. -/
theorem supermod (f : (S).Hom x y) {r : P.Cut y} (h : P.Reg q) (k : P.Reg r) :
    P.deg q + P.deg r ≤ P.deg (q ⊓ P.comap f r) + P.deg (r ⊔ P.map f q) := by
  let g := OAI.NumberTheory.BSD.RADCOM.Log.Hom.eval A.val f
  have hg : g :ₒ A.bun x ⟶ A.bun y := Hom.on_eval ..
  have e : arrow A B f = W.η.arr (g * B.id) := by
    rwₒ [W.η.arr_mul, W.η.arr_idT]
  rw [v.deg, v.deg, v.deg, v.deg, v.inf, v.comap, v.sup, v.map, e]
  exact W.map_supermod (by wt) (v.regular h) (v.regular k)

theorem ker_image (f : (S).Hom x y) (h : P.Reg q) :
    P.deg q ≤ P.deg (q ⊓ P.comap f ⊥) + P.deg (P.map f q) := by
  simpa using v.supermod f h (P.reg_bot _)

theorem le_image (f : (S).Hom x y) (h : P.Reg q) (e : len (P.map f q) = len q) :
    P.deg q ≤ P.deg (P.map f q) := by
  have hz : q ⊓ P.comap f ⊥ = ⊥ := by
    rw [P.len_map] at e
    exact len_eq_zero.mp (by linarith only [e])
  simpa only [hz, P.deg_bot, zero_add] using v.ker_image f h

theorem deg_map_cancel {f : (S).Hom x y} {g : (S).Hom y x}
    (e : (S).comp g f = (S).id x) (h : P.Reg q) : P.deg (P.map f q) = P.deg q := by
  have hl := P.len_map_cancel e q
  have hl' := v.le_image g (v.reg_map f h) (by rw [P.map_cancel e, hl])
  rw [P.map_cancel e] at hl'
  exact le_antisymm hl' (v.le_image f h hl)

theorem integral (f : (S).Hom x y) : P.Integral f :=
  ⟨v.reg_map _ (P.reg_top _),
   (v.deg_map_cancel ((S).fst_pair _ f) (P.reg_top x)).ge⟩

theorem standard : P.Standard :=
  ⟨fun _ => v.integral _, fun _ _ => v.integral _, fun _ _ _ => v.integral _,
   fun _ _ _ => v.integral _, fun _ _ => v.integral _, fun _ _ _ => v.integral _,
   fun _ _ _ => v.integral _⟩

private theorem split_of_double {z} {i : (studio I).Hom x z} {j : (studio I).Hom y z}
    {a : (studio I).Hom z x} {b : (studio I).Hom z y} (d : (S).Double i j a b) :
    P.Split i j where
  reg q r := by
    constructor
    · intro h
      exact ⟨P.map_block_fst d q r ▸ v.reg_map a h, P.map_block_snd d q r ▸ v.reg_map b h⟩
    · rintro ⟨h, k⟩
      exact P.reg_sup (v.reg_map i h) (v.reg_map j k)
  deg {q r} h k := by
    have hb : P.Reg (P.block i j q r) :=
      P.reg_sup (v.reg_map i h) (v.reg_map j k)
    apply le_antisymm
    · have hl := v.ker_image b hb
      rwa [P.map_block_snd d, ← P.block_top_left d, ← P.block_inf d,
        inf_top_eq, inf_bot_eq, P.block_bot_right, v.deg_map_cancel d.pi h] at hl
    · have ej : P.comap j (P.map i q) = ⊥ :=
        (P.block_bot_right (j := j) (i := i) q ▸ P.comap_right_block d q ⊥)
      have hl := v.supermod j k (v.reg_map i h)
      rw [ej, inf_bot_eq, P.deg_bot, zero_add, v.deg_map_cancel d.pi h, add_comm] at hl
      exact hl

theorem split (x y) : P.Split ((S).inl x y) ((S).inr x y) :=
  v.split_of_double ((S).double x y)

/-- To get readiness it remains to check rank independence, grid laws
and density. -/
theorem ready (p : P.Pure) (g : P.Grid) (d : ∀ x, s.M x ⊆ closure (s.N x)) : P.Ready where
  toPure := p
  toGrid := g
  toStandard := v.standard
  split := v.split
  dense x := v.dense x (d x)

end OAI.NumberTheory.BSD.RADCOM.Split.Tail.View
