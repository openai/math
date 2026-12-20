module
public import OAI.NumberTheory.BSD.RADCOM.Hub.Compare.Anchors
public import OAI.NumberTheory.BSD.RADCOM.C06.Split.Cylinder
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Saturation
import OAI.NumberTheory.BSD.RADCOM.Hub.Expr.API
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Reg
import OAI.NumberTheory.BSD.RADCOM.Cat.ImageAdd

/-!
# Carpets from a sublattice with shared tail

The carpet construction for retained cuts also makes sense on an arbitrary set
of anchor letters, with retained generic and regular cuts given, without
requiring *all* old cuts to be retained. Use a tail bundle B of rank one (for
plain sublattices take the tensor unit). On expressions x, evaluate as a
bundle then attach one copy of B on the right; whisker wires by its identity.
Take a family of lattices of cuts stable under images and left cylinders.
This also gives preimages and right cylinders. For carpet input
(`Tail.System`), two such lattices M (generic) and N ⊆ M (regular), with
closedness and usc for the inherited degree.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Split.Tail
open Sheet Coh OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.BSD.RADCOM.Log

variable {I : Type 1} {W : Coh}
variable (A : W.Anchors I) (B : W.C.Ob)
section
variable {x y z : Expr I}

/-- Generic fiber with shared tail. -/
abbrev target (x : Expr I) : W.G.Ob := A.host x * gen B

/-- Wire whiskered on the right by the tail. -/
abbrev arrow (f : OAI.NumberTheory.BSD.RADCOM.Log.Hom x y) : W.G.Arr := A.arr f * (gen B).id

/-- Cylinder on the right (before the tail). -/
abbrev right (x : Expr I) (u : W.G.Cut) (y : Expr I) : W.G.Cut :=
  cyl (gen B) (A.host x) (A.host y) u

end

/-- Stable under lattice, wire image and left cylinder. -/
structure Stable (M : Expr I → Set W.G.Cut) : Prop where
  top (x) : (target A B x).full ∈ M x
  le {x u} : u ∈ M x → u ≤ (target A B x).full
  bot (x) : ⊥ ∈ M x
  sup {x u v} : u ∈ M x → v ∈ M x → u ⊔ v ∈ M x
  inf {x u v} : u ∈ M x → v ∈ M x → u ⊓ v ∈ M x
  map {x y u} (f : OAI.NumberTheory.BSD.RADCOM.Log.Hom x y) : u ∈ M x → (arrow A B f).map u ∈ M y
  left {y u} (x) : u ∈ M y → A.top x * u ∈ M (x*y)

structure System where
  bundle : W.Bundle B
  rk : (gen B).rk = 1
  M : Expr I → Set W.G.Cut
  N : Expr I → Set W.G.Cut
  ms : Stable A B M
  ns : Stable A B N
  sub {x} : N x ⊆ M x
  closed (x) : IsClosed (M x)
  reg {x u} : u ∈ N x → W.Reg (A.bun x * B) u
  usc (x) : IsClosed {z : W.G.Cut × ℝ | z.1 ∈ N x ∧ z.2 ≤ W.deg (A.bun x * B) z.1}

variable {x y z : Expr I}

attribute [local wt] Anchors.src_arr Anchors.tgt_arr

theorem on_arrow (f : OAI.NumberTheory.BSD.RADCOM.Log.Hom x y) :
    arrow A B f :ₒ target A B x ⟶ target A B y := by wt

variable [W.Strict]
local notation "S" => studio I

theorem target_eq (x : Expr I) : target A B x = gen (A.bun x * B) := by
  simp [target, gen, Anchors.host, W.η.ob_mul]

theorem arrow_id (x : Expr I) : arrow A B ((S).id x) = (target A B x).id := by
  simp [arrow, target, A.arr_eq, A.host_eq, Ob.id_mul]

theorem arrow_zero (x y : Expr I) :
    arrow A B (0 : (S).Hom x y) = (target A B x).zero (target A B y) := by
  simp [arrow, target, A.arr_eq, A.host_eq]

theorem arrow_comp (g : (S).Hom y z) (f : (S).Hom x y) :
    arrow A B ((S).comp g f) = arrow A B g ⊚ arrow A B f := by
  simp [arrow, A.arr_eq, Arr.comp_mul_id]

theorem arrow_sub (f g : (S).Hom x y) :
    arrow A B (f - g) = arrow A B f - arrow A B g := by
  simp [arrow, A.arr_eq, sub_eq_add_neg]

  exact Arr.sub_mul_arr (f := Hom.eval A.fiber f) (g := Hom.eval A.fiber g)
    ⟨by simp, by simp⟩ _

theorem arrow_transport (h : x = y) :
    arrow A B ((S).transport h) = (target A B x).id := by
  subst y; exact arrow_id ..

theorem arrow_braid (x y : Expr I) :
    arrow A B ((S).braid x y) = (A.host x).swap (A.host y) * (gen B).id := by
  simp [arrow, A.arr_eq, A.host_eq]

theorem target_mul (x y : Expr I) :
    target A B (x*y) = A.host x * A.host y * gen B := by
  simp [target, A.host_mul]

open Sheet.Arr Sheet.Ob

private theorem kern (x y : Expr I) :
    (arrow A B ((S).snd x y)).ker = (arrow A B ((S).inl x y)).im := by
  simp [arrow, A.arr_eq]
  rw [ker_mul_id, ker_snd, im_mul, im_inl, im_id]

variable {A B} {M : Expr I → Set W.G.Cut} {u : W.G.Cut}
variable (h : Stable A B M)

namespace Stable

include h

omit [W.Strict] in
theorem im (f : (S).Hom x y) : (arrow A B f).im ∈ M y := by
  rwₒ [← map_full (f := arrow A B f) (X := target A B x)]
  exact h.map _ (h.top _)

private theorem comap_snd (x) (hu : u ∈ M y) :
    (arrow A B ((S).snd x y)).comap u ∈ M (x ⊞ y) := by
  have E : (arrow A B ((S).snd x y)).map ((arrow A B ((S).inr x y)).map u) = u := by
    rwₒ [← map_comp, ← arrow_comp, (S).snd_inr, arrow_id, map_id, inf_of_le_left (h.le hu)]
  rw [← E, comap_map, kern]
  rw [(on_arrow A B ((S).snd x y)).src]
  exact h.sup (h.im _) (h.inf (h.map _ hu) (h.top _))

/-- Preimage comes for free. Take graph in a sum, impose membership
on second projection and project the intersection to first factor. -/
theorem comap (f : (S).Hom x y) (hu : u ∈ M y) : (arrow A B f).comap u ∈ M x := by
  have h' := h.map ((S).fst x y) <| h.inf (h.im ((S).pair ((S).id x) f)) (h.comap_snd x hu)
  rwₒ [← map_comap, ← map_comp, ← comap_comp, ← arrow_comp, ← arrow_comp,
    (S).fst_pair, (S).snd_pair, arrow_id, map_id, inf_of_le_left] at h'
  exact h'

theorem right_mem (y) (hu : u ∈ M x) : right A B x u y ∈ M (x*y) := by
  have h' := h.map ((S).braid y x) (h.left y hu)
  rw [arrow_braid] at h'
  exact h'

end Stable

namespace System

variable (s : System A B)

include s in
theorem bundle_mul (x : Expr I) : W.Bundle (A.bun x * B) := (A.bundle x).mul s.bundle

variable [W.Metric]

local instance rankLat (x : Expr I) : RankLat (s.M x) :=
  let : Lattice (s.M x) := Subtype.lattice (fun _ _ => s.ms.sup) (fun _ _ => s.ms.inf)
  let : BoundedOrder (s.M x) := {
    top := ⟨_, s.ms.top x⟩
    bot := ⟨_, s.ms.bot x⟩
    le_top u := s.ms.le u.property
    bot_le u := bot_le (a := u.val)
  }
  let : ValLat (s.M x) := {
    len u := len u.val
    len_mono _ _ h := len_mono h
    len_val u v := len_val u.val v.val
  }
  let := (Cut.isComplete ⟨_, fun _ h => s.ms.le h⟩ (s.closed x)).completeSpace_coe
  RankLat.of _ Cut.len_bot (fun _ _ => rfl)

def D (x : Expr I) : Deg (s.M x) ℝ where
  Reg u := u.val ∈ s.N x
  deg u := W.deg (A.bun x * B) u.val

theorem full (x) : (s.D x).Full where
  top := s.ns.top x
  sup := s.ns.sup
  inf := s.ns.inf
  bot := s.ns.bot x
  deg_bot := (s.bundle_mul x).deg_bot
  supermod hu hv := W.supermod (s.reg hu) (s.reg hv)
  closed := (s.usc x).preimage
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  bdd := let ⟨c, h⟩ := Coh.Metric.bdd (s.bundle_mul x)
         ⟨c, fun _ hu => h (s.reg hu)⟩

omit [W.Strict] [W.Metric] in
theorem bound (q : s.M x) : q.val ≤ (target A B x).full := s.ms.le q.property

omit [W.Strict] [W.Metric] in
theorem src_le (q : s.M x) (f : (S).Hom x y) :
    q.val ≤ (arrow A B f).src.full :=
  (on_arrow A B f).src.symm ▸ s.bound q

omit [W.Strict] in
theorem len_top (x) : len (⊤ : s.M x) = (A.host x).rk := by
  change (target A B x).rk = _
  rw [target, Ob.rk_mul, s.rk, mul_one]

def seed : Builder.Seed (S).toPreadd (fun x => s.M x) where
  map f q := ⟨_, s.ms.map f q.property⟩
  comap f q := ⟨_, s.ms.comap f q.property⟩
  gc f q _ := map_le_iff_le_comap (s.src_le q f)
  map_id q := Subtype.ext (show (arrow A B _).map q.val = _ from by
    rw [arrow_id, map_id, inf_of_le_left (s.bound q)])
  map_comp f g q := Subtype.ext (show (arrow A B _).map q.val = _ from by
    rw [arrow_comp, map_comp])
  map_zero _ _ q := Subtype.ext (show (arrow A B _).map q.val = _ from by
    rw [arrow_zero, map_zero_arr]; rfl)
  map_sub f g q := by
    change (arrow A B _).map q.val ≤ (arrow A B f).map q.val ⊔ (arrow A B g).map q.val
    rw [arrow_sub]
    exact map_sub_le _ _ _

def times (q : s.M x) (y : Expr I) : s.M (x*y) :=
  ⟨_, s.ms.right_mem y q.property⟩

theorem map_transport_val (h : x = y) (q : s.M x) :
    (s.seed.map ((S).transport h) q).val = q.val := by
  rw [show (s.seed.map _ q).val = (arrow A B _).map q.val from rfl]
  rw [arrow_transport, map_id, inf_of_le_left (s.bound q)]

theorem times_one (q : s.M x) :
    s.seed.map ((S).transport (mul_one x)) (s.times q 1) = q := by
  apply Subtype.ext; rw [s.map_transport_val]
  change right A B x q.val 1 = _
  rw [right, A.host_one, cyl_one (s.bound q)]

theorem times_mul (q : s.M x) (y z : Expr I) :
    s.seed.map ((S).transport (mul_assoc x y z)) (s.times (s.times q y) z) =
      s.times q (y*z) := by
  apply Subtype.ext; rw [s.map_transport_val]
  change right A B _ (right A B _ _ _) _ = right A B _ _ _
  rw [right, right, right, A.host_mul, A.host_mul, cyl_cyl (s.bound q)]

theorem times_map (f : (S).Hom x y) (q : s.M x) (z : Expr I) :
    s.times (s.seed.map f q) z = s.seed.map ((S).tensor f ((S).id z)) (s.times q z) := by
  apply Subtype.ext
  change right A B _ ((arrow A B f).map _) _ = (arrow A B _).map (right A B _ _ _)
  have e : arrow A B ((S).tensor f ((S).id z)) = A.arr f * (A.host z).id * (gen B).id := by
    simp [arrow, A.arr_eq, A.host_eq]
  rw [e, right, right, map_cyl (A.on_arr f) (B' := gen B) (by wt) (s.bound q)]

theorem map_whisker_times_le (q : s.M x) (g : (S).Hom y z) :
    s.seed.map ((S).whisker x g) (s.times q y) ≤ s.times q z := by
  change (arrow A B _).map (right A B _ _ _) ≤ right A B _ _ _
  have e : arrow A B ((S).whisker x g) = (A.host x).id * A.arr g * (gen B).id := by
    simp [arrow, A.arr_eq, A.host_eq]
  rw [e]
  exact map_spec_cyl (A.on_arr g) (s.bound q)

/-- Carpet from shared tail cut lattices. -/
def carpet : Carpet S where
  Cut x := s.M x
  D := s.D
  full := s.full
  toSeed := s.seed
  rank_nullity f q v := ((arrow A B f).gap_map (s.src_le q f) v.val).symm
  rk_one := (s.len_top 1).trans (by rw [A.host_one, Ob.rk_one])
  right := s.times
  len_right q y := by
    change len (right A B _ _ y) = _ * len (⊤ : s.M y)
    rw [s.len_top, right, len_cyl (s.bound q)]
    rfl
  right_top x y := by
    apply Subtype.ext
    change right A B x (target A B x).full y = (target A B _).full
    rw [right, target_mul, target, cyl_full]
  right_sup _ _ _ := Subtype.ext (cyl_sup ..)
  right_one := s.times_one
  right_mul := s.times_mul
  right_map := s.times_map
  map_whisker_right_le := s.map_whisker_times_le

end System

/-- Identification of a carpet as the carpet from the tail system. -/
structure View (s : System A B) (P : Carpet S) where
  cut {x : Expr I} : P.Cut x → W.G.Cut
  mem {x : Expr I} (q : P.Cut x) : cut q ∈ s.M x
  surj {x : Expr I} {u : W.G.Cut} : u ∈ s.M x → ∃ q : P.Cut x, cut q = u
  le {x : Expr I} (q r : P.Cut x) : cut q ≤ cut r ↔ q ≤ r
  top (x : Expr I) : cut (⊤ : P.Cut x) = (target A B x).full
  bot (x : Expr I) : cut (⊥ : P.Cut x) = ⊥
  inf {x : Expr I} (q r : P.Cut x) : cut (q ⊓ r) = cut q ⊓ cut r
  sup {x : Expr I} (q r : P.Cut x) : cut (q ⊔ r) = cut q ⊔ cut r
  map {x y : Expr I} (f : (S).Hom x y) (q) : cut (P.map f q) = (arrow A B f).map (cut q)
  comap {x y : Expr I} (f : (S).Hom x y) (q) : cut (P.comap f q) = (arrow A B f).comap (cut q)
  right {x : Expr I} (q : P.Cut x) (y : Expr I) : cut (P.right q y) = Tail.right A B x (cut q) y
  len_cut {x : Expr I} (q : P.Cut x) : len (cut q) = len q
  reg {x : Expr I} (q : P.Cut x) : P.Reg q ↔ cut q ∈ s.N x
  deg {x : Expr I} (q : P.Cut x) : P.deg q = W.deg (A.bun x * B) (cut q)

def System.view [W.Metric] (s : System A B) : View s s.carpet where
  cut := Subtype.val
  mem := Subtype.property
  surj h := ⟨⟨_, h⟩, rfl⟩
  le _ _ := Iff.rfl
  top _ := rfl
  bot _ := rfl
  inf _ _ := rfl
  sup _ _ := rfl
  map _ _ := rfl
  comap _ _ := rfl
  right _ _ := rfl
  len_cut _ := rfl
  reg _ := Iff.rfl
  deg _ := rfl

end OAI.NumberTheory.BSD.RADCOM.Split.Tail
