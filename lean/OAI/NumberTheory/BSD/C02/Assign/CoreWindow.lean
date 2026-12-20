module

public import OAI.NumberTheory.BSD.C02.Assign.Core
public import OAI.NumberTheory.BSD.C02.Win.Laws
import OAI.NumberTheory.BSD.C02.Assign.CoreSlotsVec
import OAI.NumberTheory.BSD.C02.PriceSpace.Algebra

/-!
# Windows for the core

First make the ambient box on an interval `[x,y]`, using operations on
copies already developed. Take a *fixed* ordered pair of representative
subspaces for `x,y`. We can lift box elements (on slots of copies) to
representatives bounded between the corresponding stacks of subspaces.
Moreover we may cut down to a complement, making bottom and top match
the ordinary subspace model. This gives a relation of the kind used to
transfer validity of window identities, including closure under slicing:
an axis-supported representative yields its corresponding block
projection, again a representative, by the grading argument in
`CoreSlotsVec`. Apply HSP and restrict to embedded boxes.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.C02

open HeckeWeil.G (Slots)
open Win (Box)

variable {I : Type 1} {K Site : Type} [Field K] [CharZero K]
variable {a : Atmos I K} [a.Air] {C : Catalog Site}
variable {A : Row I} {R : Rack C}

namespace WOps

variable (W : WOps a C) [WAlgebra W]

private theorem stack_inj (L : Slot) : Function.Injective (W.stack L (R := R) (A := A)) := by
  suffices h : ∀ (J : Slot) (T : J.Tree), Function.Injective (W.stackTree J T (R := R) (A := A)) from
    h L L.tree
  intro J T
  induction T with
  | one =>
    intro x y h
    rw [stackTree, stackTree] at h
    exact funext (fun _ => W.perm_inj _ h)
  | @add J M T U ih ih' =>
    intro x y h
    rw [stackTree, stackTree] at h
    have e := W.perm_inj _ h
    have m := (Row.Match.const (U := a.U) J M).mul_right A
    have l := congrArg (W.pr m) e
    have r := congrArg (W.res m) e
    rw [pr_sum, pr_sum] at l
    rw [res_sum, res_sum] at r
    exact funext fun
      | .inl j => congrFun (ih l) j
      | .inr i => congrFun (ih' r) i
  | @via J M p T ih =>
    intro x y h
    rw [stackTree, stackTree] at h
    funext i
    obtain ⟨j,rfl⟩ := p.surjective i
    exact congrFun (ih (W.perm_inj _ h)) j

private abbrev constant (L : Slot) (x : W R A) := W.stack L (fun _ => x)

private theorem perm_constant (L J : Slot) (p : L ≃ J) (x : W R A) :
    W.perm (Row.copyPerm L J A p) (W.constant L x) = W.constant J x :=
  (W.perm_stack L J p (fun _ => .refl A) (fun _ => x)).trans
    (congrArg _ (funext fun _ => W.perm_refl x))

variable {x y : W R A}

private abbrev Wind (L : Slot) (x y : W R A) :=
  Set.Icc (W.constant L x) (W.constant L y)

private theorem wind_mix (L : Slot) (g : L.GLQ) (z : W.Wind L x y) :
    W.act (.mix a L A g) z.val ∈ W.Wind L x y :=
  ⟨(W.mix_stack_const L g x).symm.trans_le (W.act_mono _ z.prop.1),
    (W.act_mono _ z.prop.2).trans_eq (W.mix_stack_const L g y)⟩

private theorem wind_perm (L J : Slot) (p : L ≃ J) (z : W.Wind L x y) :
    W.perm (Row.copyPerm L J A p) z.val ∈ W.Wind J x y :=
  ⟨(W.perm_constant L J p x).symm.trans_le (W.perm_mono _ z.prop.1),
    (W.perm_mono _ z.prop.2).trans_eq (W.perm_constant L J p y)⟩

private theorem wind_block (L J : Slot) (z : L → W.Wind J x y) :
    W.perm (Row.prodAssoc L.row J.row A).symm (W.stack L (fun i => (z i).val)) ∈
      W.Wind (L*J) x y :=
  ⟨(W.fuse_stack L J (fun _ _ => x)).symm.trans_le
      (W.perm_mono _ (W.stack_mono L (fun i => (z i).prop.1))),
    (W.perm_mono _ (W.stack_mono L (fun i => (z i).prop.2))).trans_eq
      (W.fuse_stack L J (fun _ _ => y))⟩

/-- Ambient interval box. -/
@[implicit_reducible] private def wind (h : x ≤ y) : Box where
  L L := W.Wind (.ofSlots L) x y
  bounds L :=
    letI : Fact (W.constant (.ofSlots L) x ≤ W.constant (.ofSlots L) y) :=
      ⟨W.stack_mono _ (fun _ => h)⟩
    inferInstance
  mix L g z := ⟨_, W.wind_mix (.ofSlots L) g z⟩
  perm L J p z := ⟨_, W.wind_perm (.ofSlots L) (.ofSlots J) p z⟩
  block L J z := ⟨_, W.wind_block (.ofSlots L) (.ofSlots J) z⟩

private theorem wind_axisInj (h : x ≤ y) : (W.wind h).AxisInj := by
  intro L J i z t e
  have hv := congrArg Subtype.val e
  have hp : (L.only i z ⊥ i).val = (L.only i t ⊥ i).val :=
    congrFun (W.stack_inj (.ofSlots L) (W.perm_inj _ hv)) i
  simpa [Slots.only] using Subtype.ext hp

end WOps

namespace Assign.LinearTray

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

private theorem diag_mono (L : Slots) {X Y : Submodule ℚ V} (h : X ≤ Y) :
    diag L X ≤ diag L Y :=
  fun _ hz => (mem_diag ..).mpr fun i => h ((mem_diag ..).mp hz i)

private theorem perm_diag (L J : Slots) (p : L ≃ J) (X : Submodule ℚ V) :
    (Win.Box.subspaces V).perm L J p (diag L X) = diag J X := by
  apply Submodule.ext
  intro z
  rw [Win.Box.mem_perm, mem_diag, mem_diag]
  exact Equiv.forall_congr p (fun _ => Iff.rfl)

private theorem block_diag (L J : Slots) (X : Submodule ℚ V) :
    (Win.Box.subspaces V).block L J (fun _ => diag J X) = diag (L.prod J) X := by
  apply Submodule.ext
  intro z
  rw [Win.Box.mem_block, mem_diag]
  simp only [mem_diag]
  exact ⟨fun h p => h p.1 p.2, fun h i j => h (i,j)⟩

private theorem block_mono (L J : Slots) :
    Monotone ((Win.Box.subspaces V).block L J) :=
  fun _ _ h _ hz => (Win.Box.mem_block ..).mpr fun i => h i ((Win.Box.mem_block ..).mp hz i)

private theorem proj_diag (L J : Slots) (i : L) (X : Submodule ℚ V) :
    (diag (L.prod J) X).map (proj L J i) = diag J X := by
  apply Submodule.ext
  intro z
  rw [mem_diag]
  constructor
  · rintro ⟨v,hv,rfl⟩ j
    exact (mem_diag ..).mp hv (i,j)
  · intro h
    exact ⟨fun p => z p.2, (mem_diag ..).mpr (fun p => h p.2), rfl⟩

/-- An axis-supported representative on blocks is itself a block. -/
private theorem axis_block (L J : Slots) (i : L) (X Y : Submodule ℚ V)
    (Z : Submodule ℚ (L.prod J → V))
    (lo : diag (L.prod J) X ≤ Z)
    (hi : Z ≤ (Win.Box.subspaces V).block L J (L.only i (diag J Y) (diag J X))) :
    (Win.Box.subspaces V).block L J (L.only i (Z.map (proj L J i)) (diag J X)) = Z := by
  rw [← block_diag] at lo
  let f := (LinearEquiv.curry ℚ V L J).toLinearMap
  let Z' := Z.map f
  have lo' : diag L (diag J X) ≤ Z' := by
    intro v hv
    exact ⟨fun p => v p.1 p.2, lo hv, rfl⟩
  have hi' : Z' ≤ stack L (L.only i (diag J Y) (diag J X)) := by
    rintro _ ⟨v,hv,rfl⟩
    exact hi hv
  change (stack L _).comap f = Z
  rw [show proj L J i = (LinearMap.proj i).comp f from rfl, Submodule.map_comp,
    axis L i (diag J X) (diag J Y) (Z.map f) lo' hi']
  exact Z.comap_map_eq_of_injective (LinearEquiv.injective _)

end Assign.LinearTray

namespace WOps.Realizer
open scoped RowModel
open Assign.LinearTray Win.Box

variable {W : WOps a C} [WAlgebra W] {x y : W R A} {h : x ≤ y}

/-- Fixed endpoints and complementary space. -/
private structure Setting (M : W.Realizer R) (h : x ≤ y) where
  X : Submodule ℚ (M.F.V A)
  Y : Submodule ℚ (M.F.V A)
  hx : M.Rep x X
  hy : M.Rep y Y
  le : X ≤ Y
  V : Submodule ℚ (M.F.V A)
  disj : Disjoint X V
  span : X ⊔ V = Y

omit [WAlgebra W] in
private theorem exists_setting (M : W.Realizer R) (h : x ≤ y) :
    Nonempty (Setting M h) := by
  obtain ⟨X,Y,hx,hy,le⟩ := M.reps_le h
  obtain ⟨V,d,s⟩ := exists_complement le
  exact ⟨X,Y,hx,hy,le,V,d,s⟩

namespace Setting
variable {M : W.Realizer R} (s : Setting M h)
variable {L J : Slots}

private structure Fits (z : W.wind h L) (Z : Submodule ℚ (L → M.F.V A)) : Prop where
  rep : M.SlotRep (.ofSlots L) z.val Z
  lo : diag L s.X ≤ Z
  hi : Z ≤ diag L s.Y

private theorem bot (L : Slots) : s.Fits ⊥ (diag L s.X) :=
  ⟨M.rep_stack _ (fun _ => s.hx), le_rfl, diag_mono L s.le⟩

private theorem top (L : Slots) : s.Fits ⊤ (diag L s.Y) :=
  ⟨M.rep_stack _ (fun _ => s.hy), diag_mono L s.le, le_rfl⟩

private theorem total (z : W.wind h L) : ∃ Z, s.Fits z Z := by
  obtain ⟨Z,k,lo,hi⟩ :=
    (s.bot L).rep.interval (s.top L).rep (diag_mono L s.le) z.prop.1 z.prop.2
  exact ⟨Z,k,lo,hi⟩

variable {s}
variable {z t : W.wind h L} {Z T : Submodule ℚ (L → M.F.V A)}

private theorem Fits.sep (p : s.Fits z Z) (q : s.Fits t T)
    (e : cut L s.V Z ≤ cut L s.V T) : z ≤ t :=
  p.rep.le q.rep (le_of_cut_le s.span p.lo p.hi q.lo e)

private theorem Fits.inf (p : s.Fits z Z) (q : s.Fits t T) :
    s.Fits (z ⊓ t) (Z ⊓ T) :=
  ⟨p.rep.inf q.rep, le_inf p.lo q.lo, inf_le_left.trans p.hi⟩

private theorem Fits.sup (p : s.Fits z Z) (q : s.Fits t T) :
    s.Fits (z ⊔ t) (Z ⊔ T) :=
  ⟨p.rep.sup q.rep, p.lo.trans le_sup_left, sup_le p.hi q.hi⟩

private theorem Fits.rotate (p : s.Fits z Z) (g : L.GLQ) :
    s.Fits ((W.wind h).mix L g z) (mix L g Z) :=
  ⟨p.rep.mix g,
    (mix_diag L g s.X).symm.trans_le (Submodule.map_mono p.lo),
    (Submodule.map_mono p.hi).trans_eq (mix_diag L g s.Y)⟩

private theorem Fits.permute (p : s.Fits z Z) (e : L ≃ J) :
    s.Fits ((W.wind h).perm L J e z) ((subspaces _).perm L J e Z) :=
  ⟨p.rep.perm (.ofSlots J) e,
    (perm_diag L J e s.X).symm.trans_le (Submodule.map_mono p.lo),
    (Submodule.map_mono p.hi).trans_eq (perm_diag L J e s.Y)⟩

variable (s)

private theorem blocks (L J : Slots) {f : L → W.wind h J} {F}
    (p : ∀ i, s.Fits (f i) (F i)) :
    s.Fits ((W.wind h).block L J f) ((subspaces _).block L J F) :=
  ⟨M.rep_block (.ofSlots L) (.ofSlots J) (fun i => (p i).rep),
    (block_diag L J s.X).symm.trans_le (block_mono L J (fun i => (p i).lo)),
    (block_mono L J (fun i => (p i).hi)).trans_eq (block_diag L J s.Y)⟩

private def wing (L J : Slots) (i : L) (Z : Submodule ℚ (J → M.F.V A)) :=
  (subspaces _).block L J (L.only i Z (diag J s.X))

private theorem wing_fits (L J : Slots) (i : L)
    {z : W.wind h J} {Z} (p : s.Fits z Z) :
    s.Fits ((W.wind h).axis L J i z) (s.wing L J i Z) := by
  refine s.blocks L J (fun k => ?_)
  unfold Slots.only
  split
  · exact p
  · exact s.bot J

omit [WAlgebra W] in
private theorem cut_wing (L J : Slots) (i : L) (Z : Submodule ℚ (J → M.F.V A)) :
    cut (L.prod J) s.V (s.wing L J i Z) =
      (subspaces s.V).axis L J i (cut J s.V Z) := by
  rw [wing, cut_block]
  apply congrArg
  funext k
  unfold Slots.only
  split
  · rfl
  · exact cut_lo J s.disj

private theorem project_box (L J : Slots) (i : L)
    {z : W.wind h (L.prod J)} {Z} (p : s.Fits z Z) :
    ∃ t : W.wind h J, s.Fits t (Z.map (proj L J i)) := by
  obtain ⟨v,hv⟩ := SlotRep.project_block (L := .ofSlots L) (J := .ofSlots J) p.rep i
  have lo := (proj_diag L J i s.X).symm.trans_le (Submodule.map_mono p.lo)
  have hi := (Submodule.map_mono p.hi).trans_eq (proj_diag L J i s.Y)
  exact ⟨⟨v, (s.bot J).rep.le hv lo, hv.le (s.top J).rep hi⟩, hv, lo, hi⟩

private theorem on_wing (L J : Slots) (i : L)
    {z : W.wind h (L.prod J)} {Z} (p : s.Fits z Z)
    (hi : Z ≤ s.wing L J i (diag J s.Y)) :
    ∃ t T, s.Fits t T ∧ (W.wind h).axis L J i t = z ∧ s.wing L J i T = Z := by
  obtain ⟨t,q⟩ := s.project_box L J i p
  have e := axis_block L J i s.X s.Y Z p.lo hi
  exact ⟨t,_,q,Subtype.ext ((s.wing_fits L J i q).rep.eq p.rep e),e⟩

/-- Cover of the interval box by (a subalgebra of) genuine subspaces. -/
private def cover : (W.wind h).Rel (subspaces s.V) where
  r {L} z u := ∃ Z, s.Fits z Z ∧ cut L s.V Z = u
  bot L := ⟨_, s.bot L, cut_lo L s.disj⟩
  top L := ⟨_, s.top L, cut_hi L s.span⟩
  inf := by
    rintro L z t _ _ ⟨Z,p,rfl⟩ ⟨T,q,rfl⟩
    exact ⟨_, p.inf q, cut_inf ..⟩
  sup := by
    rintro L z t _ _ ⟨Z,p,rfl⟩ ⟨T,q,rfl⟩
    exact ⟨_, p.sup q, cut_sup s.span p.lo p.hi q.lo⟩
  mix := by
    rintro L g z _ ⟨Z,p,rfl⟩
    exact ⟨_, p.rotate g, cut_mix ..⟩
  perm := by
    rintro L J e z _ ⟨Z,p,rfl⟩
    exact ⟨_, p.permute e, cut_perm ..⟩
  block := by
    intro L J f u k
    choose Z p e using k
    exact ⟨_, s.blocks L J p, (cut_block ..).trans (congrArg _ (funext e))⟩
  slice := by
    rintro L J i z _ ⟨Z,p,rfl⟩
    obtain ⟨t,T,q,et,eT⟩ :=
      s.on_wing L J i (p.inf (s.wing_fits L J i (s.top J))) inf_le_right
    rw [← (W.wind_axisInj h).eq_slice et]
    refine ⟨T, q, (inj_subspaces _).eq_slice ?_⟩
    rw [← s.cut_wing, eT, cut_inf, s.cut_wing, cut_hi J s.span]

include s in
private theorem valid : (W.wind h).Valid := by
  have cov : s.cover.Covers :=
    { lift := by
        intro L z
        obtain ⟨Z,p⟩ := s.total z
        exact ⟨_, _, p, rfl⟩
      eq := by
        rintro L z t _ ⟨Z,p,rfl⟩ ⟨T,q,e⟩
        exact (p.sep q e.ge).antisymm (q.sep p e.le) }
  intro X L t u
  exact cov.valid (fun _ _ k => k _) t u

end Setting
end WOps.Realizer

namespace WOps
variable [Win.Box.HSP] (W : WOps a C) [WCore W]

public theorem windowed : W.toRowWeb.Windowed where
  axis L i _ _ _ := W.stack_axis L i
  mix_fuse := by
    intro L J R A g x
    rw [W.toRowWeb_reindex, W.toRowWeb_reindex]
    change W.act _ (W.act (.mix a L (J.row * A) g) x) = W.act _ (W.act _ x)
    rw [← W.act_trans, ← W.act_trans, Change.mix_fuse]
  rep := by
    intro R A x y h B e inj bot top inf sup mix perm block
    have mono (T : Slot) : Monotone (e T) := by
      intro u v k
      rw [← inf_eq_left, ← inf, inf_eq_left.mpr k]
    let f : B.Hom (W.wind h) :=
      { app := fun L u => ⟨e (.ofSlots L) u,
          (bot (.ofSlots L)).symm.trans_le (mono _ bot_le),
          (mono _ le_top).trans_eq (top _)⟩
        map_bot := fun L => Subtype.ext (bot (.ofSlots L))
        map_top := fun L => Subtype.ext (top (.ofSlots L))
        map_inf := fun L u v => Subtype.ext (inf (.ofSlots L) u v)
        map_sup := fun L u v => Subtype.ext (sup (.ofSlots L) u v)
        map_mix := fun L g u => Subtype.ext (mix (.ofSlots L) g u)
        map_perm := fun L J p u => Subtype.ext
          ((perm (.ofSlots L) (.ofSlots J) p u).trans (W.toRowWeb_reindex _ _))
        map_block := fun L J u => Subtype.ext
          ((block (.ofSlots L) (.ofSlots J) u).trans (W.toRowWeb_reindex _ _)) }
    have hf (L) : Function.Injective (f L) :=
      fun _ _ k => inj (.ofSlots L) (congrArg Subtype.val k)
    obtain ⟨s⟩ := (W.model R).exists_setting h
    obtain ⟨r⟩ := (Win.Box.HSP.linear s.valid).rep
    exact ⟨r.restrict f hf⟩

end WOps
end OAI.NumberTheory.BSD.C02
