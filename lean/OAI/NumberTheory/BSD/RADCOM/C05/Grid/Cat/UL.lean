module
public import OAI.NumberTheory.BSD.RADCOM.C05.Grid.UL
public import OAI.NumberTheory.BSD.RADCOM.C05.Grid.Cat.Join
public import OAI.NumberTheory.BSD.RADCOM.Cat.UP.Extras
public import OAI.NumberTheory.BSD.RADCOM.C05.Grid.Cat.ResTest
public import OAI.NumberTheory.BSD.RADCOM.Cat.UP.StackOps

/-!
# Ultralimits of grids

A grid is a pointwise ultralimit if at valid nodes and edges the data upstairs
fit and have that ultralimit. This does not constrain the unused portions
of any grids. The condition is closed under freezing and tensor amplification.
Laws, regularity, cuts etc. pass to such limits.
-/

public section

namespace OAI.NumberTheory.BSD.RADCOM.C05

open Sheet Filter
open scoped Classical Topology

variable {T : Tower} {D E : GridDom}
variable {ι : Type*} {C : ι → Sheet} [∀ i, (C i).Length] {U : Ultrafilter ι}
variable {W V : ∀ i, Grid T (C i)}

theorem GridDom.From.active {e : Grid.Edge T} {F G A B}
    (t : D.From e F A G B) : D.Active e := by
  cases t with | mk h => exact h

namespace Grid

/-- Rank boundedness of all active data. -/
structure Fits (U : Ultrafilter ι) (W : ∀ i, Grid T (C i)) (D : GridDom) : Prop where
  fits_X {F A} : D.Node F → D.Valid A → UP.Fits U (fun i => (W i).X F A)
  fits_arrow {e} : D.Active e → UP.FitsArr U (fun i => (W i).arrow e)

theorem fits_of_typed (d : D.Closed)
    (t : ∀ᶠ i in (U : Filter ι), (W i).Typed D)
    (h : ∀ ⦃F A⦄, D.Node F → D.Valid A → UP.Fits U (fun i => (W i).X F A)) :
    Fits U W D where
  fits_X n a := h n a
  fits_arrow e := .of_on (h e.srcF e.srcA) (h e.tgtF (e.tgtA d)) (t.mono fun _ w => w e)

end Grid

variable [Small.{1} ι] [UPTheory]

theorem up_pullback {f g h k : ∀ i, (C i).Arr}
    (hf : UP.FitsArr U f) (hg : UP.FitsArr U g)
    (hh : UP.FitsArr U h) (hk : UP.FitsArr U k)
    (p : ∀ᶠ i in (U : Filter ι), IsPullback (f i) (g i) (h i) (k i)) :
    IsPullback (UP.arr U f) (UP.arr U g) (UP.arr U h) (UP.arr U k) where
  left := by rw [UP.src_arr, UP.src_arr]; exact UP.ob_congr (p.mono fun _ => IsPullback.left)
  right := by rw [UP.tgt_arr, UP.tgt_arr]; exact UP.ob_congr (p.mono fun _ => IsPullback.right)
  top := by rw [UP.tgt_arr, UP.src_arr]; exact UP.ob_congr (p.mono fun _ => IsPullback.top)
  bot := by rw [UP.tgt_arr, UP.src_arr]; exact UP.ob_congr (p.mono fun _ => IsPullback.bot)
  mono := by
    rw [← UP.arr_pair hf hg]
    exact UP.arr_mono (hf.pair hg) (p.mono fun _ => IsPullback.mono)
  exact := by
    rw [← UP.arr_pair hf hg, ← UP.arr_neg hh, ← UP.arr_copair hh.neg hk]
    exact UP.arr_exact (hf.pair hg) (hh.neg.copair hk) (p.mono fun _ => IsPullback.exact)

namespace Grid

/-- Pointwise ultralimit on active data. -/
structure IsUL (U : Ultrafilter ι) (W : ∀ i, Grid T (C i)) (D : GridDom)
    (w : Grid T (UP U C)) : Prop extends Fits U W D where
  X {F A} : D.Node F → D.Valid A → w.X F A = UP.ob U (fun i => (W i).X F A)
  arrow {e} : D.Active e → w.arrow e = UP.arr U (fun i => (W i).arrow e)

theorem Fits.ul (h : Fits U W D) : IsUL U W D (Grid.ul U W) where
  toFits := h
  X _ _ := rfl
  arrow _ := ul_arrow ..

namespace IsUL

variable {w v : Grid T (UP U C)}
variable (p : IsUL U W D w)

include p

theorem rk {F A} (n : D.Node F) (a : D.Valid A) :
    Tendsto (fun i => ((W i).X F A).rk) (U : Filter ι) (𝓝 (w.X F A).rk) := by
  rw [p.X n a]
  exact UP.ob_rk (p.fits_X n a)

theorem freeze {K S} (r : E.Freeze K S D) :
    IsUL U (fun i => (W i).freeze K S) E (w.freeze K S) where
  fits_X n a := p.fits_X (r.node n) (r.valid a)
  X n a := p.X (r.node n) (r.valid a)
  fits_arrow e := by simp only [freeze_arrow]; exact p.fits_arrow (e.freeze r)
  arrow e := by simp only [freeze_arrow]; exact p.arrow (e.freeze r)

section
variable [∀ i, (C i).Tensor] [∀ i, (C i).Rectangle]
  [∀ i, (C i).ProductLength] [∀ i, (C i).Reg]
  {L : ∀ i, (C i).Ob}

theorem tensorLeft (l : UP.Fits U L) :
    IsUL U (fun i => (W i).tensorLeft (L i)) D (w.tensorLeft (UP.ob U L)) where
  fits_X n a := UP.Fits.mul l (p.fits_X n a)
  X n a := by
    rw [tensorLeft_X, p.X n a]
    exact (UP.ob_mul l (p.fits_X n a)).symm
  fits_arrow e := by
    simp only [tensorLeft_arrow]
    exact UP.FitsArr.mul l.id (p.fits_arrow e)
  arrow e := by
    simp only [tensorLeft_arrow]
    rw [UP.arr_mul l.id (p.fits_arrow e), UP.arr_id l, p.arrow e]

theorem tensorRight (l : UP.Fits U L) :
    IsUL U (fun i => (W i).tensorRight (L i)) D (w.tensorRight (UP.ob U L)) where
  fits_X n a := UP.Fits.mul (p.fits_X n a) l
  X n a := by
    rw [tensorRight_X, p.X n a]
    exact (UP.ob_mul (p.fits_X n a) l).symm
  fits_arrow e := by
    simp only [tensorRight_arrow]
    exact UP.FitsArr.mul (p.fits_arrow e) l.id
  arrow e := by
    simp only [tensorRight_arrow]
    rw [UP.arr_mul (p.fits_arrow e) l.id, UP.arr_id l, p.arrow e]

end

theorem typed (d : D.Closed) (h : ∀ᶠ i in (U : Filter ι), (W i).Typed D) : w.Typed D := by
  intro _ e
  rw [p.arrow e, p.X e.srcF e.srcA, p.X e.tgtF (e.tgtA d)]
  exact UP.arr_on (h.mono fun _ hi => hi e)

section

variable (q : IsUL U V D v) {f : ∀ i, Face → HMat ℕ → (C i).Arr}
include q

theorem fits_hom (h : ∀ᶠ i in (U : Filter ι), (W i).Hom D (V i) (f i))
    {F A} (n : D.Node F) (a : D.Valid A) :
    UP.FitsArr U (fun i => f i F A) :=
  .of_on (p.fits_X n a) (q.fits_X n a) (h.mono fun _ hi => hi.on n a)

theorem hom (d : D.Closed) (h : ∀ᶠ i in (U : Filter ι), (W i).Hom D (V i) (f i)) :
    w.Hom D v (fun F A => UP.arr U (fun i => f i F A)) where
  on n a := by
    rw [p.X n a, q.X n a]
    exact UP.arr_on (h.mono fun _ hi => hi.on n a)
  comm e := by
    rw [p.arrow e, q.arrow e,
      ← UP.arr_comp (p.fits_hom q h e.tgtF (e.tgtA d)) (p.fits_arrow e),
      ← UP.arr_comp (q.fits_arrow e) (p.fits_hom q h e.srcF e.srcA)]
    exact UP.arr_congr (h.mono fun _ hi => hi.comm e)

theorem iso (d : D.Closed) (h : ∀ᶠ i in (U : Filter ι), (W i).Iso D (V i) (f i)) :
    w.Iso D v (fun F A => UP.arr U (fun i => f i F A)) := by
  have k := h.mono fun _ hi => hi.toHom
  exact {
    toHom := p.hom q d k
    iso := fun n a => UP.arr_iso (p.fits_hom q k n a) (h.mono fun _ hi => hi.iso n a)
  }

end

theorem stable (d : D.Closed) {K : ∀ i, Face → HMat ℕ → (C i).Cut}
    (h : ∀ᶠ i in (U : Filter ι), (W i).Stable D (K i)) :
    w.Stable D (fun F A => UP.cut U (fun i => K i F A)) := by
  have k {F A} (n : D.Node F) (a : D.Valid A) :=
    (p.fits_X n a).cut (h.mono fun _ hi => hi.le n a)
  exact {
    le := fun n a => by
      rw [p.X n a, ← UP.cut_full (p.fits_X n a)]
      exact UP.cut_mono (p.fits_X n a).full (h.mono fun _ hi => hi.le n a)
    map := fun e => by
      rw [p.arrow e, ← UP.cut_map (p.fits_arrow e) (k e.srcF e.srcA)]
      exact UP.cut_mono (k e.tgtF (e.tgtA d)) (h.mono fun _ hi => hi.map e)
  }

theorem cuts (d : D.Closed) (h : ∀ᶠ i in (U : Filter ι), (W i).Cuts D) : w.Cuts D := by
  intro F A x n m a s nx
  let f : Edge T := .wall F x (A - x.wt)
  let g : Edge T := .res F (insert x F) A
  have i : D.Active f := .wall n (d.wall.back a s) s
  have j : D.Active g := .res n m (Face.refines_insert ..) a
  have k := h.mono fun _ hi => hi n m a s nx
  change (w.arrow f).Mono ∧ Exact (w.arrow f) (w.arrow g)
  rw [p.arrow i, p.arrow j]
  exact ⟨UP.arr_mono (p.fits_arrow i) (k.mono fun _ h => h.1),
    UP.arr_exact (p.fits_arrow i) (p.fits_arrow j) (k.mono fun _ h => h.2)⟩

variable [∀ i, (C i).Reg] [∀ i, (C i).Linear KB]

theorem word {F A G B} {f : EdgeTerm T} (wf : Word D F A G B @f) :
    UP.FitsArr U (fun i => f (W i)) ∧ f w = UP.arr U (fun i => f (W i)) := by
  induction wf with
  | edge e => exact ⟨p.fits_arrow e, p.arrow e⟩
  | id n a =>
    dsimp only
    rw [p.X n a]
    exact ⟨(p.fits_X n a).id, (UP.arr_id (p.fits_X n a)).symm⟩
  | sca n a x =>
    dsimp only
    rw [p.X n a]
    exact ⟨(p.fits_X n a).sca x, (UP.arr_sca (p.fits_X n a) x).symm⟩
  | add _ _ i j =>
    dsimp only
    rw [i.2, j.2]
    exact ⟨i.1.add, (UP.arr_add i.1 j.1).symm⟩
  | comp _ _ i j =>
    dsimp only
    rw [i.2, j.2]
    exact ⟨i.1.comp j.1, (UP.arr_comp i.1 j.1).symm⟩

variable [T.BasicLaws]

theorem laws (d : D.Closed) (h : ∀ᶠ i in (U : Filter ι), (W i).Laws D) : w.Laws D := by
  apply Laws.of_equations d (p.typed d (h.mono fun _ hi => hi.typed))
  intro _ _ _ _ _ _ f g k
  rw [(p.word f).2, (p.word g).2]
  exact UP.arr_congr (h.mono fun _ hi => k hi)

theorem regular (d : D.Closed) (h : ∀ᶠ i in (U : Filter ι), (W i).Regular D) :
    w.Regular D := by
  apply Regular.of_constraints d (p.laws d (h.mono fun _ hi => hi.toLaws))
  · intro _ _ _ _ _ _ _ _ _ _ _ _ e f g j pb
    rw [p.arrow e.active, p.arrow f.active, p.arrow g.active, p.arrow j.active]
    exact up_pullback (p.fits_arrow e.active) (p.fits_arrow f.active)
      (p.fits_arrow g.active) (p.fits_arrow j.active) (h.mono fun _ hi => pb hi)
  · intro _ _ _ _ _ e z
    rw [p.arrow e.active, p.X e.src.1 e.src.2, p.X (e.tgt d).1 (e.tgt d).2,
      ← UP.arr_zero (p.fits_X e.src.1 e.src.2) (p.fits_X (e.tgt d).1 (e.tgt d).2)]
    exact UP.arr_congr (h.mono fun _ hi => z hi)
  · intro _ e i
    rw [p.arrow e]
    exact UP.arr_iso (p.fits_arrow e) (h.mono fun _ hi => i hi)

end IsUL
end Grid

namespace PadGrid

variable [∀ i, (C i).Tensor] [∀ i, (C i).Rectangle]
  [∀ i, (C i).ProductLength] [∀ i, (C i).Reg]
  {k : Kinds} {s : Shape k} {rw : Bool} {p : Finset ℕ}
  {P Y : ∀ i, PadGrid T (C i)}

omit [Small.{1} ι] [UPTheory] [∀ i, (C i).Reg] in
theorem fits_mul (d : s.Apart (k.coord p))
    (w : ∀ ⦃a⦄, a ⊆ p → Grid.Fits U (fun i => (P i).grid a) ((s + k.coord a).dom rw))
    (y : ∀ ⦃a⦄, a ⊆ p → Grid.Fits U (fun i => (Y i).grid a) ((k.coord a).dom rw))
    (h : ∀ᶠ i in (U : Filter ι), (P i).Split s rw p (Y i))
    {a b F G A B} (j : Join s rw p a b F G A B) :
    UP.FitsArr U (fun i => (P i).mul a b F G A B) :=
  .of_on (((w j.ha).fits_X j.hF j.hA).mul ((y j.hb).fits_X j.hG j.hB))
    ((w j.sub).fits_X (j.node d) j.valid) (h.mono fun _ hi => hi.on j)

theorem Split.ul (d : s.Apart (k.coord p))
    (w : ∀ ⦃a⦄, a ⊆ p → Grid.Fits U (fun i => (P i).grid a) ((s + k.coord a).dom rw))
    (y : ∀ ⦃a⦄, a ⊆ p → Grid.Fits U (fun i => (Y i).grid a) ((k.coord a).dom rw))
    (t : ∀ᶠ i in (U : Filter ι), (Y i).Split (0 : Shape k) rw p (Y i))
    (h : ∀ᶠ i in (U : Filter ι), (P i).Split s rw p (Y i)) :
    (PadGrid.ul U P).Split s rw p (PadGrid.ul U Y) where
  left ha hb ab f v :=
    ((y hb).ul.tensorLeft ((w ha).fits_X f.node v)).iso
      ((w (Finset.union_subset ha hb)).ul.freeze (d.pad_freeze_left ha hb ab f v))
      (Shape.dom_closed ..) (h.mono fun _ hi => hi.left ha hb ab f v)
  right ha hb ab g v :=
    ((w ha).ul.tensorRight ((y hb).fits_X g.node v)).iso
      ((w (Finset.union_subset ha hb)).ul.freeze (d.pad_freeze_right ha hb ab g v))
      (Shape.dom_closed ..) (h.mono fun _ hi => hi.right ha hb ab g v)
  assoc {a b c F G H A B D} ha hb hc ab ac bc f g m x v z := by
    have r : Triple s rw p a b c F G H A B D :=
      ⟨ha, hb, hc, ab, ac, bc, f, g, m, x, v, z⟩
    have l := fits_mul d w y h r.left₁
    have n := fits_mul (Shape.zero_apart _)
      (fun _ ha => by rw [zero_add]; exact y ha) y t r.right₁
    have fx := (w ha).fits_X f.node x
    have mz := (y hc).fits_X m.node z
    simp only [PadGrid.ul_mul, PadGrid.ul_grid, Grid.ul_X]
    rw [← UP.arr_id fx, ← UP.arr_id mz, ← UP.arr_mul l mz.id, ← UP.arr_mul fx.id n,
      ← UP.arr_comp (fits_mul d w y h (r.left₂ d)) (l.mul mz.id),
      ← UP.arr_comp (fits_mul d w y h r.right₂) (fx.id.mul n)]
    exact UP.arr_congr (h.mono fun _ hi => hi.triple r)

end PadGrid
namespace ResTest.Valid

variable {τ : ResTest} {A : HMat ℕ} {w : Grid T (UP U C)}

omit [Small.{1} ι] [UPTheory] in
theorem fits_domain (h : τ.Valid D.Node) (p : Grid.Fits U W D) (a : D.Valid A) :
    UP.FitsStack U (fun i => τ.domain (W i) A) :=
  .of_part (fun j => p.fits_X (h.src j) a)

omit [Small.{1} ι] [UPTheory] in
theorem fits_range (h : τ.Valid D.Node) (p : Grid.Fits U W D) (a : D.Valid A) :
    UP.FitsStack U (fun i => τ.range (W i) A) :=
  .of_part (fun j => p.fits_X (h.tgt j) a)

omit [Small.{1} ι] [UPTheory] in
theorem fits_matrix (h : τ.Valid D.Node) (p : Grid.Fits U W D) (a : D.Valid A) :
    UP.FitsArr U (fun i => τ.matrix (W i) A) :=
  (h.fits_domain p a).mat (h.fits_range p a)

variable (h : τ.Valid D.Node) (p : Grid.IsUL U W D w) (a : D.Valid A)
include h p a

theorem domain_ul : τ.domain w A = UP.upStack (h.fits_domain p.toFits a) :=
  (congrArg stack (funext fun j => p.X (h.src j) a)).trans
    (UP.upStack_stack (fun i j => (W i).X (τ.src j) A) (fun j => p.fits_X (h.src j) a)).symm

theorem range_ul : τ.range w A = UP.upStack (h.fits_range p.toFits a) :=
  (congrArg stack (funext fun j => p.X (h.tgt j) a)).trans
    (UP.upStack_stack (fun i j => (W i).X (τ.tgt j) A) (fun j => p.fits_X (h.tgt j) a)).symm

theorem entry_ul (j k) :
    τ.entry w A j k = UP.arr U (fun i => τ.entry (W i) A j k) := by
  have act (e : τ.coef j k ≠ .zero) :
      D.Active (.res (T := T) (τ.src k) (τ.tgt j) A) :=
    .res (h.src k) (h.tgt j) (h.refines e) a
  unfold entry
  cases e : τ.coef j k with
  | zero =>
    rw [p.X (h.src k) a, p.X (h.tgt j) a]
    exact (UP.arr_zero (p.fits_X (h.src k) a) (p.fits_X (h.tgt j) a)).symm
  | pos => exact p.arrow (act (by rw [e]; decide))
  | neg =>
    have r := act (by rw [e]; decide)
    exact (congrArg Neg.neg (p.arrow r)).trans (UP.arr_neg (p.fits_arrow r)).symm

variable (t : ∀ᶠ i in (U : Filter ι), (W i).Typed D)
include t

theorem matrix_ul :
    τ.matrix w A = UP.arr U (fun i => τ.matrix (W i) A) := by
  unfold matrix
  rw [UP.arr_upStack_mat (h.fits_domain p.toFits a) (h.fits_range p.toFits a),
    h.domain_ul p a, h.range_ul p a]
  · exact congrArg _ (funext fun j => funext fun k => h.entry_ul p a j k)
  · exact fun j k => t.mono fun _ ti => h.entry_on ti a j k

theorem ker_ul :
    τ.ker w A = UP.cut U (fun i => τ.ker (W i) A) := by
  unfold ker
  rw [h.matrix_ul p a t, UP.cut_ker (h.fits_matrix p.toFits a)]

theorem len_ul :
    Tendsto (fun i => τ.len (W i) A) (U : Filter ι) (𝓝 (τ.len w A)) := by
  unfold len
  rw [h.ker_ul p a t]
  exact UP.cut_len (h.fits_matrix p.toFits a).ker

end ResTest.Valid

end OAI.NumberTheory.BSD.RADCOM.C05
