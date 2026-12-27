module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Waltz.WPCore
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.WaltzSquare
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Raw.Realize
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.JetLaws

/-!

# Joint columns

Leveraging the row formula from external products, columns inserting a
second letter are also external.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Waltz
open _root_.CategoryTheory CategoryTheory SharedCat P2 Log Spool Ward Bead
open scoped ObjLinear

section
variable {K R V : Type*} [Field K] [Ring R] [Algebra K R]
  [AddCommGroup V] [Module K V]
  {S X : Raw R} (c : Columns K V S X)

lemma row_try (x : V) (m : Matrix X.shape S.shape R)
    (h : X.proj * m = m)
    (k : ∀ u, (c.row u).matrix * m = u x • S.proj) :
    (c.col x).matrix = m := by
  obtain ⟨ι,_,b,t⟩ := c.span
  calc
    _ = X.proj * (c.col x).matrix := (c.col x).left_matrix.symm
    _ = X.proj * m := by
      rw [← Proj.Hom.matrix_id, ← t, Raw.matrix_sum, Matrix.sum_mul, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Proj.Hom.matrix_comp, Matrix.mul_assoc, Matrix.mul_assoc, k, ← Proj.Hom.matrix_comp,
        c.col_row]; rfl
    _ = m := h

end

section
variable {C : Context} {W : WX C} {ps : List (Cut W.T)} {x : W.I} {c : ℝ}
variable (h : W.Ward ps x c) (r : W.Rear) (V : Primary)
variable {d : W.T} {X Y : W.vpG (.rat _)}
variable (a : Spool (.rat _) (W.shelf ps r.word) d X)
variable (b : Spool (.rat _) (W.shelf ps (r.voice V x c)) d Y)
variable (i : W.α) (p : Nat.Primes)

def spindle := h.read r V d a.rep b.rep i p

lemma row_spindle (u) :
    ((spindle h r V a b i p).row u).matrix = h.lettering r V a b i p u := by rfl

lemma col_spindle (v) :
    ((spindle h r V a b i p).col v).matrix =
      page i ((a.more (Glass.ratTowerPlus _ p)).ink (b.more (Glass.ratTowerPlus _ p))
        ((h.jetRear r V p).col v)) := by rfl

end

variable {C : Context} {W : WX C} (w : W.Waltz) (t : W.b.Bounded)
variable (i : W.α) (p : Nat.Primes)

local notation "k" => Glass.ratTowerPlus _ p
local notation "g" => Glass.towerPlus C.R p
local notation "A" => Functor.obj (rho C p) (Bead.S (w.a.bead i) w.a.n)
local notation "B" => Functor.obj (rho C p) (Bead.S (w.b.bead i) w.b.n)
local notation "aD" X:max => Functor.obj (rho C p) (Bead.D (w.a.bead i) X w.a.n)
local notation "bD" Y:max => Functor.obj (rho C p) (Bead.D (w.b.bead i) Y w.b.n)
local notation "aJ" X:max => Bead.jetD (w.a.bead i) X p w.a.n
local notation "bJ" Y:max => Bead.jetD (w.b.bead i) Y p w.b.n

local notation "aF" => Support.live (C.R.paletteFPlus p) (w.a.L.wx.support i)
local notation "bF" => Support.live (C.R.paletteFPlus p) (w.b.L.wx.support i)
local notation "cross" => w.apart.cross g i

lemma aSo : (A).over aF := ((k).pushVP _ |>.obj w.a.S).over i

lemma bDo (Y) : (bD Y).over bF := ((k).pushVP _ |>.obj (w.b.D Y)).over i

lemma aJo (X x) : ((aJ X).col x).over aF :=
  fun m n => (g).live.mono (w.a.L.wx.beadAt_support ..)
    (((w.a.bead i).jetD_over X p w.a.n).col x m n)

lemma bJo (Y u) : ((bJ Y).row u).over bF :=
  fun m n => (g).live.mono (w.b.L.wx.beadAt_support ..)
    (((w.b.bead i).jetD_over Y p w.b.n).row u m n)

abbrev floorGauge := w.a.scalar.pair w.b.scalar w.w0

abbrev colsR (Y : Primary) :=
  spindle (w.tagR.ward t) .solo Y w.floorGauge (w.right Y) i p

abbrev colsJ (X Y : Primary) :=
  spindle (w.tagL.ward t) (w.backdrop Y) X (w.right Y) (w.both X Y) i p

lemma rowR (Y u) :
    ((w.colsR t i p Y).row u).matrix =
      mkron (A).proj ((bJ Y).row u).matrix := by
  unfold colsR
  rw [row_spindle]
  refine Eq.trans ?_ (congrArg (mkron (A).proj) (w.b.lettering t Y i p u))
  have hh := (w.b.tag.ward t).lettering_right (L := w.a.L) (M := w.b.L) (w.tagR.ward t) .solo .solo Y
    w.b.scalar (w.b.player Y) w.a.scalar (w.a.tag.ward t).orderly
    w.w0 (w.wR Y) (by intros; rfl) i p u
  exact hh

lemma rowJ (X Y u) :
    ((w.colsJ t i p X Y).row u).matrix =
      mkron ((aJ X).row u).matrix (bD Y).proj := by
  unfold colsJ
  rw [row_spindle]
  refine Eq.trans ?_ (congrArg (fun m => mkron m (bD Y).proj) (w.a.lettering t X i p u))
  have hh := (w.a.tag.ward t).lettering_left (L := w.a.L) (M := w.b.L) (w.tagL.ward t) .solo (w.backdrop Y) X
    w.a.scalar (w.a.player X) (w.b.player Y) (w.b.tag.ward t).orderly
    (w.wR Y) (w.wJ X Y) (by intros; rfl) i p u
  exact hh

abbrev stackRaw (a : w.a.L.wx.vpG (.rat _)) (b : w.b.L.wx.vpG (.rat _)) :=
  (Raw.baseChange (C.R.af p)).obj ((w.tx.obj a b).raw i)

lemma stackProj (a b) :
    (w.stackRaw i p a b).proj =
      mkron ((Raw.baseChange (C.R.af p)).obj (a.raw i)).proj
            ((Raw.baseChange (C.R.af p)).obj (b.raw i)).proj := by
  ext j l
  exact map_mul (C.R.af p) ((a.raw i).proj j.1 l.1) ((b.raw i).proj j.2 l.2)

lemma proj0 : (w.stackRaw i p w.a.S w.b.S).proj = mkron (A).proj (B).proj :=
  w.stackProj ..

lemma projR (Y) : (w.stackRaw i p w.a.S (w.b.D Y)).proj = mkron (A).proj (bD Y).proj :=
  w.stackProj ..

lemma projJ (X Y) :
    (w.stackRaw i p (w.a.D X) (w.b.D Y)).proj = mkron (aD X).proj (bD Y).proj :=
  w.stackProj ..

lemma colR (Y v) :
    ((w.colsR t i p Y).col v).matrix =
      mkron (A).proj ((bJ Y).col v).matrix := by
  refine row_try _ _ _ ?_ (fun u => ?_)
  · erw [w.projR, (cross).mul _ _ _ _ (w.aSo i p) (w.bDo i p Y), Proj.proj_idem,
      Proj.Hom.left_matrix]
  · erw [rowR, (cross).mul _ _ _ _ (w.aSo i p) (w.bJo i p Y u),
      Proj.proj_idem, ← Proj.Hom.matrix_comp, Columns.col_row, w.proj0, Proj.Hom.matrix_smul,
      Proj.Hom.matrix_id]
    ext j l
    exact mul_smul_comm ..

lemma colJ (X Y v) :
    ((w.colsJ t i p X Y).col v).matrix =
      mkron ((aJ X).col v).matrix (bD Y).proj := by
  refine row_try _ _ _ ?_ (fun u => ?_)
  · erw [w.projJ, (cross).mul _ _ _ _ (w.aJo i p X v) (w.bDo i p Y), Proj.proj_idem,
      Proj.Hom.left_matrix]
  · erw [rowJ, (cross).mul _ _ _ _ (w.aJo i p X v) (w.bDo i p Y),
      Proj.proj_idem, ← Proj.Hom.matrix_comp, Columns.col_row, w.projR, Proj.Hom.matrix_smul,
      Proj.Hom.matrix_id]
    ext j l
    exact smul_mul_assoc ..

lemma both_col (X Y u v) :
    ((w.colsJ t i p X Y).col u).matrix * ((w.colsR t i p Y).col v).matrix =
      mkron ((aJ X).col u).matrix ((bJ Y).col v).matrix := by
  refine (congrArg₂ (· * ·) (w.colJ t i p X Y u) (w.colR t i p Y v)).trans ?_
  erw [(cross).mul _ _ _ _ (w.aSo i p) (w.bDo i p Y),
    Proj.Hom.right_matrix,Proj.Hom.left_matrix]

abbrev rightCol (Y) := ((w.tagR.ward t).jet Y p).col
abbrev leftCol (X Y) := ((w.tagL.ward t).jetRear (w.backdrop Y) X p).col

def pairCol (X Y : Primary) (u : X.dR p) (v : Y.dR p) : w.base.slotG g ⟶ (w.joint X Y).slotG g :=
  w.rightCol t p Y v ≫ w.leftCol t p X Y u

lemma page_right (Y v) :
    page i ((w.floorGauge.more k).ink ((w.right Y).more k) (w.rightCol t p Y v)) =
      mkron (A).proj ((bJ Y).col v).matrix :=
  (col_spindle (w.tagR.ward t) .solo Y w.floorGauge (w.right Y) i p v).symm.trans (w.colR t i p Y v)

lemma page_pair (X Y u v) :
    page i ((w.floorGauge.more k).ink ((w.both X Y).more k) (w.pairCol t p X Y u v)) =
      mkron ((aJ X).col u).matrix ((bJ Y).col v).matrix := by
  rw [pairCol, ink_comp _ ((w.right Y).more k),page_comp]
  refine Eq.trans ?_ (w.both_col t i p X Y u v)
  unfold colsR colsJ
  rw [col_spindle, col_spindle]
  rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Waltz
