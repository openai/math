module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Libra.Antenna
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Libra.Double
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.WardPolar
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.WireBox.Records.Lifted


noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Libra

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory SharedCat _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Log P2 P4 P4.WX P4.Bead

namespace Antenna

variable {C : Context} {W : WX C} (u : Antenna W)
variable {X Y : Primary}

section
variable (a : u.High X)

attribute [local irreducible] Γ Γmap

public abbrev key (X) := (u.tx X).tag

/-! ## Splitting the read -/

private lemma sec_bump {x : W.WireBox} {Z} (hx : x.Records Z)
    (v : W.Plc) {d e} (h : v.Bump d e)
    (hd : x.High d) (he : x.High e) {k l}
    (hk : -v.get e = k) (hl : -v.get d = l) :
    ∃ s, s ≫ hx.read v l he hk.ge = 𝟙 _ := by
  subst k l
  obtain ⟨S⟩ := hx.splits_bump hd h
  exact ⟨S.s, S.s_p⟩

private lemma sec_feed (room : u.Room X) :
    ∃ s, s ≫ u.feed a = 𝟙 _ := by
  have B : W.north.Bump (u.a - W.north.single u.k) u.a := by
    have h : 0 ≤ W.north.single u.k := by simpa using (W.north.single_le_single ..).mpr room.1
    intro i
    refine ⟨(sub_le_self u.a h) i, fun {w} ne => ?_⟩
    simp
    exact Finsupp.single_eq_of_ne ne
  let r := (u.laysTag (u.key X)).records
  exact sec_bump r W.north B
    ((r.high _).mpr room.2) (u.raised a)
    (show -W.north.get u.a = 0 by rw [u.sky, neg_zero])
    (show -W.north.get (u.a - W.north.single u.k) = u.k by simp [u.sky])

/-! ## From slots to pages -/

variable (b : u.High Y)

private abbrev send (e : u.cell (u.key X) ⟶ u.cell (u.key Y)) :
    u.band (u.key X) ⟶ u.band (u.key Y) :=
  (u.gauge (u.key X)).send (u.gauge (u.key Y)) ((Γmap e).app u.pole)

variable (x : X.obj.ι) (y : Y.obj.ι) (φ : LocallyConstant ArchSector ℤ)
    (e : u.cell (u.key X) ⟶ u.cell (u.key Y))
    (he : ∀ j, e ≫ (u.tx Y).detect j =
      if j = y then (u.tx X).detect x ≫ u.stamp φ else 0)

include he

private lemma send_sense (j) :
    u.send e ≫ (u.tx Y).sense j =
      if j = y then (u.tx X).sense x ≫ u.screen φ else 0 := by
  unfold send Transmitter.sense
  rw [← RepBy.send_comp, ← NatTrans.comp_app, ← Γmap_comp, he]
  split
  · rw [Γmap_comp, NatTrans.comp_app]
    exact RepBy.send_comp _ (u.gauge 1) _ _ _
  · rw [Γmap_zero]
    exact RepBy.send_zero ..

private lemma send_emit (room : u.Room Y) :
    ∃ m : u.page a ⟶ u.page b, ∀ j,
      m ≫ (u.tx Y).emit b j = if j = y then (u.tx X).emit a x ≫ u.screen φ else 0 := by
  obtain ⟨s,hs⟩ := u.sec_feed b room
  refine ⟨u.feed a ≫ u.send e ≫ s, fun j => ?_⟩
  unfold Transmitter.emit
  rw [Category.assoc, Category.assoc, ← Category.assoc s, hs, Category.id_comp,
    u.send_sense x y φ e he]
  split
  · exact (Category.assoc ..).symm
  · exact Limits.comp_zero

/-- Any insertion on slot operators can be lifted to an integral VP
insertion on pages if there's room (high after shortening by the band). -/
public lemma feed_cell (room : u.Room Y) :
    ∃ m : u.page a ⟶ u.page b, ∀ i j,
      m.raw i ≫ u.pulse b j i =
        if j = y then u.pulse a x i ≫ (u.screen φ).raw i else 0 := by
  obtain ⟨m, hm⟩ := u.send_emit a b x y φ e he room
  refine ⟨m, fun i j => ?_⟩
  rw [pulse, pulse, ← Transmitter.emit_raw, ← Transmitter.emit_raw]
  have h := congrArg (VP.eval i).map (hm j)
  split_ifs at * <;> exact h

end

open Common
open scoped _root_.Matrix Kronecker

/-! ## Letter cells -/

section
variable (h : Y.Low)

/-- Effective dual at Tate weight two. -/
private abbrev mate := h.low_cartier.shift 1 HighOn.enabled

private lemma contracts (p : Nat.Primes) (g : GQ) :
    Y.obj.act p g * ((mate h).obj.act p g)ᵀ = (cyc ℚ p g).val ^ 2 • 1 := by
  change _ * (((Y.obj.cartier.shift 1).act p g))ᵀ = _
  rw [Coeff.shift_act, Coeff.cartier_act, pow_one, smul_smul, Matrix.transpose_smul,
    Matrix.transpose_transpose, Matrix.mul_smul, ← map_mul, mul_inv_cancel, map_one, sq]

/-- Coevaluation with Tate square source. -/
private def pair : double.obj ⟶ Y.obj.tensor (mate h).obj where
  matrix := Matrix.coevalMat ℤ Y.obj.ι
  isEquivariant p g := by
    rw [Coeff.tensor_act, Matrix.cast_coevalMat]
    ext i j
    rw [Matrix.kron_coevalMat, contracts, Matrix.smul_apply, Matrix.one_apply,
      Matrix.mul_apply, Fintype.sum_unique, double_act, Matrix.coevalMat_apply]
    exact mul_comm _ _

end

variable (t : SharedCat.Cut W.Depth)

private abbrev gate : Gate W.b W.I := .arch u.x t
private abbrev cutsFor := (u.gate t).cuts W.dial
private abbrev wordOf (X : Primary) : Wrd W.I := .ins (.plus X) u.x u.s.hi

private lemma ok (X : Primary) : W.station.Valid (fun _ => u.wordOf X) :=
  W.voice_ok X u.x u.s.hi u.light

private abbrev read (X : Primary) (j : X.obj.ι) (i : W.α) : WOp (u.wordOf X) 1 :=
  WOp.prismRow X u.x u.s.hi (t.atIndex i) j

private abbrev slotOf (ps) (X : Primary) :=
  W.station.slot (fun _ => u.wordOf X) ps

private lemma works_read (X : Primary) (j : X.obj.ι) :
    W.station.Works (u.gate t) 0 (u.read t X j) :=
  W.works_prismRow u.light X u.x (.const ..) t j

private abbrev getRow (ps) (X : Primary) (j : X.obj.ι) :
    u.slotOf ps X ⟶ W.station.slot 1 ps :=
  W.station.eval0 ps (u.read t X j)

/-! ## Insert a column -/

section
variable (h : Y.Low) (y : Y.obj.ι)

/-- Coevaluate; read second factor on arch marker. -/
private abbrev col (i : W.α) : WOp (u.wordOf double) (u.wordOf Y) :=
  ((WOp.copolar Y (mate h) double u.x u.s.hi (pair h)).comp
    ((u.read t (mate h) y i).left (u.wordOf Y))).comp
      (.weave (.rUnit (u.wordOf Y)))

private lemma works_col :
    W.station.Works (u.gate t) 0 (u.col t h y) :=
  have m := W.works_copolar Y (mate h) double u.x (fun _ => u.s.hi)
    (pair h) u.light (.const ..)
  have n := (u.works_read t (mate h) y).left (u.ok Y)
  have r := W.station.weave n.tgt (u.ok Y) (fun _ => .rUnit (u.wordOf Y))
  ((m.of_glob n.wf).comp0 n).comp0 (r.of_glob n.wf)

private lemma mat_col (i) (p : Nat.Primes) (l) (k) (c) :
    (u.col t h y i).mat p l k c = (mate h).obj.act p (ArchSector.ofRep (l u.x)).gal y k := by
  rw [col, WOp.mat_comp, WOp.mat_weave, WW.Weave.cast_mat_mul, Matrix.submatrix_apply,
    WOp.mat_comp, WOp.mat_left]
  change (((1 : Matrix Y.obj.ι Y.obj.ι ℤ_[p]) ⊗ₖ
      (u.read t (mate h) y i).mat p l) *
    (Matrix.coevalMat ℤ Y.obj.ι).castInt ℤ_[p]) (k, ()) c = _
  rw [Matrix.cast_coevalMat, Matrix.kron_coevalMat, Matrix.one_mul,
    Matrix.transpose_apply, read, WOp.mat_prismRow]

private lemma mat_read_col (i) (j : Y.obj.ι) (p : Nat.Primes) (l) (k) (c) :
    ((u.col t h y i).comp (u.read t Y j i)).mat p l k c =
      if j = y then (u.read t double () i).mat p l k c else 0 := by
  rw [WOp.mat_comp, Matrix.mul_apply]
  simp_rw [mat_col, read, WOp.mat_prismRow]
  let g := (ArchSector.ofRep (l u.x)).gal
  change (Y.obj.act p g * ((mate h).obj.act p g)ᵀ) j y = _
  rw [contracts, Matrix.smul_apply, Matrix.one_apply, double_act]
  split <;> simp [g]

private lemma insert_low (j : Y.obj.ι) :
    W.station.eval0 (u.cutsFor t) (u.col t h y) ≫ u.getRow t _ Y j =
      if j = y then u.getRow t _ double () else 0 := by
  have a := u.works_col t h y
  have b := u.works_read t Y j
  have g := a.comp0 b
  rw [getRow, ← a.has.eval0_comp b.has]
  split_ifs with e
  · refine g.eval0_eq (u.works_read t double ()) (fun i p l _ => ?_)
    ext
    rw [mat_read_col, ite_eq_left e]
  · unfold Station.eval0
    rw [g.eval_zero]
    · rfl
    intro i p l _
    ext
    rw [mat_read_col, ite_eq_right e]
    rfl

end

private lemma insert_plain (h : Y = double ∨ Y.Low) (y : Y.obj.ι) :
    ∃ e : u.slotOf (u.cutsFor t) double ⟶ u.slotOf (u.cutsFor t) Y, ∀ j,
      e ≫ u.getRow t _ Y j = if j = y then u.getRow t _ double () else 0 := by
  rcases h with h|h
  · subst Y
    refine ⟨𝟙 _, fun j => ?_⟩
    cases j
    cases y
    rw [ite_eq_left rfl, Category.id_comp]
  · exact ⟨_, u.insert_low t h y⟩

/-! ## Screen -/

variable (φ : LocallyConstant ArchSector ℤ)

private abbrev filterOp (w : Wrd W.I) (i : W.α) : WOp w w :=
  (WAtom.archWeight w u.x (t.atIndex i) φ).op

private lemma works_filter {w} (h : W.station.Valid (fun _ => w)) :
    W.station.Works (u.gate t) 0 (u.filterOp t φ w) :=
  Station.Basic.archWeight h u.x t φ φ.isLocallyConstant

private lemma filter_row (X : Primary) (j) :
    W.station.eval0 (u.cutsFor t) (u.filterOp t φ (u.wordOf X)) ≫ u.getRow t _ X j =
      u.getRow t _ X j ≫ W.station.eval0 (u.cutsFor t) (u.filterOp t φ 1) := by
  have b := u.works_read t X j
  have a := u.works_filter t φ (u.ok X)
  have c := u.works_filter t φ b.tgt
  rw [getRow, ← a.has.eval0_comp b.has, ← b.has.eval0_comp c.has]
  refine (a.comp0 b).eval0_eq (b.comp0 c) (fun i p l _ => ?_)
  rw [WOp.mat_comp, WOp.mat_comp]
  let k := φ (.ofRep (l u.x))
  let m := (u.read t X j i).mat p l
  change m * (k • (1 : Matrix _ _ _)) = (k • (1 : Matrix _ _ _)) * m
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul]

private lemma insert_screen (h : Y = double ∨ Y.Low) (y : Y.obj.ι)
    (ps) (s : u.cutsFor t = ps) :
    ∃ e : u.slotOf ps double ⟶ u.slotOf ps Y, ∀ j,
      e ≫ u.getRow t _ Y j =
        if j = y then u.getRow t _ double () ≫ W.station.eval0 ps (u.filterOp t φ 1)
        else 0 := by
  subst ps
  obtain ⟨e,he⟩ := u.insert_plain t h y
  refine ⟨W.station.eval0 _ (u.filterOp t φ (u.wordOf double)) ≫ e, fun j => ?_⟩
  rw [Category.assoc, he]
  split
  · exact u.filter_row t φ double ()
  · exact Limits.comp_zero

/-- Integral operator inserting a Betti column with sector weights. -/
public theorem insert_cell (h : Y = double ∨ Y.Low)
    (y : Y.obj.ι) :
    ∃ e : u.cell (u.key double) ⟶ u.cell (u.key Y), ∀ j,
      e ≫ (u.tx Y).detect j =
        if j = y then (u.tx double).detect () ≫ u.stamp φ else 0 :=
  u.insert_screen u.sun φ h y _ u.cuts

/-- Integral VP Betti insertion, from the square-Tate page to that or to any
low page. For every generator `y` and sector weight `φ`, there is a VP map
which on the arch band inserts in coordinate `y` with multiplier `φ`. -/
public lemma insert (kind : Y = double ∨ Y.Low)
    (a : u.High double) (b : u.High Y) (room : u.Room Y)
    (y : Y.obj.ι) (φ : LocallyConstant ArchSector ℤ) :
    ∃ e : u.page a ⟶ u.page b, ∀ i j,
      e.raw i ≫ u.pulse b j i =
        if j = y then u.pulse a () i ≫ (u.screen φ).raw i else 0 := by
  obtain ⟨e, he⟩ := u.insert_cell φ kind y
  exact u.feed_cell a b () y φ e he room

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Libra.Antenna
