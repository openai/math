module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rope.Impl.Residual
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Relay.Pairing
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rope.Beats
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rope.Impl.Complete
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Relay.Packet.QuasiIso
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cell.Matrices

/-! # Delayed relay formulas and transfer hypotheses -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.Rope.Impl


open CategoryTheory Limits P3.Paired Relay

namespace Aim
variable (r : Scale)

def diag (i : ℤ) : Piece i i :=
  -(Recipe.deltaP r i)

def cross (i j : ℤ) (h : i+1 = j) : Piece i j := by
  subst j
  exact -(Recipe.deltaA r i + Recipe.deltaC r i)

def new (n : ℤ) : ℕ → Piece n n
| 0 => Recipe.residual n
| k+1 => (diag r n).comp (new n k)

def old (n : ℤ) : ℕ → Piece (n-1) n
| 0 => Recipe.iOld r n
| k+1 => (diag r (n-1)).comp (old n k) +
         (cross r _ n (sub_add_cancel ..)).comp (new r n k)

variable {C : Type*} [Category* C] [Abelian C]

private lemma succ (Y : Pair C ℤ) (S : Sums Y.R) (k : ℕ) :
    Y.shiftIter S (k+1) = Y.shiftMap S ≫ Y.shiftIter S k := by
  induction k with
  | zero => simp [Pair.shiftIter_succ]
  | succ k ih =>
    rw [Pair.shiftIter_succ]
    conv_rhs => rw [Pair.shiftIter_succ]
    rw [ih, Category.assoc]

variable (R : Packet C) (h : R.FitsRange r) (S : Sums R.lane)

lemma diag_eval (i) :
    (diag r i).eval R = -StepBlocks.p (R.delta r).get i := by
  rw [StepBlocks.p, R.delta_get, diag, Fan.eval_neg]
  rfl

lemma cross_eval (i j) (eq : i+1 = j) :
    (cross r i j eq).eval R =
      (-(StepBlocks.a (R.delta r).get i + StepBlocks.c (R.delta r).get i))
        ≫ eqToHom (congrArg R.lane eq) := by
  subst j
  change (-(Recipe.deltaA r i + Recipe.deltaC r i)).eval R = _ ≫ 𝟙 _
  rw [Category.comp_id, StepBlocks.a, StepBlocks.c, R.delta_get,R.delta_get,
      Fan.eval_neg,Fan.eval_add]
  rfl

lemma read (n : ℤ) (k : ℕ) :
    ((R.pair r h).shiftIter S k).f n ≫ R.sec r S n =
      (S n).desc ((old r n k).eval R) ((new r n k).eval R) := by
  induction k with
  | zero =>
    rw [Pair.shiftIter_zero, HomologicalComplex.id_f,Category.id_comp]
    rfl
  | succ k ih =>
    have e : (R.pair r h).blocks - Blocks.basic _ = R.delta r := R.blocks_sub r
    rw [succ,HomologicalComplex.comp_f,Category.assoc,ih,Pair.shiftMap_f,e,
        stepX,BinSum.mat_desc,zero_comp,zero_add]
    rw [old,new,Fan.eval_add,Fan.eval_comp,Fan.eval_comp,Fan.eval_comp,
        diag_eval,diag_eval,cross_eval]

include h

lemma residual (n : ℤ) (k : ℕ) :
    R.residual (n-1) ≫ (old r n k).eval R = (old r n k).eval R ∧
    R.residual n ≫ (new r n k).eval R = (new r n k).eval R := by
  let s := std R.lane
  have nat : R.both s n ≫ ((R.pair r h).shiftIter s k).f n =
      ((R.pair r h).shiftIter s k).f n ≫ R.both s n :=
    congrArg (fun v => v.f n) (Pair.shiftIter_naturality s s (R.residualMap r h) k)
  have b := congrArg (· ≫ R.sec r s n) nat
  rw [Category.assoc,Category.assoc,(R.blockLaws h).both_sec,
      read,Packet.both,BinSum.map_desc] at b
  constructor
  · simpa only [BinSum.inl_desc] using congrArg ((s n).inl ≫ ·) b
  · simpa only [BinSum.inr_desc] using congrArg ((s n).inr ≫ ·) b

lemma post (n : ℤ) :
    (Recipe.qOld r n).eval R ≫ R.residual (n-1) = (Recipe.qOld r n).eval R ∧
    (Recipe.qNew r n).eval R ≫ R.residual n = (Recipe.qNew r n).eval R := by
  let s := std R.lane
  have b := (R.blockLaws h).q_both s n
  rw [Packet.q,Packet.both,BinSum.lift_map] at b
  constructor
  · simpa only [BinSum.lift_fst] using congrArg (· ≫ (s n).fst) b
  · simpa only [BinSum.lift_snd] using congrArg (· ≫ (s n).snd) b

end Aim


variable {P : Config} {C : Type*} [Category* C] [Abelian C]
variable {X : Sys P C} {l : X.Laws}
variable (F : Expansion l)

/-- Reading certificates for a candidate script. -/
structure Win (s : Script P) : Prop where
  delta (t n) : Reads F ((F.clipped.delta P.range).get t n) (s.delta t n)
  qOld (n) : Reads F ((Recipe.qOld P.range n).eval F.clipped) (s.readOld n)
  qNew (n) : Reads F ((Recipe.qNew P.range n).eval F.clipped) (s.readNew n)
  old (k n) : Reads F ((Aim.old P.range n (k+1)).eval F.clipped) (s.spotOld k n)
  new (k n) : Reads F ((Aim.new P.range n (k+1)).eval F.clipped) (s.spotNew k n)
  gain (n k) : ∃ f : Grid P k n (k+1) n, Reads F ((F.clipped.delta P.range).get .p n) f

lemma laws : F.clipped.BlockLaws P.range := F.clipped.blockLaws F.clipped_fits


lemma pin_one (k : ℕ) : pin F k 1 first = F.probe k 1 first := by
  have z : P.zone (Relay.initial 1) first = Set.univ := by
    simp [Config.zone, Relay.initial, first, chamber, spanCut, earlier, P.pos.le]
  rw [pin, Sys.zone, z, l.toLaws.cut_univ, Category.comp_id]

lemma Reads.solo {k d : ℕ} {n : ℤ} {φ : F.desk 1 ⟶ F.desk n}
    {g : Grid P k 1 d n} (r : Reads F φ g) (j) :
    φ ≫ pin F d n j = F.probe k 1 first ≫ X.run g first j := by
  rw [r.read, Fintype.sum_unique, ← pin_one]
  rfl

namespace Win
variable {F} {s : Script P} (w : Win F s)
include w

lemma epic : F.Epic := (w.qOld 0).epic

lemma supports : s.Supports X where
  pre_delta t n := (w.delta t n).active_left ((laws F).residual_delta ..)
  delta_post t n := (w.delta t n).active_right ((laws F).delta_residual ..)
  pre_readOld n := (w.qOld n).zone_left
  pre_readNew n := (w.qNew n).zone_left
  readOld_post n := (w.qOld n).active_right (Aim.post _ _ F.clipped_fits n).1
  readNew_post n := (w.qNew n).active_right (Aim.post _ _ F.clipped_fits n).2
  pre_spotOld k n := (w.old k n).active_left (Aim.residual _ _ F.clipped_fits n (k+1)).1
  pre_spotNew k n := (w.new k n).active_left (Aim.residual _ _ F.clipped_fits n (k+1)).2
  spotOld_post k n := (w.old k n).zone_right
  spotNew_post k n := (w.new k n).zone_right

lemma aligned : s.Aligned F where
  supports := w.supports
  residual _ _ _ := (residual_pin ..).symm
  deltaP n := (w.delta .p n).localEq (Recipe.deltaP P.range n)
    (F.clipped.delta_get P.range .p n).symm

lemma first_read : X.run (s.readNew 1) first first =
    X.arr (P.cellShrink (Nat.zero_le 1) 1 first).le := by
  have one : (Recipe.qNew P.range 1).eval F.clipped = F.clipped.unit _ := by
    let S := std F.clipped.lane
    simpa [Packet.q] using congrArg (· ≫ (S 1).snd) ((laws F).q_one S)
  have := probe_epi F w.epic 1 1 first
  rw [← cancel_epi (F.probe 1 1 first), ← (w.qNew 1).solo F, one,unit_pin,pin_one]
  exact (F.eval_arr Finset.Subset.rfl (P.cellShrink (Nat.zero_le 1) 1 first).le).symm

end Win
end BSD.P4.Rope.Impl

/-! # The low-degree identities -/

namespace BSD.P4.Rope.Impl


open CategoryTheory Limits P3.Paired SharedCat Relay

variable {P : Config} {C : Type*} [Category* C] [Abelian C]
variable {X : Sys P C} {l : X.Laws}
variable (F : Expansion l)

private lemma edge {a : Test P} {I x} (sub : I ⊆ a.face) (e : Adds x I (Relay.initial 2))
    (h : ∀ i, a ≤ P.cell 1 2 i)
    {n} {φ : F.desk 2 ⟶ F.desk n} {g : Grid P 1 2 0 n}
    (r : Reads F φ g) (j) :
    F.eval a sub ≫ (∑ i, X.arr (h i) ≫ X.run g i j) =
      (F.clipped.ins e ≫ φ) ≫ pin F 0 n j := by
  simp only [Preadditive.comp_sum,Category.assoc,r.read]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [clipped_ins, Category.assoc,unit_pin_assoc, ← r.probe_left,Expansion.probe,
      F.map_eval_assoc,F.eval_arr_assoc]

private theorem edgeL : Adds 1 (Relay.initial 1) (Relay.initial 2) :=
  Recipe.adds 1 (by decide)

private theorem edgeR : Adds 0 {1} (Relay.initial 2) :=
  ⟨by decide, fun {x} => by simp; omega⟩

private abbrev u : F.desk 2 ⟶ F.desk 1 := (Recipe.qOld P.range 2).eval F.clipped
private abbrev v : F.desk 2 ⟶ F.desk 2 := (Recipe.qNew P.range 2).eval F.clipped
private abbrev d : F.desk 1 ⟶ F.desk 1 := (F.clipped.delta P.range).p 1
private abbrev c : F.desk 1 ⟶ F.desk 2 := (F.clipped.delta P.range).c 1

private lemma zeros :
    F.clipped.ins edgeR ≫ u F = 0 ∧ F.clipped.ins edgeR ≫ v F = 0 := by
  let S := std F.desk
  have e := (laws F).ins_q S edgeR (by decide)
  rw [Packet.q,BinSum.comp_lift] at e
  constructor
  · simpa only [BinSum.lift_fst,zero_comp] using! congrArg (· ≫ (S 2).fst) e
  · simpa only [BinSum.lift_snd,zero_comp] using! congrArg (· ≫ (S 2).snd) e

private lemma chain :
    F.clipped.ins edgeL ≫ u F = F.clipped.unit _ ≫ (𝟙 _ + d F) ∧
    F.clipped.ins edgeL ≫ v F = F.clipped.unit _ ≫ c F := by
  let S := std F.desk
  have bin : (S 1).inr ≫ (F.clipped.blocks P.range).d S 1 =
      (S (1+1)).lift ((F.clipped.blocks P.range).p 1) ((F.clipped.blocks P.range).c 1) := by
    rw [Blocks.d,Blocks.block', BinSum.inr_mat]
    congr 1 <;> exact Category.comp_id _
  rw [Packet.blocks, Blocks.add_p, Blocks.basic_p, Blocks.add_c, Blocks.basic_c,
      zero_add] at bin
  have e := (laws F).q_chain S 1 (by decide)
  rw [(laws F).q_one,Category.assoc,Packet.blocks,bin,Packet.q,
      BinSum.comp_lift,BinSum.comp_lift] at e
  constructor
  · simpa only [BinSum.lift_fst] using! congrArg (· ≫ (S (1+1)).fst) e
  · simpa only [BinSum.lift_snd] using! congrArg (· ≫ (S (1+1)).snd) e

private lemma unit_first :
    F.clipped.unit _ ≫ F.probe 0 1 first = F.probe 0 1 first := by
  rw [← pin_one, unit_pin]

private lemma edge_l {n} {φ : F.desk 2 ⟶ F.desk n} {g : Grid P 1 2 0 n}
    (r : Reads F φ g) (j) (ψ : F.desk 1 ⟶ F.desk n)
    (h : F.clipped.ins edgeL ≫ φ = F.clipped.unit _ ≫ ψ)
    {z : X.cell 0 1 first ⟶ X.cell 0 n j}
    (eq : ψ ≫ pin F 0 n j = F.probe 0 1 first ≫ z) :
    ∑ i, X.arr (P.left i) ≫ X.run g i j = z := by
  have := probe_epi F r.epic 0 1 first
  rw [← cancel_epi (F.probe 0 1 first)]
  refine (edge F (I := Relay.initial 1) Finset.Subset.rfl edgeL P.left r j).trans ?_
  rw [h,Category.assoc,eq,← Category.assoc,unit_first]

private lemma edge_r {n} {φ : F.desk 2 ⟶ F.desk n} {g : Grid P 1 2 0 n}
    (r : Reads F φ g) (j)
    (h : F.clipped.ins edgeR ≫ φ = 0) :
    ∑ i, X.arr (P.right i) ≫ X.run g i j = 0 := by
  have := r.epic P.second
  rw [← cancel_epi (F.eval P.second Finset.Subset.rfl),comp_zero]
  refine (edge F (I := {1}) Finset.Subset.rfl edgeR P.right r j).trans ?_
  rw [h,zero_comp]

namespace Win
variable {F} {s : Script P} (w : Win F s)
include w

private lemma U : Reads F (u F) s.readTwo := w.qOld 2
private lemma D : Reads F (d F) s.rawP := w.delta .p 1
private lemma Cc : Reads F (c F) s.rawC := w.delta .c 1

private lemma turn_eq (k m) :
    (Aim.new P.range 1 m).eval F.clipped ≫ pin F k 1 first =
      F.probe 0 1 first ≫
        Rope.turn (-X.run s.rawP first first) m ≫ X.arr (P.solo 0 k) := by
  induction m with
  | zero =>
    change F.clipped.residual 1 ≫ _ = _
    rw [(laws F).residual_one,unit_pin,pin_one,Rope.turn,Category.id_comp]
    exact (F.eval_arr Finset.Subset.rfl (P.solo 0 k)).symm
  | succ m ih =>
    have e : (-d F) ≫ F.probe 0 1 first = F.probe 0 1 first ≫ (-X.run s.rawP first first) := by
      rw [Preadditive.neg_comp,Preadditive.comp_neg, ← w.D.solo F,pin_one]
    have diag : (Aim.diag P.range 1).eval F.clipped = -d F := Aim.diag_eval ..
    rw [Aim.new,Fan.eval_comp,diag,Category.assoc,ih,← Category.assoc,e,
        Category.assoc,Rope.turn,Category.assoc]

lemma pulse : s.Pulse X where
  active := by
    have := probe_epi F w.epic 0 1 first
    rw [← cancel_epi (F.probe 0 1 first), ← residual_pin,
        (laws F).residual_one, unit_pin,pin_one,Category.comp_id]
  left_p := by
    apply edge_l F w.U first _ (chain F).1
    rw [Preadditive.add_comp,Category.id_comp,w.D.solo F,pin_one,Preadditive.comp_add,
        Category.comp_id]
  left_c j := edge_l F (w.qNew 2) j _ (chain F).2 (w.Cc.solo F j)

  right_p := edge_r F w.U first (zeros F).1
  right_c j := edge_r F (w.qNew 2) j (zeros F).2
  spot k := by
    have := probe_epi F w.epic 0 1 first
    rw [← cancel_epi (F.probe 0 1 first), ← (w.new k 1).solo F]
    exact w.turn_eq ..

end Win
end BSD.P4.Rope.Impl

/-! # Transfer the formal pairing and its comparison to fixed windows -/

namespace BSD.P4.Rope.Impl


open CategoryTheory Limits P3.Paired Relay

variable {P : Config} {C : Type*} [Category* C] [Abelian C]
variable {X : Sys P C} {l : X.Laws}
variable (F : Expansion l)

abbrev left := F.clipped.pair P.range F.clipped_fits
abbrev twins := std (left F).R
abbrev twinned := (left F).complex' (twins F)
abbrev qn := F.clipped.q P.range (twins F)
abbrev sec := F.clipped.sec P.range (twins F)

namespace Win
variable {F} {s : Script P} (w : Win F s)
include w

lemma cover {R : ℤ → C} {L : Lines X R} (fit : L.Fits) :
    Cover (left F).blocks (s.blocks L) (ferry F L) L.active where
  inter := (Blocks.basic_inter _).add_blocks <| Inter.of_get fun t n => by
    rw [Script.perturbation_get]
    exact (w.delta t n).lane_square fit ((laws F).residual_delta ..) ((laws F).delta_residual ..)
  onto n := ferry_onto F w.epic L n
  proj := ferry_active F fit
  src t n := by
    rw [Script.blocks, add_sub_cancel_left, Script.perturbation_get]
    simp_rw [Preadditive.comp_sum, (w.delta t n).lane_run_assoc fit ((laws F).residual_delta ..)]

lemma sound : s.Sound X :=
  ⟨w.supports,w.first_read,fun _ fit => (w.cover fit).isDiff (left F).isDiff⟩


variable {Y : Pair C ℤ} {L : Lines X Y.R} (y : s.Realizes Y L) (S : Sums Y.R)

include y

lemma wave_cov : Cover (left F).blocks Y.blocks (ferry F L) L.active := by
  rw [y.blocks]
  exact w.cover y.fits

abbrev wave : left F ⟶ Y := ⟨_,(w.wave_cov y).inter⟩

def reach : twinned F ⟶ Y.complex' S := Pair.complexMap' _ _ (w.wave y)

instance : QuasiIso (w.reach y S) := by
  refine Cover.quasiIso.{0} (w.wave y) (w.wave_cov y) _ _ fun n => ?_
  have e : (left F).blocks - Blocks.basic _ = F.clipped.delta P.range :=
    F.clipped.blocks_sub _
  rw [e]
  exact filter F y.fits ((laws F).residual_delta .p n) ⟨_,w.delta .p n⟩ (w.gain n)

lemma reach_f (n) :
    (w.reach y S).f n = (twins F n).map (S n) (ferry F L _) (ferry F L _) := rfl

lemma sec_qn_reach (n) :
    sec F n ≫ qn F n ≫ (w.reach y S).f n = (w.reach y S).f n := by
  rw [(laws F).sec_q_assoc,Packet.both,reach_f,BinSum.map_map,residual_ferry,residual_ferry]

lemma row (n) : qn F n ≫ (w.reach y S).f n = s.row F L S n := by
  obtain ⟨a,b⟩ := Aim.post _ _ F.clipped_fits n
  rw [reach_f,qn,Packet.q,BinSum.lift_map,
      (w.qOld n).to_lane_probe L a,(w.qNew n).to_lane_probe L b]
  refine (S n).hom_ext ?_ ?_ <;>
    simp [Script.row,Preadditive.sum_comp,Script.read]


variable {A : C} {k : ℕ} {n : ℤ}

lemma delay_active (u : Stencil X k n A) :
    (S n).map (S n) (L.active _) (L.active _) ≫ u.delayed s L S =
      u.delayed s L S := by
  obtain ⟨a,b⟩ := Aim.residual _ _ F.clipped_fits n (k+1)
  rw [Stencil.delayed,Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Category.assoc,Script.spot,BinSum.map_desc]
  simp_rw [Preadditive.comp_sum,(w.old k n).lane_run y.fits a,(w.new k n).lane_run y.fits b]

lemma reach_spot (k n j) :
    (w.reach y S).f n ≫ s.spot L S k n j =
      ((left F).shiftIter (twins F) (k+1)).f n ≫ sec F n ≫ pin F k n j := by
  obtain ⟨a,b⟩ := Aim.residual _ _ F.clipped_fits n (k+1)
  rw [reach_f,Script.spot,BinSum.map_desc]
  conv_rhs =>
    rw [← Category.assoc,Aim.read,BinSum.desc_comp,
        (w.old k n).from_lane y.fits a,(w.new k n).from_lane y.fits b]

lemma reach_delay (u : Stencil X k n A) :
    (w.reach y S).f n ≫ u.delayed s L S =
      ((left F).shiftIter (twins F) (k+1)).f n ≫ sec F n ≫ u.localize F := by
  simp only [Stencil.delayed,Stencil.localize,Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Category.assoc, reach_spot,pin]
  simp only [Category.assoc]

end Win


abbrev driver : F.packet.Driver where
  map := F.diagram.map
  map_id := F.diagram.map_id
  map_comp := F.diagram.map_comp
  edge _ := by rw [F.packet_full,Category.comp_id]; rfl

abbrev navigator : F.clipped.Driver :=
  (driver F).clip P.range F.packet_window

variable [HasLimitsOfSize.{0,0} C]

/-- The formal projection, before passing to fixed windows. -/
def firstLeg : F.complex ⟶ twinned F :=
  F.clipped.pairProj _ F.clipped_fits (navigator F) (twins F)

instance : QuasiIso (firstLeg F) :=
  F.packet.pairProj_clip_quasiIso _ F.packet_window (driver F) (twins F)
    F.packet_full (span_complete F)

lemma firstLeg_f (n) : (firstLeg F).f n = F.select n ≫ qn F n := rfl

/-- Source-only formula controlling routing homotopies: through the formal
pairing, shift homotopy there and section readout back into cube term. -/
def sweep (k : ℕ) (i j : ℤ) : F.complex.X i ⟶ F.complex.X j :=
  (firstLeg F).f i ≫
    ((left F).shiftIterHomotopy (twins F) (k+1)).hom i j ≫
    sec F j ≫ cell.ι F.diagram j (Relay.initial j)


namespace Win
variable {F} {s : Script P} (w : Win F s)
variable {Y : Pair C ℤ} {L : Lines X Y.R} (y : s.Realizes Y L) (S : Sums Y.R)

include w y

lemma projection (n) :
    (firstLeg F ≫ w.reach y S).f n = s.project F L S n := by
  rw [HomologicalComplex.comp_f,firstLeg_f,Category.assoc,row,Script.project]

section Back
variable {A : C} {k : ℕ} {n : ℤ} (u : Stencil X k n A) (v : (S n).pt ⟶ A)
variable (eq : u.face F = s.project F L S n ≫ v)
include eq

lemma local_back :
    sec F n ≫ u.localize F = (w.reach y S).f n ≫ v := by
  rw [← w.sec_qn_reach y S n, Category.assoc,Category.assoc]
  obtain h|h := le_total n 0
  · rw [sec,Packet.sec_eq_zero _ _ _ h,zero_comp,zero_comp]
  congr 1
  rw [Stencil.face, Script.project, ← w.row y S, Category.assoc,Category.assoc] at eq
  simpa only [Expansion.select, cell.ι_π_assoc _ (deg_initial h),Category.id_comp] using
    congrArg (cell.ι F.diagram n (Relay.initial n) ≫ ·) eq

lemma back : u.delayed s L S = (Y.shiftIter S (k+1)).f n ≫ v := by
  refine (w.wave_cov y).cancelTerm (twins F) S n _ _ (w.delay_active y S u)
    (Cover.shiftIter_assoc (w.wave y) (w.wave_cov y) S _ (Nat.succ_pos _) n v) ?_
  rw [← w.reach_f y S,w.reach_delay,w.local_back y S u v eq,
      ← Category.assoc, ← HomologicalComplex.comp_f,reach,
      ← Pair.shiftIter_naturality,HomologicalComplex.comp_f,Category.assoc]

end Back

omit w y in
private def copy {Z Z' : CochainComplex C ℤ} {f g f' g' : Z ⟶ Z'}
    (H : Homotopy f g) (a : f = f') (b : g = g') : Homotopy f' g' where
  hom := H.hom
  zero := H.zero
  comm := by subst f'; subst g'; exact H.comm


lemma route (q : F.complex ⟶ Y.complex' S) (hq : ∀ n, q.f n = s.project F L S n)
    {Z : CochainComplex C ℤ} (f : F.complex ⟶ Z) (k : ℕ)
    (u : ∀ n, Stencil X k n (Z.X n)) (hf : ∀ n, f.f n = (u n).face F) :
    ∃ g : Y.complex' S ⟶ Z, (∀ n, g.f n = (u n).delayed s L S) ∧
      ∃ H : Homotopy f (q ≫ g),
        (∀ i j, H.hom i j = sweep F k i j ≫ f.f j) ∧
        ∀ (i j : ℤ) (v : (S j).pt ⟶ Z.X j) (_ : f.f j = q.f j ≫ v),
          H.hom i j = q.f i ≫ (Y.shiftIterHomotopy S (k+1)).hom i j ≫ v := by
    have : q = firstLeg F ≫ w.reach y S := by ext; rw [hq, w.projection]
    subst q
    -- lift to the formal pairing
    have loc : F.clipped.Local (navigator F) f (fun n => (u n).localize F) := by
      refine ⟨fun n => ?_,fun n => (hf n).symm⟩
      rw [Stencil.localize, Preadditive.comp_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simpa only [pin,Category.assoc] using unit_pin_assoc F k n i ((u n).entry i)
    let b : twinned F ⟶ Z := loc.factor _ F.clipped_fits (twins F)
    have eq : firstLeg F ≫ b = f := loc.pairProj_factor _ F.clipped_fits (twins F)
    -- the shift of b descends along the ferry
    let shift := (left F).shiftIter (twins F) (k+1)
    let g : Y.complex' S ⟶ Z := CochainComplex.ofHom (fun i => (u i).delayed s L S)
      (Cover.chainMap (w.wave y) (w.wave_cov y) (twins F) S (shift ≫ b) _
        (fun i => w.delay_active y S _) (fun i => w.reach_delay y S (u i)))
    have through : w.reach y S ≫ g = shift ≫ b := by ext i; exact w.reach_delay y S (u i)
    let H := (left F).shiftIterHomotopy (twins F) (k+1)
    refine ⟨g,fun _ => rfl, copy ((H.compRight b).compLeft (firstLeg F))
      (by rw [Category.id_comp,eq]) (by rw [Category.assoc,through]), ?_, ?_⟩
    · intro i j
      change (firstLeg F).f i ≫ H.hom i j ≫ sec F j ≫ (u j).localize F = _
      simp only [hf, H, sweep, Stencil.face, Category.assoc]
      obtain h|h := le_total j 0
      · simp only [sec,Packet.sec_eq_zero _ _ _ h,zero_comp]
      · rw [Expansion.select, cell.ι_π_assoc _ (deg_initial h)]
    intro i j v hv
    change (firstLeg F).f i ≫ H.hom i j ≫ b.f j = _
    have bj : b.f j = (w.reach y S).f j ≫ v :=
      w.local_back y S (u j) v (by rw [← hf,hv,hq])
    rw [bj,HomologicalComplex.comp_f,Category.assoc,reach,
        Pair.shiftIterHomotopy_naturality_assoc]

lemma prediction : s.Prediction F Y L S where
  projects := ⟨_,w.projection y S,inferInstance⟩
  back := w.back y S
  route q hq Z f k u hf := by
    obtain ⟨g,hg,H,_,hH⟩ := w.route y S q hq f k u hf
    exact ⟨g, hg, H, hH⟩


omit y in
lemma correct : s.Correct F where
  sound := w.sound
  prediction := w.prediction

end Win
end BSD.P4.Rope.Impl

end OAI.NumberTheory.BirchSwinnertonDyer
