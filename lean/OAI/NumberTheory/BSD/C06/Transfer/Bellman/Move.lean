module
public import OAI.NumberTheory.BSD.C06.Transfer.Spec
public import OAI.NumberTheory.BSD.C06.Transfer.Semantic.Signal
public import OAI.NumberTheory.BSD.C06.Transfer.Bellman.Game
import OAI.NumberTheory.BSD.C06.Diagonal.TestLink
import OAI.NumberTheory.BSD.Cat.Ultra.Single

/-!
# The graph game

For a shape, marker, and axes, the moves specify graphs by semantic
signals (candidate acts). Pay is the sum of errors on a finite test
suite. These are gap costs of semantic cuts and enjoy all properties
needed by Game.

Convert a strategy into the promised output of ViaFlags, including
commutant invariance. Reduce transfer to a cheap-move hypothesis on
rich balanced states.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.Transfer
open ShaFiniteness ShaFiniteness.Stage ShaFiniteness.Stage.Obj ShaFiniteness.AddSeed C05 C06.Diagonal HeckeWeil.AR

variable {N : Stage} [N.Tensor]

structure Move (P : Shape N) (m : MarkAlg) (α : Type) [Finite α] (d : P.S.Obj) where
  signal (a : m.Lbl α) {W W'} (h : W + a.wt.pad (InLeft α) = W') :
    Signal d (P.gen W.tile) (P.gen W'.tile)
  split (U U' V : Herm α ℚ) (a : m.Lbl α)
      (h : U.block V + a.wt.pad (InLeft α) = U'.block V) :
    Signal.Split (signal a h) (P.genSplit U.tile V.tile) (P.genSplit U'.tile V.tile)

variable {P : Shape N} {m : MarkAlg} {α : Type} [Finite α]
variable {C : Stage} {M L : P.S.Model C} {d e : P.S.Obj} {A : Cell d}

namespace Move

instance : Nonempty (Move P m α d) :=
  ⟨⟨fun _ {_ _} _ => ⊥, fun _ _ _ _ _ => Signal.split_bot _ _⟩⟩

variable (k : N.Scalars Kalg) (r : Move P m α d)

def graphs (w : A.Window M L) : Graphs P L m (InLeft α) :=
  fun a _ _ h => w.read (r.signal a h)

def pull (B : Cell e) : Move P m α (e ⊗ₚ d) where
  signal a {_ _} h := (r.signal a h).pull B
  split U U' V a h := (r.split U U' V a h).pull B

def shift (f : d ≅ₚ e) : Move P m α e where
  signal a {_ _} h := (r.signal a h).move f
  split U U' V a h := (r.split U U' V a h).move f

theorem graphs_pull {B : Cell e} {M' : P.S.Model C} (v : B.Window M' M)
    (w : A.Window M L) :
    (r.pull B).graphs (v.trans w) = r.graphs w := by
  funext a X Y h
  exact v.read_pull w (r.signal a h)

theorem graphs_shift (f : d ≅ₚ e) (w : A.Window M L) :
    (r.shift f).graphs (w.move f) = r.graphs w := by
  funext a X Y h
  exact w.read_move (r.signal a h) f

abbrev Tests (m : MarkAlg) (α : Type) [Finite α] := RawActs.Test m (InLeft α)

def fee (M : P.S.Model C) (A : Cell d) (t : Tests m α) :=
  defect P _ k (r.graphs (A.window M)) t

theorem fee_nonneg (M : P.S.Model C) (A : Cell d) (t : Tests m α) :
    0 ≤ r.fee k M A t :=
  RawActs.err_nonneg ..

section

variable {ι : Type*} {D : ι → Stage} {Q : Transport D C}
    {J : ∀ i, P.S.Model (D i)} (l : Q.ModelLink J M)

@[implicit_reducible] private def atW (U : Herm α ℚ) :
    Q.Link (fun i => (P.rep (J i)).atWidth U) ((P.rep M).atWidth U) :=
  l.atObj (P.gen U.tile)

private theorem rel_wall (p : WallPos α ℚ) (U V) :
    (atW l U).relHom (atW l V) (fun i => ((P.rep (J i)).wall α p).run U V)
      (((P.rep M).wall α p).run U V) := by
  by_cases h : U + WallPos.weight p = V
  · simp only [TileRep.wall_run _ p h]
    exact l.rel_map _
  · have hz {D : Stage} (F : TileRep ℚ D) : (F.wall α p).run U V = 0 :=
      GOp.off _ (by rw [WallAct.deg]; exact h)
    simp only [hz]
    exact Transport.Link.rel_zero _ _

private theorem rel_eta (U : Herm α ℚ) (c : Kalg) :
    (atW l U).relHom (atW l U) (fun i => eta P (J i) k U c) (eta P M k U c) :=
  l.rel_map _

end

private def iLink {x y : C.Obj} (e : x ≅ₒ y) :
    (Stage.AddFun.id C).transport.Link (fun _ => x) y :=
  ⟨trivial, e⟩


private theorem rel_graph {x x' y y' : C.Obj} (e : x ≅ₒ x') (f : y ≅ₒ y')
    {R : (x ×ₒ y).Cut} {R' : (x' ×ₒ y').Cut} (h : (e.prod f).cut R = R') :
    ((iLink e).prod (iLink f)).relCut (fun _ => R) R' := by
  have k : iLink (e.prod f) = (iLink e).prod (iLink f) := by
    apply Transport.Link.eq_prod <;> rw [Transport.Link.relHom_iff] <;> rfl
  rw [← k]
  change (e.prod f).cut R.incl.range = R'
  rw [Cut.range_incl, h]

theorem fee_window (w : A.Window M L) (t : Tests m α) :
    r.fee k M A t = defect P L k (r.graphs w) t := by
  obtain ⟨i,hi⟩ := (A.window M).exists_iso w
  let l : (Stage.AddFun.id C).transport.ModelLink (fun _ => A.grade M) L :=
    ⟨fun x => iLink (i.app x),
      fun g => (Transport.Link.relHom_iff ..).mpr (i.naturality g)⟩
  have hg : RawActs.Linked (atW l) (fun _ => r.graphs (A.window M)) (r.graphs w) := by
    intro a U V h
    exact rel_graph _ _ ((A.window M).iso_read w i hi (r.signal a h))
  exact hg.err_rel (rel_wall l) (rel_eta k l) (fun v b => v () = b)
    (fun k => k.iso.vol_eq) t

theorem fee_pull {B : Cell e} (w : B.Window M L) (A : Cell d) (t : Tests m α) :
    (r.pull B).fee k M (B.thenCell A) t = r.fee k L A t := by
  rw [fee_window k _ (w.trans (A.window L)), graphs_pull]
  rfl

theorem fee_shift (M : P.S.Model C) (A : Cell d) (f : d ≅ₚ e) (t : Tests m α) :
    (r.shift f).fee k M (A.move f) t = r.fee k M A t := by
  rw [fee_window k _ ((A.window M).move f), graphs_shift]
  rfl


theorem fee_gap (A : Cell d) (t : Tests m α) :
    ∃ (x : P.S.Obj) (U V : Syn x), ∀ {C : Stage} (M : P.S.Model C),
      r.fee k M A t = gap (U.eval M) (V.eval M) := by
  let x := P.gen t.src.tile
  let y := P.gen t.tgt.tile
  let q {C : Stage} (M : P.S.Model C) := ((A.window M).q x).prod ((A.window M).q y)
  let u {C : Stage} (M : P.S.Model C) :=
    (q M).pull (RawActs.left (r.graphs (A.window M)) ((P.rep _).wall _) (eta P _ k) t)
  let v {C : Stage} (M : P.S.Model C) :=
    (q M).pull (RawActs.right (r.graphs (A.window M)) ((P.rep _).wall _) (eta P _ k) t)
  have rel {ι : Type 1} {C : ι → Stage} {D : Stage} {Q : Transport C D} [Q.Exact]
      {M : ∀ i, P.S.Model (C i)} {L : P.S.Model D} (l : Q.ModelLink M L) :
      ((l.atObj _).prod (l.atObj _)).relCut (fun i => u (M i)) (u L) ∧
      ((l.atObj _).prod (l.atObj _)).relCut (fun i => v (M i)) (v L) := by
    have hg : RawActs.Linked (atW (A.linkGrade l)) (fun i => r.graphs (A.window (M i)))
        (r.graphs (A.window L)) := by
      intro a _ _ h
      exact Cell.Window.rel_read l (r.signal a h)
    obtain ⟨hl,hr⟩ := hg.test (rel_wall _) (rel_eta k _) t
    have hq := (A.rel_window_q l x).prod (A.rel_window_q l y)
    exact ⟨hq.pull hl, hq.pull hr⟩
  let U : Signal d x y := ⟨u, fun l => (rel l).1⟩
  let V : Signal d x y := ⟨v, fun l => (rel l).2⟩
  refine ⟨_,U.toSyn,V.toSyn,?_⟩
  intro C M
  rw [RelSyn.eval_toSyn, RelSyn.eval_toSyn, Obj.Iso.gap_cut]
  exact ((q M).gap_pull _ _).symm


variable {D : Calibration P}

private theorem gap_vol_zero {X : C.Obj} (h : X.vol = 0) (U V : X.Cut) :
    gap U V = 0 := by
  have z (W : X.Cut) : len W = 0 :=
    le_antisymm ((len_mono le_top).trans_eq ((len_top X).trans h)) (by simpa using len_mono (show ⊥ ≤ W from bot_le))
  rw [gap, z, z, sub_zero]

theorem fee_free (x : State D) (A : Cell d)
    (h : A.mass x.M = 0) (t : Tests m α) : r.fee k x.M A t = 0 := by
  have z (U : Herm (α ⊕ α) ℚ) : ((P.rep (A.grade x.M)).atWidth U).vol = 0 :=
    ((x.reg.grade A).vol (P.gen U.tile)).trans (by rw [Model.mass_grade, h, zero_mul])
  unfold fee defect RawActs.err
  apply gap_vol_zero
  rw [vol_prod, z, z, add_zero]

@[implicit_reducible] def game (D : Calibration P) (ts : Finset (Tests m α)) :
    Game D where
  Move := Move P m α
  can _ := inferInstance
  pay {_} M {_} A r := ∑ t ∈ ts, r.fee k M A t
  pull A r := r.pull A
  shift f r := r.shift f
  pay_pull w B r := Finset.sum_congr rfl (fun t _ => r.fee_pull k w B t)
  pay_shift {_} M {_} {_} A f r := Finset.sum_congr rfl (fun t _ => r.fee_shift k M A f t)
  pay_nonneg {_} M {_} A r := Finset.sum_nonneg (fun t _ => r.fee_nonneg k M A t)
  scale {_} {_} {_} {_} h {_} A r := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun t _ => ?_)
    obtain ⟨_,U,V,hu⟩ := r.fee_gap k A t
    rw [hu,hu,h.gap]
  free x {_} A h r := Finset.sum_eq_zero (fun t _ => r.fee_free k x A h t)
  continuous {_} {_} {_} {_} h {_} A r := by
    simp only [div_eq_mul_inv, Finset.sum_mul]
    apply tendsto_finsetSum
    intro t _
    obtain ⟨_,U,V,hu⟩ := r.fee_gap k A t
    simp only [hu]
    simpa only [div_eq_mul_inv] using h.gap U V

end Move

namespace Game.Path

variable {D : Calibration P} {G : Game D} (M : P.S.Model C) (p : G.Path (Cell.whole d))

@[implicit_reducible] def frame : Frame M d p.n where
  step j := (p.vert j).boundary M
  mono i x := Syn.cyl_mono (p.mono i) x M
  zero x := by rw [p.start]; rfl
  last x := by rw [p.stop]; rfl

theorem honest : (p.frame M).Honest := by
  intro _ F _ x t j
  exact (p.vert j).honest M F x t

private theorem liftRel_eq {X Y : C.Obj} (L H : X.Cut) (L' H' : Y.Cut)
    (U : (L.interval H ×ₒ L'.interval H').Cut) :
    liftRel L H L' H' U =
      ((Subquot.interval L H).prod (.interval L' H')).pull U := by
  apply Cut.ext
  rintro ⟨x,y⟩
  rw [mem_liftRel L H L' H' U x y]
  simp only [Subquot.mem_pull, Subquot.prod_r, Subquot.r_interval]
  constructor
  · rintro ⟨hx,hy,h⟩
    exact ⟨(_, _), ⟨⟨⟨x,hx⟩,rfl,rfl⟩,⟨⟨y,hy⟩,rfl,rfl⟩⟩, h⟩
  · rintro ⟨⟨a,b⟩,⟨⟨z,rfl,rfl⟩,⟨w,rfl,rfl⟩⟩,h⟩
    exact ⟨z.property,w.property,h⟩

set_option backward.isDefEq.respectTransparency false in
theorem honestGraphs (i : Fin p.n) (r : Transfer.Move P m α d) :
    (p.frame M).HonestGraphs i (r.graphs ((p.cell i).window M)) := by
  intro U U' V a h
  unfold Frame.HonestRel Frame.lift
  rw [liftRel_eq]
  exact (r.split U U' V a h).invariant ((p.cell i).window M)

end Game.Path

open Move

/-- Arbitrarily cheap moves are available for rich balanced states. -/
def CheapCell (P : Shape N) (k : N.Scalars Kalg) (ts : Finset (Tests m α)) : Prop :=
  ∀ (D : Calibration P) (x : State D), x.Rich → x.Balanced → ∀ (ε : ℝ), 0 < ε →
    ∃ (d : P.S.Obj) (A : Cell d) (r : Move P m α d), D.Spectator d ∧ 0 < A.mass x.M ∧
      ∀ t ∈ ts, r.fee k x.M A t < ε * A.mass x.M

theorem CheapCell.game {k : N.Scalars Kalg} {ts : Finset (Tests m α)}
    (h : CheapCell P k ts) {D : Calibration P} (x : State D)
    (hr : x.Rich) (hb : x.Balanced) (ε : ℝ) (he : 0 < ε) :
    ∃ d, D.Spectator d ∧ ∃ (A : Cell d) (r : Move P m α d),
      (game k D ts).pay x.M A r < ε * A.mass x.M := by
  have hn : (0 : ℝ) < ts.card + 1 := add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) one_pos
  obtain ⟨d,A,r,hd,ha,ht⟩ := h D x hr hb _ (div_pos he hn)
  refine ⟨d,hd,A,r, lt_of_le_of_lt (Finset.sum_le_sum (fun t h => (ht t h).le)) ?_⟩
  rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, mul_div_assoc']
  refine mul_lt_mul_of_pos_right ((div_lt_iff₀ hn).mpr ?_) ha
  rw [mul_comm ε]
  exact mul_lt_mul_of_pos_right (lt_add_one _) he

theorem of_cheap [WallMeetGap]
    (h : ∀ (m : MarkAlg), m.Rich → Ripe m → ∀ A : Env, Sep.Admissible A.C →
      ∀ P : Shape A.C, P.Free → ∀ n : ℕ, 2 ≤ n →
      ∀ ts : Finset (Tests m (Fin n)), CheapCell P A.scalars ts) :
    ViaFlags := by
  constructor
  intro m hm hr A hs P hp C _ _ M hg n hn ts ε he
  obtain ⟨D,hD⟩ := hg.regular hp
  have ho : 0 < M.mass := hg.mass_one.symm ▸ one_pos
  let x : State D := ⟨C,M,hD,ho⟩
  obtain ⟨s,hs⟩ := (game A.scalars D ts).cheap hp
    (h m hm hr A hs P hp n hn ts).game x ε he
  let r (i) : Move P m (Fin n) s.d := s.path.move i
  refine ⟨s.d,_,s.path.frame M,fun i => (s.path.cell i).mass M,
    fun i => (r i).graphs ((s.path.cell i).window M),
    s.good.1, (hD.vol s.d).symm ▸ mul_pos ho s.good.pos, fun i => Cell.mass_nonneg ..,
    (s.path.sum_mass M).trans (Cell.mass_whole M), ?_,
    s.path.honest M, fun i => s.path.honestGraphs M i (r i), ?_⟩
  · intro i
    beta_reduce
    rw [← Model.mass_grade]
    exact (hD.regular_grade ho (s.path.cell i)).good
  · intro t ht
    rw [hD.vol]
    refine lt_of_le_of_lt ?_ ((div_lt_iff₀ (mul_pos ho s.good.pos)).mp hs)
    exact Finset.sum_le_sum (fun i _ => Finset.single_le_sum
      (fun j _ => (r i).fee_nonneg A.scalars M (s.path.cell i) j) ht)

end OAI.NumberTheory.BSD.Transfer
