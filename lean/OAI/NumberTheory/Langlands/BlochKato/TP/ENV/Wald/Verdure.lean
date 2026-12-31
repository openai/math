module

public import OAI.NumberTheory.Langlands.BlochKato.TP.ENV.Wald.Flowing
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Spools.Mark
public import OAI.NumberTheory.Langlands.BlochKato.TP.ENV.Wald.Shadow

/-!
# Ordinary Laurent entry
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.ENV.Wald


open Studio Local CMP Fabric

variable {K R : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K] [Ring R]
  {S : Spools R (Paint K)} {B : Album S.nominal} {A : Affix S.F B} (g : A.Billed)
  (p : ℕ) [Fact p.Prime] {I : Type} [Fintype I]
variable {X Y : Test} {x y : ℕ} {k j : Set (Paint K)} {d e : Paint K}

variable (A) in
structure Bower (X : Test) (x : ℕ) (k : Set (Paint K)) : Prop where
  root : X.root = x
  cut : A.cut X = k

lemma Base.bower {X : Fan} (h : Base X x k) : Bower A X.test x k := ⟨h.1,h.cut A⟩

structure Growth (x : ℕ) (d : Paint K) where
  t : Holes
  eq : d = -drip K x t

def Growth.zero : Growth x (0 : Paint K) := ⟨0,by simp⟩

def Growth.add (h : Growth x d) (l : Growth x e) : Growth x (d+e) :=
  ⟨h.t + l.t, by rw [map_add,neg_add,← h.eq,← l.eq]⟩

abbrev tick (K : Type) [Group K] [TopologicalSpace K] [GalCompact K]
    [MeasurableSpace K] [BorelSpace K] (p : ℕ) [Fact p.Prime] (x : ℕ) :=
  timer p (tack K x)

abbrev vee := (rat p).toPlace

def Growth.tick (w : ℝ) : Growth x (tick K p x w) :=
  ⟨-Finsupp.single (vee p) (w * (tuner p).gain), by
    rw [map_neg,neg_neg]
    exact (lined K x (u:=tuner p) rfl 0).scale _⟩

lemma Bower.line (h : Bower A X x k) (l : Growth x d) :
    Port.Lined X.root (vee p) d (l.t (vee p)) (tick K p x) (tuner p).gain := by
  rcases l with ⟨t,rfl⟩
  rw [h.root]
  exact lined K x (u:=tuner p) rfl t

lemma Bower.peg (h : Bower A X x k) (l : Growth x d) : Pegs K X.face d := by
  rw [l.eq]
  exact (Pegs.drip (h.root ▸ X.rooted) _).neg

/-- Ordinary cap-to-Laurent map at p. -/
def leaf (M) (h : Bower A X x k) (l : Growth x d) :
    ((S.F M).cap [tick K p x] k d).cycles 0 →ₗ[R] (B.curve M X).L (vee p) :=
  (ordinary g M X h.cut).enter _ _ (l.t (vee p)) _ (tuner p).gain

variable (M : Coef) (h : Bower A X x k) (l : Growth x d)

lemma leaf_up (w : Growth x e) (le : d ≤ e) (z) :
    leaf g p M h w (((S.F M).capUp _ _ le).cycles 0 z) = leaf g p M h l z :=
  (ordinary g M X h.cut).refl.push (h.line p l) (h.line p w) (Tow.up _ _ le)
    (fun x => ((A.place M X h.cut).up (h.peg l) (h.peg w) le x).symm) z

lemma leaf_down {m n} (i : n ≤ m) (z) :
    leaf g p (digit p n) h l ((((S.warp p).cap _ _ _).down i).cycles 0 z) =
      (B.map (digit.down p i) X).loc _ (leaf g p (digit p m) h l z) :=
  (map_link g h.cut _).push (h.line p l) (h.line p l) (Tow.down (S.warp p) i _ _ _)
    (g.place_map h.cut (digit.down p i) (h.peg l)) z

lemma leaf_plain (h' : Bower A Y y j) (l' : Growth y d) (q : X ≤ Y)
    (c : (S.F M).CapTo [tick K p y] j d [tick K p x] k d) (z) :
    leaf g p M h l (c.map.cycles 0 z) = (B.plain M q).loc _ (leaf g p M h' l' z) :=
  (plain_link g M h.cut h'.cut q).push (h'.line p l') (h.line p l)
    (Tow.route _ c) (g.place_fits M h'.cut h.cut q (h'.peg l')) z

lemma leaf_nom (b : B.Basic) (z) :
    leaf g p M h Growth.zero (((S.F M).slotCap _ k 0).cycles 0 (S.address M k z)) =
      B.nomL M X (vee p) z := by
  let t := ordinary g M X h.cut
  have l := h.line p .zero
  let y : t.fil.tail (vee p) 0 :=
    ⟨_,(B.fil M X).mem_reg.mp (b.reg_nom M X z) (vee p)⟩
  have e : ((S.F M).slotCap [tick K p x] k 0).cycles 0 (S.address M k z) =
      t.knot (vee p) 0 0 _ (tuner p).gain y :=
    Subtype.ext (Port.knot_global t.read l (g.place_nom h.cut z) rfl)
  rw [e]
  exact t.enter_knot l y

lemma leaf_mark (b : B.Basic) (m : ℕ) (i : I) (z) :
    leaf g p (digit p m) h Growth.zero
      (((S.F _).slotCap _ k 0).cycles 0 (S.mark p I m i k z)) =
      B.nomL (digit p m) X (vee p) (S.nominal.map (coord p m i) z) :=
  leaf_nom g p _ h b _

variable {p g} [DecidableEq I] {s : Shader p I} {T : Staff (S.warp p) I} {O : Coat s T}

abbrev vein (O : Coat s T) (x a c m k) (i : I) :
    ((T.patch x a c).F m).Op (S.F (digit p m)) k (O.due x a c m) :=
  ((((S.warp p).F m).powSpokes I).pr k i).putL (O.peekAt x a c m k)

lemma Wells.leaf_vein (W : Wells O g) {X : Fan} (h : Base X x k)
    (l : Growth x d) (a c m D)
    (i : I) (le : -drip K x D + O.due x a c m ≤ d) (z) :
    leaf g p (digit p m) h.bower l
        (((vein O x a c m k i).capMap [tick K p x] le).cycles 0 z) =
      branch B p m X.test (vee p) i
        (W.river.ins X x k a c D (vee p) (tuner p) m z) := by
  let w := W.well h a c m
  rw [W.ins h]
  refine (w.change.rev.trans (map_link g (h.cut A) (coord p m i))).push
    (h.line (u:=tuner p) D rfl) ((h.bower (A:=A)).line p l) (Tow.op (vein O x a c m k i) _ le) ?_ z
  have peg := (h.bower (A:=A)).peg l
  intro v
  change (A.map (coord p m i) X.test).f _ =
    ((A.place _ X.test (h.cut A)).emb d).f _
  rw [vein, ← tap_pr, Op.putL_map,S.op_diag,w.paid (h.peg D) peg le]
  exact g.place_map _ (coord p m i) peg _

end OAI.NumberTheory.Langlands.BlochKato.TP.ENV.Wald
