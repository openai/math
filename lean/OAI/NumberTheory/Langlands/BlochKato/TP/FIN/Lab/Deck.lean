module

public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab.Triangle
public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab.Atlas.Fit
import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab.WingTri
import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab.TileRead
import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab.Tile.Good.TileWing

/-!
# Installing ordinary and wing rotors
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab


open Local BKF
variable {p : ℕ} [Fact p.Prime] {V : Type} [AddCommGroup V]
open Filter
variable {m : Mesh (Torch p) V} (d : Panel p)
variable {ι : Type} [Fintype ι] [DecidableEq ι] (K : Kit p ι)

lemma Tile.cInt_val {R : Type} [CommRing R] (t : Tile p R) (F : Matrix ι ι R) :
    (t.cInt K F).map (valR p R) = t.C K F := by
  have sq :
      ((K.up t.q t.b).map t.T.x).map (valR p R) =
        (Upq K t.q t.b).map t.x :=
    Matrix.ext fun _ _ => (extend_inc ..).symm
  rw [Tile.cInt,Tile.C,Tile.P,Matrix.map_mul,mmap_smul,map_pow,← extend_inc,sq]

lemma pi_congmat {i j I : Type} {B : I → Type} [∀ k, CommRing (B k)]
    {x : ∀ k, B k} {M N : Matrix i j (∀ k, B k)}
    (h : ∀ k, CongMat (x k) (M.map (Pi.evalRingHom B k)) (N.map (Pi.evalRingHom B k))) :
    CongMat x M N :=
  CongMat.of_entry fun a b => pi_dvd fun k => (h k).entry a b

namespace Atlas

variable (A : Atlas m) (move : (ι → V) → (ι → V) → Prop)

abbrev tile (i) := (A.atSpot i).tile d

structure Deck (N : ℕ) where
  F : ∀ i, Matrix ι ι (A.atSpot i).R
  mark (i) : (A.tile d i).Marked K N (F i)
  show_move : ∀ v w, move v w → ∀ i a,
    (A.atSpot i).act ((A.atSpot i).T.Z ^ N) (w a) =
      ∑ b, (A.atSpot i).act ((A.tile d i).cInt K (F i) a b) (v b)

variable {A d K move} {N : ℕ}

lemma Lit.deck (h : A.Lit d) (hk : K.Sound.{0})
    (e : ∀ i, (A.atSpot i).Shows d K move) :
    ∀ᶠ N in atTop, Nonempty (A.Deck d K move N) := by
  unfold Spot.Shows at e
  have : ∀ᶠ N in atTop, ∀ i, ∃ F, (A.tile d i).Marked K N F :=
    eventually_all.mpr fun i => (h i).good.exists_marked hk
  filter_upwards [this,eventually_all.mpr e] with N hm he
  choose F g using hm
  exact ⟨⟨F,g,fun _ _ hv i => he i _ (g i) _ _ hv⟩⟩

variable (D : A.Deck d K move N)

def Deck.C : Matrix ι ι A.Q := piMatrix fun i => (A.tile d i).C K (D.F i)
abbrev Deck.rotor := Scope.install A.action N D.C

include D

lemma Deck.agreement (h : A.Lit d) (hk : K.Sound.{0}) :
    (d.display K).Agreement A.x A.y N D.C := by
  apply Pact.pi
  intro i
  have dr :
      ((d.display K).DR.map A.x).map (Pi.evalRingHom _ i) = (A.tile d i).DR K := by
    rw [Scope.DR,Tile.DR,Matrix.map_mul,Matrix.map_mul,Matrix.map_mul]
    rfl
  dsimp only
  rw [dr]
  exact (h i).good.pact hk.toBasic hk.toDecodes (D.mark i)

lemma Deck.link (h : A.Lit d) (hk : K.Sound.{0}) :
    (d.display K).Link m D.rotor :=
  (A.fit d K h).link (D.agreement h hk)

lemma Deck.clears {v w} (e : move v w) :
    (d.display K).Clear m D.rotor v w := by
  have z : m.x ((d.display K).z ^ N) =
      A.action (A.lift fun i => (A.atSpot i).T.Z ^ N) := by
    rw [A.match_x (by intro; exact fun _ _ => rfl),map_pow]
    exact congrArg A.action (funext fun i => ((A.tile d i).Z_pow N).symm)
  change col (m.x ((d.display K).z ^ N)) w = mv A.action D.C v
  funext a
  rw [z,col_apply,A.eval_lift,mv_apply]
  simp_rw [D.show_move v w e]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  have : D.C a b = A.lift fun i => (A.tile d i).cInt K (D.F i) a b :=
    funext fun i => Matrix.ext_iff.mpr ((A.tile d i).cInt_val ..).symm a b
  rw [this,A.eval_lift]

variable {W : K.Wing} {move' : (K.Wide → V) → (K.Wide → V) → Prop}
variable (G : A.Deck d W.over move' N)

/-- Clearing operators of ordinary and over-kit are compatible. -/
lemma Deck.pad_eq (h : A.Lit d) (hw : W.Sound.{0}) (v) :
    pad (D.rotor.C v) = G.rotor.C (pad v) := by
  have loc := fun i => (h i).good.tri hw (D.mark i) (G.mark i)
  have tri : Tri D.C G.C :=
    ⟨fun a b => funext fun i => (loc i).top a b, fun a b => funext fun i => (loc i).zero a b⟩
  exact tri.pad_mv _ _

omit D

lemma Deck.approx (h : A.Lit d) (hw : W.Sound.{0}) (a : ℕ) :
    ∀ᶠ n in atTop, (d.display W.over).Approx m G.rotor (d.sheet W n) a := by
  have tile := fun i => (h i).good.table (d.upos _) (d.upos _) hw (G.mark i) a
  filter_upwards [eventually_all.mpr tile] with n e
  refine (A.fit d W.over h).approx (A.sheet_x d h W n) (A.sheet_y d h W n) ?_
  apply CongMat.entry
  apply pi_congmat
  intro i
  rw [Matrix.map_mul,mmap_smul,Matrix.map_mul]
  exact e i

end Atlas

end OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab
