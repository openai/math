module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Join.Stock
public import OAI.NumberTheory.Langlands.BlochKato.TP.Join.Path
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Grid.GridUL
public import OAI.NumberTheory.Langlands.BlochKato.TP.Twist.Frame
import OAI.NumberTheory.Langlands.BlochKato.TP.Join.CropFrame
import OAI.NumberTheory.Langlands.BlochKato.TP.Join.TwinUL

/-!
# Stock is closed, and there is stock via averaging
-/

public section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Join

open ArithmeticGeometry.Langlands CategoryTheory.Langlands

noncomputable section

open Twist TP.Script ArithmeticGeometry.Langlands.Script Filter

variable {P α μ : Type} [DecidableEq α] [AddCommGroup P] [Lattice P]
  {A : Anch} {b : Piers P} {R : LAND.Region} {k : Beacon P A}

section
variable {C : Ac.{0}} [Abel C] {Y : Grid C (α → P)}

theorem Stock.drop {D : StageCat} {B : Grid D.cat (Context A (Option μ))}
    (h : Stock R b k Y D B) (d : ℝ) (X : D.cat) :
    Stock R b k Y D
      ((B.reindex (strip d) (strip_mono d)).map (tRight X) (tRight_exact X)) := by
  obtain ⟨s⟩ := h
  refine ⟨{ s with twin := ?_ }⟩
  intro p j I
  exact (s.twin p j (Band.extend I (d,0))).right
    ((window B _).viewMap (tRight X) (tRight_exact X))

theorem Stock.ul [Serre.Available.{0}] (hr : R.Closed)
    {I : Type} (U : UFrame I) (D : I → StageCat)
    (B : ∀ i, Grid (D i).cat (Context A μ)) (h : ∀ i, Stock R b k Y (D i) (B i))
    (ok) :
    Stock R b k Y (StageCat.rank U D)
      (Grid.ul (U.ranked (fun i => (D i).cat)) B ok) := by
  let s (i) := Classical.choice (h i)
  let W i := (s i).W
  let L := U.ranked (fun i => (D i).cat)
  have okW (p) : L.ok (fun i => (W i).obj p) :=
    ⟨_,Eventually.of_forall fun i => ((s i).length p).le⟩
  let g := Grid.ul L W okW
  have reach (a) : Grid.Reaches U W (fun i => (s i).word a) := by
    intro p
    obtain ⟨q,hq⟩ := a.exists_sends p
    exact ⟨q,Eventually.of_forall fun i => (s i).sends hq⟩
  exact ⟨{
    region := hr U (fun i => (D i).cat) (fun i => (s i).region)
    W := g
    meet := Grid.ul_meet _ _ _ (fun i => (s i).meet)
    length p := tendsto_nhds_unique
      (U.ranked_transfers (fun i => (D i).cat) (g.obj p))
      (tendsto_const_nhds.congr' (Eventually.of_forall fun i => ((s i).length p).symm))
    word := Grid.ulHom L W okW (fun i => (s i).word) reach
    sends h := Grid.ulActor_sends L W okW (reach _) (Eventually.of_forall fun i => (s i).sends h)
    twin p j x := Twin.ul U (fun i => line (W i) p j) (fun i => window (B i) x)
      (fun _ => okW _) (fun _ => ok _) (fun i => (s i).twin p j x)
  }⟩

end

theorem supply [Serre.Available.{0}] [IsOrderedAddMonoid P] [Finite μ]
    (v : k.Valid b)
    {I : Type} {U : UFrame I} {C : I → StageCat}
    {y : ∀ i, Raw (C i).cat P} (snd : Raw.Sound U b.size y)
    (reg : R (StageCat.rank U C).cat)
    (all : ∀ i, AllLengths (C i).cat)
    (w : ∃ N z, Working U.f b y k μ N z)
    (Y : Grid (StageCat.rank U C).cat (α → P))
    (meetY : Y.Meet) (lenY : ∀ p, len _ (Y.obj p) = Yvol b p)
    (peel : Peeled snd.grid Y) :
    ∃ B : Grid (StageCat.rank U C).cat (Context A μ),
      Stock R b k Y (StageCat.rank U C) B ∧ Nonempty (Frame B 1) := by
  obtain ⟨_,_,h⟩ := w
  obtain ⟨q,t,⟨c⟩,test⟩ := average all h snd v
  have base (x : Band μ) : Twin b k snd.grid (window t.grid x) := by
    intro n g hg le
    obtain ⟨f,lim,a⟩ := test n g hg x
    let p := fun i => (k.shore n g i,x)
    have hp : ∀ i, p i ≤ p .root := fun i => ⟨k.shore_le ..,le_rfl⟩
    change due (tracks snd.grid le) (tracks t.grid hp) ≤
      k.fee n g * (len _ (snd.grid.obj _) * len _ (t.grid.obj ((Pin.H,⊤),x)))
    rw [snd.len_eq,t.len_eq]
    simp [Piers.size,b.mass_pin, vol,wWidth,A.width_top]
    exact le_of_tendsto_of_tendsto (tendsto_due_raw snd.coding t.coding le hp) lim a
  refine ⟨t.grid, ⟨{
    region := reg
    W := Y
    meet := meetY
    length := lenY
    word := RingHom.id _
    sends := id
    twin := ?_
  }⟩, c.frame t⟩
  intro p i x
  obtain ⟨S,⟨e⟩⟩ := peel i p
  exact (base x).left (S := S) {
    mono := monotone_id
    exactF := e.exactF
    frame := e.frame
    natural := e.natural
  }

end
end OAI.NumberTheory.Langlands.BlochKato.TP.Join
