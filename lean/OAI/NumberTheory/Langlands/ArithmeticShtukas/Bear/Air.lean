module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear.SkySnap
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.BareLaw
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear.Exhibits.PairFlight
import OAI.NumberTheory.Langlands.LatticeModifications.Pane

/-! Movement of bearing sensors along any Air peg. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear

open _root_.CategoryTheory DG
open LatticeModifications PIT Supply Cuisine Emission

open Lab _root_.Filter Probe
open scoped Ac

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
variable {I J : Type} {S : Theme I} {T : Theme J} {U : UFrame I} {V : UFrame J}
variable {x : Years K S} {y : Years K T} {b : U.Branch V} {k : Shift x b y}
variable {p : x.Buttons} {q : y.Buttons} {s : ℕ → ℕ} {c : Seal.Mode}
variable {F : Face} {m : S.Records} {n : T.Records} {r : ℝ}
variable {σ : Type} [Fintype σ] {d : σ → ℕ} {st : Stencil σ F}

variable {Z : Type} {w w' : Qty → Prop}
  {R : Recipe U (x.lamp m) Z} {S' : Recipe V (y.lamp n) Z}
  {z : Z} {a : (k.projector F m n).Admits} {v : (branch x U F m).Obj}
variable {A : (x.venue U c F m).C.Obj} {B : (y.venue V c F n).C.Obj}
  {u : (showSeed x U c F m).obj ((gather x U F m).obj v) ⟶ A}
  {u' : (showSeed y V c F n).obj ((gather y V F n).obj ((sends a).v v)) ⟶ B}

abbrev onAir (c : Seal.Mode) (k : Shift x b y) (F : Face) (m : S.Records) (n : T.Records) :=
  ((bareDepot K c).emit k F m n).h

variable [DayLaw] [CastLaw] [BareLaw] [CanvasLaw] [Bare.Hand]
variable (h : k.Air p q s F m n r)
  (res : (showSeed x U c F m).Resolves (gather x U F m))
  (snd : Sounds x U c F m w R z)
  (snd' : Sounds y V c F n w' S' z)
  (cross : SnapCross h.plugged w R S')
  (peg : (sends a).Carry
    (((showSeed x U c F m).pre (gather x U F m)).post (onAir c k F m n))
    ((showSeed y V c F n).pre (gather y V F n)))
  (hu : Bears x U c F m w R z ((gather x U F m).obj v) u)
  (hu' : Bears y V c F n w' S' z ((gather y V F n).obj ((sends a).v v)) u')

include h res snd snd' cross peg hu hu'

private theorem by_snapshot (snap : k.Snapshot F m n r d st) (eq : FlatSnap snap)
    (cov : st.Covers F.cone) (ent : st.route.Enters (orthant σ) F.cone) :
    Align ((onAir c k F m n).map u) u' (peg.iso v) := by
  have prod := h.src.choose_spec.polished.toProduction
  have prod' := h.tgt.choose_spec.polished.toProduction
  have lft := snd.restrict (gather x U F m) v prod snap.left ent hu
  have rgt := snd'.restrict (gather y V F n) ((sends a).v v) prod' snap.right ent hu'
  obtain ⟨sp⟩ := snap.splice h
  refine Exhibits.cross (A := x.scene U F m) (D := (y.venue V c F n).C)
    (F := (bareDepot K c).emit k F m n) (h := r) (sig := sends a)
    lft.ex rgt.ex prod.valid.ready res cov ((BareLaw.valid K c).emits h).shows
    lft.high rgt.high (a.full _) peg (Flash.combined b (y.lot V F n).H)
    h.plugged.flash.left_scales (Flash.right_scales ..)
    (sp.yoke a h.plugged (snap.ok h)) ?_
  exact (lft.far.and rgt.far).mono fun _ vw =>
    ⟨vw.1,vw.2,fun hl _ => snap_holds snap eq cross (snap.ok h) sp lft vw.1 hl⟩

theorem fly [PairMintLaw] [Forge.DialLaw] :
    Align ((onAir c k F m n).map u) u' (peg.iso v) := by
  obtain ⟨snap,eq⟩ := even_snap h (Face.daylot_ok (fun _ => id))
  exact by_snapshot h res snd snd' cross peg hu hu' snap eq F.window_covers F.window_enters

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear
