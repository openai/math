module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.BadgerSale
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Choreo.Episode.Wardrobe

/-!
The annual warranty grants wardrobe at a tune, when we have
the launching rights on its tags and adequate clearance.
Exactly at g.perAnnum, with RowAwards given by the sash chips
(no movement through years required for the warranty itself).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Rush Lander Supply Emission Anchor Stereo Cuisine Tide Mountain MGL
open _root_.Filter Choreo Episode Badger
open scoped Ac

variable {F : Type} [Field F] [NumberField F] {g : Config F}
  {Z : Backdrop} {G : Foundry Z g.setup} {s : G.Shop}
  [GenericKit.{0}] [Serre.Available.{0}]
  {J : Type} {V : UFrame J} {o : Outpost Z} {l : g.setup.Scope o.p}
  {u : Hut s o l}
  {L : LabelKit} {R : RateAtlas L}
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  {v : Vox R o.p C} {H : Fleet R o.p}
  [HaveLocale]

open Wall AG AG.Space

variable
  [ChowBM l.ground.k] [Biv (Space l.ground.k)] [Good (pt l.ground.k)]
  [MarkActionLaws o.p l.ground.k g.n g.Emb] [WTProgram (l.roster Unit)]
  [Orientation l.ground.k] [ChainOrientation o.p l.ground.k g.n g.Emb]
  [TileOrientation o.p l.ground.k g.n g.Emb]

variable {D : Daylight g.setup} {θ : Tune l (g.slot l)} {e : Episode l (g.slot l) V}
  {x : Tape u.plate v} {sx : x.Slot H} {n : ℕ} {r : Sash g l n}
  {B : BoxOffice.Board} {T : Bundle g o.p → Prop}

lemma Sash.Sale.wardrobe
    {X : θ.pair.fx → ℚ} {Y : θ.pair.fy → ℚ}
    {row : e.Streets u} {A : Set (AutoSpace g.n F)} {U : Set (Offset g.n F)}
    (sale : r.Sale sx B T)
    (warm : ∀ᶠ i in V.f, T (θ.site (e.T i)).s.q.tag)
    (compact : IsCompact (closure A))
    (clear : ∀ Ω : Worth.Mask g.setup, (Ω : Set _) ⊆ U → Gold.Clear l A Ω) :
    e.Wardrobe D sx θ X Y B row A U (g.perAnnum θ.D.σ)
      (fun i k => r.chips sx θ.pair.fx e.f (e.T i) (e.W i)
        (k.layouts ((e.crew u row).pull ((diagonal V).piece i))))
      (fun i k => r.chips sx θ.pair.fy e.f (e.T i) (e.W i)
        (k.layouts ((e.crew u row).pull ((diagonal V).piece i)))) := by
  apply warm.mono
  intro i t b sun
  let a : Appointment sx :=
    ⟨_, b.wide, _, θ.site (e.T i), (b.persona sx).stay, e.f⟩
  obtain ⟨L, R, ten⟩ :=
    sale a t θ.D (θ.player X Y) sun (fun j => row ⟨i, j⟩) {w | l.Bank w}
  exact ⟨L, R, ten, compact, fun Ω _ => clear Ω⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas
