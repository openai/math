module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Dulcimer.Parallax
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bandstand.Daybook
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Net

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

open LatticeModifications ArithmeticIntersections Compression EN

variable {E : GField} {J ι κ : Type}
variable [Fintype ι] [DecidableEq ι] [Fintype κ] [Fintype J]
variable {B : Base} {N : Sky finiteKit B.R} {M : Lab finiteKit}

private def Season.grow
    {D : BandData ι κ J E} {S} {P : PlaceTower} {mtr : Meter B N}
    {H H' : Region N} {w : ℝ} {z : Msg ι Unit M}
    (d : Season D S P mtr H w z) (e : ∀ a x, H a x → H' a x) :
    Season D S P mtr H' w z :=
  {d with resp :=
    {d.resp with
     horizontal := fun s h => e _ _ (d.resp.horizontal s h)
     height := by
       intro η h
       obtain ⟨C,t⟩ := d.resp.height η h
       refine ⟨C, fun s h a b => ?_⟩
       obtain ⟨y,u,v⟩ := t s h a b
       exact ⟨y,e _ _ u,v⟩ }}

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Dulcimer
open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup EN
open Compression Pulse FieldSetup Audition _root_.Filter

variable [HaveSun] [GenericKit.{0}] [VelocityKit.{0}]
variable {B : Base} [B.Valid] [SlopeTensor B.R] [B.R.GroupingKit]
variable (T : Tower B) [T.Valid] [T.ProductLaws] [HasPicard T.K] [LevelPolicy T.K]
variable {P : PlaceTower} {K : LabelKit} {R : RateAtlas K}
variable {F : Type} [Field F] [NumberField F]
variable {f : Festival B P R} (hf : f.Headliner)
variable (g : Config F) [AuthenticPolicy g T.K] {S : Finset Nat.Primes} (hs : g.S₀ ⊆ S)

variable {J κ : Type} [Fintype J] [Fintype κ]

section
variable {T g}
variable {D : BandData g.setup.Main κ J g.split}
variable {M : Lab finiteKit} {z : Msg g.setup.Main Unit M} {w : PosReal}

@[expose]
def Shiftable (u : Bandstand.Daybook T f g S D z w) : Prop :=
  ∀ a (σ : Gal(g.split/ℚ)), ∃ y,
    swivel f.lift (T.levelLock S) σ _ (repeated (u.season.view a)) (repeated y) ∧
    ∀ {p : Nat.Primes} {v v' : AbovePrime g.split p},
      Compatible P σ v v' → (u.season.scene a).Good v' →
      Activated (meter (f.screen.slot w)) w z y (u.season.scene a).Λ v ((u.season.scene a).path P v')
end

variable [HorizontalLockAPI] [ScalarAPI g.E] [Reprise] [T.D.sub.sys.Complete] [Pirouette]
include hf hs

theorem songbook (hsplit : ∃ n, g.split = P.K n)
    [Nonempty J]
    {D : BandData g.setup.Main κ J g.split} (su : D.Suited S)
    {M : Lab finiteKit} {z : Msg g.setup.Main Unit M} (hz : z.Valid) (w : PosReal) :
    ∃ u : Bandstand.Daybook T f g S D z w, Shiftable u ∧
      ∀ t α, Pit.fixed (KF T.K g.i) (u.still t α) := by
  obtain ⟨r,hr⟩ := su.prints
  obtain ⟨x,resp,h⟩ := (parallax T hf g hs hsplit w).lag hr.fleet hz
  let season := Season.mk su r x hr resp
  choose still stored fix using fun t α =>
    copper (allows T g hs) (season.view_hor (Bandstand.step T g ∘ α)) t
  refine ⟨⟨season.grow (fun _ _ => widen (allows T g hs)),still,stored⟩,?_,fix⟩
  intro a σ
  obtain ⟨y,_,p⟩ := h _ (season.eligible a) σ
  exact ⟨y,p⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Dulcimer
