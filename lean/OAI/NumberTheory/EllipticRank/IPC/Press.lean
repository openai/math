module

public import OAI.NumberTheory.EllipticRank.IPC.Patch
public import OAI.NumberTheory.EllipticRank.IPC.Arm

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.IPC
open Gems _root_.OAI.NumberTheory.EllipticRank.Inv LEX LEX.Env
open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Flow (Test Read)
open scoped Classical
open Inv.Palette Inv.Palette.Wallet
open Trace

namespace Expedition
variable {E : Env} {P : Palette} {D : Expedition E P}

variable {K I : Shape P.g}

lemma loss_nn (w : P.Wallet) (A : Cold P) (n : ℕ) : 0 ≤ w.loss A n := le_max_left ..

lemma fines_nn (w : P.Wallet) (a : Bundle P.W (K.prod I)) (img n) :
    0 ≤ w.fines a img n := by
  unfold fines
  pay [loss_nn w (blueprint a img) n, we_nn a]

/-- A batch press for production of siblings. -/
structure Press (D : Expedition E P) (a : Bundle P.W (K.prod I)) (img : Bool) (n : ℕ) where
  x : D.Draw (.pi fun _ : Fin n => a.slots)
  serial : ℕ
  /-- Reference wallet prices. -/
  market : D.Stage

namespace Press
variable {a : Bundle P.W (K.prod I)} {img : Bool} {n : ℕ}
    (A : D.Press a img n)

def b := A.market.wallet.q.proj a
def score := A.market.wallet.cold (blueprint a img)
def full := A.market.wallet.cold ((blueprint a img).copies n)
def loss := A.market.wallet.loss (blueprint a img) n

def stamp : P.Stamp where
  id := A.serial
  hero := false
  source := none
  rate := if img then A.b else wr a - A.b
  err := A.market.wallet.fines a img n
  nn := fines_nn ..

def port : P.Port := ⟨if img then I else K, A.stamp⟩

def part (x : E.Ω → (K.prod I).Label) : (i : Bool) → (E.Ω → (if i then I else K).Label)
  | false => left x
  | true => right x

variable (i : Fin n)
def src := (A.x.nth i).beam a
def freeze : Exact E.Ω := if img then tap (A.src i) (-1) else tap (right (A.src i)) 1
def out := part (A.src i) img
def tile (d : ℝ := 0) := A.freeze i + tap (A.out i) d
def film := (A.x.nth i).film (blueprint a img)
def tag : D.Tag (.key A.port) := ⟨A.out i,D.y,i⟩
abbrev ticket := (A.tag i).ticket
abbrev one := A.stamp.one (if img then I else K)
def solo : D.Draw A.one.slots := .single (A.tag i)
lemma solo_beam : (A.solo i).beam A.one = A.out i := Draw.solo_beam (A.tag i)

def cut : D.Cut where
  take := A.x.box
  give := Finset.univ.image A.ticket
  prop := ∅
  freeze := ∑ i, A.freeze i

lemma inj : Function.Injective A.ticket :=
  fun _ _ e => Fin.ext (congrArg (fun x => x.tag.num) e)

lemma mem : A.ticket i ∈ A.cut.give :=
  Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩

lemma mem_iff {y} : y ∈ A.cut.give ↔ ∃ i, A.ticket i = y := by simp [cut]

lemma solo_sub : (A.solo i).box ⊆ A.cut.give := by
  change (Draw.single (A.tag i)).box ⊆ _
  simpa using A.mem i

lemma stock_give : stock A.cut.give (.key A.port) = n := by
  rw [stock, Finset.filter_true_of_mem (by
    intro t m; obtain ⟨j,rfl⟩ := A.mem_iff.mp m; rfl)]
  simp [cut, Finset.card_image_of_injective _ A.inj]

lemma freeze_tray : A.cut.freeze + tray A.cut.give = ∑ i, A.tile i := by
  simp only [cut,tray,Finset.sum_image A.inj.injOn,tile,Finset.sum_add_distrib]
  rfl

lemma fines : A.loss + 5 * we a + P.s.dust ≤ A.stamp.err := by
  change _ ≤ P.s.G * (A.loss + we a + P.s.dust)
  pay [show 0 ≤ A.loss from loss_nn .., we_nn a]

lemma loss_nn : 0 ≤ A.loss := Expedition.loss_nn ..

variable (T : D.Stage)

lemma foyer : A.cut.foyer T = T.τ := by simp [Cut.foyer,cut]

lemma tape :
    A.cut.tape T = T.base A.x.box + ∑ i, A.tile i := by
  rw [Cut.tape,Cut.hold,add_left_comm,A.freeze_tray]
  rfl

abbrev post := A.cut.post T

lemma step : (A.post T).τ = T.τ.step A.cut.freeze (A.cut.hold T) := by
  rw [← A.foyer T]; rfl

def rest := A.x.panel (blueprint a img) T (Finset.univ.erase i)

structure Fit : Prop where
  model : A.market.Model T
  sub : A.x.box ⊆ T.box
  fresh : ∀ y ∈ T.box, y.slot ≠ .key A.port
  nh : a.l.All fun t => t.stamp.hero = false
  size : (K.prod I).vol ≤ P.s.M
  hn : 2 ≤ n

end Press
end Expedition
end OAI.NumberTheory.EllipticRank.IPC
