module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Parapet.Map
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Parapet.Profile
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.World.WorldRename
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Cell.SubdivisionExists

/-!
# Label and background transport.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

namespace Parapet

open Assembly Model Filter _root_.MeasureTheory

variable {p : ℕ} [Fact p.Prime] {N L : Type}
variable {Ω : Type} {Ls : Ω → Type} {κ : Casting Ls L} [∀ n, Finite (Ls n)]

variable [Finite L] {D : Stage p N κ} {M : Model D.rawData}
variable {w v : World D} {a : Apt N} {C : Cell Plane} {t s b : ℝ}
variable {x y : M.A w t} {X Y Z : Raw p Ls}

variable {L' : Type} [Finite L']
variable {Ls' : Ω → Type} {κ' : Casting Ls' L'} [∀ n, Finite (Ls' n)]
variable {E : Stage p N κ'}

/-- Map of raw stages (not of their models). -/
structure Send (D : Stage p N κ) (E : Stage p N κ') where
  world : World D → World E
  raw : Raw p Ls →+* Raw p Ls'
  cost {w v : World D} {r} : w.Cost v r → (world w).Cost (world v) r
  relay (w : World D) : Relay w (world w) raw

variable (κ')

/-- Can reset the role alphabet arbitrarily,
as we are only going to transport liveness, grade and projection data,
not the bit readings themselves. -/
abbrev pullStage (D : Stage p N κ) (f : ∀ n, Ls' n → Ls n) (Q : ∀ n, Probe (D.c n).D.data (Ls' n)) :
    Stage p N κ' :=
  { D with bg := fun n => Q n * (D.bg n).pull (f n) }

def pullWorld (f : ∀ n, Ls' n → Ls n) (Q : ∀ n, Probe (D.c n).D.data (Ls' n)) (w : World D) :
    World (pullStage κ' D f Q) :=
  ⟨fun n => (w.k n).pull (f n),w.good.mono fun n h => h.pull (f n)⟩

variable (f : ∀ n, Ls' n → Ls n) (Q : ∀ n, Probe (D.c n).D.data (Ls' n))

lemma pull_afford {S : D.Basket} (h : w.Afford S b) :
    (pullWorld κ' f Q w).Afford (fun n => (fun g => g.pull (f n)) '' S n) b :=
  fun _ hr => (h _ hr).mono fun n k => (k.pull (f n)).mul_bg (Q n)

lemma pull_full {z} (h : w.Full z X b) :
    (pullWorld κ' f Q w).Full z (Raw.pull f X) b :=
  fun _ hd => (pull_afford κ' f Q (h _ hd)).subset fun n => by
    dsimp only; rw [Stage.full,Stage.full,Vertical.pull_full]; exact le_rfl

def pullSend : Send D (pullStage κ' D f Q) where
  world := pullWorld κ' f Q
  raw := Raw.pull f
  cost h := fun _ hr => (h _ hr).mono fun n k => (k.pull (f n)).mul_bg (Q n)
  relay _ := {
    live := fun _ _ h => ⟨h.liveAt.mono fun _ k => k.pull _,h.bounded.imp fun _ => pull_full κ' f Q⟩
    sight := fun _ _ h k => (h k).mono fun _ g t ht hb => (g t ht hb).pull _
    read := fun _ _ _ h _ hd q => (pull_afford κ' f Q (h _ hd q)).subset fun n => by
      dsimp only; rw [Stage.step,Stage.step,Set.image_singleton,Offer.pull_step]; exact le_rfl
  }

variable {κ'}

def renameSend [Engine] (e : Perms Ω) : Send D D where
  world w := w.rename e
  raw := Raw.rename e
  cost h := h.rename e
  relay w := {
    live := fun _ _ h => h.rename e
    sight := fun _ _ h k => ((h k).and w.good).mono fun n g t ht hb =>
      (g.1 t ht hb).rename g.2 (e n)
    read := fun _ _ _ h => h.rename e
  }

variable [Engine] [Nontrivial N] [Good M]
variable (σ : Send D E) (M' : Model E.rawData) [Good M']

/-- Projection identities on live representatives persist along sends. -/
theorem Send.projects (hx : w.Live t X) (hy : w.Live t Y)
    (he : (M.cuts w t a).proj C (M.val w t X) = M.val w t Y) :
    (M'.cuts (σ.world w) t a).proj C (M'.val (σ.world w) t (σ.raw X)) =
      M'.val (σ.world w) t (σ.raw Y) := by
  obtain ⟨b,hb⟩ := Data.Live.has (d := D.rawData) hx
  obtain ⟨S,hs,hC⟩ := Cell.exists_isSubdivision_mem (le_top (a := C))
  obtain ⟨v,h,k⟩ := (graph_iff hs hC hb hy).mpr he
  exact ((σ.relay v).graph k).sound hs hC ((σ.relay w).live hx) ((σ.relay w).live hy) (σ.cost h)

theorem Send.on (hx : w.Live t X) (ho : (M.cuts w t a).On C (M.val w t X)) :
    (M'.cuts (σ.world w) t a).On C (M'.val (σ.world w) t (σ.raw X)) :=
  σ.projects M' hx hx ho

lemma Send.grade (hx : w.Live t X) (g : Grade (M.val w t X) b) :
    Grade (M'.val (σ.world w) t (σ.raw X)) b :=
  (grade_val ((σ.relay w).live hx) _).mpr ((σ.relay w).val ((grade_val hx _).mp g))

variable (M)

lemma Send.level_le (hx : w.Live t X) (a q) :
    level a (M.val w t X) q ≤ level a (M'.val (σ.world w) t (σ.raw X)) q := by
  refine Parapet.level_le fun b C hq g => level_ge hq ?_
  obtain ⟨v,h,Y,l,e⟩ := Good.represent ((M.cuts w t a).proj C (M.val w t X))
  have k := grade_map h.le g
  rw [e] at k
  rw [Good.map_cuts,Good.map_val _ hx] at e
  rw [← grade_map_iff (σ.cost h),Good.map_cuts,Good.map_val _ ((σ.relay w).live hx),
    σ.projects M' (hx.extend h.le) l e]
  exact σ.grade M' l k

end Parapet

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
