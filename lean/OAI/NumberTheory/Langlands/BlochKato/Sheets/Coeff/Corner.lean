module

public import OAI.NumberTheory.Langlands.BlochKato.Sheets.Coeff.Window
public import OAI.NumberTheory.Langlands.BlochKato.Corner

/-!
# Corners pass to coefficient subquotients
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Sheets.Coeff

open Section Fam
open scoped ENNReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {p : Nat.Primes} {F : Fam B.D}
  {E : Type} [CompleteLattice E] [Ranked E]
  (g : Glass F E)
  [F.Sound] [BasicAPI]

namespace Up
variable (c : Corner F p)

omit [F.Sound] [BasicAPI] in
lemma prin (s : B.D.pr) : c.inc.hom (F.scalar s) = c.world.scalar (B.pushP p s) := by
  rw [show F.scalar s = F.cut s (F.scalar 0) by simp,c.inc.cut,c.inc.free,c.world.cut_scalar,add_zero]

lemma scalar (d) : c.inc.hom (F.scalar d) = c.world.scalar (B.push p d) := by
  let : c.world.Sound := ⟨c.valid⟩
  rw [scalar_minor,map_iInf]
  simp only [Minor.money, prin, Surface.coe_pushP]
  exact scalar_iInf (fun j => (B.push p).monotone j.prop) (fun i ε h => by
    simp only [Surface.deg_push]; exact Minor.near d i ε h)

local notation "inc" => c.inc.hom
local notation "U" => c.world
omit [F.Sound] [BasicAPI] in
lemma dot (z : E) : Dot (inc (g.inc z)) (rk z) := by
  constructor
  · intro w
    rw [← c.inc.free, ← map_inf, ← map_bot c.inc.hom, c.inc.ell,
      g.cost w (.scalar _),F.free_rank,ENNReal.toReal_ofReal (vol_nonneg _)]
  · have le (d) : (U).cut d (inc (g.inc z)) ≤ inc (g.inc z) := by
      obtain ⟨s,l⟩ := B.pushP_exists_le p d
      apply ((U).cut_anti l _).trans
      rw [← c.inc.cut,g.cut]
    intro d
    exact le_antisymm (le d) (((U).le_cut_iff ..).mpr (le _))

local notation "C" => (B.corner p)
omit [F.Sound] [BasicAPI] in
private lemma decomp (u : (C).D) : ∃ d, ∃ s : (C).D.pr, u = s + B.push p d := by
  refine ⟨B.rel ((C).age u), (C).ax false ((C).side false u) +
    (C).ax true ((C).side true u), ?_⟩
  rw [Submodule.coe_add,Surface.coe_ax,Surface.coe_ax,Surface.push_rel,add_comm,← add_assoc]
  exact ((C).decomp false u).symm

variable [AxisAPI]

lemma sealed (z : E) (u) :
    (U).bd ((U).scalar u ⊔ inc (g.inc z)) = (U).scalar u ⊔ inc (g.inc z) := by
  let : (U).Sound := ⟨c.valid⟩
  obtain ⟨d,s,rfl⟩ := decomp u
  have h : (U).bd ((U).scalar (B.push p d) ⊔ inc (g.inc z)) =
      (U).scalar (B.push p d) ⊔ inc (g.inc z) := by
    rw [← scalar c,← map_sup,minor,map_iInf]
    apply sealed_iInf
    intro j
    rw [map_sup,Minor.money,prin]
    exact (dot g c z).sealed _
  rw [← (U).cut_scalar, ← (dot g c z).cut s, ← map_sup,← (U).basic.cut_bd,h]

lemma full (z : E) : Full (inc (g.inc z)) (rk z) := by
  let : (U).Sound := ⟨c.valid⟩
  refine ⟨?_,(dot g c z).cut,sealed g c z,(dot g c z).meet (sealed g c z)⟩
  intro w u
  obtain ⟨d,s,rfl⟩ := decomp u
  rw [← (U).cut_scalar, ← (dot g c z).cut s, ← map_inf,
    ← map_bot ((U).cut s),(U).ell_cut,(U).ell_cut, ← scalar c, ← map_inf,
    ← map_bot c.inc.hom, c.inc.ell,c.inc.ell,g.cost _ (.scalar _)]

variable {a b : E} (ne : a < b)
local notation "W" => window g ne

def up : Window (U) where
  lo := inc (g.inc a)
  hi := inc (g.inc b)
  le := OrderHomClass.mono c.inc.hom (g.mono ne.le)
  bot := rk a
  top := rk b
  lt := (W).lt
  l := full g c a
  h := full g c b

local notation "V" => up g c ne

def extension : Extension (B.pushP p) (W).fam (V).fam where
  hom := Pane.map _ _ c.inc.hom rfl rfl
  free := by
    apply Pane.ext
    change inc (F.scalar 0 ⊓ (W).hi ⊔ (W).lo) = _
    rw [map_sup,map_inf,c.inc.free]; rfl
  cut s x := Pane.ext (c.inc.cut s _)
  ell w x y := congrArg (_ * ·) (c.inc.ell ..)

def corner : Corner (W).fam p where
  world := (V).fam
  valid := by let : (U).Sound := ⟨c.valid⟩; exact (V).valid
  «inc» := extension g c ne
  split := {
    axis := fun i _ _ _ s t u v w x => c.split.axis i s t u v w x.val
    rectangle := fun f fn _ _ s t _ _ u v q _ _ j k l m x => c.split.rectangle f fn s t u v q j k l m x.val
  }

end Up

variable [AxisAPI] {a b : E} (ne : a < b)

/-- Corner system under coefficient window change. -/
def corners (c : Corners F) : Corners (window g ne).fam where
  scalar := {
    lower := fun w _ n => (c.scalar.lower w n).trans_eq (Window.scalar_len ..).symm
    sharp := fun n k => (c.scalar.sharp n k).congr fun _ =>
      congrArg (_ - ·) (congrArg ENNReal.toReal (Window.scalar_len ..).symm)
  }
  atPrime p := Up.corner g (c.atPrime p) ne

end OAI.NumberTheory.Langlands.BlochKato.Sheets.Coeff
