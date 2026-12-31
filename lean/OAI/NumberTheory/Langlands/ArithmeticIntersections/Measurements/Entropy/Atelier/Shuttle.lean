module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Atelier.Bleed

/-!
# The shuttle: a Literal recipe

Given a desk port and two independent free pad alphabets, do an arbitrary
side batch and return a ready joint port.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy

namespace Atelier

variable {lens : Unit} [Observer lens]

open Desk _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal Thin Filter
open scoped RealInnerProductSpace ENNReal Topology Classical
open Real (log exp)

set_option autoImplicit false

variable [VerticalSystem] {V : Venue} {L : Type} [Finite L] [Nonempty L]

def joint (a : Bundle V) (B : Type) : Code (a.file.L × B) :=
  a.port.code.pull Prod.fst ⊔ info Prod.snd

structure Spools where
  col : Bool → Type
  [finite : ∀ u, Finite (col u)]
  [nonempty : ∀ u, Nonempty (col u)]

attribute [instance] Spools.finite Spools.nonempty

abbrev Spools.both (B : Spools) := B.col false × B.col true

structure Shuttle (a : Bundle V) (o : Pole) (B : Spools) where
  sides : Multiset (Side V (a.file.L × B.both))
  allowed : ∀ i ∈ sides, i.y ≤ joint a B.both

namespace Shuttle

abbrev tail := Frame.seq 2
abbrev sideTick : tail.C := 0
abbrev nextTick : tail.C := 1

def cast (o : Pole) (i : Side V L) : Rod V tail.C L :=
  Rod.bare i.a ((i.edge.vec o).re • Dial.tick sideTick)
    ((i.edge.vec o).im • Dial.tick sideTick) i.y

omit [Nonempty L] in
lemma cast_board (o : Pole) (i : Side V L) (σ) :
    (cast o i).board σ = i.payload o (σ sideTick) := by
  simp [cast,Rod.bare,Rod.board,Rod.site,Side.payload,Dial.tick,mul_comm]
  congr 2; apply Complex.ext <;> simp [mul_comm]


variable {a : Bundle V} {o : Pole} {B : Spools} (m : Shuttle a o B)

def length : Bool → ℝ
  | false => 1
  | true => 2

omit [VerticalSystem] in
lemma length_pos (u) : 0 < length u := by cases u <;> norm_num [length]

abbrev input (a : Bundle V) (o : Pole) (B : Spools) : Option Bool → Bundle V
  | none => a
  | some u => bobbin V (B.col u) o (length u)

def pair (X : Option Bool → Type) :
    (X none × X (some false) × X (some true)) ≃ ∀ i, X i :=
  ⟨fun x => Option.rec x.1 (Bool.rec x.2.1 x.2.2),
    fun f => (f none,f (some false),f (some true)), fun _ => rfl,
    fun _ => funext fun i => by rcases i with _|(_|_) <;> rfl⟩

def advance (a : Bundle V) (o : Pole) (B : Spools) :=
  Rod.post (V := V) (o.sign • Dial.tick nextTick) (joint a B.both)

abbrev step : Literal.Step (input a o B) where
  L := a.file.L × B.both
  proj := pair (fun i => (input a o B i).file.L)
  tail := tail
  total := Frame.total_seq _
  pos := 0
  added := advance a o B ::ₘ m.sides.map (cast o)
  reads := by
    intro r hr
    refine le_trans (b := joint a B.both) ?_
      (sup_le (le_iSup_of_le none le_rfl) ((info_le_iSup ..).mpr fun _ _ k =>
        Prod.ext (k (some false)) (k (some true))))
    rcases Multiset.mem_cons.mp hr with rfl|h
    · exact le_rfl
    obtain ⟨_,k,rfl⟩ := Multiset.mem_map.mp h
    exact m.allowed _ k

abbrev finish : Bundle V where
  file := m.step.file
  port := m.step.write (advance a o B)
  mem := m.step.write_mem (Multiset.mem_cons_self ..)
  axial := rfl

lemma finish_code : m.finish.port.code = joint a B.both := rfl

def d : Dial m.step.frame.C := o.sign • Dial.tick (m.step.extra nextTick)

lemma finish_place : m.finish.port.y = m.d := by
  change Dial.wire m.step.extra (o.sign • Dial.tick nextTick) + 0 = _
  rw [add_zero]; rfl

variable {sp : File V → Prop}

lemma made (g : Generated sp a.file) : Generated sp m.finish.file :=
  .step _ m.step (Option.rec g (fun _ => bobbin_made))

abbrev middle :=
  m.step.incoming + (m.sides.map (cast o)).map m.step.write

lemma remainder : m.finish.file.q - {m.finish.port} = m.middle := by
  have k : m.finish.file.q = m.finish.port ::ₘ m.middle := by
    change m.step.incoming + (Multiset.map _
      (advance a o B ::ₘ m.sides.map (cast o))) = _
    rw [Multiset.map_cons,Multiset.add_cons]
  rw [k]; simp

lemma holds : m.middle.Holds 0 (joint a B.both) := by
  intro x y h
  have k i := h (m.step.pass i (input a o B i).port)
    (Multiset.mem_add.mpr (.inl (m.step.pass_incoming i (input a o B i).mem)))
    (m.step.x_port i) ((m.step.y_port i).trans rfl)
  exact ⟨k none,Prod.ext (k (some false)) (k (some true))⟩

variable (ρ : m.step.frame.C → ℕ)

abbrev sheet (u) :=
  (input a o B (some u)).page (ρ ∘ m.step.slot (some u))

def scene : Raster V (a.file.L × B.both) :=
  fun σ => (a.page (ρ ∘ m.step.slot none) σ).both
    ((m.sheet ρ false σ).both (m.sheet ρ true σ))

def clock := ρ (m.step.extra sideTick)
def next := ρ (m.step.extra nextTick)

lemma incoming_eq (σ : Scale) : m.step.incoming.board (σ ∘ ρ) = m.scene ρ σ := by
  have off i : m.step.offset i = -Dial.wire (m.step.slot i) (input a o B i).port.y := by
    rw [Literal.Step.offset]
    rw [show Dial.wire m.step.extra (m.step.pos i) = 0 by rfl, zero_sub]
  rw [m.step.board_incoming,stacked]
  rw [scene,Pad.both,Pad.both,Pad.pull_sup,pad_pull_comp,pad_pull_comp]
  simp only [off]
  rw [iSup_option,iSup_bool_eq]
  congr 1
  rw [sup_comm]
  rfl

abbrev window := shopView o (m.scene ρ) m.sides (m.clock ρ)

lemma middle_eq (σ : Scale) : m.middle.board (σ ∘ ρ) = m.window ρ σ := by
  change Quiver.board (m.step.incoming + Quiver.send m.step.extra id 0
    (m.sides.map (cast o))) _ = _
  rw [Quiver.board_add,m.incoming_eq,Quiver.board_send]
  simp [pad_pull_id,Quiver.board,window,shopView,bundlePost,clock]

  congr 3; funext i
  exact cast_board o i ((σ ∘ ρ) ∘ m.step.extra)

lemma move_eq (σ : Scale) (c) : m.finish.file.q.moved m.finish.port (σ ∘ ρ) c =
    m.window ρ σ ⊔ axis (joint a B.both) (o.sign * σ (m.next ρ) + c) := by
  rw [Quiver.moved,m.remainder,m.middle_eq,m.finish_place]
  rfl

lemma pad_eq (σ : Scale) : m.finish.file.pad ρ σ =
    m.window ρ σ ⊔ axis (joint a B.both) (o.sign * σ (m.next ρ)) := by
  rw [File.pad,← Quiver.moved_zero m.finish.mem m.finish.axial rfl, m.move_eq,add_zero]

lemma page_ge :
    (m.window ρ).vert (-(fun σ => o.sign * σ (m.next ρ))) ≤ m.finish.page ρ := by
  intro σ
  rw [Bundle.page,m.pad_eq,m.finish_place]
  exact Pad.vert_mono le_sup_left _

lemma has_original : (a.page (ρ ∘ m.step.slot none)).pull Prod.fst ≤ m.window ρ :=
  fun _ => le_sup_of_le_left (show _ ≤ m.scene ρ _ from le_sup_left)

variable {ρ} (r : m.step.frame.Realizes ρ)
include r

lemma order : m.clock ρ < m.next ρ :=
  m.step.realizes_extra r sideTick nextTick (show (0:Fin 2) < 1 by decide)


lemma blank : Scale.Uses (m.clock ρ) (m.scene ρ) := by
  intro σ τ h
  have k (i) : σ ∘ (ρ ∘ m.step.slot i) = τ ∘ (ρ ∘ m.step.slot i) :=
    funext fun _ => h _ (m.step.slot_lt_extra r _ _ _)
  simp only [scene,sheet, Bundle.page, File.pad,k]

lemma uses : Scale.Uses (m.next ρ) (m.window ρ) := by
  intro σ τ h
  rw [window,shopView,shopView,m.blank r (fun i l => h i (l.trans (m.order r))),h _ (m.order r)]

variable {rigid : Bool} {e : ℝ} [SaveAPI] [StripLaw V sp] (g : Generated sp a.file)
    (h : a.Ready rigid o e)
include g h

lemma still : AtRest o (m.scene ρ) (joint a B.both) (e + log (Nat.card B.both)) := by
  have k u : AtRest o (m.sheet ρ u) (info id) (log (Nat.card (B.col u))) :=
    rest (StripLaw.edged (special := sp) bobbin_made).sep (bobbin_ready (rigid := true) (length_pos u))
      (m.step.realizes_slot r (some u))
  have both : AtRest o (fun σ => (m.sheet ρ false σ).both (m.sheet ρ true σ))
      (info (id : B.both → B.both)) (log (Nat.card B.both)) := by
    rw [show info (id : B.both → B.both) = info Prod.fst ⊔ info Prod.snd from info_prod ..]
    have n (u) : (Nat.card (B.col u) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
    rw [Nat.card_prod,Nat.cast_mul,Real.log_mul (n false) (n true)]
    exact (k false).product (k true)
  exact (rest (StripLaw.edged g).sep h (m.step.realizes_slot r none)).product both

lemma sides_done : ∀ i ∈ m.sides, i.Done o (m.window ρ) :=
  fun _ k => (m.still r g h).done m.sides k (m.allowed _ k) _

lemma faces (w : View V) :
    w.Face (m.window ρ) V.ap (-o.axis) (joint a B.both) :=
  ((m.still r g h).face w).more (w.free (fun _ => le_sup_left))


omit r

lemma active : ∃ e', m.finish.Ready true o e' ∧
    e - e' ≤ (m.sides.map Side.cost).sum - log (Nat.card B.both) := by
  have r := m.step.frame.realizes_pick
  have f := bleed (m.still r g h) m.sides m.allowed (m.blank r)
  obtain ⟨c,b,p⟩ := unveil f (m.uses r)
  refine ⟨c,⟨?_,behind _ (by rw [m.remainder]; exact m.holds) (m.step.extra nextTick)
    zero_lt_one (by rw [one_smul]; exact m.finish_place)⟩,by linarith⟩
  refine (StripLaw.edged (m.made g)).response_of_one m.finish.mem m.finish.axial rfl r ?_
  intro d
  simp only [m.move_eq,m.pad_eq]
  exact p d

end Shuttle


end Atelier

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
