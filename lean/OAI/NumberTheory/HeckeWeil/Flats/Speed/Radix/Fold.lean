module
public import OAI.NumberTheory.HeckeWeil.Flats.Speed.Radix.Fabric

/-!
# Fibre stats and the edge fabric

Even with high in-degrees we can compute our masks, and route
payloads along a fixed graph, for linear costs.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats.Speed.Radix

open scoped Classical

variable {E I J α : Type}

/-- Write at a static location (free). -/
def writeAt (j : J) (y : J → α) (a : α) : J → α :=
  fun k => if k = j then a else y k

@[wire_rule] lemma write_gates [Finite J] [Bus α] (j : J) :
    Gates (fun p : (J → α) × α => writeAt j p.1 p.2) 0 := by
  unfold writeAt; wire; oom

section Fold

/-- At least one hit among enabled edges. -/
def hits (t : E → J) (x : E → Prop) (j : J) := ∃ e, t e = j ∧ x e

/-- At most one. -/
def solo (t : E → J) (x : E → Prop) (j : J) :=
  ∀ e e', t e = j → x e → t e' = j → x e' → e = e'

/-- Compute both stats jointly (`solo` requires knowing `hits` for update). -/
def stats (t : E → J) (x : E → Prop) : J → Prop × Prop :=
  fun j => (hits t x j, solo t x j)

private def accum (y : Prop × Prop) (b : Prop) :=
  (y.1 ∨ b, y.2 ∧ ¬ (y.1 ∧ b))

private def small (t : E → J) (S : Finset E) (x : E → Prop) :=
  stats t (fun e => e ∈ S ∧ x e)

private lemma small_insert (t : E → J) {e : E} {S : Finset E} (he : e ∉ S) (x : E → Prop) :
    small t (insert e S) x =
      let y := small t S x
      writeAt (t e) y (accum (y (t e)) (x e)) := by
  funext j
  dsimp [writeAt]
  split
  · subst j
    simp only [small, stats, accum, hits, solo, Finset.mem_insert, Prod.mk.injEq, eq_iff_iff]
    constructor <;> grind -verbose
  · simp only [small, stats, hits, solo, Finset.mem_insert, Prod.mk.injEq, eq_iff_iff]
    constructor <;> grind -verbose

@[wire_rule] lemma stats_gates [Finite E] [Finite J] (t : E → J) :
    Gates (stats t) (4 * Nat.card E) := by
  suffices h : ∀ S, Gates (small t S) (4 * S.card) by
    let := Fintype.ofFinite E
    rw [← show small t Finset.univ = stats t by funext x; simp [small]]
    simpa [Nat.card_eq_fintype_card] using h Finset.univ
  intro S
  induction S using Finset.induction with
  | empty =>
    rw [show small t ∅ = fun _ _ => (False, True) by funext; simp [small, stats, hits, solo]]
    wire; oom
  | @insert e S he ih =>
    rw [funext (small_insert t he), Finset.card_insert_of_notMem he]
    wire [ih, accum]; oom

@[wire_rule] lemma hits_gates [Finite E] [Finite J] (t : E → J) :
    Gates (hits t) (4 * Nat.card E) := by
  change Gates (fun x =>
    let y := stats t x
    fun j => (y j).1) _
  wire; oom

@[wire_rule] lemma solo_gates [Finite E] [Finite J] (t : E → J) :
    Gates (solo t) (4 * Nat.card E) := by
  change Gates (fun x =>
    let y := stats t x
    fun j => (y j).2) _
  wire; oom

end Fold

/-- Relation harvested from enabled edges. -/
def edge (s : E → I) (t : E → J) (x : E → Prop) : Link I J :=
  ⟨fun i j => ∃ e, x e ∧ s e = i ∧ t e = j⟩

lemma post_edge (s : E → I) (t : E → J) (x : E → Prop) (a) :
    (edge s t x).post a = hits t (fun e => x e ∧ a (s e)) := by
  ext j
  exact ⟨by rintro ⟨_, ⟨e, p, rfl, rfl⟩, q⟩; exact ⟨e, rfl, p, q⟩,
         fun ⟨e, h, p, q⟩ => ⟨_, ⟨e, p, rfl, h⟩, q⟩⟩

lemma pre_edge (s : E → I) (t : E → J) (x : E → Prop) (b) :
    (edge s t x).pre b = hits s (fun e => x e ∧ b (t e)) := by
  ext i
  exact ⟨by rintro ⟨_, ⟨e, p, rfl, rfl⟩, q⟩; exact ⟨e, rfl, p, q⟩,
         fun ⟨e, h, p, q⟩ => ⟨_, ⟨e, p, h, rfl⟩, q⟩⟩

/-- Basic programmable fabric; one send per enabled edge, OR at receiver. -/
@[implicit_reducible]
def Fabric.edges [Finite E] [Finite I] [Finite J] (s : E → I) (t : E → J) : Fabric I J where
  Knob := E → Prop
  get := edge s t
  toll := 128 * Nat.card E
  post := by simp only [post_edge]; wire; oom
  pre := by simp only [pre_edge]; wire; oom

@[oom_hint] lemma Fabric.toll_edges [Finite E] [Finite I] [Finite J] (s : E → I) (t : E → J) :
    (Fabric.edges s t).toll = 128 * Nat.card E := rfl

end OAI.NumberTheory.HeckeWeil.Flats.Speed.Radix
