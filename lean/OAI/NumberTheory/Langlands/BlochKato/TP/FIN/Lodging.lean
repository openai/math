module

public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Detection
public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Crop
public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Foliage

/-!
Indices for assembly:

* Several patch heights `Level`.
* Several Fans `Room`.
* Fixed tuners `Mode` bijective with the places in S; near tuner
  reduces to the standard p tuner definitionally.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.FIN

open Local Studio CMP Board

inductive Level (b : Board) : ℝ → Prop
  | a : Level b b.a
  | c : Level b b.C
  | b' : Level b b.B

inductive Room (b : Board) (J : Finset ℕ) : Fan → Prop
  | vertex (x : ↥J) : Room b J (.vertex x)
  | long (e : Edge J) : Room b J (e.long b)
  | view (e : Edge J) (p : Board.Pane) : Room b J (e.view b p)
  | tree (t : Triangle J) : Room b J (t.tree b)

instance (b : Board) : Finite {r // Level b r} := by
  let s : Set ℝ := {b.a,b.C,b.B}
  exact (show Set.Finite s by simp [s]).subset
    (t := {r | Level b r}) (by intro r h; cases h <;> simp [s])

instance (b : Board) (J : Finset ℕ) : Finite {X // Room b J X} :=
  let v := Set.finite_range (fun x : ↥J => Fan.vertex x)
  let l := Set.finite_range (fun e : Edge J => e.long b)
  let w := Set.finite_range (fun p : Edge J × Board.Pane => p.1.view b p.2)
  let t := Set.finite_range (fun t : Triangle J => t.tree b)
  (v.union (l.union (w.union t))).subset (t := {X | Room b J X}) (by

    intro X h
    cases h with
    | vertex x => exact .inl ⟨x,rfl⟩
    | long e => exact .inr (.inl ⟨e,rfl⟩)
    | view e p => exact .inr (.inr (.inl ⟨(e,p),rfl⟩))
    | tree r => exact .inr (.inr (.inr ⟨r,rfl⟩)))

variable {b : Board} {J : Finset ℕ} {X : Fan}

lemma Room.short (m : Room b J X) (r : b.Ready) (j : J.card=4)
    {h} (n : 16*b.τ < h) : X.Short h := by
  cases m with
  | vertex x => simp [Fan.Short,Fan.vertex,Fan.leaves]
  | long e => exact e.fan_short (r.short j e n)
  | view e p => exact e.fan_short ((r.short j e n).of_le (r.pane_le j e p))
  | tree t => exact t.short r j n

lemma Room.sub (m : Room b J X) : X.face ⊆ J := by
  cases m <;> simp [Edge.view,Edge.long,Edge.fan,Fan.vertex,Triangle.tree,
    edgeFan,Finset.insert_subset_iff]

lemma Room.root (m : Room b J X) : X.root ∈ J := m.sub X.rooted

open scoped Classical

section
variable (p : ℕ) [Fact p.Prime]

def standard (v : VPlace) :=
  if v=(tuner p).v then tuner p else Tuner.pure v

lemma standard_place (v) : (standard p v).v = v := by
  unfold standard
  split
  · exact (by symm; assumption)
  · rfl

@[ext] structure Mode (S : Finset VPlace) where
  u : Tuner
  mem : u.v ∈ S
  eq : u = standard p u.v

end


namespace Mode
variable {S : Finset VPlace} {p : ℕ} [Fact p.Prime]

lemma ext_v {u w : Mode p S} (h : u.u.v = w.u.v) : u = w :=
  Mode.ext (u.eq.trans ((congrArg _ h).trans w.eq.symm))

def places (p : ℕ) [Fact p.Prime] (S) : Mode p S ≃ ↥S where
  toFun u := ⟨_,u.mem⟩
  invFun v := ⟨standard p v, by rw [standard_place]; exact v.2, by rw [standard_place]⟩
  left_inv _ := ext_v (standard_place ..)
  right_inv _ := Subtype.ext (standard_place ..)

instance : Fintype (Mode p S) := Fintype.ofEquiv ↥S (places p S).symm

def close (hp : (tuner p).v ∈ S) : Mode p S := ⟨tuner p,hp,by simp [standard]⟩

def night (p : ℕ) [Fact p.Prime] (ha : arch ∈ S) : Mode p S :=
  (places p S).symm ⟨_,ha⟩

lemma night_place (p : ℕ) [Fact p.Prime] (ha : arch ∈ S) :
    (night p ha).u.v = arch := standard_place ..

end Mode

end OAI.NumberTheory.Langlands.BlochKato.TP.FIN
