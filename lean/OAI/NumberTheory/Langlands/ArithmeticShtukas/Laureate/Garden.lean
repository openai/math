module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Grove
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Fence

/-!
# Reading strokes
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate

open _root_.CategoryTheory DG

set_option backward.isDefEq.lazyProjDelta false

open LatticeModifications Supply Galley Hall

variable {K : Ac.{0}} [Tensor K] {S : Store.{0}} {I J : Type} {U : UFrame I} {V : UFrame J}
  [Serre.Available.{0}] {x : Brine K S U} {y : Brine K S V} {z : Galley.Bow x} {w : Galley.Bow y}
  {F : Face} {L : Layout S}
variable {r : Derby z w F L}
variable {g : SSP.Gate x.W y.W} {base : J → I} {core : S.Region} {Λ : Type}
  (p : SSP.Prize Λ g base core)

open SSP DG.Brand Vat
open scoped Ac

variable {X Y Z : x.Spool} {X' Y' Z' : y.Spool}

variable {b : U.Branch V} {H : Galley.Flight z w b g}
variable {A : Dock z F L} {B : Dock w F L} {η : Enh A.D B.D} (W : Wake H A B η)

open Probe Filter
variable [Db.Law] {σ : Type} [Fintype σ] {d : σ → ℕ}

variable {a : Aperture z F d} {a' : Aperture w F d}
variable (R : Antenna H a a') (m : S.Move)


open Press
variable {T : Type} (t : T → z.Y F L)


variable {p m}
variable (l : a.Inked A m) {u : Cider p a A m} (h : Fragrant u)
include l

local notation:max "lv" s:max => corner d s

lemma edge_base (p : Prize Λ g base core) {i j} (e : (copse t).edge i j) :
    ∀ᶠ s in atTop, Across (well p a A m (t i.y) i.X (bundle d s))
      (well p a A m (t j.y) j.X (bundle d s))
      (printWire (rainbow p) ((pigment p).map ((leaves t (a.photo m L)).stroke e s)))
      (atV (((turret p d).j.comp (a.lamp A m)).h.map ((droplet t A).map e)) (lv s)) := by
  have q i : ∀ᶠ s in atTop, a.Sees (t i) (bundle d s) := l.opens.high _
  filter_upwards [q i.y,q j.y] with s si sj
  have := l.iso _ i.X _ si
  have := l.iso _ j.X _ sj
  have g := atV_post_enh (plain p) ((a.lamp A m).h.map ((droplet t A).map e)) (lv s)
  rw [DGCat.Obj.comp_h_map]
  erw [g]
  refine ((addMark p).across _).trans (Across.push ?_ _)
  erw [trail_eq, trail_eq, across]
  exact l.edge e _ si sj

attribute [local irreducible] DGCat.Obj.post DGCat.instCategoryObj
include h

lemma edge_mural {i j} (e : (vivid p t).edge i j) :
    ∀ᶠ s in atTop, Across (well p a A m (t i.y) i.X (bundle d s))
      (well p a A m (t j.y) j.X (bundle d s))
      (printWire (rainbow p) ((mural p a m t).stroke e s))
      (atV ((dew t u).rep.map e) (lv s)) := by
  unfold mural
  induction e with
  | base e =>
    simp only [Print.stroke_base, Colors.map.eq_1]
    exact edge_base t l p e
  | aux v f =>
    simp only [Print.stroke_aux, Colors.map.eq_2]
    exact h (t v) f
  | seq _ _ h k =>
    refine (h.and k).mono (fun s ⟨hs,ks⟩ => ?_)
    dsimp only
    rw [Print.stroke_seq, Colors.map.eq_3, atV_comp, print_seq]
    exact hs.comp ks

lemma framed_mural :
    ∃ f : Frame ((soak (rainbow p)).probed d) (mural p a m t) (dew t u).rep,
      f.Ticks ((soak (rainbow p)).time d) (muralTime p a m t) := by
  refine frame _ _ _ (fun i s => well p a A m (t i.y) i.X (bundle d s)) ?_ ?_
    (fun _ _ e => edge_mural t l h e)
  · intro i
    have hs : ∀ᶠ s in atTop, a.Sees (t i.y) (bundle d s) := l.opens.high _
    exact hs.mono fun _ h => (flame p l _ i.X).fits h
  · intro i
    have hs : ∀ᶠ s in atTop, a.Sees (t i.y) (bundle d s) := l.opens.high _
    exact ((high_left hs).and (high_right hs)).mono
      (fun _ h k => (flame p l _ i.X).tick k h.1 h.2)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate
