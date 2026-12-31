module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Benchmark
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Green

/-!
# Short-fan coefficient systems of an Album

Here we define the germs from which the geometric cochains will be built,
and collect the needed axioms into `Library` (just `Operates` and a
disk preservation condition), `Book` (gluing and depth properties)
and `Cubes` (cube cohomology and estimates).

Only short fans occur in these axioms (except that we ask that raw principal
parts are Stone also for long fans, for `Checked`).
The construction of full complexes and compact comparison maps is separate.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Album

noncomputable section
open DC Function

variable {R : Type} [Ring R] {W : Nominal R}

structure Library (B : Album W) : Prop extends B.Operates where
  /-- The switched restriction between short fans preserves the disk
  away from the punctures. -/
  sw_disk {M : Coef} {a : Dye M} {S h} (c : Scene S h)
    (g : a.Good S) {v : VPlace} (hv : v ∉ S)
    {D F : Fan} (hd : D.Short h) (hf : F.Short h)
    (p : D ≤ F) :
    Set.MapsTo ((B.switch a (Fan.test_mono p)).loc v)
      ((B.fil M F.test).tail v 0) ((B.fil M D.test).tail v 0)

namespace Library

section Germs

variable {B : Album W} (L : B.Library)
variable {S : Finset VPlace} {h : ℝ} (c : Scene S h)
variable {M : Coef} {a : Dye M}

/-- Laurent germ. Needs no scene. -/
abbrev laurent (h : ℝ) (ha : a.Action) (v : VPlace) : Germ R h where
  val D := (B.curve M D.val.test).L v
  res p := (B.switch a (Fan.test_mono p)).loc v
  res_self x := by rw [L.switch_id ha]; rfl
  res_res p q x := by
    rw [L.switch_comp ha (Fan.test_mono p) (Fan.test_mono q)]; rfl

/-- Laurent filtration. -/
abbrev vault (h : ℝ) (ha : a.Action) (v : VPlace) : Vault (L.laurent h ha v) where
  tail D := (B.fil M D.val.test).tail v
  anti D := (B.fil M D.val.test).anti v
  fixed p e t := by
    change Set.MapsTo ((B.switch _ (Fan.test_mono p)).loc _) _ _
    rw [L.switch_same ha _ e]
    exact L.plain_tail _ _ _ _ (.inl e)

variable (g : a.Good S)

/-- Disk germ, away from the punctures. -/
abbrev disk {v : VPlace} (hv : v ∉ S) : Germ R h :=
  (L.laurent h g.toAction v).sub
    (fun D => (B.fil M D.val.test).tail v 0)
    (fun {D F} p => L.sw_disk c g hv D.property F.property p)

/-- Compact coefficient germ (principal parts). -/
abbrev compact : Germ R h where
  val D := Ob.of R (B.p S M D)
  res p := B.send S a p
  res_self {D} x := by
    obtain ⟨x,rfl⟩ := Curve.mkP_surj x
    rw [L.send_mk c g D.property, L.switch_id g.toAction]; rfl

  res_res {D F Z} p q x := by
    obtain ⟨x,rfl⟩ := Curve.mkP_surj x
    rw [L.send_mk c g F.property, L.send_mk c g D.property, L.send_mk c g D.property,
      L.switch_comp g.toAction (Fan.test_mono p) (Fan.test_mono q)]; rfl

def pay (v : ↥S) : (L.laurent h g.toAction v).Hom (L.compact c g) where
  app D := (B.fil M D.val.test).light S v
  map_res {D F} p x := by
    change (B.curve _ _).mkP S _ _ =
      B.send S a p ((B.curve M F.val.test).mkP S _ _)
    rw [L.send_mk c g D.property]
    congr 1
    funext w
    by_cases e : w = v
    · subst w
      simp [laurent]
    · simp [e]

/-- Net for join estimates. -/
abbrev net : Net R h (↥S) where
  P := L.compact c g
  L v := L.laurent h g.toAction v
  pay := L.pay c g
  vault v := L.vault h g.toAction v

end Germs

section Conditions
open scoped ENNReal
open Filter
variable {E : Point} {W : Nominal E.R} {B : Album W} (L : B.Library)
variable {M : Coef} {a : Dye M} {S : Finset VPlace} {h : ℝ}

/-- Gluing and depth conditions for a single scene. -/
structure Chapter (c : Scene S h) (g : a.Good S) : Prop where
  compact : (L.compact c g).Local
  laurent (v : VPlace) : (L.laurent h g.toAction v).Local
  disk {v} (hv : v ∉ S) : (L.disk c g hv).Local
  forward (v : ↥S) (u : ℝ) (hu : 0 < u) (source : ℝ) :
    ∃ target, (L.vault h g.toAction v).Guard u 0 source target
  backward (v : ↥S) (u : ℝ) (hu : 0 < u) (target : ℝ) :
    ∃ source, (L.vault h g.toAction v).Guard u 0 source target
  lift (v : ↥S) (u : ℝ) (hu : 0 < u) :
    ∃ source, ∀ target, ∀ᶠ d in atTop, (L.vault h g.toAction v).Guard u d source target
  finite (D : Fan) (hd : D.Short h) (d : Holes) (here : Here S d) :
    let F := B.fil M D.test
    E.length (B.p S M D ⧸ (F.stack S (F.mer S) d).range) ≠ ⊤

structure Book : Prop where
  p_stone (S : Finset VPlace) (M : Coef) (D) : E.Stone (B.p S M D)
  tailStone (M : Coef) (D : Fan) (v t) : E.Stone ((B.fil M D.test).tail v t)
  chapter {S : Finset VPlace} {h : ℝ} {M : Coef} {a : Dye M} (c : Scene S h) (g : a.Good S) : L.Chapter c g

/-- Trimming and insertion requirements. -/
structure Opens (c : Scene S h) (g : a.Good S) (b : ℕ → ℝ) : Prop where
  compactTrims : (L.compact c g).Trims
  compactInserts : (L.compact c g).Inserts b
  laurentTrims (v : VPlace) : (L.laurent h g.toAction v).Trims
  laurentInserts (v : VPlace) : (L.laurent h g.toAction v).Inserts b
  diskTrims {v} (hv : v ∉ S) : (L.disk c g hv).Trims
  diskInserts {v} (hv : v ∉ S) : (L.disk c g hv).Inserts b
  vaultInserts (v : ↥S)
    (D : Fan) (hd : D.Short h) (I) (hi : I ⊆ D.leaves)
    (hm : ∀ i ∈ I, b i < (D.win i).mass) (t) (i : ℤ) (hi' : i < I.card) :
    let V := L.vault h g.toAction v
    Subsingleton ((V.slot.cell (V.ins D I hd t)).total.H i)

structure Cubes (b : ℕ → ℝ) : Prop where
  opens {S : Finset VPlace} {h : ℝ} {M : Coef} {a : Dye M} (c : Scene S h) (g : a.Good S) :
    L.Opens c g b
  pressure {M : Coef} (a : Dye M) (ha : a.Action) :
    ∃ m A, Thin A ∧ ∀ {S : Finset VPlace} {h : ℝ} (c : Scene S h) (g : a.Good S),
      (L.net c g).Pressure b m A

end Conditions
end Library
end
end OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Album
