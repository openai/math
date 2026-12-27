module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.DiasPull
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.SeenTensor


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P4
open Log P2

universe u v w h

variable {α β γ I : Type}

/-- Which sensors to see. Object and morphism universes independent. -/
structure Horizon (R : Realization) where
  D : Type
  C : D → Type u
  [cat : ∀ d, Category.{v} (C d)]
  [ab : ∀ d, Abelian (C d)]
  size : SizeSystem C
  gate (d : D) : ((Nat.Primes × ℕ) → R.sat.RAb) ⥤ C d
  [left : ∀ d, PreservesFiniteLimits (gate d)]
  [right : ∀ d, PreservesFiniteColimits (gate d)]
  len_le (d : D) (X : Nat.Primes × ℕ → R.sat.RAb) :
    (size.len d) ((gate d).obj X) ≤ ⨆ p, R.eyes.len p (X p)
  /-- E.g. a large-prime filter; useful for supplying seed solutions. -/
  through : Filter (Nat.Primes × ℕ)
  congr (d : D) {X Y : Nat.Primes × ℕ → R.sat.RAb} {f g : X ⟶ Y}
    (h : ∀ᶠ p in through, f p = g p) : (gate d).map f = (gate d).map g

namespace Horizon
attribute [instance] cat ab left right

@[instance_reducible] def basic (R : Realization) : Horizon R where
  D := Nat.Primes × ℕ
  C _ := R.sat.RAb
  size := R.eyes.toSizeSystem
  gate d := Pi.eval _ d
  len_le d X := le_iSup (fun p => R.eyes.len p (X p)) d
  through := ⊤
  congr d _ _ _ _ h := Filter.eventually_top.mp h d

variable {R : Realization} (H : Horizon.{u,v} R)

abbrev Ent (α : Type) := SensorPi H.C α
abbrev Dias (b : Budget α) := H.size.Cat b.error
abbrev fogQ (b : Budget α) : H.Ent (α × ℕ) ⥤ H.Dias b := H.size.Q _

@[instance_reducible]
def narrow (α : Type) : P4.Ent R α ⥤ H.Ent α :=
  Functor.pi' fun p =>
    Pi.comap (fun _ => R.sat.RAb) (Prod.mk p.1) ⋙ H.gate p.2

instance : PreservesFiniteLimits (H.narrow α) := by unfold narrow; infer_instance
instance : PreservesFiniteColimits (H.narrow α) := by unfold narrow; infer_instance
instance : (H.narrow α).Additive := Functor.additive_of_preserves_binary_products _

abbrev pull {b : Budget α} (r : β → α) : H.Dias b ⥤ H.Dias (b.comp r) :=
  H.size.pull _ (Dias.error_pull b r).le

theorem pull_id {b : Budget α} : H.pull (b:=b) id = 𝟭 _ :=
  H.size.pull_id b.error

theorem pull_id_map {b : Budget α} {X Y : H.Dias b} (f : X ⟶ Y) :
    (H.pull id).map f = f := H.size.pull_id_map _ _

theorem pull_comp {b : Budget α} (r : β → α) (t : γ → β) :
    H.pull (b:=b) r ⋙ H.pull t = H.pull (fun i => r (t i)) :=
  H.size.pull_pull ..

variable [R.World]

abbrev scrub (b : Budget α) (B : α → AxBlock ℝ I) :=
  P4.scrub R b B ⋙ H.narrow _

abbrev haze (b : Budget α) (B : α × ℕ → AxBlock ℝ I) :=
  H.scrub b.bump B ⋙ H.fogQ b

theorem haze_pull_map {b : Budget α} {B : α × ℕ → AxBlock ℝ I} (r : β → α)
    {X Y : Seen R b.bump B} (f : X ⟶ Y) :
    (H.pull r).map ((H.haze b B).map f) =
      (H.haze (b.comp r) (B ∘ Prod.map r id)).map
        ((Seen.pull (b.comp r).bump (Prod.map r id)).map f) :=
  H.size.pull_map _ _ _

/-- Equality for each plot index at eventual prime powers. -/
def Close {b : Budget α} {B : α → AxBlock ℝ I} {X Y : Seen R b B}
    (f g : X ⟶ Y) : Prop :=
  ∀ i : α, ∀ᶠ p in H.through,
    let s : Sonde R b B := ⟨i,p.1,p.2⟩
    f s = g s

theorem close {b : Budget α} {B : α → AxBlock ℝ I} {X Y : Seen R b B}
    {f g : X ⟶ Y} (h : H.Close f g) :
    (H.scrub b B).map f = (H.scrub b B).map g := by
  funext ⟨i,d⟩
  apply H.congr d
  exact (h i).mono fun p e =>
    let s : Sonde R b B := ⟨i,p.1,p.2⟩
    without_expected_type congrArg s.sense.apply.map e

end Horizon

structure Drapery (R : Realization) [R.World] extends Horizon.{u,v} R where
  V {α I : Type} (b : Budget α) (B : α × ℕ → AxBlock ℝ I) : Type w
  [catV : ∀ {α I : Type} (b : Budget α) (B : α × ℕ → AxBlock ℝ I), Category.{h} (V b B)]
  via {α I : Type} (b : Budget α) (B : α × ℕ → AxBlock ℝ I) :
    V b B ⥤ toHorizon.Dias b
  hazy {α I : Type} {b : Budget α} {B : α × ℕ → AxBlock ℝ I} {X} :
    Rig (saw R b.bump B) X → Rig (via b B) ((toHorizon.haze b B).obj X)
  lift {α I : Type} {b : Budget α} {B : α × ℕ → AxBlock ℝ I} {X Y : Seen R b.bump B}
    {u : Rig (saw ..) X} {v : Rig (saw ..) Y} {f} :
    u.Lift v f → (hazy u).Lift (hazy v) ((toHorizon.haze b B).map f)
  /-- Sufficient condition for lifting, allowed on certain seeds.
  Doesn't need to include ordinary lifts nor satisfy any composition law. -/
  Can {α I : Type} {b : Budget α} {B : α × ℕ → AxBlock ℝ I} {X Y} :
    Rig (saw R b.bump B) X → Rig (saw R b.bump B) Y → (X ⟶ Y) → Prop
  can {α I : Type} {b : Budget α} {B : α × ℕ → AxBlock ℝ I} {X Y : Seen R b.bump B}
    {u : Rig (saw ..) X} {v : Rig (saw ..) Y} {f} :
    Can u v f → (hazy u).Lift (hazy v) ((toHorizon.haze b B).map f)
  can_pull {α β I : Type} {b : Budget α} {B : α × ℕ → AxBlock ℝ I} {X Y : Seen R b.bump B}
    {u : Rig (saw ..) X} {v : Rig (saw ..) Y} {f} (q : β → α) :
    Can u v f → Can (b:=b.comp q)
      (u.pull (Prod.map q id) (.refl _)) (v.pull (Prod.map q id) (.refl _))
      ((Seen.pull (b.comp q).bump (Prod.map q id)).map f)
  can_left {α I J K : Type} {b : Budget α}
    {B : α × ℕ → AxBlock ℝ I} {B' : α × ℕ → AxBlock ℝ J} {B'' : α × ℕ → AxBlock ℝ K}
    {X : Seen R b.bump B} {u : Rig (saw ..) X}
    {Y Z : Seen R b.bump B'} {v : Rig (saw ..) Y} {w : Rig (saw ..) Z} {g}
    (fork : ∀ i, Forked (B i).s (B' i).s (B'' i).s) :
    u.Represented → Can v w g → Can
      (u.tensor (tensorSquare fork) v) (u.tensor (tensorSquare fork) w)
      ((Seen.tensor fork).map (𝟙 _) g)
  can_right {α I J K : Type} {b : Budget α}
    {B : α × ℕ → AxBlock ℝ I} {B' : α × ℕ → AxBlock ℝ J} {B'' : α × ℕ → AxBlock ℝ K}
    {X Y : Seen R b.bump B} {u : Rig (saw ..) X} {v : Rig (saw ..) Y} {f}
    {Z : Seen R b.bump B'} {w : Rig (saw ..) Z}
    (fork : ∀ i, Forked (B i).s (B' i).s (B'' i).s) :
    Can u v f → w.Represented → Can
      (u.tensor (tensorSquare fork) w) (v.tensor (tensorSquare fork) w)
      ((Seen.tensor fork).map f (𝟙 _))
  /-- A tag enabling hypotheses for the ordinary master induction. -/
  strict : Bool

attribute [instance] Drapery.catV

namespace Drapery

variable {R : Realization} [R.World] (S : Drapery R)
    {b : Budget α} {B : α × ℕ → AxBlock ℝ I} {X Y : Seen R b.bump B}
    {u : Rig (saw R b.bump B) X} {v : Rig (saw R b.bump B) Y} {f : X ⟶ Y}

lemma lIso {e} (h : u.LIso v e) :
    (S.hazy u).LIso (S.hazy v) ((S.haze b B).mapIso e) :=
  ⟨S.lift h.hom, S.lift h.inv⟩

lemma lsm (h : u.LSM v f) :
    (S.hazy u).LSM (S.hazy v) ((S.haze b B).map f) :=
  let ⟨_, k, eq⟩ := h.exists_ret
  ⟨S.lift h.lift,_,S.lift k, by rw [← Functor.map_comp,eq,CategoryTheory.Functor.map_id]⟩

lemma lse (h : u.LSE v f) :
    (S.hazy u).LSE (S.hazy v) ((S.haze b B).map f) :=
  let ⟨_, k, eq⟩ := h.exists_sec
  ⟨S.lift h.lift,_,S.lift k, by rw [← Functor.map_comp,eq,CategoryTheory.Functor.map_id]⟩

/-- Specialization giving definitionally the ordinary `Dias`, `haze`,
`listenQ` and `Rig.hazy`. -/
@[instance_reducible]
def ordinary (R : Realization) [R.World] : Drapery R where
  toHorizon := .basic R
  V b B := Obj (House R b.bump B)
  via b B := listenQ R b B
  hazy := Rig.hazy
  lift := Rig.Lift.hazy
  Can := Rig.Lift
  can := Rig.Lift.hazy
  can_pull _ h := h.pull _ _
  can_left _ _ h := (Rig.lift_id _).tensor _ h
  can_right _ h _ := h.tensor _ (Rig.lift_id _)
  strict := true

end Drapery
end BSD.P4

end OAI.NumberTheory.BirchSwinnertonDyer
