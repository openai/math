module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall.Core
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall.Note
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sonde
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Virtual
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Basic

/-!
# Trades at an ordinary and a sharp price

Specialize the Ward formalism to the arithmetic virtual projectives.
Our ordinary objects use the original integral ring with a loose budget.
Sharp objects over the rational ring use another plot and the given budget.
The comparison category uses the same plot as the sharp one but a loose budget.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall
open _root_.CategoryTheory CategoryTheory Log P2 P4

variable {α β I J : Type} (R : Realization) [R.World]

abbrev Shed (b : Budget α) (B : α → AxBlock ℝ I) (cash : Bool := true) :=
  VP (fund R cash) b (fun i => patch R (B i).s)

/-- Step into the rational price system. -/
abbrev step (b : Budget α) (B : α → AxBlock ℝ I) (cash : Bool := true) :
    House R b B ⥤ Shed R b B cash :=
  (drain R cash).vp fun _ _ hx => vein_patch R hx

abbrev booth (b : Budget α) (B : α → AxBlock ℝ I)
    (cash : Bool := true) : Store where
  O := House R b.loose B
  S := Shed R b B cash
  T := Shed R b.loose B cash
  rinse := step R b.loose B cash
  relax := VP.relax b.linLe_loose.le
  faith :=
    { map_injective := fun h => VP.Hom.ext fun i => congrArg (fun f => f.raw i) h }

/-! ### Budget, reindexing and support -/

abbrev moveShed {b : Budget α} {B : α → AxBlock ℝ I}
    {c : Budget β} {B' : β → AxBlock ℝ J} (q : β → α) (le : (b.comp q).Le c)
    (hs : ∀ j, (B (q j)).s ⊆ (B' j).s) (cash : Bool := true) :
    Shed R b B cash ⥤ Shed R c B' cash :=
  VP.pull q le (fun j => (patch R).mono (hs j))

/-- Change of index with budget and support allowed to enlarge. -/
@[instance_reducible] def stretch {b : Budget α} {B : α → AxBlock ℝ I}
    {c : Budget β} {B' : β → AxBlock ℝ J} (q : β → α) (le : (b.comp q).Le c)
    (hs : ∀ j, (B (q j)).s ⊆ (B' j).s) (cash : Bool := true) :
    Aisle (booth R b B cash) (booth R c B' cash) :=
  Aisle.strict
    (VP.pull (b := b.loose) q le.loose (fun j => R.live.mono (hs j)))
    (moveShed R q le hs cash)
    (moveShed R (b := b.loose) q le.loose hs cash)
    rfl rfl

abbrev haul (b : Budget α) (B : α → AxBlock ℝ I) (q : β → α)
    (cash : Bool := true) : Aisle (booth R b B cash)
      (booth R (b.comp q) (fun j => B (q j)) cash) :=
  stretch R q .rfl (fun _ => le_rfl) cash

@[instance_reducible] def Ward.pull
    {R : Realization} [R.World] {b : Budget α} {B : α → AxBlock ℝ I} {cash}
    {a : Obj (House R b.loose B)} (x : Ward (booth R b B cash) a) (q : β → α) :
    Ward (booth R (b.comp q) (fun j => B (q j)) cash)
      ((Obj.change (VP.reindex q)).obj a) :=
  x.hike (haul R b B q cash)

/-! ### Optional denominator prices -/

abbrev easeShed (b : Budget α) (B : α → AxBlock ℝ I) (cash : Bool) :
    Shed R b B ⥤ Shed R b B cash :=
  (refund R cash).vp (fun _ _ h => h)

@[instance_reducible] def rebate (b : Budget α) (B : α → AxBlock ℝ I) (cash : Bool) :
    Aisle (booth R b B) (booth R b B cash) :=
  Aisle.strict (𝟭 _) (easeShed R b B cash) (easeShed R b.loose B cash) rfl rfl

variable {R} {b : Budget α} {B : α → AxBlock ℝ I}
variable {a : Obj (House R b.loose B)}

@[instance_reducible] def Ward.opt (x : Ward (booth R b B) a) (cash : Bool) :
    Ward (booth R b B cash) a :=
  x.hike (rebate R b B cash)

namespace Ward

theorem pull_routed {cash} (x : Ward (booth R b B cash) a) (q : β → α) :
    x.Routed (x.pull q) (VP.reindex q) (VP.reindex q) :=
  routed_strict x

theorem opt_routed (x : Ward (booth R b B) a) (cash : Bool) :
    x.Routed (x.opt cash) (easeShed R b B cash) (easeShed R b.loose B cash) :=
  routed_strict x

theorem opt_pull (x : Ward (booth R b B) a) (cash : Bool) (q : β → α) :
    (x.pull q).opt cash = (x.opt cash).pull q :=
  ((x.pull_routed q).trans ((x.pull q).opt_routed cash)).unique
    (((x.opt_routed cash).trans (pull_routed _ q)).via rfl rfl)

end Ward

/-! ### Basic price -/

section
open Limits
variable (P : Type 1) [Category.{0} P] [Preadditive P] [HasFiniteBiproducts P]
  [IsIdempotentComplete P]

abbrev lobby : Store where
  O := P
  S := P
  T := P
  rinse := 𝟭 _
  relax := 𝟭 _

@[instance_reducible] def taut (x : Obj P) : Ward (lobby P) x :=
  ⟨x, Iso.refl _⟩

end

/-- A comparison over the identity. -/
def Ward.Clear {W : Store} {a' : Obj W.O} (x : Ward W a') : Prop :=
  ∃ k, x.key = SpanKey.mk (Iso.refl k)

theorem Ward.Routed.clear {W V : Store} {a' : Obj W.O} {b' : Obj V.O}
    {x : Ward W a'} {y : Ward V b'}
    {S : W.S ⥤ V.S} {T : W.T ⥤ V.T} [S.Additive] [T.Additive]
    (h : x.Routed y S T) (hx : x.Clear) : y.Clear := by
  obtain ⟨k, hk⟩ := hx
  use (Obj.change T).obj k
  rw [h.key, hk]
  simp [SpanKey.map]

variable (R b B)

abbrev ease : House R b B ⥤ House R b.loose B :=
  VP.relax b.linLe_loose.le

@[instance_reducible] def entrance (cash : Bool := true) :
    Aisle (lobby (House R b B)) (booth R b B cash) :=
  Aisle.strict
    (ease R b B)
    (step R b B cash)
    (ease R b B ⋙ step R b.loose B cash)
    rfl rfl

/-- The canonical price on a model over the original budget. -/
@[instance_reducible] def premium (z : Obj (House R b B)) (cash : Bool := true) :
    Ward (booth R b B cash) ((Obj.change (ease R b B)).obj z) :=
  (taut _ z).hike (entrance R b B cash)

theorem premium_clear (z : Obj (House R b B)) (cash : Bool) : (premium R b B z cash).Clear :=
  have h : (taut _ z).Routed (premium R b B z cash) (step R b B cash)
      (ease R b B ⋙ step R b.loose B cash) := Ward.routed_strict _
  h.clear ⟨_, rfl⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall
