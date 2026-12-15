module
public import OAI.NumberTheory.Beal.ProbeCalculus.ReadRealization

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Beal.ProbeCalculus.Internal
open OAI.NumberTheory.Beal.Cone Filter
set_option autoImplicit false

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}
variable {X Y Z : ι → Type}
variable {A : ∀ i, Env (X i)} {B : ∀ i, Env (Y i)} {C : ∀ i, Env (Z i)}
variable {I J K : Sector} {a b c : Plane} {s t : ι → Plane}
variable {D : ι → Type} [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]
variable {H : ι → Type} [∀ i, Finite (H i)] [∀ i, Nonempty (H i)]
variable {Γ : Ctx L D} {Δ : Ctx L H}

section

variable {X Y : Type}

open scoped Classical in
/-- Encode the values of f in a finite abelian group even for infinite target. -/
def tapCode (f : X → Y) (x : X) : X → ZMod 2 :=
  fun z => if f x = f z then 1 else 0

theorem tapCode_eq {f : X → Y} {x x' : X} :
    tapCode f x = tapCode f x' ↔ f x = f x' := by
  constructor
  · intro h
    simpa [tapCode] using congrFun h x'
  · intro h
    funext z
    unfold tapCode
    rw [h]

end

variable [∀ i, Finite (X i)]

abbrev ProbeRequest.tap (s : ι → Plane) (f : ∀ i, X i → Y i) : ProbeRequest L X :=
  ofBody (valid_tap s) (fun i => tapCode (f i))

variable [∀ i, Nonempty (X i)]

def Read.tapSeq (s : ι → Plane) (f : ∀ i, X i → Y i) : Read L A :=
  mk A (ProbeRequest.tap s f)

def Read.tap (a : Plane) (f : ∀ i, X i → Y i) : Read L A :=
  tapSeq (fun _ => a) f

variable [Costs]

namespace World

variable {x : W.Val X}

theorem sees_tapSeq {f : ∀ i, X i → Y i} :
    W.Sees (Read.tapSeq s f : Read L A) x ↔
      W.Assigns A x ∧ W.AtSeq s (fun i w => f i (x i w)) := by
  rw [Read.tapSeq, sees_mk]
  refine and_congr_right fun _ => ?_
  change W.Supplies (Raw.tap s) (fun i w => tapCode (f i) (x i w)) ↔ _
  rw [supplies_tap]
  exact ⟨fun h => h.of_factors (.of_forall fun _ _ _ => tapCode_eq.mp),
    fun h => h.of_factors (.of_forall fun _ _ _ => tapCode_eq.mpr)⟩

theorem sees_tap {f : ∀ i, X i → Y i} :
    W.Sees (Read.tap a f : Read L A) x ↔
      W.Assigns A x ∧ W.At a (fun i w => f i (x i w)) :=
  sees_tapSeq

end World

namespace Read

theorem realizes_tapSeq (s : ι → Plane) (f : ∀ i, X i → Y i) :
    (tapSeq s f : Read L A).Realizes (fun i => Body.tap (L.lab i) (s i) (f i)) := by
  refine (realizes_mk_ofBody (valid_tap s) (fun i => tapCode (f i))).congr (.of_forall fun _ => ?_)
  rw [Body.comap_tap, Function.id_comp]
  exact le_antisymm (Body.tap_mono _ _ fun _ _ => tapCode_eq.mpr)
    (Body.tap_mono _ _ fun _ _ => tapCode_eq.mp)

theorem realizes_tap (a : Plane) (f : ∀ i, X i → Y i) :
    (tap a f : Read L A).Realizes (fun i => Body.tap (L.lab i) a (f i)) :=
  realizes_tapSeq _ _

@[simp] theorem tap_zero (f : ∀ i, X i → Y i) : (tap 0 f : Read L A) = ⊥ := by
  refine ext fun W x hx => ?_
  simp [World.sees_tap, hx, hx.zero.map f]

theorem cost_tapSeq_atom (a : ι → Plane) :
    (tapSeq a (fun _ => id) : Read L (fun i => Env.atom I (X i))).cost =
      Asymptotic.mk u (fun i => I.width (fun r => max (temp r (a i)) 0) *
        Real.log (Nat.card (X i))) := by
  classical
  rw [(realizes_tapSeq ..).cost]
  refine Asymptotic.mk_congr (.of_forall fun i => ?_)
  beta_reduce
  rw [add_comm, ← Body.taps_singleton, ← Body.taps_singleton _ 0,
    ← Body.taps_union, Finset.singleton_union, Costs.cost_atom _ _ _ (Finset.insert_nonempty ..)]
  simp [Sector.w_pair]

theorem cost_tap_atom (a : Plane) :
    (tap a (fun _ => id) : Read L (fun i => Env.atom I (X i))).cost =
      Asymptotic.mk u (fun i => I.width (fun r => max (temp r a) 0) *
        Real.log (Nat.card (X i))) :=
  cost_tapSeq_atom _

variable [∀ i, Finite (Y i)] [∀ i, Nonempty (Y i)]

variable {f : ∀ i, Y i → X i}
    (hf : ∀ᶠ i in u, (B i).Local (A i) (f i))
include hf

theorem comap_tapSeq (s : ι → Plane) (g : ∀ i, X i → Z i) :
    ((tapSeq s g : Read L A).comap f : Read L B) =
      tapSeq s (fun i y => g i (f i y)) := by
  refine ext fun W x hx => ?_
  simp [World.sees_comap hf, World.sees_tapSeq, hx, hx.map hf]

theorem comap_tap (a : Plane) (g : ∀ i, X i → Z i) :
    ((tap a g : Read L A).comap f : Read L B) =
      tap a (fun i y => g i (f i y)) :=
  comap_tapSeq hf _ _

end Read

end OAI.NumberTheory.Beal.ProbeCalculus.Internal
