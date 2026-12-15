module
public import OAI.NumberTheory.Beal.ProbeCalculus.SaturationWorld

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Beal.ProbeCalculus.Internal
open OAI.NumberTheory.Beal.Cone Filter
open scoped Classical
set_option autoImplicit false

variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
variable {X Y Z : ι → Type}
variable {A : ∀ i, Env (X i)} {B : ∀ i, Env (Y i)}
variable {C : ι → Type} [∀ i, Finite (C i)] [∀ i, Nonempty (C i)]
variable {I J K : Sector}
variable {W : World L} {a b : Plane} {s t : ι → Plane}
variable {x x' : W.Val X} {y : W.Val Y}
open Saturation

namespace World

theorem adm_const (W : World L) (f : ∀ i, X i) :
    W.Adm (fun i _ => f i) :=
  .of_forall fun _ => .of_forall fun _ _ => rfl

theorem Adm.of_factors (hx : W.Adm x)
    (h : ∀ᶠ i in u, ∀ w v, x i w = x i v → y i w = y i v) :
    W.Adm y :=
  hx.mono fun _ hc => (hc.and h).mono fun _ h ω => h.2 _ _ (h.1 ω)

theorem Adm.congr (hx : W.Adm x) (h : ∀ᶠ i in u, x i = x' i) : W.Adm x' :=
  hx.of_factors (h.mono fun i hi => by rw [hi]; simp)

theorem Adm.map (hx : W.Adm x) (f : ∀ i, X i → Y i) :
    W.Adm (fun i w => f i (x i w)) :=
  hx.of_factors (.of_forall fun i _ _ => congrArg (f i))

theorem Adm.pair (hx : W.Adm x) (hy : W.Adm y) :
    W.Adm (fun i w => (x i w, y i w)) :=
  (hx.and hy).mono fun _ hc => (hc.1.and hc.2).mono fun _ h ω => Prod.ext (h.1 ω) (h.2 ω)

theorem adm_pi {κ : Type} [Finite κ] {X : κ → ι → Type}
    {x : W.Val (fun i => ∀ j, X j i)} :
    W.Adm x ↔ ∀ j, W.Adm (fun i w => x i w j) :=
  ⟨fun h j => h.map fun _ x => x j,
   fun h => (eventually_all.mpr h).mono fun _ hc =>
    (eventually_all.mpr hc).mono fun _ h ω => funext fun j => h j ω⟩

theorem local_const (W : World L) (A : ∀ i, Env (X i)) (f : ∀ i, X i) :
    W.Local A (fun i _ => f i) :=
  ⟨adm_const .., .of_forall fun _ => .of_forall fun _ _ _ _ _ => Env.rel_refl⟩

theorem Local.congr (hx : W.Local A x) (h : ∀ᶠ i in u, x i = x' i) : W.Local A x' :=
  ⟨hx.1.congr h, hx.2.mono fun _ hc => (hc.and h).mono fun i hi => by
    show Env.Local _ _ (fun _ => x' i _)
    rw [← hi.2]
    exact hi.1⟩

theorem Local.map (hx : W.Local A x) {f : ∀ i, X i → Y i}
    (hf : ∀ᶠ i in u, (A i).Local (B i) (f i)) :
    W.Local B (fun i w => f i (x i w)) :=
  ⟨hx.1.map _, hx.2.mono fun _ hc => (hc.and hf).mono fun _ hi => hi.2.comp hi.1⟩

theorem local_prod {z : W.Val (fun i => X i × Y i)} :
    W.Local (fun i => (A i).prod (B i)) z ↔
      W.Local A (fun i w => (z i w).1) ∧ W.Local B (fun i w => (z i w).2) := by
  constructor
  · exact fun h => ⟨h.map (.of_forall fun _ => Env.local_fst),
                     h.map (.of_forall fun _ => Env.local_snd)⟩
  · rintro ⟨⟨hx,hx'⟩,⟨hy,hy'⟩⟩
    exact ⟨hx.pair hy, (hx'.and hy').mono fun _ hc =>
      (hc.1.and hc.2).mono fun _ h _ _ _ r => ⟨h.1 r,h.2 r⟩⟩

theorem local_pi {κ : Type} [Finite κ] {X : κ → ι → Type}
    {A : ∀ j i, Env (X j i)} {x : W.Val (fun i => ∀ j, X j i)} :
    W.Local (fun i => Env.pi (fun j => A j i)) x ↔
      ∀ j, W.Local (A j) (fun i w => x i w j) := by
  refine ⟨fun h j => h.map (.of_forall fun _ _ _ _ r => r j), ?_⟩
  intro h
  exact ⟨adm_pi.mpr fun j => (h j).1,
    (eventually_all.mpr fun j => (h j).2).mono fun _ hc =>
      (eventually_all.mpr hc).mono fun _ hi _ _ _ r j => hi j r⟩

theorem local_atom :
    W.Local (fun i => Env.atom I (X i)) x ↔ W.Typed I x := by
  simp [Local, Typed, Ctx.Local, Ctx.Typed]

theorem Local.typed (hx : W.Local A x) {f : ∀ i, X i → Y i}
    (hf : ∀ᶠ i in u, (A i).Typed I (f i)) :
    W.Typed I (fun i w => f i (x i w)) :=
  local_atom.mp (hx.map (hf.mono fun _ => Env.local_atom.mpr))

theorem Typed.mono (hx : W.Typed I x) (h : I ≤ J) : W.Typed J x :=
  ⟨hx.1, hx.2.mono fun _ hc => hc.mono fun _ hi => hi.mono h⟩

theorem typed_const (W : World L) (I : Sector) (f : ∀ i, X i) :
    W.Typed I (fun i _ => f i) :=
  local_atom.mp (local_const ..)

theorem Typed.of_factors (hx : W.Typed I x)
    (h : ∀ᶠ i in u, ∀ w v, x i w = x i v → y i w = y i v) :
    W.Typed I y :=
  ⟨hx.1.of_factors h, hx.2.mono fun _ hc =>
    (hc.and h).mono fun _ hi _ _ r => hi.2 _ _ (hi.1 r)⟩

theorem Typed.congr (hx : W.Typed I x) (h : ∀ᶠ i in u, x i = x' i) :
    W.Typed I x' :=
  local_atom.mp ((local_atom.mpr hx).congr h)

theorem Typed.map (hx : W.Typed I x) (f : ∀ i, X i → Y i) :
    W.Typed I (fun i w => f i (x i w)) :=
  (local_atom.mpr hx).typed (.of_forall fun _ => Env.typed_atom)

theorem Typed.pair (hx : W.Typed I x) (hy : W.Typed I y) :
    W.Typed I (fun i w => (x i w, y i w)) :=
  ⟨hx.1.pair hy.1, (hx.2.and hy.2).mono fun _ hc =>
    (hc.1.and hc.2).mono fun _ h _ _ r => Prod.ext (h.1 r) (h.2 r)⟩

theorem Typed.map₂ (hx : W.Typed I x) (hy : W.Typed I y)
    (f : ∀ i, X i → Y i → Z i) :
    W.Typed I (fun i w => f i (x i w) (y i w)) :=
  (hx.pair hy).map fun i z => f i z.1 z.2

theorem typed_pi {κ : Type} [Finite κ] {X : κ → ι → Type}
    {x : W.Val (fun i => ∀ j, X j i)} :
    W.Typed I x ↔ ∀ j, W.Typed I (fun i w => x i w j) := by
  refine ⟨fun h j => h.map fun _ x => x j, ?_⟩
  intro h
  exact ⟨adm_pi.mpr fun j => (h j).1,
    (eventually_all.mpr fun j => (h j).2).mono fun _ hc =>
      (eventually_all.mpr hc).mono fun _ hi _ _ r => funext fun j => hi j r⟩

@[simp] theorem typed_zero [∀ i, Zero (X i)] : W.Typed I (0 : W.Val X) :=
  W.typed_const _ (fun _ => 0)

theorem Typed.neg [∀ i, Neg (X i)] (hx : W.Typed I x) : W.Typed I (-x) :=
  hx.map fun _ a => -a

theorem Typed.add [∀ i, Add (X i)] (hx : W.Typed I x) (hx' : W.Typed I x') :
    W.Typed I (x + x') :=
  hx.map₂ hx' fun _ a b => a + b

theorem Typed.sub [∀ i, Sub (X i)] (hx : W.Typed I x) (hx' : W.Typed I x') :
    W.Typed I (x - x') :=
  hx.map₂ hx' fun _ a b => a - b

theorem Typed.mul [∀ i, Mul (X i)] (hx : W.Typed I x) (hx' : W.Typed I x') :
    W.Typed I (x * x') :=
  hx.map₂ hx' fun _ a b => a * b

theorem typed_sum {κ : Type*} [∀ i, AddCommMonoid (X i)]
    {x : κ → W.Val X} {d : Finset κ}
    (h : ∀ j ∈ d, W.Typed I (x j)) :
    W.Typed I (∑ j ∈ d, x j) := by
  classical
  induction d using Finset.induction with
  | empty => simp
  | @insert j d hj ih =>
    rw [Finset.sum_insert hj]
    exact (h j (by simp)).add (ih fun k hk => h k (by simp [hk]))

theorem shiftSeq_local :
    (W.shiftSeq s).Local A x ↔ W.Local A x := Iff.rfl

@[simp] theorem shiftSeq_zero (W : World L) : W.shiftSeq 0 = W := by simp [shiftSeq]
@[simp] theorem shift_zero (W : World L) : W.shift 0 = W := W.shiftSeq_zero

theorem shiftSeq_shiftSeq (W : World L) (s t : ι → Plane) :
    (W.shiftSeq s).shiftSeq t = W.shiftSeq (s+t) := by simp [shiftSeq, add_assoc]

theorem shift_shift (W : World L) (a b : Plane) :
    (W.shift a).shift b = W.shift (a+b) := shiftSeq_shiftSeq _ _ _

@[simp] theorem shiftSeq_typed : (W.shiftSeq s).Typed I x ↔ W.Typed I x := Iff.rfl
@[simp] theorem shift_typed : (W.shift a).Typed I x ↔ W.Typed I x := Iff.rfl

end World
end OAI.NumberTheory.Beal.ProbeCalculus.Internal
