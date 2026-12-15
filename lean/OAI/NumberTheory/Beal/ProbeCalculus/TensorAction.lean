module
public import OAI.NumberTheory.Beal.ProbeCalculus.Definitions
public import OAI.NumberTheory.Beal.ProbeCalculus.Validity
import all OAI.NumberTheory.Beal.ProbeCalculus.Definitions

/-!
# Tensor interface for the reading calculus

We allow *approximate* shears in raw probes, and assume the body can
always be made locally from taps.
-/

public section
noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.Cone Filter
attribute [local instance] Cone.costs

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}
variable {X Y Z : ι → Type}
variable {A : ∀ i, Env (X i)} {B : ∀ i, Env (Y i)} {C : ∀ i, Env (Z i)}
variable {I J K : Sector} {a b c : Plane} {s t : ι → Plane}
variable {x x' : W.Val X} {y : W.Val Y}

/-- Probe from raw body (assuming Valid). -/
def Probe.ofBody (L : Series u) (I : Sector) {X : ι → Type}
    [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
    (b : ∀ i, Body (L.lab i) (X i)) : Probe L I X :=
  Internal.Probe.ofBody L I b

/-- realizes the price increments of this reading, by adding this body
(no seed/subtraction). Uniformly, i.e. also in larger contexts. -/
def Read.Realizes [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
    (R : Read L A) (b : ∀ i, Body (L.lab i) (X i)) : Prop :=
  Internal.Read.Realizes R b

namespace Probe

variable [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
    {b : ∀ i, Body (L.lab i) (X i)}

theorem len_ofBody (I : Sector) (h : Valid L b) :
    (ofBody L I b).len = Asymptotic.mk u (fun i => (b i).cost (Env.atom I (X i))) :=
  Internal.Probe.len_ofBody I h

theorem res_ofBody (h : Valid L b) (hji : J ≤ I) :
    (ofBody L I b).res J = ofBody L J b :=
  Internal.Probe.res_ofBody h hji

theorem shiftSeq_ofBody (I : Sector) (h : Valid L b) (s : ι → Plane) :
    (ofBody L I b).shiftSeq s = ofBody L I (fun i => (b i).shift (s i)) :=
  Internal.Probe.shiftSeq_ofBody I h s

theorem ofBody_congr (I : Sector) (h : Valid L b)
    {c : ∀ i, Body (L.lab i) (X i)} (hbc : ∀ᶠ i in u, b i = c i) :
    ofBody L I b = ofBody L I c :=
  Internal.Probe.ofBody_congr I h hbc

theorem realizes_read_ofBody [∀ i, Finite (Y i)] [∀ i, Nonempty (Y i)]
    (h : Valid L b)
    {f : ∀ i, Y i → X i} (hf : ∀ᶠ i in u, (B i).Typed I (f i)) :
    ((ofBody L I b).read f : Read L B).Realizes (fun i => (b i).comap (f i)) :=
  Internal.Probe.realizes_read_ofBody h hf

end Probe

theorem Valid.shift [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
    {b : ∀ i, Body (L.lab i) (X i)} (h : Valid L b) (s : ι → Plane) :
    Valid L (fun i => (b i).shift (s i)) :=
  Internal.valid_shift h s

namespace Read

variable [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
    {R S : Read L A} {b c : ∀ i, Body (L.lab i) (X i)}

theorem realizes_bot : (⊥ : Read L A).Realizes (fun _ => 0) :=
  Internal.Read.realizes_bot

theorem realizes_tapSeq (s : ι → Plane) (f : ∀ i, X i → Y i) :
    (tapSeq s f : Read L A).Realizes (fun i => Body.tap (L.lab i) (s i) (f i)) :=
  Internal.Read.realizes_tapSeq s f

theorem realizes_tap (a : Plane) (f : ∀ i, X i → Y i) :
    (tap a f : Read L A).Realizes (fun i => Body.tap (L.lab i) a (f i)) :=
  realizes_tapSeq _ _

theorem Realizes.sup (h : R.Realizes b) (k : S.Realizes c) :
    (R ⊔ S).Realizes (fun i => b i + c i) :=
  Internal.Read.Realizes.sup h k

theorem realizes_finset_sup {κ : Type*} {d : Finset κ}
    {R : κ → Read L A} {b : κ → ∀ i, Body (L.lab i) (X i)}
    (h : ∀ j ∈ d, (R j).Realizes (b j)) :
    (d.sup R).Realizes (fun i => ∑ j ∈ d, b j i) :=
  Internal.Read.realizes_finset_sup h

theorem Realizes.cost (h : R.Realizes b) :
    R.cost = Asymptotic.mk u (fun i => (Body.tap (L.lab i) 0 id + b i).cost (A i)) :=
  Internal.Read.Realizes.cost h

theorem Realizes.comap [∀ i, Finite (Y i)] [∀ i, Nonempty (Y i)]
    (h : R.Realizes b) {f : ∀ i, Y i → X i}
    (hf : ∀ᶠ i in u, (B i).Local (A i) (f i)) :
    (R.comap f : Read L B).Realizes (fun i => (b i).comap (f i)) :=
  Internal.Read.Realizes.comap h hf

theorem Realizes.add_tap_zero (h : R.Realizes b) (f : ∀ i, X i → Y i) :
    R.Realizes (fun i => Body.tap (L.lab i) 0 (f i) + b i) :=
  Internal.Read.Realizes.add_tap_zero h f

theorem Realizes.congr (h : R.Realizes b) (hbc : ∀ᶠ i in u, b i = c i) :
    R.Realizes c :=
  Internal.Read.Realizes.congr h hbc

theorem Realizes.of_frame (h : R.Realizes b)
    (he : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in u,
      (b i).FrameLE (c i) ε ∧ (c i).FrameLE (b i) ε) :
    R.Realizes c :=
  Internal.Read.Realizes.of_frame h he

theorem Realizes.ub (h : R.Realizes b) (k : S.Realizes c) {d : ι → ℝ}
    (he : ∀ᶠ i in u, (b i).FrameLE (c i) (d i)) :
    R.UB S (Asymptotic.mk u d) :=
  Internal.Read.Realizes.ub h k he

theorem Realizes.le (h : R.Realizes b) (k : S.Realizes c)
    (he : ∀ᶠ i in u, b i ≤ c i) : R ≤ S :=
  Internal.Read.Realizes.le h k he

theorem le_sup_of_slide {Rm : Read L A} {bm : ∀ i, Body (L.lab i) (X i)}
    (h : R.Realizes b) (k : S.Realizes c) (hm : Rm.Realizes bm)
    (he : ∀ᶠ i in u, ∃ t ∈ Set.Icc (0:ℝ) 1, Body.Slide t (b i) (c i) (bm i)) :
    Rm ≤ R ⊔ S :=
  Internal.Read.le_sup_of_slide h k hm he

end Read

end OAI.NumberTheory.Beal.ProbeCalculus
