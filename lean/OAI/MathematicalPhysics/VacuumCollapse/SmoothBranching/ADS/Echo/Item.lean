module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.Palette
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcBasic

/-!
# Item operations

Some arithmetic for items over a family, including phases and speeds.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Wave

/-- Arcs closed under module operations (to cover both Cart spaces and phase
and speed modules). -/
class ArcModule [Zoom] (A : Type) [AddCommGroup A] [Module K A] [Arcs A] : Prop where
  add {f g : K → A} : Arc f → Arc g → Arc (fun t => f t + g t)
  neg {f : K → A} : Arc f → Arc (fun t => -f t)
  smul {c : K → K} {f : K → A} : Arc c → Arc f → Arc (fun t => c t • f t)

instance (priority := 5) [Zoom] {A : Type} [AddCommGroup A] [Module K A]
    [Prices A] [Arcs A] [Cart A] : ArcModule A where
  add := Arc.add
  neg := Arc.neg
  smul := Arc.smul

variable [Request] [Design] [Block] [Loom]

instance : ArcModule Phase where
  add hf hg i := (hf i).add (hg i)
  neg hf i := (hf i).neg
  smul hc hf i := hc.smul (hf i)

instance : ArcModule Speed where
  add hf hg := ⟨hf.1.add hg.1, hf.2.1.add hg.2.1, ArcModule.add hf.2.2 hg.2.2⟩
  neg hf := ⟨hf.1.neg, hf.2.1.neg, ArcModule.neg hf.2.2⟩
  smul hc hf := ⟨hc.smul hf.1, hc.smul hf.2.1, ArcModule.smul hc hf.2.2⟩

namespace Family.Item

variable {X R : Type} [Reps X R] {F : Family X} {w v : ℝ}

section

variable {A S : Type} [Prices A] [Arcs A] [Reps A S] {f g : X → A}

theorem const {a : A} (ha : Price w a) : F.Item w (fun _ => a) where
  price _ _ := ha
  lifts := .const _
  arc _ := .const _

theorem zero [AddCommGroup A] [PriceGroup A] : F.Item w (fun _ => (0 : A)) :=
  const .zero

theorem one [One A] [PriceOne A] : F.Item 0 (fun _ => (1 : A)) :=
  const .one

theorem congr (h : F.Item w f) (hv : F.Valid) (e : Set.EqOn f g F.dom) :
    F.Item w g where
  price _ hx := e hx ▸ h.price _ hx
  lifts := h.lifts.congr e
  arc hm := (h.arc hm).congr fun _ ht => e (hv.mapsTo hm ht)

section

variable [AddCommGroup A] [Module K A] [ArcModule A]

theorem smul [PriceSMul K A] [SMul ℝ S] [RepsSMul K ℝ A S] {c : X → K}
    (hc : F.Item v c) (h : F.Item w f) : F.Item (v+w) (fun x => c x • f x) where
  price x hx := (hc.price x hx).smul (h.price x hx)
  lifts := hc.lifts.smul h.lifts
  arc hm := ArcModule.smul (hc.arc hm) (h.arc hm)

variable [PriceGroup A] [AddCommGroup S] [RepsGroup A S]

theorem add (h : F.Item w f) (j : F.Item w g) : F.Item w (fun x => f x + g x) where
  price x hx := (h.price x hx).add (j.price x hx)
  lifts := h.lifts.add j.lifts
  arc hm := ArcModule.add (h.arc hm) (j.arc hm)

theorem neg (h : F.Item w f) : F.Item w (fun x => -f x) where
  price x hx := (h.price x hx).neg
  lifts := h.lifts.neg
  arc hm := ArcModule.neg (h.arc hm)

theorem sub (h : F.Item w f) (j : F.Item w g) : F.Item w (fun x => f x - g x) := by
  simpa only [sub_eq_add_neg] using h.add j.neg

theorem sum {ι : Type*} {u : ι → X → A} {s : Finset ι}
    (h : ∀ i ∈ s, F.Item w (u i)) : F.Item w (fun x => ∑ i ∈ s, u i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

end

theorem mul [Ring A] [Module K A] [IsScalarTower K A A] [SMulCommClass K A A]
    [Cart A] [PriceMul A] [Mul S] [RepsMul A S]
    (h : F.Item w f) (j : F.Item v g) : F.Item (w+v) (fun x => f x * g x) where
  price x hx := (h.price x hx).mul (j.price x hx)
  lifts := h.lifts.mul j.lifts
  arc hm := (h.arc hm).mul (j.arc hm)

variable {B T : Type} [Prices B] [Arcs B] [Reps B T] {b : X → B} {p : X → A × B}

theorem pair (h : F.Item w f) (j : F.Item w b) : F.Item w (fun x => (f x, b x)) where
  price x hx := ⟨h.price x hx, j.price x hx⟩
  lifts := h.lifts.pair j.lifts
  arc hm := ⟨h.arc hm, j.arc hm⟩

theorem fst (h : F.Item w p) : F.Item w (fun x => (p x).1) where
  price x hx := (h.price x hx).1
  lifts := h.lifts.fst
  arc hm := (h.arc hm).1

theorem snd (h : F.Item w p) : F.Item w (fun x => (p x).2) where
  price x hx := (h.price x hx).2
  lifts := h.lifts.snd
  arc hm := (h.arc hm).2

end

section

variable {ι : Type} {A S : ι → Type}
  [∀ i, Prices (A i)] [∀ i, Arcs (A i)] [∀ i, Reps (A i) (S i)] {f : X → ∀ i, A i}

theorem apply (h : F.Item w f) (i) : F.Item w (fun x => f x i) where
  price x hx := h.price x hx i
  lifts := h.lifts.apply i
  arc hm := h.arc hm i

theorem pi (h : ∀ i, F.Item w (fun x => f x i)) : F.Item w f where
  price x hx i := (h i).price x hx
  lifts := .pi fun i => (h i).lifts
  arc hm i := (h i).arc hm

end

section

variable {f : X → Phase} {σ : X → Speed}

theorem site (h : F.Item w f) (i : Site) : F.Item w (fun x => f x i) where
  price x hx := h.price x hx i
  lifts := (h.lifts.pair (.const i)).post Phase.lifts_eval
  arc hm := h.arc hm i

theorem triple (h : F.Item w σ) : F.Item w (fun x => Speed.triple (σ x)) where
  price x hx := h.price x hx
  lifts := h.lifts
  arc hm := h.arc hm

theorem of_triple (h : F.Item w (fun x => Speed.triple (σ x))) : F.Item w σ where
  price x hx := h.price x hx
  lifts := h.lifts
  arc hm := h.arc hm

theorem d0 (h : F.Item w σ) : F.Item w (fun x => (σ x).d0) := h.triple.fst

theorem Ω (h : F.Item w σ) : F.Item w (fun x => (σ x).Ω) := h.triple.snd.fst

theorem ν (h : F.Item w σ) : F.Item w (fun x => (σ x).ν) := h.triple.snd.snd

end

end Family.Item

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo
