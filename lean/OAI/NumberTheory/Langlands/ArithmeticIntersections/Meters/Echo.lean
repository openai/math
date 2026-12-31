module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Epoch.Cloth

/-!
# Repeating blocks

Slot compatibility as identities of clips at fixed epoch.
Half-factorization with possibly a zero-rate remainder, to build
the square-root chain for Gaussianity.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

variable {rawFog : UFrame ℕ} [RawFree rawFog]


open Measurements
open Filter
open scoped SG
open Cuts

namespace Epoch

variable {p : ℕ} [Fact p.Prime] {N : Type} {r : Epoch p N}
variable {X Y : ℕ → Type} [∀ s, Finite (X s)] [∀ s, Finite (Y s)]
variable {m : ℕ → ℝ}

section

variable (I : Type) [Finite I]

def echo (x : r.Clip X) : r.Clip (fun s => I → X s) :=
  family fun _ => x

lemma pull_echo (x : r.Clip X) (s) {L : Type} [Finite L] (f : L → I → X s) :
    (echo I x s).pull f = ⨆ i, (x s).pull (fun w => f w i) := by
  simp only [echo, family, crowd, State.pull_iSup, ← State.pull_comp]; rfl

lemma Tame.echo [∀ s, Nonempty (X s)] {x : r.Clip X} (h : r.Tame m x) :
    r.Tame m (echo I x) :=
  .pi (fun _ => h)

lemma Curve.echo [∀ s, Nonempty (X s)] {x y : r.Clip X} {v}
    (h : r.Curve m x y v) :
    r.Curve m (echo I x) (echo I y) (Nat.card I * v) := by
  let := Fintype.ofFinite I
  rw [Nat.card_eq_fintype_card, ← nsmul_eq_mul, ← Finset.card_univ,
    ← Finset.sum_const]
  exact .pi (fun _ => h)


lemma echo_heat (t : ℝ) :
    echo I (r.heat t : r.Clip X) = r.heat t := by
  funext s
  simp only [echo, family, crowd, heat, fire, State.pull_sup, Scene.pull_record,
    id_eq, iSup_sup_eq, ← Scene.record_pi_id]

/-- Gate identity under slots. -/
lemma echo_pull (x : r.Clip X) {J : Type} [Finite J] (f : ∀ s, Y s ≃ X s)
    (g : ∀ s, (J → Y s) ≃ (I → X s)) (e : I ≃ J)
    (h : ∀ s w i, g s w i = f s (w (e i))) :
    pull g (echo I x) = echo J (pull f x) := by
  funext s; rw [pull, pull_echo]
  simp only [echo, family, crowd, pull, ← State.pull_comp]
  conv_rhs => rw [← Equiv.iSup_comp e]
  simp only [h]; rfl

/-- Product identity under slots. -/
lemma echo_prod (x : r.Clip X) (y : r.Clip Y)
    (g : ∀ s, ((I → X s) × (I → Y s)) ≃ (I → X s × Y s))
    (h : ∀ s w i, g s w i = (w.1 i, w.2 i)) :
    pull g (echo I (bothClip x y)) = bothClip (echo I x) (echo I y) := by
  funext s
  rw [pull, pull_echo I (bothClip x y) s (g s), bothClip, bothClip]
  simp only [h, twin, State.pull_sup, ← State.pull_comp, pull_echo, iSup_sup_eq]
  rfl


end

section
variable {I J K : Type} [Finite I] [Finite J] [Finite K]

lemma crowd_sum_pull {D : ProbeData} {W : Type} [Finite W] (x : State D W)
    (f : ((I → W) × (J → W)) → (K → W)) (e : (I ⊕ J) ≃ K)
    (hl : ∀ w i, f w (e (.inl i)) = w.1 i)
    (hr : ∀ w j, f w (e (.inr j)) = w.2 j) :
    (crowd (fun _ => x)).pull f = twin (crowd (fun _ => x)) (crowd (fun _ => x)) := by
  simp only [twin,crowd,State.pull_iSup,← State.pull_comp, Function.comp_def]
  conv_lhs => rw [← Equiv.iSup_comp e, iSup_sum]
  simp only [hl,hr]

lemma echo_sum_pull (x : r.Clip X)
    (f : ∀ s, ((I → X s) × (J → X s)) ≃ (K → X s)) (e : (I ⊕ J) ≃ K)
    (hl : ∀ s w i, f s w (e (.inl i)) = w.1 i)
    (hr : ∀ s w j, f s w (e (.inr j)) = w.2 j) :
    pull f (echo K x) = bothClip (echo I x) (echo J x) :=
  funext fun s => crowd_sum_pull _ _ _ (hl s) (hr s)

end


variable {D : Type} [Finite D]

/-- Split the copies in each drawer into two belts; contravariant
action of an actual gate. The same gate works on every choice of clips. -/
lemma belt_sum (A B C : Belt D) (W : Lab finiteKit)
    (e : ∀ s d, (A.index s d ⊕ B.index s d) ≃ C.index s d) :
    ∃ g : GA (A.register W ⋄₉ B.register W) (C.register W),
      ∀ x : D → r.Clip (fun _ => W),
        ∀ᶠ s in haze.f, (belt C W x s).pull (g.rep s) = bothClip (belt A W x) (belt B W x) s := by
  let p : Shelf.Plot (A.register W ⋄₉ B.register W)
      (fun s d => A.Word W s d × B.Word W s d) :=
    (A.plot W).prod (B.plot W)
  let f (s d) : (A.Word W s d × B.Word W s d) ≃ C.Word W s d :=
    (Equiv.sumArrowEquivProdArrow _ _ _).symm.trans ((e s d).arrowCongr (.refl _))
  refine ⟨p.gate (C.plot W) f, fun x => ?_⟩
  suffices eq : pull (p.wire (C.plot W) f) (belt C W x) =
      bothClip (belt A W x) (belt B W x) by
    filter_upwards [(p.mark (C.plot W) f).ae] with s k
    rw [funext k]
    exact congrFun eq s
  change pull _ (r.weave (C.plot W) _) =
    bothClip (r.weave (A.plot W) _) (r.weave (B.plot W) _)
  rw [weave_gate p (C.plot W), ← weave_prod]
  apply congrArg (r.weave p)
  funext d s
  exact crowd_sum_pull _ (f s d) (e s d)
    (by intros; simp [f]; rfl)
    (by intros; simp [f]; rfl)


/-- Two identical halves plus a zero-rate remainder. -/
lemma belt_half (A : Belt D) (W : Lab finiteKit) :
    ∃ B R : Belt D, (∀ d, (R.spool d).rate = 0) ∧
    ∃ g : GA ((B.register W ⋄₉ B.register W) ⋄₉ R.register W) (A.register W),
      ∀ x : D → r.Clip (fun _ => W),
        ∀ᶠ s in haze.f, (belt A W x s).pull (g.rep s) =
          bothClip (bothClip (belt B W x) (belt B W x)) (belt R W x) s := by
  choose b z hz h using fun d => (A.spool d).halve
  let B : Belt D := ⟨b⟩
  let R : Belt D := ⟨z⟩
  let BB : Belt D := ⟨fun d => (b d).sum (b d)⟩
  obtain ⟨g,hg⟩ := belt_sum (r := r) B B BB W (fun _ _ => .refl _)
  obtain ⟨f,hf⟩ := belt_sum (r := r) BB R A W (fun s d => (h d s).some.symm)
  refine ⟨B,R,hz,(g ⊗₉ GA.id _) ≫₉ f, fun x => ?_⟩
  filter_upwards [hf x, hg x,
    ((g.mark.tensor (Patchwork.Specs.mark_id (R.register W))).seq f.mark).ae] with s hf hg ae
  have eq : ((g ⊗₉ GA.id _) ≫₉ f).rep s =
      f.rep s ∘ fun w => (g.rep s w.1, w.2) := funext ae
  rw [eq, State.pull_comp, hf]
  simp only [bothClip]
  dsimp only [bothClip] at hg
  rw [← hg]
  simp only [twin,State.pull_sup,← State.pull_comp]
  rfl

end Epoch

namespace Cuts

/-- If label state has heat at least t, it can control a t-heated fresh spectator. -/
lemma emit_fire {p : ℕ} [Fact p.Prime] {N : Type}
    (c : LocalScene p N) (a : Apt N) {X Y : Type} [Finite X] [Finite Y]
    (g : X × Y ≃ X × Y) (hg : ∀ w, (g w).1 = w.1)
    (t : ℝ) {x : State c.D.data X} (hx : fire c a t ≤ x) :
    (twin x (fire c a t)).pull g = twin x (fire c a t) := by
  have he : twin x (fire (L := Y) c a t) = x.pull Prod.fst ⊔ fire c a t := by
    conv_lhs => rw [← sup_eq_left.mpr hx]
    rw [twin, State.pull_sup, sup_assoc]
    congr 1
    simp only [fire,State.pull_sup,Scene.pull_record]
    rw [sup_sup_sup_comm, ← Scene.record_prod, ← Scene.record_prod]; rfl
  rw [he, State.pull_sup, ← State.pull_comp, show Prod.fst ∘ g = Prod.fst from funext hg]
  simp only [fire,State.pull_sup,Scene.pull_record,id_eq]
  have h (z) : c.D.record z g = c.D.record z id :=
    c.D.record_eq _ (fun _ _ => g.injective.eq_iff)
  rw [h,h]

end Cuts

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
