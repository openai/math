module

public import OAI.NumberTheory.Beal.ProbeCalculus.ReadingLaws

public section
noncomputable section

namespace OAI.NumberTheory.Beal.ProbeCalculus
open Cone Filter

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}
variable {X Y Z : ι → Type}
variable [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
variable [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]
variable [∀ i, Finite (Z i)] [∀ i, AddCommGroup (Z i)]
variable {I : Sector} {a : Plane}
variable {P P' : Probe L I X} {Q : Probe L I Y}
variable {x : W.Val X} {y : W.Val Y} {f : ∀ i, X i →+ Y i}

lemma World.Has.post_tapSeq {s} (hx : W.Has (Probe.tapSeq s : Probe L I X) x)
    (g : ∀ i, X i → Y i) :
    W.Has (Probe.tapSeq s : Probe L I Y) (fun i ω => g i (x i ω)) := by
  rw [World.has_tapSeq] at hx ⊢
  exact ⟨hx.1.map _, hx.2.map _⟩

lemma World.Has.post_tap (hx : W.Has (Probe.tap a : Probe L I X) x)
    (g : ∀ i, X i → Y i) :
    W.Has (Probe.tap a : Probe L I Y) (fun i ω => g i (x i ω)) :=
  hx.post_tapSeq g

/-- Quotient probe; intended for surjective `f`. -/
def Probe.push (P : Probe L I X) (f : ∀ i, X i →+ Y i) : Probe L I Y :=
  (Probe.tapSeq (fun i => up (P.exists_le_tapSeq.choose i))).transfer f P

lemma World.Has.post_push (hx : W.Has P x) (f : ∀ i, X i →+ Y i) :
    W.Has (P.push f) (fun i ω => f i (x i ω)) := by
  rw [Probe.push, World.has_transfer]
  exact ⟨x,hx, by simp only [sub_self]; exact World.has_zero⟩

lemma World.has_push (hf : ∀ i, Function.Surjective (f i)) :
    W.Has (P.push f) y ↔ ∃ x, W.Has P x ∧ (fun i ω => f i (x i ω)) = y := by
  refine ⟨?_, by rintro ⟨x,hx,rfl⟩; exact hx.post_push f⟩
  rw [Probe.push, World.has_transfer]
  rintro ⟨x,hx,ht⟩
  refine ⟨_, ((ht.post_tapSeq (fun i => Function.surjInv (hf i))).mono
    P.exists_le_tapSeq.choose_spec).add hx, ?_⟩
  funext i ω
  simp [Function.surjInv_eq]

namespace Probe

lemma le_push_iff (hf : ∀ i, Function.Surjective (f i)) :
    Q ≤ P.push f ↔ ∀ (W : World L) (x : W.Val X), W.Has P x → W.Has Q (fun i ω => f i (x i ω)) := by
  refine ⟨fun h W x hx => (hx.post_push f).mono h, fun h => le_iff.mpr fun W y hy => ?_⟩
  obtain ⟨x,hx,rfl⟩ := (World.has_push hf).mp hy
  exact h W x hx

lemma pull_le_iff_le_push (hf : ∀ i, Function.Surjective (f i)) (hp : tap a ≤ P) :
    Q.pull a f ≤ P ↔ Q ≤ P.push f := by
  rw [le_push_iff hf, le_iff]
  exact ⟨fun h W x hx => (World.has_pull.mp (h W x hx)).2,
    fun h W x hx => World.has_pull.mpr ⟨hx.mono hp, h W x hx⟩⟩

lemma tap_le_push (hf : ∀ i, Function.Surjective (f i)) (hp : tap a ≤ P) :
    tap a ≤ P.push f := by
  rw [← pull_le_iff_le_push hf hp, pull_tap]
  exact hp

lemma pull_push_le (hf : ∀ i, Function.Surjective (f i)) (hp : tap a ≤ P) :
    (P.push f).pull a f ≤ P :=
  (pull_le_iff_le_push hf hp).mpr le_rfl

lemma push_mono (hf : ∀ i, Function.Surjective (f i)) (h : P ≤ P') :
    P.push f ≤ P'.push f :=
  (le_push_iff hf).mpr fun _ _ hx => (hx.mono h).post_push f

lemma push_pull (hf : ∀ i, Function.Surjective (f i)) (hq : tap a ≤ Q) :
    (Q.pull a f).push f = Q := by
  refine le_antisymm (le_iff.mpr fun W y hy => ?_)
    ((pull_le_iff_le_push hf (tap_le_pull ..)).mp le_rfl)
  let x : W.Val X := fun i ω => Function.surjInv (hf i) (y i ω)
  have e : (fun i ω => f i (x i ω)) = y := by funext i ω; exact Function.surjInv_eq _ _
  rw [World.has_push hf]
  refine ⟨x, World.has_pull.mpr ⟨(hy.mono hq).post_tap _, by rwa [e]⟩, e⟩

lemma pull_push_exact (g : ∀ i, Z i →+ X i)
    (hf : ∀ i, Function.Surjective (f i)) (h : ∀ i, Function.Exact (g i) (f i))
    (hp : tap a ≤ P) :
    (P.push f).pull a f = P.transfer g (tap a) := by
  apply le_antisymm <;> refine le_iff.mpr ?_ <;> intro W x <;>
    rw [World.has_transfer, World.has_pull, World.has_push hf]
  · rintro ⟨z,hz,hx⟩
    refine ⟨?_, _, hx, ?_⟩
    · apply ((hx.mono hp).add (hz.post_tap (fun i => g i))).congr
      exact Eventually.of_forall fun i => funext fun _ => sub_add_cancel ..
    · funext i ω
      rw [map_sub, (h i _).mpr ⟨_, rfl⟩, sub_zero]
  · rintro ⟨hx,b,hb,hbe⟩
    refine ⟨_, (hx.sub (hb.mono hp)).post_tap (fun i => Function.invFun (g i)), ?_⟩
    apply hb.congr
    refine Eventually.of_forall fun i => funext fun ω => ?_
    have hr : x i ω - b i ω ∈ Set.range (g i) :=
      (h i _).mp (by rw [map_sub, sub_eq_zero]; exact congrFun (congrFun hbe.symm i) ω)
    rw [Pi.sub_apply, Pi.sub_apply, Function.invFun_eq hr, sub_sub_cancel]

lemma cap_push (g : ∀ i, Z i →+ X i)
    (hf : ∀ i, Function.Surjective (f i)) (h : ∀ i, Function.Exact (g i) (f i))
    (hp : tap a ≤ P) :
    (P.push f).cap a = P.cap a - (P.pull a g).cap a := by
  rw [← cap_pull_of_surjective _ _ (tap_le_push hf hp) (Eventually.of_forall hf),
    pull_push_exact g hf h hp,
    cap, len_transfer _ _ le_rfl, defect_tap_right (tap_le_pull ..), sub_right_comm]
  rfl

lemma push_eq_of_exact (g : ∀ i, Z i →+ X i)
    (hf : ∀ i, Function.Surjective (f i)) (h : ∀ i, Function.Exact (g i) (f i))
    (hp : tap a ≤ P) (hq : Q.pull a f ≤ P)
    (hc : P.cap a = Q.cap a + (P.pull a g).cap a) :
    P.push f = Q := by
  have : (P.push f).cap a = Q.cap a := by rw [cap_push g hf h hp, hc, add_sub_cancel_right]
  exact (eq_of_len ((pull_le_iff_le_push hf hp).mp hq) (sub_left_inj.mp this.symm)).symm

end Probe
end OAI.NumberTheory.Beal.ProbeCalculus
