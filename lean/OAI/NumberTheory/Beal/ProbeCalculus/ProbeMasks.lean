module
public import OAI.NumberTheory.Beal.ProbeCalculus.ProbeFocus

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Beal.ProbeCalculus.Internal
open OAI.NumberTheory.Beal.Cone Filter
open scoped Classical
set_option autoImplicit false

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}
variable {X Y Z : ι → Type}
variable {A : ∀ i, Env (X i)} {B : ∀ i, Env (Y i)}
variable {C : ι → Type} [∀ i, Finite (C i)] [∀ i, Nonempty (C i)]
variable {I J K : Sector} {a b c : Plane} {s t : ι → Plane}
variable {x x' : W.Val X} {y : W.Val Y}
variable [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
variable [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]

variable [Costs]

namespace World
open Probe

theorem Has.mask_map
    (hx : W.Has (Probe.mask J a b : Probe L I X) x)
    (h : J ≤ I) (f : ∀ i, X i →+ Y i) :
    W.Has (Probe.mask J a b : Probe L I Y) (fun i w => f i (x i w)) := by
  -- Check on pieces that asking for the image adds nothing.
  have e : (mask J a b : Probe L I X).ask (mask J a b : Probe L I Y) f = mask J a b := by
    apply eq_of_res h
    · rw [res_ask _ _ _ h, res_mask _ _ h, res_mask _ _ h]
      exact pull_tap ..
    · intro K k ha
      rw [res_ask _ _ _ k, res_mask_apart _ _ h k ha, res_mask_apart _ _ h k ha]
      exact pull_tap ..
  exact ((has_ask le_rfl).mp (e.symm ▸ hx)).2

theorem has_mask_of_injective (h : J ≤ I) (f : ∀ i, X i →+ Y i)
    (hf : ∀ᶠ i in u, Function.Injective (f i))
    (hx : W.Has (Probe.mask J a b : Probe L I Y) (fun i w => f i (x i w))) :
    W.Has (Probe.mask J a b : Probe L I X) x := by
  have ht : W.Typed I x := hx.typed.of_factors (hf.mono fun _ hi _ _ e => hi e)
  obtain ⟨P,hp⟩ : ∃ P : Probe L I X, W.Has P x := by
    obtain ⟨_,ha⟩ := ht.1.exists_at
    exact ⟨_,has_tapSeq.mpr ⟨ht,ha⟩⟩
  -- Now test by asking for P and also for the masked image.
  have key {K} (Q : Probe L K X) (c : Plane) :
      tap c ≤ Q.ask (tap c : Probe L K Y) f := by
    intro W z hz
    obtain ⟨hq,hc⟩ := (has_ask le_rfl).mp hz
    exact has_tap.mpr ⟨hq.typed, (has_tap.mp hc).2.of_factors (hf.mono fun _ hi _ _ e => hi e)⟩
  have le : mask J a b ≤ P.ask (mask J a b : Probe L I Y) f := by
    apply le_of_res h
    · rw [res_ask _ _ _ h, res_mask _ _ h, res_mask _ _ h]
      exact key _ _
    · intro K k ha
      rw [res_ask _ _ _ k, res_mask_apart _ _ h k ha, res_mask_apart _ _ h k ha]
      exact key _ _
  exact le _ _ ((has_ask le_rfl).mpr ⟨hp,hx⟩)

theorem has_mask_pi {κ : Type} [Finite κ] {X : κ → ι → Type}
    [∀ j i, Finite (X j i)] [∀ j i, AddCommGroup (X j i)]
    (h : J ≤ I) (x : W.Val (fun i => ∀ j, X j i)) :
    W.Has (Probe.mask J a b : Probe L I _) x ↔
      ∀ j, W.Has (Probe.mask J a b : Probe L I (X j)) (fun i w => x i w j) := by
  constructor
  · exact fun hx j => hx.mask_map h (fun _ => Pi.evalAddMonoidHom _ j)
  · intro hx
    let := Fintype.ofFinite κ
    have e : x = ∑ j, (fun i w => Pi.single j (x i w j)) := by
      funext i w
      rw [Finset.sum_apply, Finset.sum_apply, Finset.univ_sum_single]
    rw [e]
    exact has_sum fun j _ => (hx j).mask_map h (fun i => AddMonoidHom.single (X · i) j)

theorem split (h : I.Split J K) (hx : W.Has (Probe.tap a : Probe L I X) x)
    (b : Plane) :
    ∃ y z, W.Has (Probe.tap a : Probe L J X) y ∧
      W.Has (Probe.tap a : Probe L K X) z ∧ W.At b (x - (y + z)) := by
  -- A probe asking for witnesses lies below the given tap on both halves.
  have le : (tap a : Probe L J X).patch
      ((tap a : Probe L K X).patch (tap b : Probe L I X)) ≤ tap a := by
    rw [le_split h, res_patch _ _ h.left_le, res_patch_bisect _ _ h.bisect,
      res_patch _ _ h.right_le, res_tap a h.left_le, res_tap a h.right_le]
    exact ⟨inf_le_left,inf_le_left⟩
  obtain ⟨y,hy,hxy⟩ := (has_patch h.left_le).mp (hx.mono le)
  obtain ⟨z,hz,ha⟩ := (has_patch h.right_le).mp hxy
  exact ⟨y,z,hy,hz, by rw [← sub_sub]; exact (has_tap.mp ha).2⟩

/-- High-enough fragment on any subsector, given a floor. -/
theorem fragment (h : J ≤ I) (hx : W.Has (Probe.tap a : Probe L I X) x)
    (b : Plane) :
    ∃ y, W.Has (Probe.tap a : Probe L J X) y ∧
      W.Has (Probe.mask J a b : Probe L I X) (x-y) := by
  rw [← has_patch h]
  apply hx.mono
  apply le_of_res h
  · rw [res_patch _ _ h, res_tap _ h]
    exact inf_le_left
  · intro K k ha
    refine (res_mono k (patch_le _ _ h)).trans ?_
    rw [res_mask_apart _ _ h k ha, res_tap _ k]

theorem has_focus_iff {P : Probe L J X} (h : J ≤ I)
    (hp : P ≤ Probe.tap b) (ht : W.Typed J x')
    (hd : W.Has (Probe.mask J a b : Probe L I X) (x-x')) :
    W.Has (P.focus I a) x ↔ W.Has P x' := by
  have hf := hd.mono (focus_mono h hp)
  have e : W.Has P x' ↔ W.Has (P.focus I a) x' := by
    simpa only [res_focus _ _ h, and_iff_right ht] using
      (has_res (x := x') (P := P.focus I a) h)
  rw [e]
  exact ⟨fun hx => by simpa using hx.sub hf, fun hx => by simpa using hf.add hx⟩

end World
end OAI.NumberTheory.Beal.ProbeCalculus.Internal
