module

public import OAI.Geometry.PlaneColoring.Pipes.Basic
public import OAI.Geometry.PlaneColoring.Cover.AdjacentReadings
public import OAI.Geometry.PlaneColoring.Cover.SeamPinning
import OAI.Geometry.PlaneColoring.Pipes.Interpolation.CutSystem

/-!
# Simultaneous angular interpolation

Samples exist without any parity or recurrence hypothesis. Each of the
two sides at a given phase gets an infinitesimal satisfying all dense
open constraints; the infinitesimals have been chosen to guarantee
enough jumps by a general open-set lemma. Apply this lemma to the words
of color sets read at finitely many positions, including all integer
shifts of the angle.
-/

open Set Filter _root_.Topology Relation

namespace OAI.Geometry.PlaneColoring.Pipes
namespace Interpolation

/-- Cut property implies matching paths for finite alphabets. -/
lemma reach {s : System} (hc : Cut s) {α : Type} [Finite α] (w : ℝ → Bool → α)
    (openTest : ∀ T : Set α, ∃ u : Set ℝ, IsOpen u ∧
      ∀ t b, Mark s u t b ↔ w t b ∈ T)
    {a b : ℝ} (ab : a < b) :
    TransGen (fun t z => t < z ∧ w t true = w z false) a b := by
  let step (t z : ℝ) := t < z ∧ w t true = w z false
  let T : Set α := {i | ∃ t < b, ReflTransGen step a t ∧ w t true = i}
  suffices w b false ∈ T by
    obtain ⟨t,tb,r,e⟩ := this
    exact TransGen.tail' r ⟨tb,e⟩
  -- Take a reachable time for each reachable word.
  have : Nonempty T := ⟨w a true,a,ab,.refl,rfl⟩
  choose t ht using fun i : T => i.property

  obtain ⟨i,last⟩ := Finite.exists_max t
  have mi : w (t i) true ∈ T := by rw [(ht i).2.2]; exact i.property
  by_contra mb
  -- Get a jump out of T, later than all these times.
  obtain ⟨u,hu,h⟩ := openTest T
  obtain ⟨x,⟨lo,hi⟩,l,n⟩ := hc u hu (t i) b (ht i).1 ((h ..).mpr mi) (mt (h ..).mp mb)
  let j : T := ⟨w x false,(h ..).mp l⟩
  have r : ReflTransGen step a x :=
    (ht j).2.1.tail ⟨(last j).trans_lt lo,(ht j).2.2⟩
  exact n ((h ..).mpr ⟨x,hi,r,rfl⟩)

/-- It suffices that words are the locally constant values sampled
using the cut system. -/
lemma has_test {s : System} {α : Type} (w : ℝ → Bool → α) (W : ℝ → α)
    (h : ∀ t : ℝ, ∀ b, ∀ᶠ e in ((s t b).1 : Filter ℝ),
      ∀ᶠ z in 𝓝 (Fan.shift t b e), W z = w t b)
    (T : Set α) :
    ∃ u : Set ℝ, IsOpen u ∧ ∀ t b, Mark s u t b ↔ w t b ∈ T := by
  refine ⟨interior (W ⁻¹' T),isOpen_interior,fun t b => ⟨fun m => ?_,fun hw => ?_⟩⟩
  · obtain ⟨e,he,hm⟩ := ((h t b).and m).exists
    rw [← he.self_of_nhds]
    show _ ∈ W ⁻¹' T; exact interior_subset hm
  · exact (h t b).mono fun _ he => mem_interior_iff_mem_nhds.mpr
      (he.mono fun _ eq => show W _ ∈ T from eq.symm ▸ hw)

lemma phase_congr {a b : ℝ} (h : (a : Ang) = b) : (a : Phase) = b := by
  rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff] at h ⊢
  obtain ⟨k,h⟩ := h
  exact ⟨k*6, by simpa using h⟩

lemma phase_add (a : ℝ) (k : ℤ) : (↑(a + k) : Phase) = a := by
  rw [AddCircle.coe_add, add_eq_left, AddCircle.coe_eq_zero_iff]
  exact ⟨k,by simp⟩

lemma slot_mod (k : ℤ) : (↑(k % 6) : Ang) = k := by
  have h : (↑(k % 6) : ℝ) - k = -(k/6 : ℤ) * (6 : ℝ) := by
    exact_mod_cast show (k % 6) - k = -(k/6) * 6 by omega
  rw [← coe_intCast, ← coe_intCast, ← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
  exact ⟨-(k/6),by simpa using h.symm⟩

lemma synchronized (H : Cover) (s : System) :
    ∃ l : ℂ → Ang → Bool → Palette,
      ∀ x (t : ℝ) (k : ℤ) (b : Bool), ∀ᶠ e in ((s t b).1 : Filter ℝ),
        H.Reading x (Fan.shift (t+k) b e) (l x ((t:Ang)+k) b) := by
  have slot (x : ℂ) (a : Ang) (b : Bool) :
      ∃ p, ∀ t : ℝ, (t : Ang) = a → ∀ᶠ e in ((s t b).1 : Filter ℝ),
        H.Reading x (Fan.shift t b e) p := by
    induction a using QuotientAddGroup.induction_on with | _ z =>
      obtain ⟨p,hp⟩ := (s z b).2.reading H x z b
      refine ⟨p, fun t e => ?_⟩
      rw [phase_congr e]
      exact hp.mono fun _ h =>
        h.congr_ray (Fan.ray_shift_congr (ray_eq_ray_iff_coe.mpr e) ..)
  choose l hl using slot
  refine ⟨l, fun x t k b => ?_⟩
  rw [← phase_add t k]
  exact hl x _ b _ (by rw [AddCircle.coe_add,coe_intCast])

end Interpolation

open Interpolation

public theorem exists_sample (H : Cover) : Nonempty (Sample H) := by
  obtain ⟨s,hc⟩ := exists_cut
  obtain ⟨l,hl⟩ := synchronized H s
  refine ⟨⟨l, ?_, ?_⟩⟩
  · intro a b X
    have h : ∀ᶠ e in ((s a b).1 : Filter ℝ), ∀ i ∈ X,
        H.Reading i.1 (Fan.shift (a+i.2) b e) (l i.1 ((a:Ang)+i.2) b) :=
      (eventually_all_finite X.finite_toSet).mpr (fun i _ => hl ..)
    exact (h.frequently.filter_mono (s a b).2.1).mono fun _ he x k => he (x,k)
  · intro X a b ab
    let Idx := ↥X × (Set.Ico 0 (6:ℤ))
    let w (t : ℝ) (b : Bool) (i : Idx) := l i.1 ((t:Ang)+(i.2.val:Ang)) b
    let W (t : ℝ) (i : Idx) := H.M (i.1 + ray (t+i.2.val))
    have path := reach hc w (has_test w W (by
      intro t b
      suffices ∀ᶠ e in ((s t b).1 : Filter ℝ), ∀ i,
          ∀ᶠ z in 𝓝 (Fan.shift t b e), W z i = w t b i by
        exact this.mono fun _ he => (eventually_all.mpr he).mono fun _ => funext
      rw [eventually_all]
      intro i
      refine (hl i.1 t i.2 b).mono fun e he => ?_
      rw [Fan.shift, add_right_comm] at he
      exact (continuous_id.add continuous_const).continuousAt.eventually he)) ab
    refine TransGen.mono ?_ _ _ path
    intro t u h
    refine ⟨h.1, fun x hx k => ?_⟩
    rw [← slot_mod k]
    exact congrFun h.2 ⟨⟨x,hx⟩,k%6,by omega,by omega⟩

public theorem exists_score (H : Cover) [H.Good] [H.HasParity] : Nonempty (Score H) :=
  (exists_sample H).elim fun s => ⟨⟨s, fun _ h => h.sectors⟩⟩

end OAI.Geometry.PlaneColoring.Pipes
