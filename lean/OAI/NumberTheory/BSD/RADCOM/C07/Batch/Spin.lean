module
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Tensor
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Basic
public import OAI.NumberTheory.BSD.RADCOM.C07.Batch.Probe
public import OAI.NumberTheory.BSD.RADCOM.C07.Batch.Gear
public import OAI.NumberTheory.BSD.RADCOM.C03.Core
public import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Extra
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.NeutralTensor

/-!
# Spinning spectators

In trial batches, one commuting gear per probe is carried on a tensor
of spectators, one per trial. We construct these bundle data and fix
the color convention: the spectator for each trial bears the color of
its vertical eye.

-/

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace OAI.NumberTheory.BSD.RADCOM.Trials

open Sheet

/-- Color-tag condition on a bundle: colors drawn from given axes. -/
abbrev Tint {C : Sheet} [C.Tensor] [C.Tag] (A : C.Ob) (s : Finset ℕ) :=
  A.Colors ((fun i : ℕ => (i:ℝ)) '' (s : Set ℕ))

namespace Tint
variable {C : Sheet} [C.Tensor] [C.Tag]
  {A B : C.Ob} {s u : Finset ℕ}

theorem mono (h : Tint A s) (hs : s ⊆ u) : Tint A u :=
  Ob.Colors.mono h (Set.image_mono hs)

theorem both (ha : Tint A s) (hb : Tint B u) : Tint (A*B) (s ∪ u) := by
  unfold Tint
  rw [Finset.coe_union, Set.image_union]
  exact ha.mul_union hb

theorem apart (ha : Tint A s) (hb : Tint B u) (hs : Disjoint s u) :
    A.Apart B :=
  Ob.Colors.apart ha hb (Set.disjoint_image_of_injective Nat.cast_injective
    (Finset.disjoint_coe.mpr hs))

end Tint

variable (W : Coh) [W.Core]

/-- Multiplier contribution of the spectator. -/
def spinRate (t : Draw) : ℝ := 1 / (16 * t.w.a * t.w.c)

theorem spinRate_pos (t : Draw) : 0 < spinRate t := by
  have := t.w.a_pos
  have := t.w.c_pos
  unfold spinRate
  positivity

structure Wheel (C : Sheet) where
  ob : C.Ob
  gear : Key → Gear C

instance (C : Sheet) : Inhabited (Wheel C) :=
  ⟨⟨0, fun _ => ⟨fun _ _ => (0 : C.Ob).id⟩⟩⟩

structure Spinning (t : Draw) (r : ℝ) (J : Finset Key) (z : Wheel W.C) : Prop where
  neutral : W.Neutral z.ob
  tint : Tint z.ob {t.y}
  rate : W.r z.ob = r
  on : ∀ i ∈ J, (z.gear i).On z.ob
  pair : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → (z.gear i).Comm (z.gear j)

def wheel (t : Draw) : Wheel W.C := Classical.epsilon (Spinning W t (spinRate t) Finset.univ)

open Classical in
def spin (D : Finset Draw) : W.C.Ob :=
  let f t := (wheel W t).ob
  if h : (D : Set Draw).Pairwise (fun t u => Commute (f t) (f u)) then
    D.noncommProd f h
  else 1

def spinGear (D : Finset Draw) (p : Probe) : Gear W.C :=
  ((wheel W p.t).gear p.key).after (spin W (D.erase p.t))

theorem exists_wheel [W.Scaled] (t : Draw) (r : ℝ) (hr : 0 < r) (J : Finset Key) :
    ∃ z, Spinning W t r J z := by
  induction J using Finset.induction generalizing r with
  | empty =>
    obtain ⟨A,B,f,ha,_,ra,_⟩ := Coh.Scaled.exists_scale (W := W) r hr
    refine ⟨⟨A.tag t.y, Wheel.gear default⟩, ?_, ?_, ?_, by simp, by simp⟩
    · exact ha.of_iso (Tag.enter_on ..) (Tag.enter_iso ..)
    · simp [Tint]
    · exact (W.r_iso (Tag.enter_on ..) (Tag.enter_iso ..)).symm.trans ra
  | @insert k J hk ih =>
    obtain ⟨z,h⟩ := ih (r/2) (by positivity)
    let I : W.C.Ob := 1
    let B := (I ⊞ I).tag t.y
    let g := (Gear.twoCopies I).conj (Tag.enter (I ⊞ I) (t.y : ℝ))
    have kg : g.On B := (Gear.twoCopies_on I).conj (Tag.enter_on ..) (Tag.enter_iso ..)
    let p (i : Key) := if i=k then g.before z.ob else (z.gear i).after B
    refine ⟨⟨z.ob * B, p⟩, h.neutral.mul ?_, ?_, ?_, ?_, ?_⟩
    · exact (W.neutral_one.plus W.neutral_one).of_iso (Tag.enter_on ..) (Tag.enter_iso ..)
    · exact Ob.Colors.mul h.tint (by simp [B])
    · have e : W.r (I ⊞ I) = W.r B := W.r_iso (Tag.enter_on (I ⊞ I) (t.y : ℝ)) (Tag.enter_iso ..)
      change W.r (z.ob * B) = r
      rw [W.r_mul, h.rate, ← e, W.r_plus, W.r_one]
      ring
    · intro i hi
      dsimp only [p]
      split
      · exact kg.before _
      · rename_i ne
        exact (h.on i ((Finset.mem_insert.mp hi).resolve_left ne)).after _
    · intro i hi j hj ne
      dsimp only [p]
      split <;> rename_i hi' <;> split <;> rename_i hj'
      · exact (ne (hi'.trans hj'.symm)).elim
      · exact ((h.on j ((Finset.mem_insert.mp hj).resolve_left hj')).comm kg).symm
      · exact (h.on i ((Finset.mem_insert.mp hi).resolve_left hi')).comm kg
      · have iJ := (Finset.mem_insert.mp hi).resolve_left hi'
        have jJ := (Finset.mem_insert.mp hj).resolve_left hj'
        exact (h.pair i iJ j jJ ne).after _ (h.on i iJ) (h.on j jJ)

variable [W.Scaled]

theorem spins (t : Draw) : Spinning W t (spinRate t) Finset.univ (wheel W t) :=
  Classical.epsilon_spec (exists_wheel W t _ (spinRate_pos t) _)

namespace Compatible

variable {D S : Finset Draw}

theorem wheel_pair (h : Compatible D) :
    (D : Set Draw).Pairwise (fun t u => Commute (wheel W t).ob (wheel W u).ob) := by
  intro t ht u hu ne
  exact ((spins W t).tint.apart (spins W u).tint
    (by simpa using mt (h.y_inj ht hu) ne)).commute

theorem spin_eq (h : Compatible D) :
    spin W D = D.noncommProd (fun t => (wheel W t).ob) (h.wheel_pair W) := by
  simp only [spin, dite_eq_left (h.wheel_pair W)]

theorem spin_union (hs : Compatible S) (hd : Compatible D) (sep : Separate S D) :
    spin W (S ∪ D) = spin W S * spin W D := by
  rw [(hs.union hd sep).spin_eq W, hs.spin_eq W, hd.spin_eq W]
  exact Finset.noncommProd_union_of_disjoint sep.disjoint _ _

theorem spin_empty : spin W ∅ = 1 := by rw [empty.spin_eq W]; simp
theorem spin_singleton (t) : spin W {t} = (wheel W t).ob := by
  rw [singleton.spin_eq W]
  simp

theorem spin_tint (h : Compatible D) : Tint (spin W D) (eyes D) := by
  refine build ?_ ?_ D h
  · rw [spin_empty]; exact .one _
  · intro t D h sep ih
    rw [spin_union W singleton h sep, spin_singleton, eyes_union, eyes_singleton]
    exact (spins W t).tint.both ih

theorem spin_neutral (h : Compatible D) : W.Neutral (spin W D) := by
  refine build ?_ ?_ D h
  · rw [spin_empty]; exact W.neutral_one
  · intro t D h sep ih
    rw [spin_union W singleton h sep, spin_singleton]
    exact (spins W t).neutral.mul ih

theorem spin_rate (h : Compatible D) : W.r (spin W D) = ∏ t ∈ D, spinRate t := by
  refine build ?_ ?_ D h
  · rw [spin_empty, W.r_one, Finset.prod_empty]
  · intro t D h sep ih
    rw [spin_union W singleton h sep, spin_singleton, W.r_mul,
      Finset.prod_union sep.disjoint, Finset.prod_singleton, ih, (spins W t).rate]

theorem spin_head (h : Compatible D) {t} (ht : t ∈ D) :
    spin W D = (wheel W t).ob * spin W (D.erase t) := by
  conv_lhs => rw [← Finset.insert_erase ht]
  rw [← Finset.singleton_union, spin_union W singleton (h.erase t) (h.sep_erase ht),
    spin_singleton]

theorem spinGear_on (h : Compatible D) {p : Probe} (ht : p.t ∈ D) :
    (spinGear W D p).On (spin W D) := by
  rw [h.spin_head W ht]
  exact ((spins W p.t).on _ (Finset.mem_univ _)).after _

theorem spinGear_union (hs : Compatible S) (hd : Compatible D) (sep : Separate S D)
    {p : Probe} (ht : p.t ∈ S) :
    spinGear W (S ∪ D) p = (spinGear W S p).after (spin W D) := by
  have hsep : Separate (S.erase p.t) D :=
    Disjoint.mono_left (region_mono (Finset.erase_subset ..)) sep
  rw [spinGear, spinGear, Finset.erase_union_distrib,
    Finset.erase_eq_of_notMem (Finset.disjoint_left.mp sep.disjoint ht),
    spin_union W (hs.erase _) hd hsep, Gear.after_mul]

theorem spinGear_union_right (hs : Compatible S) (hd : Compatible D) (sep : Separate S D)
    {p : Probe} (ht : p.t ∈ D) :
    spinGear W (S ∪ D) p = (spinGear W D p).before (spin W S) := by
  rw [Finset.union_comm, spinGear_union W hd hs (Disjoint.symm sep) ht,
    (hd.spinGear_on W ht).before_eq_after ((hs.spin_tint W).apart (hd.spin_tint W) sep.eyes)]

theorem spinGear_pair (h : Compatible D) {p q : Probe}
    (hp : p.t ∈ D) (hq : q.t ∈ D) (hne : p ≠ q) :
    (spinGear W D p).Comm (spinGear W D q) := by
  by_cases e : q.t = p.t
  · rw [spinGear, spinGear, e]
    have a := Finset.mem_univ p.key
    have b := Finset.mem_univ q.key
    exact ((spins W p.t).pair _ a _ b (fun eq => hne (Prod.ext e.symm eq))).after _
      ((spins W p.t).on _ a) ((spins W p.t).on _ b)
  · have sep := h.sep_erase hp
    have hp' := Finset.mem_singleton_self p.t
    have hq' := Finset.mem_erase.mpr ⟨e,hq⟩
    rw [← Finset.insert_erase hp, ← Finset.singleton_union,
      spinGear_union W singleton (h.erase _) sep hp',
      spinGear_union_right W singleton (h.erase _) sep hq']
    exact (singleton.spinGear_on W hp').comm ((h.erase _).spinGear_on W hq')

end Compatible
end OAI.NumberTheory.BSD.RADCOM.Trials
