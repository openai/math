module
public import OAI.NumberTheory.Beal.ProbeCalculus.ProbeShift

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
variable {P Q R : Probe L I X}
namespace Probe

open World

variable (f : ∀ i, X i →+ Y i) (F G : Probe L I Y)

theorem tap_le_pull (a : Plane) : tap a ≤ F.pull a f :=
  le_iff.mpr fun _ _ h => (has_pull.mp h).1

theorem pull_tap (a : Plane) : (tap a : Probe L I Y).pull a f = tap a := by
  refine le_antisymm ?_ (tap_le_pull f _ a)
  rw [le_iff]
  intro W x hx
  obtain ⟨ht,ha⟩ := has_tap.mp hx
  exact has_pull.mpr ⟨hx, has_tap.mpr ⟨ht.map _, ha.map _⟩⟩

theorem pull_sup (a : Plane) :
    (F ⊔ G).pull a f = F.pull a f ⊔ G.pull a f := by
  refine ext fun _ _ => ?_
  rw [has_pull,has_sup,has_sup,has_pull,has_pull]
  rw [and_and_and_comm, and_self]

theorem pull_mono {F G : Probe L I Y} (h : F ≤ G) :
    F.pull a f ≤ G.pull a f := by
  rw [← sup_eq_right, ← pull_sup, sup_eq_right.mpr h]

theorem shift_pull (a b : Plane) :
    (F.pull a f).shift b = (F.shift b).pull (a+b) f := by
  refine (eq_shiftSeq ?_).symm
  intro W x
  change (W.shift b).Has _ _ ↔ _
  rw [has_pull, ← shift_tap, has_shift, has_shift, has_pull]

theorem pull_raise (h : ∀ r ∈ I, temp r a ≤ temp r b) :
    F.pull b f = F.pull a f ⊔ tap b := by
  refine ext fun _ _ => ?_
  rw [has_pull,has_sup,has_pull]
  exact ⟨fun k => ⟨⟨k.1.mono (tap_mono h),k.2⟩,k.1⟩, fun k => ⟨k.2,k.1.2⟩⟩

theorem has_pull_send :
    W.Has (F.pull a f) x ↔
      W.Has (tap a : Probe L I X) x ∧ W.Has F (W.send f x) :=
  has_pull

theorem has_transfer_send :
    W.Has (F.transfer f P) y ↔
      ∃ x, W.Has P x ∧ W.Has F (y - W.send f x) :=
  has_transfer

theorem transfer_le (P : Probe L I X) : F.transfer f P ≤ F := by
  rw [le_iff]
  intro W x hx
  rw [has_transfer_send]
  exact ⟨0, has_zero, by simpa⟩

theorem len_transfer (h : tap a ≤ P) :
    (F.transfer f P).len = F.len - (F.pull a f).defect P := by
  have hsup : F.pull a f ⊔ P = P.ask F f := by
    refine ext fun W x => ?_
    rw [has_sup, has_pull_send, has_ask le_rfl]
    exact ⟨fun k => ⟨k.2,k.1.2⟩, fun k => ⟨⟨k.1.mono h,k.2⟩,k.1⟩⟩
  rw [transfer, defect, hsup, sub_sub_eq_add_sub, eq_sub_iff_add_eq]
  rw [add_comm, len_ask_add_tr _ _ _ le_rfl, add_comm]

theorem pull_transfer (h : tap a ≤ P) :
    (F.transfer f P).pull a f = P ⊓ F.pull a f := by
  refine ext fun W x => ?_
  rw [has_pull_send, has_transfer_send, has_inf]
  constructor
  · rintro ⟨hx,z,hz,hf⟩
    refine ⟨z,hz,?_⟩
    rw [has_pull_send, map_sub]
    exact ⟨hx.sub (hz.mono h),hf⟩
  · rintro ⟨z,hz,hg⟩
    rw [has_pull_send,map_sub] at hg
    exact ⟨by simpa using hg.1.add (hz.mono h), z, hz, hg.2⟩

theorem le_transfer_iff (h : tap a ≤ P) :
    G ≤ F.transfer f P ↔ G ≤ F ∧ G.pull a f ≤ P := by
  constructor
  · intro k
    refine ⟨k.trans (transfer_le f F P), (pull_mono f k).trans ?_⟩
    rw [pull_transfer f F h]
    exact inf_le_left
  · rintro ⟨h₁,h₂⟩
    rw [le_iff]
    intro W y
    rw [has_transfer_send]
    rintro ⟨x,hx,hy⟩
    have k := hx.mono h₂
    rw [has_pull_send] at k
    simpa using (hy.mono h₁).add k.2

theorem exists_pull_interval (h : F ≤ G)
    (hp : F.pull a f ≤ P) (hq : P ≤ G.pull a f) :
    ∃ H : Probe L I Y, F ≤ H ∧ H ≤ G ∧ H.pull a f = P := by
  have ht := (tap_le_pull f F a).trans hp
  exact ⟨G.transfer f P, (le_transfer_iff f G F ht).mpr ⟨h,hp⟩,
    transfer_le f G P, by rw [pull_transfer f G ht, inf_eq_left.mpr hq]⟩

theorem defect_pull_le (a : Plane) :
    (F.pull a f).defect (G.pull a f) ≤ F.defect G := by
  have ht := tap_le_pull f G a
  have k := len_mono ((le_transfer_iff f F (F ⊓ G) ht).mpr
    ⟨inf_le_left,pull_mono f inf_le_right⟩)
  rw [len_transfer f F ht, le_sub_comm] at k
  rw [defect_eq_sub_inf F G]
  exact k

theorem cap_pull_le (h : tap a ≤ F) : (F.pull a f).cap a ≤ F.cap a := by
  rw [← defect_tap_right (tap_le_pull f F a), ← defect_tap_right h, ← pull_tap (Y := Y) f a]
  exact defect_pull_le _ _ _ _

theorem cap_pull_of_surjective (h : tap a ≤ F)
    (hf : ∀ᶠ i in u, Function.Surjective (f i)) :
    (F.pull a f).cap a = F.cap a := by
  have e : F.transfer f (tap a) = tap a := by
    refine le_antisymm ?_ ((le_transfer_iff f F _ le_rfl).mpr ⟨h,(pull_tap f a).le⟩)
    rw [le_iff]
    intro W y hy
    rw [has_transfer]
    let g := fun i => Function.invFun (f i)
    obtain ⟨ht,ha⟩ := has_tap.mp hy
    refine ⟨_, has_tap.mpr ⟨ht.map g,ha.map g⟩, has_zero.congr ?_⟩
    filter_upwards [hf] with i hi
    funext w
    rw [Function.rightInverse_invFun hi, sub_self]
    rfl
  have k := len_transfer f F (a := a) le_rfl
  rw [e, defect_tap_right (tap_le_pull f F a)] at k
  change _ = F.len - (tap a : Probe L I Y).len
  rw [k, sub_sub_cancel]

theorem defect_pull_interval
    (h : (G.pull a f).len - (F.pull a f).len = G.len - F.len)
    {U V : Probe L I Y} (hu₀ : F ≤ U) (hu₁ : U ≤ G) (hv₀ : F ≤ V) (hv₁ : V ≤ G) :
    (U.pull a f).defect (V.pull a f) = U.defect V := by
  let d (T : Probe L I Y) := (T.pull a f).len - T.len
  have hd : Antitone d := by
    intro R S hrs
    have k := defect_pull_le f S R a
    rw [defect_of_ge (pull_mono f hrs), defect_of_ge hrs] at k
    rw [← sub_nonpos, sub_sub_sub_comm] at k
    exact sub_nonpos.mp k
  have e (R S : Probe L I Y) :
      (S.pull a f).len - (R.pull a f).len = S.len - R.len ↔ d S = d R := by
    unfold d
    rw [sub_eq_sub_iff_add_eq_add, sub_eq_sub_iff_add_eq_add, add_comm S.len]
  have ec {T} (h₀ : F ≤ T) (h₁ : T ≤ G) : d T = d F :=
    le_antisymm (hd h₀) (((e F G).mp h).ge.trans (hd h₁))
  rw [defect, ← pull_sup, defect]
  exact (e ..).mpr ((ec (hu₀.trans le_sup_left) (sup_le hu₁ hv₁)).trans (ec hv₀ hv₁).symm)

end Probe
end OAI.NumberTheory.Beal.ProbeCalculus.Internal
