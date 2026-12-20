module
public import OAI.NumberTheory.BSD.RADCOM.C02.Enlarge.Fixed
import OAI.NumberTheory.BSD.RADCOM.C02.Enlarge.Raise.Finish
import OAI.NumberTheory.BSD.RADCOM.C02.Enlarge.Raise.Wind
import OAI.NumberTheory.BSD.RADCOM.C02.Enlarge.Raise.Loss

/-!
# Optimizer argument

For a fixed comparison pattern, take the sup of the loss on atoms,
over the choice of atom and of tester cue. This is bounded by the
input comparison. We show it bounds loss on the entire closure.

In a coat step, shear gives a bound on **average** loss (meet and join),
with separate tester cues. Apply it after tensoring in an atom.
By ignoring the additional factor when testing the meet, and ignoring
the original factors when testing the join, we get

   loss(meet) + loss(atom) ≤ 2 * sup.

Since the second summand can approach sup we're done for the meet,
and similarly for the join.

-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Enlarge

open OAI.NumberTheory.HeckeWeil G AR C02 Mark Web Lat Loose Filter
open scoped Classical Topology

namespace Raise.Focus

variable {F : Frame} [Copies F] {S : Signals F}
  {τ : Type} {σ : Type 1} {r : σ → Meter S τ}
  {X Y : Mark.frame F τ}

variable {d : Ink r} (f : Focus d)

abbrev spread₂ (X) := f.spread .two X

lemma target_duo (x y : Family r X) (a) :
    f.spread₂ X ▷ᵍ f.target (fun b => x b ⊕ₘ y b) a =
      f.target x a ⊕ₘ f.target y a := by
  unfold spread₂ spread target lpair
  rw [paste_stack]
  congr 1; funext i; cases i <;> rfl

lemma target_shear (x y : Family r X) (a) :
    f.spread₂ X ▷ᵍ f.target (fun b => lshear (x b) (y b)) a =
      lshear (f.target x a) (f.target y a) := by
  unfold lshear
  rw [← target_duo]
  exact (paste_mix ..).symm

lemma target_inf (x y : Family r X) (a) :
    f.target (x ⊓ y) a = f.target x a ⊓ f.target y a :=
  paste_inf ..

lemma target_sup (x y : Family r X) (a) :
    f.target (x ⊔ y) a = f.target x a ⊔ f.target y a :=
  paste_sup ..

lemma width (x y : Family r X) (a) :
    dist (lshear (f.target x a) (f.target y a)) (sorted (f.target x a) (f.target y a)) =
      dist (lshear (x a) (y a)) (sorted (x a) (y a)) := by
  rw [sorted, ← target_inf, ← target_sup, ← target_duo, ← target_shear, dist_act]
  exact dist_paste_l ..

def testStorm (p q : f.Test X) (s : ℝ) : f.Test (Slots.two ▤ X) :=
  f.stack .two (vec (f.liftBy p s) q)

lemma storm (p q : f.Test X) (s : ℝ) :
    gust (f.ray p) (f.ray q) s =
      fun a t => f.spread₂ X ▷ᵍ f.ray (f.testStorm p q s) a t := by
  funext a t
  rw [testStorm, ray_stack]
  unfold gust
  rw [← f.ray_liftBy]
  unfold lpair; congr 1; funext i; cases i <;> rfl

def Holds (l : List Bool) (s : ℝ) : Prop :=
  ∀ {X} {x : Family r X}, Coat d l x → ∀ p, f.loss x p ≤ s

variable [Nonempty σ] {f} {l : List Bool} {s : ℝ} {x y : Family r X}

lemma avg (h : f.Holds l s) (hx : Coat d l x) (hy : Coat d l y)
    (p q : f.Test X) :
    f.loss (x ⊓ y) p + f.loss (x ⊔ y) q ≤ 2*s := by
  let _ := d.tight
  have hi : Coat d _ (x ⊓ y) := .step false hx hy
  have hu : Coat d _ (x ⊔ y) := .step true hx hy
  simp only [loss, target_inf, target_sup]
  refine average (f.sound p) (f.sound q) ?_ f.hd ?_ ?_ ?_ ?_ ?_
  · intro k; rw [storm]; exact (f.sound _).act _
  · exact fun a => paste_capped (capped_cue ..) (hx.capped a)
  · exact fun a => paste_capped (capped_cue ..) (hy.capped a)
  · intro a b
    rw [← target_inf, ← target_inf]
    simp only [target, paste_length]
    rw [f.baseTarget_len a b, hi.len_eq a b]
  · intro a b
    rw [width, width]
    exact (hx.shear hy).common
      ((hi.mono (List.sublist_append_left ..)).duo
        (hu.mono (List.sublist_append_right ..))) a b
  · intro k
    simp only [storm, ← target_shear, rayPair_act]
    exact h (hx.shear hy) (f.testStorm _ _ _)

lemma beat (h : f.Holds l s) (hx : Coat d l x) (hy : Coat d l y)
    {t : Family r Y} (ht : Atom d t) (p : f.Test X) (q : f.Test Y) (b : Bool) :
    f.loss (fun a => pick b (x a) (y a)) p + f.loss t q ≤ 2*s := by
  have e := avg h (hx.ten_atom ht) (hy.ten_atom ht)
  have i : ((fun a => x a ⊗ᵍ t a) ⊓ (fun a => y a ⊗ᵍ t a)) =
      fun a => (x ⊓ y) a ⊗ᵍ t a := funext fun _ => (inf_ten ..).symm
  have u : ((fun a => x a ⊗ᵍ t a) ⊔ (fun a => y a ⊗ᵍ t a)) =
      fun a => (x ⊔ y) a ⊗ᵍ t a := funext fun _ => (sup_ten ..).symm
  rw [i,u] at e
  have ht' := (Coat.nil ht).len_eq
  cases b
  · specialize e (f.first Y p) (f.second X q)
    rw [loss_first _ _ _ ht', loss_second _ (x ⊔ y) _ (Coat.step true hx hy).len_eq] at e
    exact e
  · specialize e (f.second X q) (f.first Y p)
    rw [add_comm, loss_first _ _ _ ht', loss_second _ (x ⊓ y) _ (Coat.step false hx hy).len_eq] at e
    exact e

lemma extend (h : f.Holds [] s) (l : List Bool) : f.Holds l s := by
  let L : Set ℝ := {v | ∃ X, ∃ x : Family r X, ∃ q, Coat d [] x ∧ f.loss x q = v}
  have hL : L.Nonempty := by
    let I := Slots.two
    let X := F.copy I ⌢ₘ (Layout.empty (τ := τ))
    exact ⟨_,X,0,⟨.anchor _ 0⟩,Coat.nil (atom_zero d X ⟨I,⟨F.id _⟩⟩),rfl⟩
  have hs : s ∈ upperBounds L := by rintro _ ⟨_,_,q,hx,rfl⟩; exact h hx q
  suffices k : f.Holds l (sSup L) from
    fun _ _ hx q => (k hx q).trans (csSup_le hL (fun _ ha => hs ha))
  induction l with
  | nil =>
    intro X x hx p
    exact le_csSup (show BddAbove L from ⟨s,hs⟩) ⟨X,x,p,hx,rfl⟩
  | cons b l ih =>
    intro X z hz p
    have j : sSup L ≤ 2 * sSup L - f.loss z p := by
      apply csSup_le hL
      rintro _ ⟨_,_,q,ht,rfl⟩
      rw [le_sub_iff_add_le, add_comm]
      cases hz with
      | step _ hx hy => exact beat ih hx hy ht.asAtom p q b
    linarith

lemma finished {c : ℝ} (h : ComparesBoxes r d.pt f.Δ c)
    (hx : x ∈ Finish d) (q : f.Test X) : f.loss x q ≤ c * f.z.cost := by
  have b : f.Holds [] (c * f.z.cost) := fun ha => f.loss_atom h ha.asAtom
  have v := f.sound q
  obtain ⟨C,hC⟩ := v.speed
  refine f.hd.pass_le _ _ C (fun ε hε => ?_)
  obtain ⟨l,y,hy,e⟩ := Finish.approx hx hε
  refine ⟨_, extend b l hy q, fun i => ?_⟩
  apply (rayPair_close (v.ray i) (v.zero i) _ _).trans
  rw [target, target, dist_paste_l, mul_comm ε C]
  exact mul_le_mul_of_nonneg (hC i) (e i).le (size_nonneg _) hε.le

lemma raises (d : Ink r) : (Finish.system d).Raises d.pt := by
  intro Δ c hd h A B C L z m t ht q x hx
  let f : Focus d := ⟨Δ,hd,A,B,z,m,t,ht⟩
  exact (f.loss_eq x ⟨q⟩).symm.trans_le (finished h hx _)

end Raise.Focus
open Raise

public theorem provideRaising : Raising where
  fixed := by
    intro F _ _ S τ α _ σ _ _ _ r pt j
    let d : Ink r := ⟨α,pt,j.box,j.rigid,j.common,j.fuse,j.tight,j.center,j.clear⟩
    exact ⟨Finish.system d, Finish.supports d, Focus.raises d⟩

end OAI.NumberTheory.BSD.RADCOM.Enlarge
