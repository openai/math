module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Studio.Wave
import Mathlib.Combinatorics.Additive.RuzsaCovering

/-!
# A full-range list detects bijectivity

If the range of a tune contains a list of full wave, and the list
systems are sub-systems bounded at that wave, the tune is bijective.

Surjectivity: Ruzsa covering with the attaining list.
Injectivity: a list in the kernel combines independently with a
preimage of the attaining list. Since the combined list is subject to
the same ceiling, the kernel list was small. This uses naturality under
reindexing, not a representative formula for the tune.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch

namespace Studio

open ArithmeticIntersections Toric Toric.Axis Filter Topology

variable {g : ℕ} {i j : Pool} {X Y : ℕ → Type} {d : ℝ}
variable [∀ n, AddCommGroup (X n)] [∀ n, AddCommGroup (Y n)]

abbrev Pool.prod (i j : Pool) : Pool := ⟨fun n => i n × j n⟩

abbrev r1 : Reach (i.prod j) i := fun _ => Prod.fst
abbrev r2 : Reach (i.prod j) j := fun _ => Prod.snd

def joinRun (x : Run i X) (y : Run j X) : Run (i.prod j) X :=
  follow r1 x + follow r2 y

variable {A B : Bass} {a : Tune A (chorus g X)}

lemma joinRun_sing {u : A i} {v : A j} {x : Run i X} {y : Run j X}
    (hx : sing g x = a.atI u) (hy : sing g y = a.atI v) :
    sing g (joinRun x y) = a.atI (A.play r1 u + A.play r2 v) := by
  rw [joinRun, map_add, map_add, ← play_sing, ← play_sing,
    hx, hy, a.play, a.play]

open scoped Pointwise
private lemma cover {G M N : Type} [AddCommGroup G]
    [Finite M] [Finite N] [Nonempty M] [Nonempty N]
    (x : M → G) (y : N → G) :
    ∃ r s : M → N,
      logCard (Set.range fun a => x a - (y (r a) - y (s a))) + logCard (Set.range y) ≤
        logCard (Set.range fun p : M × N => x p.1 + y p.2) := by
  have e : (Set.range x + Set.range y) = Set.range fun p : M × N => x p.1 + y p.2 := by
    ext; simp [Set.mem_add]
  let k : ℝ := Nat.card ↥(Set.range x + Set.range y) / Nat.card (Set.range y)
  have hy : 0 < (Nat.card (Set.range y) : ℝ) := Nat.cast_pos.mpr Nat.card_pos
  obtain ⟨F,_,h,hc,hf⟩ := Set.ruzsa_covering_add
    (Set.finite_range x) (Set.finite_range y) (Set.range_nonempty y)
    (K := k) (le_of_eq (div_mul_cancel₀ _ hy.ne').symm)
  have H (a) : ∃ b c, x a - (y b - y c) ∈ F := by
    have := hc (Set.mem_range_self a)
    rw [Set.mem_add] at this
    obtain ⟨d,hd,z,hz,he⟩ := this
    rw [Set.mem_sub] at hz
    obtain ⟨_,⟨b,rfl⟩,_,⟨c,rfl⟩,rfl⟩ := hz
    exact ⟨b,c, by rw [← he,add_sub_cancel_right]; exact hd⟩

  choose r s hrs using H
  refine ⟨r,s,?_⟩
  rw [← logCard_prod, ← e]
  apply logCard_le_of_card_le
  rw [Nat.card_prod]
  have hm : Set.range (fun a => x a - (y (r a) - y (s a))) ⊆ F :=
    Set.range_subset_iff.mpr hrs
  apply le_trans (Nat.mul_le_mul_right _ (Nat.card_mono hf hm))
  exact_mod_cast (le_div_iff₀ hy).mp h

lemma Hits.epi {f : Tune B A} (H : Hits (a.comp f) d) (ha : Shield a d) : f.Epi := by
  obtain ⟨j,y,hy,hi,b,hb⟩ := H
  change sing g y = a.atI (f.atI b) at hb
  intro i u
  obtain ⟨x,hx⟩ := sing_onto (a.atI u)
  choose r s hrs using (fun n => cover (x n) (y n))
  have he : sing g x = sing g (follow r y - follow s y) :=
    sing_eq.mpr ((ha.thrift _ (joinRun_sing hx hb)).remove (hy.inject hi) (.of_forall hrs))
  refine ⟨B.play r b - B.play s b, ha.mono i ?_⟩
  rw [map_sub, f.play, f.play, map_sub, a.play, a.play, ← hb, ← hx, he, map_sub]
  rfl

private lemma combine {G H M N : Type} [AddCommGroup G] [AddCommGroup H]
    [Finite M] [Finite N] [Nonempty M] [Nonempty N]
    (x : M → G) (y : N → G)
    (r : M × N → N) (z : N → H)
    (hr : ∀ a b : M × N, x a.1 + y a.2 = x b.1 + y b.2 → r a = r b)
    (hz : Function.Injective z) :
    logCard (Set.range x) + logCard N ≤
      logCard (Set.range fun p : M × N => x p.1 + y p.2) +
      logCard (Set.range fun p : M × N => z p.2 - z (r p)) := by
  choose inv he using (Set.rangeFactorization_surjective (f := x))
  let c : Set.range x × N → M × N := fun p => (inv p.1,p.2)
  rw [← logCard_prod, ← logCard_prod]
  refine logCard_le_of_injective (f := fun p =>
    (Set.rangeFactorization (fun p : M × N => x p.1 + y p.2) (c p),
      Set.rangeFactorization (fun p : M × N => z p.2 - z (r p)) (c p))) ?_
  intro p q e
  have e1 : x (inv p.1) + y p.2 = x (inv q.1) + y q.2 :=
    congrArg Subtype.val (congrArg Prod.fst e)
  have e2 : z p.2 - z (r (c p)) = z q.2 - z (r (c q)) :=
    congrArg Subtype.val (congrArg Prod.snd e)
  rw [hr (c p) (c q) e1] at e2
  have hp := hz (show z p.2 = z q.2 by simpa using e2)
  rw [hp] at e1
  exact Prod.ext ((he p.1).symm.trans ((Subtype.ext (add_right_cancel e1)).trans (he _))) hp

lemma Hits.mono {b : Tune A (chorus g Y)} (H : Hits b d) (ha : Shield a d) : b.Mono := by
  obtain ⟨j,z,hz,hi,v,hv⟩ := H
  obtain ⟨y,hy⟩ := sing_onto (a.atI v)
  intro i
  refine (injective_iff_map_eq_zero _).mpr (fun u hu => ?_)
  obtain ⟨x,hx⟩ := sing_onto (a.atI u)
  let t := A.play r1 u + A.play r2 v
  let w := joinRun x y
  have hj : sing g w = a.atI t := joinRun_sing hx hy
  have he : sing g (follow (r2 (i := i)) z) = b.atI t := by
    rw [← play_sing, hv, show t = _ + _ from rfl, map_add, b.play, hu, map_zero, zero_add, b.play]
  let p : Reach (i.prod j) (i.prod j) := fun n e => Function.invFun (w n) (w n e)
  have hp : A.play p t = t := by
    apply ha.mono _
    rw [a.play, ← hj, play_sing,
      show follow p w = w from funext fun _ => funext fun _ => Function.invFun_eq ⟨_,rfl⟩]
  let q := follow (r2 (i := i)) z - follow p (follow r2 z)
  have hq : Low g q := by
    apply sing_eq.mp
    rw [← play_sing g p, he, ← b.play, hp]
  have hc : Ceiling g (fun n => ran w n × ran q n) d :=
    (ha.thrift t hj).add_tiny hq (.of_forall fun _ => le_of_eq (logCard_prod ..))
  apply ha.mono _
  rw [map_zero, ← hx, sing_null]
  apply hc.remove hz
  filter_upwards [hi] with n hn
  rw [logCard_prod]
  exact combine (x n) (y n) (fun e => (p n e).2) (z n)
    (fun _ _ h => congrArg (fun s => (Function.invFun (w n) s).2) h) hn

lemma Hits.bij {b : Tune B (chorus g Y)} {f : Tune A B} (H : Hits (b.comp f) d)
    (ha : Shield a d) (hb : Shield b d) : f.Bij :=
  ⟨fun i _ _ h => H.mono ha i (congrArg (fun z => b.atI z) h), H.epi hb⟩

end Studio
end OAI.NumberTheory.Langlands.BlochKato.TP.Torch
