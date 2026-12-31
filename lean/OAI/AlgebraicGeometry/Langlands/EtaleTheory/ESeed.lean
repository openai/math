module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Slot
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Adjunction

/-! # Generators on cohomology sheaves of a slot complex -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

open GAlg Function

variable {S : Site} {X : Spc} {ι : Type 1} {d : ι → ℕ} {n : ℕ}

lemma Psh.Discontinuous.of_finite {F : Psh X}
    {I : Type 1} [Finite I] {G : I → Psh X} (d : ∀ i, (G i).Discontinuous S)
    (f : ∀ i, F.Hom (G i))
    (hb : ∀ ⦃Y⦄ (u : Y ⟶ X), S.Chart u → Bijective (fun s i => (f i).app u s)) :
    F.Discontinuous S := by
  let e := (equivShrink.{0} I).symm
  apply Psh.Discontinuous.of_pi (fun i => d (e i)) (fun i => f (e i))
  intro Y u hu
  exact (Equiv.piCongrLeft' (fun i => ((G i).val u)) e.symm).bijective.comp (hb u hu)

namespace Coeff

variable (A : Coeff X)

lemma discontinuous_slot [Finite ι] (d : ι → ℕ)
    (h : ∀ i, (A.term i).Discontinuous S) (n) :
    ((A.slot d).term n).Discontinuous S := by
  apply Psh.Discontinuous.of_finite (fun s : Slot d n => h s.j)
    (fun s => { app := fun u => (A.val u).look s, natural := fun _ _ _ => rfl })
  exact fun _ _ _ => bijective_id

variable (S)

def putCoh (s : Slot d n) : (A.coh S s.j).Hom ((A.slot d).coh S n) :=
  (A.putH s).sh S

def lookCoh (s : Slot d n) : ((A.slot d).coh S n).Hom (A.coh S s.j) :=
  (A.lookH s).sh S

lemma lookCoh_put (s : Slot d n) :
    (A.lookCoh S s).comp (A.putCoh S s) = (A.coh S s.j).id := by
  have h : (A.lookH s).comp (A.putH s) = (A.H s.j).id := by
    ext U u x
    exact (A.val u).lookH_putH s x
  exact (Psh.Hom.comp_sh ..).symm.trans (by rw [h,Psh.id_sh]; rfl)

lemma lookCoh_put_ne (s : Slot d n) {t} (h : t ≠ s) :
    (A.lookCoh S t).comp (A.putCoh S s) = 0 := by
  have e : (A.lookH t).comp (A.putH s) = 0 := by
    ext U u x
    exact (A.val u).lookH_putH_ne s x h
  exact (Psh.Hom.comp_sh ..).symm.trans (by rw [e,Psh.Hom.zero_sh])

lemma putCoh_globalize (s : Slot d n) (x) :
    (A.putCoh S s).gamma ((A.H s.j).globalize S x) =
      ((A.slot d).H n).globalize S (A.Ob.putH s x) :=
  Psh.Hom.globalize ..

lemma Hom.putCoh {A B : Coeff X} (f : A.Hom B) (s : Slot d n) :
    ((f.slot d).coh S n).comp (A.putCoh S s) =
      (B.putCoh S s).comp (f.coh S s.j) := by
  have e : ((f.slot d).H n).comp (A.putH s) = (B.putH s).comp (f.H s.j) := by
    ext U u x
    exact (f.app u).slot_putH s x
  exact (Psh.Hom.comp_sh ..).symm.trans
    ((congrArg (Psh.Hom.sh · S) e).trans (Psh.Hom.comp_sh ..))

variable {S}

lemma putCoh_sum [Finite ι] (p : S.Pt X) (x : ((A.slot d).coh S n).pt p) :
    ∑ s : Slot d n, (A.putCoh S s).pt p ((A.lookCoh S s).pt p x) = x := by
  let B := (A.slot d).H n
  obtain ⟨M,z,rfl⟩ := (B.colim S p.x).rep x
  calc
    _ = ∑ s : Slot d n, B.germ M ((A.putH s).app M.u ((A.lookH s).app M.u z)) :=
      Finset.sum_congr rfl fun s _ =>
        (congrArg ((A.putCoh S s).pt p) ((A.lookH s).stalk_germ ..)).trans
          ((A.putH s).stalk_germ ..)
    _ = _ := by
      rw [← map_sum]
      exact congrArg (B.germ M) ((A.val M.u).putH_sum z)

lemma lookCoh_ext [Finite ι] (p : S.Pt X) (x y : ((A.slot d).coh S n).pt p)
    (h : ∀ s : Slot d n, (A.lookCoh S s).pt p x = (A.lookCoh S s).pt p y) :
    x = y := by
  rw [← A.putCoh_sum p x, ← A.putCoh_sum p y]
  simp only [h]

end Coeff

namespace GAlg

abbrev Fiber (d : ι → ℕ) (n : ℕ) := {i // d i = n}

abbrev Fiber.slot (i : Fiber d n) : Slot d n :=
  ⟨i,0,by rw [Nat.zero_add,i.2]⟩

lemma Fiber.slot_injective : Injective (Fiber.slot (d:=d) (n:=n)) :=
  fun _ _ h => Subtype.ext (congrArg Slot.i h)

end GAlg

namespace Sh

variable (A : Sh S X) {B : Sh S X}

lemma descent_slot [Finite ι] (d : ι → ℕ) :
    (A.resolved.slot d).Descent S :=
  fun _ u _ => Coeff.desc_of_discontinuous _
    ((A.pull u).resolved.discontinuous_slot d
      ((A.pull u).psh.one.discontinuous_derived S))

def seed (i : Fiber d n) : A.Hom ((A.resolved.slot d).coh S n) :=
  (A.resolved.putCoh S i.slot).comp A.intoCoh

lemma seed_globalize (i : Fiber d n) (x) :
    (A.seed i).gamma x = ((A.resolved.slot d).H n).globalize S
      (A.resolved.Ob.putH i.slot (A.enter x)) := by
  have e : A.intoCoh.gamma x = (A.resolved.H 0).globalize S (A.enter x) :=
    A.intoCoh_sec (S.id X) x
  exact (congrArg (A.resolved.putCoh S i.slot).gamma e).trans
    (A.resolved.putCoh_globalize S i.slot _)

lemma Hom.seed {A : Sh S X} (f : A.Hom B) (i : Fiber d n) :
    ((f.resolved.slot d).coh S n).comp (A.seed i) =
      (B.seed i).comp f := by
  unfold Sh.seed
  rw [← comp_assoc, Coeff.Hom.putCoh, comp_assoc,
    intoCoh_hom f, comp_assoc]

lemma seed_ext [Finite ι] (p : S.Pt X) (x y : ((A.resolved.slot d).coh S n).pt p)
    (h : ∀ i : Fiber d n, (A.resolved.lookCoh S i.slot).pt p x =
      (A.resolved.lookCoh S i.slot).pt p y) : x = y := by
  apply A.resolved.lookCoh_ext
  rintro ⟨i,_|j,e⟩
  · exact h ⟨i,by simpa using e⟩
  · exact (A.resolved_succ j p).allEq _ _

lemma seed_sum (p : S.Pt X) [Fintype (Fiber d n)] (x : Fiber d n → A.pt p)
    (i : Fiber d n) :
    (A.resolved.lookCoh S i.slot).pt p (∑ j, (A.seed j).pt p (x j)) = A.intoCoh.pt p (x i) := by
  rw [map_sum,Fintype.sum_eq_single i]
  · exact congrArg (fun f => Sh.Hom.pt f p (A.intoCoh.pt p (x i)))
      (A.resolved.lookCoh_put S i.slot)
  · intro j h
    have t : i.slot ≠ j.slot := fun e => h (Fiber.slot_injective e.symm)
    exact congrArg (fun f => Sh.Hom.pt f p (A.intoCoh.pt p (x j)))
      (A.resolved.lookCoh_put_ne S j.slot t)

lemma seed_bijective [Finite ι] (d : ι → ℕ) (n) [Fintype (Fiber d n)] (p : S.Pt X) :
    Bijective (fun x : Fiber d n → A.pt p => ∑ i, (A.seed i).pt p (x i)) := by
  constructor
  · intro x y e
    funext i
    apply (A.bijective_intoCoh p).1
    dsimp only at e
    rw [← A.seed_sum p x, ← A.seed_sum p y, e]
  · intro z
    choose x h using fun i : Fiber d n =>
      (A.bijective_intoCoh p).2 ((A.resolved.lookCoh S i.slot).pt p z)
    exact ⟨x,A.seed_ext p _ _ fun i => (A.seed_sum p x i).trans (h i)⟩

end Sh

end OAI.AlgebraicGeometry.Langlands.EtaleTheory
