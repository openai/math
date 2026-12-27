module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.Kol.Congruence

/-!
# Product rule yields the network

Allocate packets, first the seed and then by adding axes.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.Kol
open Common _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Star
namespace Loom
open Gauge Packet

lemma gal_transfer (g : Γ) (P : E4.pts Ω) : g • Star.transfer Ω P = Star.transfer Ω (g • P) :=
  map_transfer g.toAlgHom P

variable {p ℓ q : Nat.Primes}

def Made (L : Loom) (l m : ℕ) [NeZero l] [NeZero m] (D R : C.pts Ω)
    (P : (E 1).pts Ω) : Prop :=
  ∃ Q, L.Bears l m D R Q ∧ Star.transfer Ω Q = P

variable {L : Loom} {l m : ℕ} [NeZero l] [NeZero m] {D R D' R' : C.pts Ω} {P P' : (E 1).pts Ω}

lemma Made.swap : L.Made l m D R P → L.Made m l R D P
  | ⟨Q,h,e⟩ => ⟨Q,h.swap,e⟩

lemma Made.unique : L.Made l m D R P → L.Made l m D R P' → P = P' := by
  rintro ⟨Q,h,rfl⟩ ⟨Q',h',rfl⟩; rw [h.unique h']

lemma action (g : Γ) (hg : scene.χ g = 1) (hd : Rolls l g D D') (hr : Rolls m g R R') :
    L.Made l m D R P → L.Made l m D' R' P' → g • P = P' := by
  rintro ⟨Q,h,rfl⟩ ⟨Q',h',rfl⟩; rw [gal_transfer,L.equivariance g hg hd hr h h']

lemma link (h : Admissible p ℓ) (co : m.Coprime 4)
    (hd : addOrderOf D = ℓ.val) (hr : addOrderOf R = m) :
    L.Made ℓ.val m D R P → L.Made m 1 R 0 P' →
    (starScreen h).red P = (starScreen h).red (F ℓ • P') := by
  rintro ⟨Q,hp,rfl⟩ ⟨Q',hp',rfl⟩
  exact L.congruence h co (addOrderOf_dvd_iff_nsmul_eq_zero.mp (dvd_of_eq hd))
    (addOrderOf_dvd_iff_nsmul_eq_zero.mp (dvd_of_eq hr)) hp hp'

variable (L : Loom)

lemma row (X : Lines p ℓ) (hm : m=1 ∨ m.Prime ∧ 2<m) (hc : ℓ.val.Coprime m)
    (hr : addOrderOf R = m) :
    ∃ f : Index ℓ → (E 1).pts Ω, (∀ i, L.Made ℓ.val m (X.d i) R (f i)) ∧ ∑ i, f i = 0 := by
  obtain ⟨f,hf,hs⟩ := L.trace ℓ m X.prime.gt_two X.prime.mod_four hm hc X.d X.exact_order
    X.apart R hr
  exact ⟨fun i ↦ Star.transfer Ω (f i),fun i ↦ ⟨_,hf i,rfl⟩,by rw [← map_sum,hs,map_zero]⟩

lemma seed_made : L.Made 1 1 0 0 (Star.transfer Ω (lamp L.M.a L.M.a_root)) :=
  ⟨_,L.M.bears_lamp L.J,rfl⟩

def first (p : Nat.Primes) : Packet (E 1) scene (dummy p) (dummy p) where
  P _ _ := Star.transfer Ω (lamp L.M.a L.M.a_root)
  pos g hg _ _ := action g hg (.zero g) (.zero g) L.seed_made L.seed_made
  balanced := ⟨False.elim,False.elim⟩

lemma one (X : Lines p ℓ) :
    ∃ A : Packet (E 1) scene X.gauge (dummy p),
      Link (starScreen X.prime) A (L.first p) ∧ ∀ i, L.Made ℓ.val 1 (X.d i) 0 (A.P i ()) := by
  obtain ⟨f,hf,hs⟩ := L.row X (.inl rfl) (Nat.coprime_one_right _) addOrderOf_zero
  let A : Packet (E 1) scene X.gauge (dummy p) := {
    P := fun i _ ↦ f i
    pos g hg i _ := action g hg (X.rolls g i) (.zero g) (hf i) (hf _)
    balanced := ⟨fun _ _ ↦ hs,False.elim⟩ }
  exact ⟨A,fun i _ ↦ link X.prime (Nat.coprime_one_left _) (X.exact_order i)
    addOrderOf_zero (hf i) L.seed_made,hf⟩

lemma two_steps (X : Lines p q) (Y : Lines p ℓ) (hne : q ≠ ℓ)
    (A : Packet (E 1) scene Y.gauge (dummy p))
    (hA : ∀ j, L.Made ℓ.val 1 (Y.d j) 0 (A.P j ())) :
    ∃ B : Packet (E 1) scene X.gauge Y.gauge, Link (starScreen X.prime) B A := by
  have co := q.prop.coprime_iff_not_dvd.mpr (not_dvd hne)
  choose f hf hs using fun j ↦ L.row X (.inr ⟨ℓ.prop,Y.prime.gt_two⟩) co (Y.exact_order j)
  have ht (i) : ∑ j, f j i = 0 := by
    obtain ⟨r,hr,hz⟩ := L.row Y (.inr ⟨q.prop,X.prime.gt_two⟩) co.symm (X.exact_order i)
    exact (Finset.sum_congr rfl fun j _ ↦ (hf j i).swap.unique (hr j)).trans hz
  let B : Packet (E 1) scene X.gauge Y.gauge := {
    P := fun i j ↦ f j i
    pos g hg i j := action g hg (X.rolls g i) (Y.rolls g j) (hf j i) (hf _ _)
    balanced := ⟨fun _ ↦ hs,fun _ ↦ ht⟩ }
  have cy : ℓ.val.Coprime 4 := ℓ.prop.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (by decide) (by have := Y.prime.seven; omega))
  exact ⟨B,fun i j ↦ link X.prime cy (X.exact_order i) (Y.exact_order j) (hf j i) (hA j)⟩

private lemma conjugate_lamp (a : Ω) (h : a^2+a+2=0) :
    scene.τ • lamp a h = lamp (-1-a) (by linear_combination h) := by
  refine (map_lamp scene.τ.toAlgHom a h).trans ?_
  congr 1
  exact conjugate_root h scene.neg

include L in
lemma network (hp : 2 < p.val) (hG : ¬∃ y, p.val • y = G) : Network (E 1) (E 7) p := by
  have hδ := root_discr L.M.a_root
  let T := twist 1 7 (2*L.M.a+1) (by push_cast; rw [show 4=2*2 by rfl,pow_mul,hδ]; ring)
  refine ⟨scene,T.toAddMonoidHom,T.injective,twist_discr 1 7 hδ _,L.first p,G,?_,hG,?_⟩
  · let P := lamp L.M.a L.M.a_root
    change T (Star.transfer Ω P - scene.τ • Star.transfer Ω P) = _
    rw [gal_transfer,← map_sub,conjugate_lamp]
    exact twist_transfer_lamp ..
  intro ℓ hℓ
  obtain ⟨Y⟩ := L.minus.frame hp hℓ
  obtain ⟨A,hA,hf⟩ := L.one Y
  refine ⟨Y.toAxis,_,A,hA,?_⟩
  intro q hq hne
  obtain ⟨X⟩ := L.minus.frame hp hq
  exact ⟨X.toAxis,_,L.two_steps X Y hne A hf⟩

end Loom

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.Kol
