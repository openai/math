module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Patch
public import OAI.NumberTheory.Langlands.BlochKato.SR.SRPorts
public import OAI.NumberTheory.Langlands.BlochKato.SR.Grove.Orient
import OAI.NumberTheory.Langlands.ConvexSet
import OAI.NumberTheory.Langlands.Concave.MoreauMap
import OAI.NumberTheory.Langlands.Concave.MoreauEnvelope

/-!
# Pair activations and the axes of Ports

A balcony relates a pair of torches to the scalar `Ports.ax` coordinates.
Here and later we work in just one orientation; mirroring swaps axes
at a lower level (of the Grove). We'll need to activate into racks
with different coordinate ordering, hence we generalize the placement.
We show that the projection rule of §44 follows.

-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SR

open _root_.Filter
open scoped Topology

open Cal

variable {κ : Type} {E : κ → Type} {G : Grove E}
variable {a b c : Rack E}

abbrev Grove.ground (G : Grove E) : Ground where
  X := G.X (.nil E)
  o := G.o _

/-- An ordered pair with horizontal first. -/
structure Couple (T : Torch G a) (U : Torch G b) : Prop extends T.Pair U where
  h : T.side = false
  v : U.side = true

variable {ι : Type} [Fintype ι] [DecidableEq ι]

structure Balcony (T : Torch G a) (U : Torch G b) (j : Join a b c)
    (p : Ports ι G.ground) where
  ok : Couple T U
  showAt : G.X c → p.D.X
  iso : Isometry showAt
  env (i) (x) {t} : 0 < t →
    (side p.D.d i).M t (showAt x) = (side (G.d c) i).M t x
  surplus (x) {r s} : 0 < r → 0 < s →
    p.D.d.surplus r s (showAt x) = (G.d c).surplus r s x
  ax (x s r) : p.ax x s r = showAt (duet T U j x (-s/2) (-r/2))

variable {T : Torch G a} {U : Torch G b} {j : Join a b c}

namespace Couple

lemma h_duet (o : Couple T U) (j : Join a b c) (x s r) {t} (ht : 0 < t) :
    (G.d c).h.M t (duet T U j x s r) =
      (G.d a).h.M t (T.act (.start _) x s) := by
  have e := o.right.env j (T.act (.start _) x s) r ht
  rw [← o.sides,o.h] at e
  exact e

lemma v_duet (o : Couple T U) (j : Join a b c) (x s r) {t} (ht : 0 < t) :
    (G.d c).v.M t (duet T U j x s r) =
      (G.d b).v.M t (U.act (.start _) x r) := by
  rw [o.swap]
  have e := o.left.env j.swap (U.act (.start _) x r) s ht
  rw [← o.symm.sides,o.v] at e
  exact e

end Couple
namespace Balcony

open Langlands

variable {p : Ports ι G.ground}
variable (B : Balcony T U j p)

lemma H (B : Balcony T U j p) (x s) {t} (ht : 0 < t) :
    p.H x t s = (G.d a).h.M t (T.act (.start _) x (-s/2)) := by
  rw [Ports.H,B.ax]
  exact (B.env false _ ht).trans (B.ok.h_duet j _ _ _ ht)

lemma V (B : Balcony T U j p) (x r) {t} (ht : 0 < t) :
    p.V x t r = (G.d b).v.M t (U.act (.start _) x (-r/2)) := by
  rw [Ports.V,B.ax]
  exact (B.env true _ ht).trans (B.ok.v_duet j _ _ _ ht)

lemma S (B : Balcony T U j p) (x s r) {t u} (ht : 0 < t) (hu : 0 < u) :
    p.S x t u s r = (G.d c).surplus t u (duet T U j x (-s/2) (-r/2)) / (t*u) := by
  rw [Ports.S,Deck.S,B.ax,B.surplus _ ht hu]

private lemma h_prox (x s r) {t} (ht : 0 < t) :
    p.D.d.h.prox t (p.ax x s r) =
      B.showAt (U.act j ((G.d a).h.prox t (T.act (.start _) x (-s/2))) (-r/2)) := by
  rw [B.ax]
  refine (prox_commute B.iso (fun _ ht x => B.env false x ht) _ ht).trans ?_
  have e := B.ok.right.prox j (T.act (.start _) x (-s/2)) (-r/2) ht
  rw [← B.ok.sides, B.ok.h] at e
  exact congrArg _ e

private lemma v_prox (x s r) {t} (ht : 0 < t) :
    p.D.d.v.prox t (p.ax x s r) =
      B.showAt (T.act j.swap ((G.d b).v.prox t (U.act (.start _) x (-r/2))) (-s/2)) := by
  rw [B.ax,B.ok.swap]
  refine (prox_commute B.iso (fun _ ht x => B.env true x ht) _ ht).trans ?_
  have e := B.ok.left.prox j.swap (U.act (.start _) x (-r/2)) (-s/2) ht
  rw [← B.ok.symm.sides,B.ok.v] at e
  exact congrArg _ e

lemma projection (B : Balcony T U j p) : p.Projection := by
  intro x u r α hu _ _
  let y := U.act (.start _) x (-r/2)
  obtain ⟨z,hz⟩ := B.ok.symm.project j.square_start.symm (-r/2)
    (interp y ((G.d b).v.prox u y) α)
  refine ⟨z, ?_⟩
  intro s
  have l (w) : dist (p.ax z s r) (B.showAt (U.act j w (-r/2))) ≤
      dist (interp (p.ax x s r) (p.D.d.v.prox u (p.ax x s r)) α)
        (B.showAt (U.act j w (-r/2))) := by
    rw [B.v_prox x s r hu, B.ax, B.ax, B.ok.swap, B.ok.swap j, ← B.iso.interp, B.iso.dist_eq,
      B.iso.dist_eq]
    unfold duet
    rw [←(B.ok.left.iso j.swap (-s/2)).interp]
    exact hz _ _
  dsimp only
  constructor
  · intro z'; rw [B.ax z']; exact l _
  · intro h hh; rw [B.h_prox x s r hh]; exact l _

end Balcony

/-! ### Total heat -/

variable {F : G.Heat} {R : ℝ}

namespace Grove.Heat.Law

lemma act (h : F.Law R) (lit : U.Lit) (j : Join a b c) (x s) {u} (hu : 0 ≤ u) :
    F.warm c (U.act j x s) u = U.act j (F.warm a x u) (s-u) := by
  have f : Faces (fun t => F.warm c (U.act j x t) u) (U.tip j) :=
    (lit.faces j x).parallel
      (fun _ _ => by rw [(h.iso _ hu).dist_eq,(lit.faces j x).ruler])
      (fun _ => Real.le_sqrt_of_sq_le (h.move _ _ hu).le)
  rw [sub_eq_add_neg s]
  refine congrFun (f.unique ((lit.faces j _).shift (-u)) (Chills.trans ?_
    (((lit.chills j _).shift (-u))).symm)) s
  simpa only [Chills, ←sub_eq_add_neg, ←h.split _ _ _ hu, (h.iso _ hu).dist_eq]
    using lit.chills j x

lemma duet_warm (h : F.Law R) (e : T.Pair U) (j : Join a b c) (x s r) {u} (hu : 0 ≤ u) :
    F.warm c (duet T U j x s r) u = duet T U j (F.warm _ x u) (s-u) (r-u) := by
  unfold duet
  rw [h.act e.right _ _ _ hu, h.act e.left _ _ _ hu]

lemma env_warm (h : F.Law R) (lit : U.Lit) (j : Join a b c)
    (i) (x s) {u t} (hu : 0 ≤ u) (ht : 0 < t) :
    (side (G.d c) i).M t (U.act j x s) ≤
      (side (G.d c) i).M (2*t) (U.act j (F.warm a x u) (s-u)) := by
  have cr : Concave.Carries (side (G.d c) i) (side (G.d c) i) (F.warm c · u) :=
    ⟨fun _ _ => ((h.iso c hu).dist_eq ..).le,
      fun _ e => (h.raises c i hu _ e).1, fun _ e => (h.raises c i hu _ e).2⟩
  rw [←h.act lit j _ _ hu]
  exact (cr.M_le ht _).trans (Concave.M_mono _ ht (by linarith) _)

end Grove.Heat.Law

lemma Balcony.warming {p : Ports ι G.ground}
    (B : Balcony T U j p) (h : F.Law R) {K} (hk : Real.sqrt R ≤ K) :
    p.Warming K := by
  intro x s u t hu ht
  refine ⟨F.warm _ x u, (dist_triangle _ x _).trans ?_, ?_⟩
  · have k0 := (Real.sqrt_nonneg _).trans hk
    rw [add_comm _ (K*u)]
    refine add_le_add (le_of_sq_le_sq ?_ (by positivity)) le_rfl
    have hn : G.mass (.nil E) = 0 := by simp [Grove.mass,Rack.nil]
    rw [h.move _ _ hu, hn,add_zero,mul_pow,mul_comm (K^2)]
    exact mul_le_mul_of_nonneg_left ((Real.sqrt_le_iff.mp hk).2) (sq_nonneg _)
  · have ht' : 0 < 2*t := by positivity
    rw [B.H _ _ ht,B.H _ _ ht',B.V _ _ ht,B.V _ _ ht',
      show -(s+2*u)/2 = -s/2-u by ring]
    exact add_le_add (h.env_warm B.ok.left _ false _ _ hu ht)
      (h.env_warm B.ok.right _ true _ _ hu ht)

end OAI.NumberTheory.Langlands.BlochKato.SR

/-!
# Reflecting a Grove

We keep the two orientations on *literally* the same spaces.
The deck Ports is shown in D-C order. Mirroring uses C-D order within the same rack.
-/

namespace OAI.NumberTheory.Langlands.BlochKato.SR

open _root_.Filter
open scoped Topology

open Cal

variable {κ : Type} {E : κ → Type} {G : Grove E}
variable {a b c : Rack E}


def Torch.flip (T : Torch G a) : Torch G.flip a := ⟨T.opp,T.tip⟩

variable {T : Torch G a} {U : Torch G b}

lemma Torch.Lit.flip (h : T.Lit) : T.flip.Lit where
  base := h.base.flip
  unit := h.unit
  speed := h.speed
  other j := by rw [Grove.flip_side]; simp only [opp,Torch.flip,Bool.not_not]; exact h.other j
  carry := h.carry
  spark j := by rw [Grove.flip_dom]; exact h.spark j

lemma Torch.Pair.flip (h : T.Pair U) : U.flip.Pair T.flip :=
  ⟨h.right.flip,h.left.flip,congrArg Bool.not h.symm.sides,h.symm.comm⟩

lemma Couple.flip (h : Couple T U) : Couple U.flip T.flip :=
  ⟨h.toPair.flip,congrArg Bool.not h.v,congrArg Bool.not h.h⟩

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma Balcony.mirror {p : Ports ι G.ground} {q : Ports ι G.flip.ground}
    {j : Join a b c} (A : Balcony T U j p) (B : Balcony U.flip T.flip j.swap q) :
    p.Mirror q where
  horiz x _ s ht := (A.H x s ht).trans (B.V x s ht).symm
  vert x _ r ht := (A.V x r ht).trans (B.H x r ht).symm
  both := by
    intro x u v s r hu hv
    rw [A.S _ _ _ hu hv,B.S _ _ _ hv hu,A.ok.swap,mul_comm u]
    congr 1
    exact ((G.d c).surplus_swap v u _).symm

end OAI.NumberTheory.Langlands.BlochKato.SR
