module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.MotionOne
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Homotopy
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Bubble.Ground
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.MV
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.CircleProduct

/-!
# Compact specialization on Betti cohomology

For a model with tube, with threaded punctured family, we construct
`spill` from tip cohomology to central cohomology via pick-map
restriction of classes on the logarithmic total space.

* Invariant under one turn.
* Restriction at marked logarithmic points via tube.
* Agreement for a pullback with bridge, via any class on total.
* Naturality in coefficients.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

@[expose] public noncomputable section
open Set Metric Filter
open _root_.Topology Topology

namespace BSD.P6.PoGeo.Bubble

open CategoryTheory
open BSD.Common BSD.Plate BSD.Ad.Door
open scoped BSD.Common.Analytic
open Sing

section Pull
variable {W X Y : Type} [TopologicalSpace W] [TopologicalSpace X] [TopologicalSpace Y]
  {f : X → Y} {a : W → X} {g : W → Y} {M : Type} [AddCommGroup M]

lemma bPull_twice (ha : Continuous a) (hf : Continuous f) (hg : Continuous g)
    (e : ∀ w, f (a w) = g w) (y : Betti Y M) :
    bPull ha M (bPull hf M y) = bPull hg M y := by
  rw [bPull_bPull, bPull_congr (hf.comp ha) hg M e]

lemma pull_homotopic (h : Continuous f) (f' : X → Y) (h' : Continuous f')
    (p : ContinuousMap.Homotopic ⟨_, h⟩ ⟨_, h'⟩) (y : Betti Y M) :
    bPull h M y = bPull h' M y :=
  congrArg (fun φ : (Betti Y M).Hom (Betti X M) => φ y) (bPull_homotopic p M)

end Pull

open BSD.Common.TruncPath

variable {L : Latch} {Y : QP L.R} {A : QP L.K} (m : Model L Y A)
    (t : Tip L.U) (h : Y.Threaded (Log.line L))
    (M : Type) [AddCommGroup M]

namespace Log

variable (Y)

/-- Restriction to tip fiber from logarithmic total. -/
abbrev eval : (Betti (total t Y) M).Hom (Y.B (L.minus.atPoint t.base) M) :=
  bPull (Y.space.continuous_incl (param t) (base t)) M

variable {Y}

attribute [local instance] contractible

include h in
lemma bijective_eval : Function.Bijective (eval Y t M) :=
  (h.pull _ (cont t)).toFiber_bijective M (base t)

lemma eval_linear (R : Type) [CommRing R] [Module R M] :
    (eval Y t M).Linear R := bPull_linear (Y.space.continuous_incl (param t) (base t)) _ _

variable {M}

lemma eval_coeff {N : Type} [AddCommGroup N] (u : M →+ N) (x) :
    eval Y t N (bCoeff _ u x) = bCoeff _ u (eval Y t M x) :=
  bPull_bCoeff ..

lemma move_eval (b : Base t) (p : Path (base t) b) (x) :
    h.motionQ M (.mk (p.map (cont t))) (eval Y t M x) =
      bPull (Y.space.continuous_incl (param t) b) M x :=
  h.motionQ_restrict M (cont t) (.mk p) x

lemma turn_eval (x) :
    h.motionQ M (Loop.arc t.turn) (eval Y t M x) =
      eval Y t M (bPull (continuous_shift t Y) M x) := by
  let p := PathConnectedSpace.somePath (base t) (step t (base t))
  rw [← path_turn t p]
  refine (move_eval t h _ p x).trans ?_
  exact (bPull_bPull (Y.space.continuous_incl (param t) (base t)) (continuous_shift t Y) x).symm

end Log

namespace Model

/-- Compact specialization ("spill") to the chosen central fiber. -/
def spill :
    (Y.B (L.minus.atPoint t.base) M).Hom (A.B L.σ M) :=
  (bPull (m.continuous_pick t) M).comp
    ((Log.eval Y t M).inverse (Log.bijective_eval t h M))

lemma spill_linear (R : Type) [CommRing R] [Module R M] :
    (m.spill t h M).Linear R :=
  DG.Hom.Semilinear.comp (bPull_linear (m.continuous_pick t) M R) <|
    DG.Hom.Linear.inverse (Log.eval_linear t M R) (Log.bijective_eval t h M)

variable {M}

lemma spill_eval (x) :
    m.spill t h M (Log.eval Y t M x) = bPull (m.continuous_pick t) M x :=
  congrArg (bPull (m.continuous_pick t) M) (DG.Hom.inverse_apply _ (Log.bijective_eval t h M) x)

lemma spill_coeff {N : Type} [AddCommGroup N] (u : M →+ N) (x) :
    m.spill t h N (bCoeff _ u x) = bCoeff _ u (m.spill t h M x) := by
  obtain ⟨x, rfl⟩ := (Log.bijective_eval t h M).surjective x
  rw [← Log.eval_coeff, spill_eval, spill_eval, bPull_bCoeff]
  rfl

lemma spill_turn (x) :
    m.spill t h M (h.motionQ M (Loop.arc t.turn) x) = m.spill t h M x := by
  obtain ⟨x, rfl⟩ := (Log.bijective_eval t h M).surjective x
  rw [Log.turn_eval, spill_eval, spill_eval, bPull_bPull]
  exact (pull_homotopic _ _ _ (m.pick_shift t) _).symm

lemma spill_restrict {z : ℂ} (hz : t.floor < z.im) {s : L.U} {p : PathQ t.base s}
    (hp : t.mark z = ⟨s, p⟩) (x) :
    bRes (m.T.domain s) M (m.spill t h M x) =
      bPull (m.continuous_sectionAt s) M (h.motionQ M p x) := by
  have := Log.contractible t
  let b := Log.of t z hz
  let γ := PathConnectedSpace.somePath (Log.base t) b
  cases hp.symm.trans (Log.mark_eq t b γ)
  obtain ⟨x, rfl⟩ := (Log.bijective_eval t h M).surjective x
  rw [spill_eval]
  erw [Log.move_eval t h b γ x]
  exact (bPull_bPull ..).trans ((pull_homotopic _ _ _ (m.pick_fiber t b) _).trans
    (bPull_bPull ..).symm)

end Model

namespace Bridge

variable {m t M}
variable {E F : Type} [TopologicalSpace E] [TopologicalSpace F]
    {z : E → ℂ} {c d : E} (B : Bridge t z c d) (C : Cart m z F)

include B in
lemma spill_punct (hr : (L.minus.atPoint t.base).comp L.minus.C = L.σ)
    (hd : z d = L.minus.atPoint t.base L.minus.z) (x) :
    m.spill t h M (bPull (C.continuous_punct hr d hd) M x) =
      bPull (C.continuous_center c B.center) M x := by
  have : Log.eval Y t M (bPull (B.continuous_carry C) M x)
      = bPull (C.continuous_punct hr d hd) M x :=
    bPull_twice (Y.space.continuous_incl (Log.param t) (Log.base t))
      (B.continuous_carry C) (C.continuous_punct hr d hd) (fun y => B.carry_tip C y hr hd) x
  rw [← this, m.spill_eval, bPull_bPull]
  exact (pull_homotopic _ _ _ (B.carry_pick C) _).symm

end Bridge
end BSD.P6.PoGeo.Bubble
end

/-!
## Cohomology of two-step ramification

We start with the rewind lemma: a mod-n class on the punctured space
of a rewindable family extends across zero after base change by n-th power.
Apply to the two-step tower, and deduce specialization.
-/

@[expose] public noncomputable section
open Set Metric Filter
open _root_.Topology Topology

namespace BSD.P6.PoGeo.Bubble

open CategoryTheory
open BSD.Common BSD.Plate BSD.Ad.Door
open scoped BSD.Common.Analytic
open Sing

namespace Rewind

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {R : Type} [CommRing R]
    (n : ℕ+) (kill : (n.val : R) = 0)

include kill

lemma powered {x : Y → X} (hx : Continuous x) {θ : Y → Circle} (hθ : Continuous θ)
    (a : Betti (X × Circle) R) :
    bPull (hx.prodMk (hθ.pow (n : ℕ))) R a =
      bPull (hx.prodMk (continuous_const (y := 1))) R a := by
  have e := congrArg (bPull (hx.prodMk hθ) R) (bPull_prod_circle_pow n kill 1 a)
  rw [bPull_bPull, bPull_bPull] at e
  exact e

variable {p : X → ℂ} (r : Rewind p)
    {q : Y → ℂ}

/-- Pull a class to the near-region, where the point can be rewound
into punctured locus along positive real radius. -/
def nearby (a : Betti {x : X // p x ≠ 0} R) : Betti r.near R :=
  bPull (continuous_id.prodMk (continuous_const (y := 1))) R
    (bPull r.continuous_turn R a)

lemma nearby_match {x : Y → r.near} (hx : Continuous x) (hp : Continuous p)
    (ne : ∀ y, p (x y) ≠ 0)
    (hq : Continuous q) (h : ∀ y, p (x y) = q y ^ (n : ℕ))
    (a : Betti {x : X // p x ≠ 0} R) :
    bPull ((continuous_subtype_val.comp hx).subtype_mk ne) R a =
      bPull hx R (r.nearby a) := by
  have qne y : q y ≠ 0 := fun eq ↦ ne y ((h y).trans <| by rw [eq, zero_pow n.ne_zero])
  obtain ⟨θ, hθ, H⟩ := r.rotate_pow hx hp ne _ hq qne h
  calc
    _ = _ := pull_homotopic _ _ _ H a
    _ = bPull (hx.prodMk (hθ.pow (n : ℕ))) R (bPull r.continuous_turn R a) :=
      (bPull_bPull (hx.prodMk (hθ.pow (n : ℕ))) r.continuous_turn a).symm
    _ = _ := (powered n kill hx hθ (bPull r.continuous_turn R a)).trans
      (bPull_bPull hx (continuous_id.prodMk (continuous_const (y := 1)))
        (bPull r.continuous_turn R a)).symm

include r

/-- Extend pulled class across zero. -/
lemma extend {x : Y → X} (hx : Continuous x) (hp : Continuous p)
    (hq : Continuous q) (h : ∀ y, p (x y) = q y ^ (n : ℕ))
    (a : Betti {x : X // p x ≠ 0} R) :
    let U := {y | p (x y) ≠ 0}
    ∃ b : Betti Y R, bRes U R b =
      bPull ((hx.comp continuous_subtype_val).subtype_mk (fun y : U ↦ y.2)) R a := by
  intro U
  let V := x ⁻¹' r.near
  have cov : U ∪ V = univ := eq_univ_of_forall fun y ↦
    if h : p (x y) = 0 then Or.inr (r.mem_near _ h) else Or.inl h
  have MV := Sing.MV.opens (u := U) (isOpen_ne_fun (hp.comp hx) continuous_const)
    (r.isOpen_near.preimage hx) cov
  let i : V → r.near := fun y ↦ ⟨_, y.2⟩
  have hi : Continuous i := (hx.comp continuous_subtype_val).subtype_mk _
  let j : U → {x : X // p x ≠ 0} := fun y ↦ ⟨_, y.2⟩
  have hj : Continuous j := (hx.comp continuous_subtype_val).subtype_mk _
  have eq : bPull MV.cp R (bPull hj R a) =
      bPull MV.cs R (bPull hi R (r.nearby a)) := by
    rw [bPull_bPull, bPull_bPull]
    exact r.nearby_match n kill (hi.comp MV.cs) hp (fun y ↦ y.2.1)
      (hq.comp continuous_subtype_val) (fun y ↦ h y) a
  obtain ⟨b, e, _⟩ := (MV.co R).glue eq
  exact ⟨b, e⟩

/-- Extension criterion with arbitrary embedding onto punctured locus.
Compatibility after pullback to any space mapping there. -/
lemma extend_via {x : Y → X} (hx : Continuous x) (hp : Continuous p)
    (hq : Continuous q) (h : ∀ y, p (x y) = q y ^ (n : ℕ))
    {Z : Type} [TopologicalSpace Z] {j : Z → X}
    (hj : IsEmbedding j) (hr : range j = {x | p x ≠ 0})
    (a : Betti Z R) :
    ∃ b : Betti Y R, ∀ {D : Type} [TopologicalSpace D] {u : D → Y} {v : D → Z}
      (hu : Continuous u) (hv : Continuous v),
      (∀ d, x (u d) = j (v d)) → bPull hu R b = bPull hv R a := by
  have k (s : {x : X // p x ≠ 0}) : ∃ z, j z = s :=
    show _ ∈ range j from hr.symm ▸ s.2
  choose g hg using k
  have cg : Continuous g :=
    hj.isInducing.continuous_iff.mpr (by rw [show j ∘ g = Subtype.val from funext hg]
                                         exact continuous_subtype_val)
  obtain ⟨b, hb⟩ := r.extend n kill hx hp hq h (bPull cg R a)
  refine ⟨b, ?_⟩
  intro D _ u v hu hv he
  have ne d : p (x (u d)) ≠ 0 := by
    rw [he]
    exact show _ ∈ {x | p x ≠ 0} from hr ▸ mem_range_self _
  let U := {y | p (x y) ≠ 0}
  calc
    _ = bPull (hu.subtype_mk ne) R (bRes U R b) := (bPull_bPull ..).symm
    _ = _ := by
      rw [hb, bPull_bPull]
      exact bPull_twice _ _ _ (fun d ↦ hj.injective ((hg _).trans (he d))) a

end Rewind

namespace Ram

variable {L : Latch} {Y : QP L.R} {A : QP L.K}
    (r : Ram L) (m : Model L Y A)
    {R : Type} [CommRing R] (n : ℕ+)

abbrev Marks (Y : QP L.R) (R : Type) [CommRing R] :=
  ∀ (e : r.w.E) (q : r.J.R →+* ℂ), r.w.Over e q → Y.B (r.down q) R

def sectionOf (u : r.Marks Y R) (e : r.w.P) : Y.B (r.param e) R :=
  u _ _ (r.w.over_param e)

/-- We say a class upstairs represents the markings if it restricts
to each marked class over punctured parameters. When this holds we
will also compute its restrictions at centers. -/
def Represents (u : r.Marks Y R) (b : Betti (r.Last m n) R) : Prop :=
  ∀ c q h, bPull (r.continuous_restrictP m n c q h) R b =
    u (r.w.π n c) q h

lemma represents_intro {u : r.Marks Y R} {b}
    (h : ∀ c (e : r.w.P), r.w.π n c = e →
      ∀ h, bPull (r.continuous_restrictP m n c (r.w.param e) h) R b =
        r.sectionOf u e) :
    r.Represents m n u b := by
  intro c q hq
  obtain ⟨e, he, rfl⟩ : ∃ e : r.w.P, r.w.π n c = e ∧ r.w.param e = q :=
    ⟨⟨_, hq.ne⟩, rfl, hq.param⟩
  rw [h c e he]
  unfold sectionOf
  congr 1
  exact he.symm

/-- If the marked section on the punctured cover is the restriction
of a total class, then after the second ramification there is a
representing class on the total family including centers. -/
lemma represents_of_prelim (hn : (n.val : R) = 0)
    (u : r.Marks Y R) (x : Betti (r.Prelim Y) R)
    (hx : ∀ e, Y.toFiber r.param R e x = r.sectionOf u e) :
    ∃ b, r.Represents m n u b := by
  obtain ⟨rew⟩ := r.rewind m
  obtain ⟨b, hb⟩ := rew.extend_via n hn (r.lower_sq m n).continuous_fst
    (r.continuous_s m) (r.continuous_t m n) (r.lower_pow m n)
    (r.isEmbedding_j m) (r.range_j m) x
  refine ⟨b, r.represents_intro m n ?_⟩
  intro c e he h
  rw [← hx]
  exact hb _ (Y.space.continuous_incl _ _) (fun _ => r.lower_restrictP m n c e he _ _)

variable {r m n}

/-- For a bridge, spilling of the marked class over the tip
agrees with the restriction of any representing class at
the center. `E ▸ ...` casts the fiber from the point written in
root coordinates. -/
lemma Represents.spill {u : r.Marks Y R} {b} (hb : r.Represents m n u b)
    {t : Tip L.U} (h : Y.Threaded (Log.line L))
    {c d} (B : r.RootBridge n t c d) (hc : r.Center n c)
    (q : r.J.R →+* ℂ) (hq : r.w.Over (r.w.π n d) q)
    (E : r.down q = L.minus.atPoint t.base) :
    m.spill t h R (E ▸ u (r.w.π n d) q hq) =
      bPull (r.continuous_restrictC m n c hc) R b := by
  suffices f : ∀ (a : L.R →+* ℂ) (E : a = L.minus.atPoint t.base)
      (ha : a.comp L.minus.C = L.σ)
      (hd : r.z (r.w.π n d) = a L.minus.z),
      m.spill t h R (E ▸ bPull ((r.top m n).continuous_punct ha d hd) R b) =
        bPull (r.continuous_restrictC m n c hc) R b by
    rw [← hb _ q hq]
    exact f _ E (r.over_const hq) (r.over_z hq)
  rintro _ rfl ha hd
  exact (r.descend n t B).spill_punct h (r.top m n) ha hd b

end Ram
end BSD.P6.PoGeo.Bubble

end
end OAI.NumberTheory.BirchSwinnertonDyer
