module

public import OAI.AlgebraicGeometry.ZilberPink.Boundary.ReducedFlags
public import OAI.AlgebraicGeometry.ZilberPink.Boundary.Fiber

/-!
# Tubular arc

The family of arcs in the big domain defined by matching flags in the
Jacobi. Also holomorphicity for step action and local unipotent transport of
flags.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Boundary.Seed
open OAI.NumberTheory.Transcendence Groups
open Pink Matrix Set
open scoped ComplexOrder

variable {n : Type} [Fintype n] [DecidableEq n]
variable (S : Seed n)
open Filter Topology Analytic
open scoped PointedDomain
variable [Needs] [DomainLaws]
open Hodge
open scoped Plot

lemma mover (x : S.jac.dom) :
    ∃ v : S.jac.dom → S.jac.P, HolAt v x ∧
      ∀ᶠ y in 𝓝 x, S.lev (v y) = 1 ∧ Align (v y) (S.jac.h (S.zero (S.r y))) (S.jac.h y) := by
  obtain ⟨j,hj,hx⟩ := S.from_base x
  obtain ⟨a,-,ha,he⟩ := DomainLaws.flag_chart x
  let u (y) : S.J := a y * j
  have hu : HolAt u x := QGrp.regAt_mul ha regAt_const
  refine ⟨fun y => u y * (S.lev (u y))⁻¹,
    QGrp.regAt_mul hu (QGrp.regAt_inv ((S.lev.hol _).comp hu)), ?_⟩
  filter_upwards [he] with y hy
  have hu' : Align (u y) (S.jac.h S.jac.pt) (S.jac.h y) :=
    align_mul hy (by rw [← hx]; exact align_act hj _)
  refine ⟨by rw [map_mul,map_inv,S.lev_lev,mul_inv_cancel],align_mul hu' (align_inv ?_)⟩
  have eq (z) : (S.jac.h z).map S.lev = S.jac.h (S.zero (S.r z)) :=
    Hodge.ext (MonoidHom.ext (S.lev_h z))
  have := DomainLaws.align_map S.lev hu'
  rwa [eq,eq,S.r_base,S.zero_base] at this

variable (k : ℕ+)

omit [DomainLaws] [Needs] in
lemma step_hol (z) : HolAt (S.step k) z := Plot.regAt (S.step_regular k) _

lemma step_act_hol (p : ℂ × S.jac.dom) :
    HolAt (fun q => S.jac.act (S.step k q.1) q.2) p :=
  align_act_hol S.jac_inj ((S.step_hol k _).comp regAt_fst)
    regAt_snd (Eventually.of_forall fun _ => S.step_moves ..)

/-- Graph relation defining the arc. -/
def ArcAt (x) (z : ℂ) (b) :=
  Align (S.i (S.step k z)) ((S.jac.h x).map S.i) (S.big.pure.h b)

def tube : Set (S.jac.dom × ℂ) := {p | ∃ b, S.ArcAt k p.1 p.2 b}

def arc (x) (z : ℂ) :=
  open scoped Classical in
  if h : ∃ b, S.ArcAt k x z b then h.choose else S.big.pure.pt

omit [DomainLaws] in
lemma arc_flag {x z} (h : (x,z) ∈ S.tube k) : S.ArcAt k x z (S.arc k x z) := by
  change ∃ b, S.ArcAt k x z b at h
  rw [arc,dite_eq_left h]
  exact h.choose_spec

lemma of_arc {x z b} (h : S.ArcAt k x z b) :
    (x,z) ∈ S.tube k ∧ S.arc k x z = b :=
  ⟨⟨_,h⟩,align_unique S.big.prime.inj (S.arc_flag k ⟨_,h⟩) h⟩

lemma arc_open_hol {p} (hp : p ∈ S.tube k) :
    S.tube k ∈ 𝓝 p ∧ HolAt (fun q => S.arc k q.1 q.2) p := by
  obtain ⟨u,hut,hu,he⟩ := DomainLaws.flag_chart p.1
  obtain ⟨f,hf,hf'⟩ := align_family (t := p) (fun q => (S.jac.h q.1).map S.i)
    (fun q => S.i (u q.1)) (by rw [hut,map_one])
    ((S.i.hol _).comp (hu.comp regAt_fst))
    ((continuous_fst.continuousAt.eventually he).mono fun _ h => DomainLaws.align_map S.i h)
    ((S.i.hol _).comp ((S.step_hol k _).comp regAt_snd))
    (S.arc_flag k hp)
  exact ⟨mem_of_superset hf' (fun _ h => ⟨_,h⟩),
    hf.congr (hf'.mono fun _ h => (S.of_arc k h).2.symm)⟩

lemma tube_open : IsOpen (S.tube k) :=
  isOpen_iff_mem_nhds.mpr fun _ hp => (S.arc_open_hol k hp).1

lemma arc_hol : HolOn (fun q => S.arc k q.1 q.2) (S.tube k) :=
  fun _ hp => (S.arc_open_hol k hp).2

lemma arc_comp {x y z z' b b'} {g : S.J} {a : S.big.pure.P}
    (h : S.ArcAt k x z b)
    (hg : Align g (S.jac.h x) (S.jac.h y))
    (ha : Align a (S.big.pure.h b) (S.big.pure.h b'))
    (he : S.i (S.step k z' * g) = a * S.i (S.step k z)) : S.ArcAt k y z' b' := by
  have := align_mul (align_mul ha h) (align_inv (DomainLaws.align_map S.i hg))
  rwa [← he,map_mul,mul_inv_cancel_right] at this

lemma shift (u) {x z} (h : (x,z+u) ∈ S.tube k) :
    (S.jac.act (S.step k u) x,z) ∈ S.tube k ∧
      S.arc k (S.jac.act (S.step k u) x) z = S.arc k x (z+u) :=
  S.of_arc k (S.arc_comp k (S.arc_flag k h) (align_act (S.step_moves ..) _)
    (align_one.mpr rfl) (by rw [one_mul,S.step_add]))

lemma arcAt_act {g} (hg : g ∈ S.jac.moves) (hi : S.i g ∈ S.big.pure.moves)
    {x z b} (h : S.ArcAt k x z b) :
    S.ArcAt k (S.jac.act g x) (S.mj g * z) (S.big.pure.act (S.i g) b) :=
  S.arc_comp k h (align_act hg _) (align_act hi _)
    (by rw [← S.conj_step,inv_mul_cancel_right,map_mul])

lemma arcAt_add {u} (hi : S.i (S.step k u) ∈ S.big.pure.moves)
    {x z b} (h : S.ArcAt k x z b) :
    S.ArcAt k x (u+z) (S.big.pure.act (S.i (S.step k u)) b) :=
  S.arc_comp k h (align_one.mpr rfl) (align_act hi _) (by rw [mul_one,S.step_add,map_mul])

lemma arc_act {g} (hg : g ∈ S.jac.moves) (hi : S.i g ∈ S.big.pure.moves)
    {x z} (h : (x,z) ∈ S.tube k) :
    (S.jac.act g x, S.mj g * z) ∈ S.tube k ∧
    S.arc k (S.jac.act g x) (S.mj g * z) = S.big.pure.act (S.i g) (S.arc k x z) :=
  S.of_arc k (S.arcAt_act k hg hi (S.arc_flag k h))

lemma arc_align {g} (hm : S.mj g = 1)
    {x y z b b'} (h : S.ArcAt k x z b) (h' : S.ArcAt k y z b') :
    Align (S.i g) (S.big.pure.h b) (S.big.pure.h b') ↔
    Align g (S.jac.h x) (S.jac.h y) := by
  rw [← DomainLaws.align_inj S.i S.i_inj g]
  have c : Commute g (S.step k z) := by
    rw [Commute,SemiconjBy, ← mul_inv_eq_iff_eq_mul,S.conj_step,hm,Units.val_one,one_mul]
  have d := c.map S.i.hom
  constructor
  · intro a
    have := align_mul (align_inv h') (align_mul a h)
    rwa [d.eq,inv_mul_cancel_left] at this
  · intro a
    have := align_mul (align_mul h' a) (align_inv h)
    rwa [← d.eq,mul_inv_cancel_right] at this

lemma arc_inj {x y z} (h : (x,z) ∈ S.tube k) (h' : (y,z) ∈ S.tube k)
    (e : S.arc k x z = S.arc k y z) : x = y := by
  apply align_unique S.jac_inj (align_one.mpr (Eq.refl (S.jac.h x).F))
  rw [← S.arc_align k (map_one _) (S.arc_flag k h) (S.arc_flag k h'),e,map_one,align_one]

end OAI.AlgebraicGeometry.ZilberPink.Boundary.Seed
