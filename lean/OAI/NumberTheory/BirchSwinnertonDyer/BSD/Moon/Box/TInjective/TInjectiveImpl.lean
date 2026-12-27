module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.AC
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Baer
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Serre
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Finitary

/-!
# Injective primary part

Here we invoke local noetherianity. See `TInjective`.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.TInjective

open CategoryTheory Plate

variable {X Y : Land} {G B I : Box X}

/-! Uniform torsion bound. -/

private theorem cmul {u : G.raw B} (c : u.Closed 0) (n : ℕ) : (n • u).Closed 0 :=
  ⟨by rw [DG.Deg, map_nsmul,c.deg.eq], by rw [DG.Cycle, map_nsmul,c.cyc.eq,smul_zero]⟩

variable (p : Nat.Primes)

private theorem bound (g : Noeth G) (a : G.raw B) :
    ∃ n, ∀ x t, Tors p (a x t) → Killed p n (a x t) := by
  let F (n : ℕ) := (cmul (closed_rid B) (p.val^n)).ker
  have h : Monotone F := fun _ _ l _ _ k => Killed.mono k l
  obtain ⟨n,s⟩ := g.holds_range a F h.directed_le
  exact ⟨n,fun x t k => k.elim (s x t)⟩

/-! Push preserves primary. -/

theorem push {p : Nat.Primes} {f : Y ⟶ X} {C : Box Y} {e : (pull f B).raw C}
    (h : RawCart f e) (c : RawPrimary p C) : RawPrimary p B := by
  intro x t
  induction t using DG.induction with
  | add _ _ a b => exact a.add b
  | deg i t d =>
    obtain ⟨G,⟨g,_⟩,a,_,s,rfl⟩ := noeth_germGen B x i t d
    obtain ⟨n,k⟩ := bound p (g.pull f) (e.comp (rp f a))
    have z : p.val ^ n • a = 0 := h.cancel (by
      rw [map_nsmul, raw.comp_nsmul, map_zero, raw.comp_zero]
      exact raw.ext' (fun y t => k y t (c y _)))
    exact ⟨n,congrArg (fun a : G.raw B => a x s) z⟩

/-! Primary part of inj remains inj. -/

private theorem desc (i : Inj I) {u : G.raw B} (c : u.Closed 0)
    (a : G.raw I) (h : ∀ x t, u x t = 0 → a x t = 0) :
    ∃ w : B.raw I, w.comp u = a := by
  obtain ⟨r,rfl⟩ := c.epic_rangeRestrict.exists_desc c.closed_rangeRestrict.deg a
    (fun x t k => h x t (congrArg Subtype.val k))
  obtain ⟨w,rfl⟩ := i.extend c.range.closed_ι.deg c.range.monic_ι r
  exact ⟨w,rfl⟩

theorem tors (i : Inj I) : Inj (boxdot p (U p X) I) := by
  refine of_baer _ (fun _ => And.right) noeth_germGen ?_
  rintro G ⟨g,_⟩ S _ v -
  obtain ⟨a,ea⟩ := i.extend S.closed_ι.deg S.monic_ι ((boxdot.unit p I).comp v)
  obtain ⟨n,k⟩ := bound p g a
  obtain ⟨b,eb⟩ := desc i (cmul S.closed_π (p.val ^ n)) (p.val ^ n • a) (by
    intro x t h
    have hx : p.val ^ n • t ∈ S x :=
      (S.π_eq_zero ..).mp ((map_nsmul ..).trans h)
    apply k x t
    apply (tors_shift (m := n)).mp
    rw [← map_nsmul]
    exact boxdot.mem_range_unit.mp ⟨v x ⟨_,hx⟩,
      congrArg (fun u => u x ⟨_,hx⟩) ea.symm⟩)
  have z : p.val ^ n • (a - b.comp S.π) = 0 := by
    rw [smul_sub, ← eb, raw.comp_nsmul, sub_self]
  obtain ⟨w,ew⟩ := boxdot.monic_unit.exists_lift boxdot.closed_unit.deg
    (a - b.comp S.π) (fun x t => boxdot.mem_range_unit.mpr
      ⟨n,congrArg (fun u : G.raw I => u x t) z⟩)
  refine ⟨w,boxdot.monic_unit.cancel ?_⟩
  rw [← raw.comp_assoc, ew,raw.sub_comp,ea,raw.comp_assoc,
    S.π_comp_ι,raw.comp_zero,sub_zero]

/-! Approximation. -/

open Approx

variable {K : Type} [Field K] [Countable K] [IsAlgClosed K] {A : Box (spec K)}

private theorem fixMap {p : Nat.Primes} {f : X ⟶ spec K} (a : A.IsDivisible)
    (g : Noeth G) {v : G.raw (boxdot p (pull f A) I)} {j}
    (d : (G.raw _).Deg j v) :
    ∃ u, Tiny p u ∧ (act p f I u).comp v = v := by
  let F (u : {u : A.raw A // Tiny p u}) :=
    (Noeth.closed_grade
      (((raw.deg_comp ((act p f I).deg₀ u.2.deg) d).cast (zero_add _)).sub d)).ker
  have mem (u) (x : X.Pt) (t : G.stalk x) :
      t ∈ F u x ↔ act p f I u.1 x (v x t) = v x t := sub_eq_zero
  have := g.graded
  obtain ⟨u,_,m⟩ := exists_maximalFor_of_wellFoundedGT (fun _ => True) F
    ⟨⟨0,.zero⟩, trivial⟩
  refine ⟨u.1,u.2,raw.ext' fun x t => (mem u x t).mp ?_⟩
  obtain ⟨w,hw,e,h⟩ := improve a u.2 x (v x t)
  have l : F u ≤ F ⟨w,hw⟩ := fun _ _ ht => (mem ..).mpr (h _ _ ((mem ..).mp ht))
  exact m trivial l x ((mem ..).mpr e)

theorem ac (f : X ⟶ spec K) (a : A.IsDivisible) (i : Inj I) :
    Inj (boxdot p (pull f A) I) := by
  refine of_baer _ (fun _ => And.right) noeth_germGen ?_
  rintro G ⟨g,_⟩ S _ v d
  obtain ⟨u,tu,fix⟩ := fixMap a (g.sub S) d
  rw [← fix]
  obtain ⟨-,tu⟩ := tu
  clear fix
  induction tu with
  | factor r s =>
    obtain ⟨b,h⟩ := (tors p i).extend S.closed_ι.deg S.monic_ι
      ((act p f I r).comp v)
    refine ⟨(act p f I s).comp b, ?_⟩
    erw [act_comp,raw.comp_assoc,h]
    rfl
  | add _ _ ih jh =>
    obtain ⟨b,h⟩ := ih
    obtain ⟨c,k⟩ := jh
    exact ⟨b + c,by rw [raw.add_comp,h,k,map_add,raw.add_comp]⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.TInjective
