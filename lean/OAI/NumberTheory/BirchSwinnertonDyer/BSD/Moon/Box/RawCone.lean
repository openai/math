module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Seed
public import Mathlib.Algebra.Exact.Basic

/-!
# Raw cone diagrams
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box

open Plate CategoryTheory

variable {X : Land} {A B C T : Box X}

/--
Presentation of `C` as a mapping cone. Think `C = A[1] ⊕ B`,
with `v,w` inclusion of `B` and projection onto `A[1]` respectively,
and block-triangular differential with off-diagonal `u`.
-/
structure RawCone (u : A.raw B) (v : B.raw C) (w : C.raw A) : Prop where
  cu : u.Closed 0
  cv : v.Closed 0
  cw : w.Closed 1
  zero : w.comp v = 0
  split : ∃ s : C.raw B, ∃ t : A.raw C,
    (C.raw B).Deg 0 s ∧ (A.raw C).Deg (-1) t ∧
    s.comp v = rid B ∧ w.comp t = rid A ∧
    t.comp w + v.comp s = rid C ∧
    (C.raw B).d s = -(u.comp w) ∧ (A.raw C).d t = v.comp u

variable {u : A.raw B} {v : B.raw C} {w : C.raw A}

theorem RawCone.inj (r : RawCone u v w) (a : A.Inj) (b : B.Inj) : C.Inj := by
  obtain ⟨s,t,_,_,_,_,h,_,_⟩ := r.split
  constructor
  intro S T f df mf x
  obtain ⟨y,hy⟩ := a.extend df mf (w.comp x)
  obtain ⟨z,hz⟩ := b.extend df mf (s.comp x)
  refine ⟨t.comp y + v.comp z, ?_⟩
  simpa [hy,hz] using congrArg (·.comp x) h

/-! ## Exactness at the homotopy level -/

def kpost (g : (B.raw C).H) : (A.raw B).H →+ (A.raw C).H :=
  kcompPair g

def kpre (f : (A.raw B).H) : (B.raw C).H →+ (A.raw C).H :=
  kcompPair.toAddMonoidHom.flip f

@[simp] theorem kpost_apply (g : (B.raw C).H) (f : (A.raw B).H) :
    kpost g f = kcomp g f := rfl

@[simp] theorem kpre_apply (f : (A.raw B).H) (g : (B.raw C).H) :
    kpre f g = kcomp g f := rfl

structure KExact (f : (A.raw B).H) (g : (B.raw C).H) : Prop where
  post (T : Box X) : Function.Exact (kpost (A:=T) f) (kpost g)
  pre (T : Box X) : Function.Exact (kpre (C:=T) g) (kpre f)

/--
A bracket criterion for exactness against all homotopy classes.

Assume `u` followed by `v` is nullhomotopic. A third map `w`
and two nullhomotopies `q, r` exhibit the identity on the middle
term as the bracket of `v`, `w`, and (the parity sign twist of) `u`.
This implies exactness: a cycle `x` to B for which `v.comp x = d n`
lifts through `u` up to homotopy, as `q.comp x - (odd w).comp n`;
likewise dually.
-/
theorem kExact_of_bracket (cu : (A.raw B).Cycle u) (cv : (B.raw C).Cycle v)
    (cw : (C.raw A).Cycle w)
    (z : (A.raw C).Boundary (v.comp u))
    (q : B.raw A) (r : C.raw B)
    (dq : (B.raw A).d q = w.comp v)
    (dr : (C.raw B).d r = ((A.raw B).odd u).comp w)
    (e : u.comp q - r.comp v = rid B) :
    KExact ((A.raw B).cl u cu) ((B.raw C).cl v cv) := by
  have hz : kcomp ((B.raw C).cl v cv) ((A.raw B).cl u cu) = 0 := by simpa
  constructor
  · intro T x
    refine ⟨?_, ?_⟩
    · obtain ⟨x,cx,rfl⟩ := DG.exists_cl _ x
      rw [kpost_apply, kcomp_cl, DG.cl_eq_zero]
      rintro ⟨n,dn⟩
      let y := q.comp x - ((C.raw A).odd w).comp n
      have cy : (T.raw A).Cycle y := by
        simp [DG.Cycle, y, raw.d_comp, dn, dq, DG.d_odd, cw.eq, cx.eq]
      refine ⟨(T.raw A).cl y cy, ?_⟩
      rw [kpost_apply, kcomp_cl, DG.cl_eq]
      refine ⟨((C.raw B).odd r).comp n, ?_⟩
      have hx : u.comp (q.comp x) - r.comp (v.comp x) = x := by
        simpa using congrArg (·.comp x) e
      simp [raw.d_comp, dn, dr, DG.d_odd, raw.odd_comp, y]
      rw [sub_eq_iff_eq_add.mp hx]; abel
    · rintro ⟨x,rfl⟩
      rw [kpost_apply, kpost_apply, ← kcomp_assoc, hz, kzero_comp]
  · intro T x
    refine ⟨?_, ?_⟩
    · obtain ⟨x,cx,rfl⟩ := DG.exists_cl _ x
      rw [kpre_apply, kcomp_cl, DG.cl_eq_zero]
      rintro ⟨n,dn⟩
      let y := -(x.comp r + ((A.raw T).odd n).comp w)
      have cy : (C.raw T).Cycle y := by
        simp [DG.Cycle, y, raw.d_comp, dn, dr, DG.d_odd, raw.odd_comp, cw.eq, cx.eq]
      refine ⟨(C.raw T).cl y cy, ?_⟩
      rw [kpre_apply, kcomp_cl, DG.cl_eq]
      refine ⟨-(n.comp q), ?_⟩
      have hx : x.comp (u.comp q) - x.comp (r.comp v) = x := by
        simpa using congrArg x.comp e
      simp [raw.d_comp, dn, dq, y]
      rw [sub_eq_iff_eq_add.mp hx]; abel
    · rintro ⟨x,rfl⟩
      rw [kpre_apply, kpre_apply, kcomp_assoc, hz, kcomp_zero]

namespace RawCone

theorem kleft (r : RawCone u v w) :
    KExact ((C.raw A).cl w r.cw.cyc) ((A.raw B).cl u r.cu.cyc) := by
  obtain ⟨s,t,_,_,_,wt,_,ds,dt⟩ := r.split
  exact kExact_of_bracket _ _ r.cv.cyc ⟨-s, by simp [ds]⟩ t 0 dt
    (by simp [r.cw.deg.odd, r.zero]) (by simp [wt])

theorem kmiddle (r : RawCone u v w) :
    KExact ((A.raw B).cl u r.cu.cyc) ((B.raw C).cl v r.cv.cyc) := by
  obtain ⟨s,t,_,_,sv,_,_,ds,dt⟩ := r.split
  exact kExact_of_bracket _ _ r.cw.cyc ⟨t,dt⟩ 0 (-s)
    (by simp [r.zero]) (by simp [ds,r.cu.deg.odd]) (by simp [sv])

theorem kright (r : RawCone u v w) :
    KExact ((B.raw C).cl v r.cv.cyc) ((C.raw A).cl w r.cw.cyc) := by
  obtain ⟨s,t,_,_,_,_,e,ds,dt⟩ := r.split
  exact kExact_of_bracket _ _ r.cu.cyc.neg (by simp [r.zero]) s (-t)
    (by simp [ds]) (by simp [dt,r.cv.deg.odd])
    (by simpa using (add_comm ..).trans e)

end RawCone

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box
