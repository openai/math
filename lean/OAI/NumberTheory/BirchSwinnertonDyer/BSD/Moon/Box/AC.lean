module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Unit
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.BoxPush
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Local

/-!
# Finite approximations on boxdot

Over an algebraically closed field, a divisible A admits finite rank
operations (factoring additively through U in the graded world)
acting as local units on boxdot(A,B): after pullback, any given stalk
element or section is fixed by such an operation.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

@[expose] public noncomputable section

namespace BSD.Moon.Box.Approx

open CategoryTheory Plate DG

variable {X Y : Land} {p : Nat.Primes}

section

variable {A B C : Box X}

/-- Factors additively through U. -/
inductive Small (p : Nat.Primes) : A.raw B → Prop where
  | factor (a : A.raw (U p X)) (b : (U p X).raw B) : Small p (b.comp a)
  | add {u v} : Small p u → Small p v → Small p (u + v)

theorem Small.comp {u : B.raw C} (h : Small p u) (v : A.raw B) : Small p (u.comp v) := by
  induction h with
  | factor a b => exact .factor (a.comp v) b
  | add _ _ ih jh => exact ih.add jh

structure Tiny (p : Nat.Primes) (u : A.raw A) : Prop where
  deg : (A.raw A).Deg 0 u
  small : Small p u

theorem Tiny.zero : Tiny p (0 : A.raw A) :=
  ⟨deg_zero .., Small.factor 0 0⟩

theorem Tiny.join {u v : A.raw A} (h : Tiny p u) (j : Tiny p v) :
    Tiny p (u + v.comp (rid A - u)) :=
  ⟨h.deg.add (raw.deg_comp j.deg ((closed_rid A).deg.sub h.deg)),
    h.small.add (j.small.comp _)⟩

end

variable (p) in
/-- Left-slot action. -/
def act (f : Y ⟶ X) {A A' : Box X} (B : Box Y) :
    (A.raw A').Hom ((boxdot p (pull f A) B).raw (boxdot p (pull f A') B)) :=
  (boxdot.whiskerRight p B).comp (rp f)

section

variable {A A' A'' : Box X} {f : Y ⟶ X} {B : Box Y}

theorem act_comp (u : A.raw A') (v : A'.raw A'') :
    act p f B (v.comp u) = (act p f B v).comp (act p f B u) :=
  boxdot.whiskerRight_comp (rp f u) (rp f v)

@[simp] theorem act_rid : act p f B (rid A) = rid _ :=
  boxdot.whiskerRight_rid

theorem act_join (u v : A.raw A) (y) (z) :
    act p f B (u + v.comp (rid A - u)) y z =
    act p f B u y z + act p f B v y (z - act p f B u y z) := by
  rw [map_add,act_comp,map_sub,act_rid]
  rfl

theorem act_sym (u : A.raw A') (y) {a : A.stalk (f y)} {b : B.stalk y} {n}
    (ha : Killed p n a) (hb : Killed p n b) :
    act p f B u y (Cot.sym p n a b) = Cot.sym p n (u (f y) a) b := by
  rw [act, Hom.comp_apply, boxdot.whiskerRight_apply]
  exact dgCot.whiskerRight_sym _ ha hb

end

open Modular.Auto

variable {K : Type} [Field K] [Countable K] [IsAlgClosed K]
variable {A : Box (spec K)}

private theorem cardMap {C : Box (spec K)} {x} {i j k : ℤ} (e : i+k = j)
    {a : A.stalk x} {b : C.stalk x} (da : (A.stalk x).Deg i a)
    (db : (C.stalk x).Deg j b) (t : A.stalk x →+ C.stalk x) (h : t a = b) :
    ∃ u : A.raw C, (A.raw C).Deg k u ∧ u x a = b := by
  let s := ((C.stalk x).part j).comp (t.comp ((A.stalk x).part i))
  have ds : (A.stalk x).OfDeg (C.stalk x) k s := by
    intro r c dc
    by_cases h : i = r
    · subst r
      rw [e]
      exact deg_part ..
    · simp [s,dc.part,h]
  refine ⟨(germ x).inverse₀ (ac_germ ..) (iHom.ofDeg s ds),
    ((germ x).inverse₀ (ac_germ ..)).deg₀ (iHom.deg_ofDeg s ds), ?_⟩
  rw [← germ_apply, Hom.apply_inverse₀]
  change (C.stalk x).part j (t ((A.stalk x).part i a)) = b
  rw [da.eq,h,db.eq]

private theorem fix_stalk (d : A.IsDivisible)
    {x} {i} {a : A.stalk x} (da : (A.stalk x).Deg i a) (ta : Tors p a) :
    ∃ u : A.raw A, Tiny p u ∧ u x a = a := by
  obtain ⟨n,hn⟩ := ta.order
  obtain ⟨t,ht⟩ := PMod.read_exact hn
  obtain ⟨s,hs⟩ := PMod.send_gen (d x) a n
    (addOrderOf_dvd_iff_nsmul_eq_zero.mp (dvd_of_eq hn))
  have dg : ((U p (spec K)).stalk x).Deg 0 (PMod.gen n : PMod p) := single_deg _
  obtain ⟨u,du,hu⟩ := cardMap (add_neg_cancel i) da dg t ht
  obtain ⟨v,dv,hv⟩ := cardMap (zero_add i) dg da s hs
  exact ⟨v.comp u, ⟨by simpa using raw.deg_comp dv du, .factor ..⟩,
    by rw [raw.comp_apply, iHom.comp_apply, hu,hv]⟩

variable (p)

theorem fix_element (d : A.IsDivisible) {f : Y ⟶ spec K} {B : Box Y}
    (y : Y.Pt) (z : (boxdot p (pull f A) B).stalk y) :
    ∃ u, Tiny p u ∧ act p f B u y z = z := by
  let w := fun r : A.raw A => act p f B r y
  suffices ∀ r, (A.raw A).Deg 0 r → ∃ u, Tiny p u ∧ w u (w r z) = w r z by
    simpa [w] using this _ (closed_rid A).deg
  induction z using Cot.induction_deg with
  | sym n i j a b ha hb da _ =>
    intro r dr
    have hr := iHom.deg_iff.mp (raw.deg_iff.mp dr (f y))
    obtain ⟨u,hu,e⟩ := fix_stalk d (hr da) (ha.map _).tors
    refine ⟨u,hu,?_⟩
    unfold w
    erw [act_sym r y ha hb,act_sym (f := f) u y (ha.map (r (f y))) hb,e]
  | add z t ih jh =>
    intro r dr
    obtain ⟨u,hu,e⟩ := ih _ dr
    obtain ⟨v,hv,e'⟩ := jh (r - u.comp r) (dr.sub (raw.deg_comp hu.deg dr))
    unfold w at *
    rw [map_sub, act_comp] at e'
    refine ⟨_, hu.join hv, ?_⟩
    simp only [raw.sub_apply, iHom.sub_apply, raw.comp_apply, iHom.comp_apply] at e'
    erw [map_add (act p f B r y) z t, map_add (act p f B (u + v.comp (rid A - u)) y),
      act_join, act_join, e, sub_self, map_zero, add_zero, e']
    exact congrArg (_ + ·) ((add_comm _ _).trans (sub_add_cancel _ _))

variable {p}

section
variable {f : Y ⟶ spec K} {B : Box Y}

theorem improve (d : A.IsDivisible) {u : A.raw A} (hu : Tiny p u)
    (y : Y.Pt) (z : (boxdot p (pull f A) B).stalk y) :
    ∃ w, Tiny p w ∧ act p f B w y z = z ∧
      ∀ y t, act p f B u y t = t → act p f B w y t = t := by
  obtain ⟨v,hv,e⟩ := fix_element p d y (z - act p f B u y z)
  exact ⟨_, hu.join hv, by rw [act_join,e]; abel, fun _ _ h => by
    rw [act_join, h, sub_self, map_zero, add_zero]⟩

/-- On sections: maximize the open locus where the element is fixed. -/
theorem fix_sec (d : A.IsDivisible) (s : (boxdot p (pull f A) B).sec) :
    ∃ u, Tiny p u ∧ ∀ y, act p f B u y (s y) = s y := by
  obtain ⟨u,hu,m⟩ := exists_maximalFor_of_wellFoundedGT (Tiny p)
    (fun u => openLocus (fun y => act p f B u y (s y) = s y)) ⟨0,.zero⟩
  refine ⟨u,hu,fun y => ?_⟩
  obtain ⟨w,hw,e,h⟩ := improve d hu y (s y)
  exact openLocus.of_mem (m hw (openLocus.mono (fun _ => h _ _))
    ((((act p f B w).gl s.gl).eq_locus s.gl y).mpr e))

end
end BSD.Moon.Box.Approx

end

/-!
# Raw projection over algebraically closed point

For a degree-zero raw cartesian arrow B → C
(after pullback on B), left whiskering with a divisible A is again
raw cartesian. Over an algebraically closed field, test via sections
and use finite approximations on A to reduce to A=U.
-/

public noncomputable section

namespace BSD.Moon.Box

open CategoryTheory Plate

variable {K : Type} [Field K] [Countable K] [IsAlgClosed K]
variable {A B : Box (spec K)}
variable {Y : Land} {f : Y ⟶ spec K} {C : Box Y} {e : (pull f B).raw C}

theorem rawCart_ac (d : e.Closed 0) :
    RawCart f e ↔ Function.Bijective (rs e ∘ B.res f) := by
  refine ⟨fun h => h.bijective_sec, ?_⟩
  rw [rawCart_iff d]
  let h := cartPush f C
  have s : h.sec ∘ rs (h.lift e) = rs e ∘ B.res f := by
    ext t y
    simp only [Function.comp_apply,RawCart.sec_apply,rs_apply]
    exact congrArg (fun e => e y (t (f y))) (h.fac e)
  rw [← s, h.bijective_sec.of_comp_iff']
  intro m x
  rw [← (B.ac_eval x).of_comp_iff]
  exact ((push f C).ac_eval x).comp m

variable {p : Nat.Primes}

theorem RawPrimary.sec (c : C.RawPrimary p) : Moon.primary p C.sec := by
  intro s
  obtain ⟨n,hn⟩ := et_bound (fun n y => Killed p n (s y))
    (fun _ _ h _ e => e.mono h) (by
      intro R k y
      obtain ⟨n,hy⟩ := c y (s y)
      exact (p.val ^ n • s).gl.sep R (fun _ g hg => k g hg n) y hy)
  exact ⟨n,Box.sec.ext hn⟩

theorem boxdot.mem_range_unit_sec (s : C.sec) :
    s ∈ Set.range (rs (boxdot.unit p C)) ↔ Tors p s := by
  constructor
  · rintro ⟨t,rfl⟩
    exact ((rawPrimary_boxdot p _ _).sec t).map _
  intro h
  exact (boxdot.monic_unit.sec_mem_range s).mpr
    fun y => boxdot.mem_range_unit.mpr (h.map (C.eval y))

namespace Approx

variable (p) (h : RawCart f e)

private def someMap (p : Nat.Primes) (h : RawCart f e) (A : Box (spec K)) : (boxdot p A B).sec.Hom (boxdot p (pull f A) C).sec :=
  (boxdot.closed_whiskerLeft h.closed).sec.comp ((boxdot p A B).res f)

omit [IsAlgClosed K] in
private theorem someMap_apply (s : (boxdot p A B).sec) (y) :
    someMap p h A s y = boxdot.whiskerLeft p (pull f A) e y (s (f y)) := by rfl

variable {p}

omit [IsAlgClosed K] in
private theorem someMap_nat {A' : Box (spec K)} (u : A.raw A') (s : (boxdot p A B).sec) :
    someMap p h A' (rs (act p (𝟙 _) B u) s) = rs (act p f C u) (someMap p h A s) := by
  ext y
  rw [someMap_apply, rs_apply, someMap_apply]
  have q := congrArg
    (fun m : (boxdot p (pull f A) (pull f B)).raw _ => m y (s (f y)))
    (boxdot.exchange_v (rp f u) h.closed.deg)
  rw [act,DG.Hom.comp_apply]
  erw [← boxdot.rp_whiskerRight] at q
  exact q

variable (p) in
omit [IsAlgClosed K] in
private theorem someMap_U : Function.Bijective (someMap p h (U p _)) := by
  have comm (s) :
      rs (boxdot.unit p C) (someMap p h (U p _) s) = h.sec (rs (boxdot.unit p B) s) := by
    ext y
    simp only [rs_apply,RawCart.sec_apply]
    have q := congrArg
      (fun m : (boxdot p (U p Y) (pull f B)).raw C => m y (s (f y)))
      (boxdot.unit_natural e)
    rw [← boxdot.rp_unit] at q
    exact q
  constructor
  · intro s t eq
    exact (boxdot.monic_unit (p := p)).sec_injective
      (h.bijective_sec.1 (by rw [← comm, ← comm,eq]))
  intro t
  obtain ⟨s,eq⟩ := h.bijective_sec.2 (rs (boxdot.unit p C) t)
  have hs : Tors p s := by
    rw [← tors_map_iff h.bijective_sec.1,eq]
    exact (boxdot.mem_range_unit_sec _).mp ⟨t,rfl⟩
  obtain ⟨a,rfl⟩ := (boxdot.mem_range_unit_sec _).mpr hs
  exact ⟨a, boxdot.monic_unit.sec_injective ((comm a).trans eq)⟩

variable (p) in
private theorem someMap_bij (a : A.IsDivisible) : Function.Bijective (someMap p h A) := by
  constructor
  · refine (injective_iff_map_eq_zero _).mpr (fun s hs => ?_)
    have step (u) (hu : Small p u) : rs (act p (𝟙 _) B (u : A.raw A)) s = 0 := by
      induction hu with
      | factor u v =>
        have m : rs (act p (𝟙 _) B u) s = 0 :=
          (someMap_U p h).1 (by rw [someMap_nat,hs,map_zero,map_zero])
        rw [act_comp,rs_comp,DG.iHom.comp_apply,m,map_zero]
      | add => simp [*]
    obtain ⟨u,hu,k⟩ := fix_sec (f := 𝟙 _) a s
    exact (sec.ext k).symm.trans (step u hu.small)
  · intro t
    have step (u : A.raw A) (hu : Small p u) :
        ∃ s, someMap p h A s = rs (act p f C u) t := by
      induction hu with
      | factor u v =>
        obtain ⟨w,hw⟩ := (someMap_U p h).2 (rs (act p f C u) t)
        exact ⟨_, by rw [act_comp,rs_comp,DG.iHom.comp_apply,← hw,← someMap_nat]⟩
      | add _ _ ih jh =>
        obtain ⟨s,hs⟩ := ih
        obtain ⟨r,hr⟩ := jh
        exact ⟨s+r, by simp [hs,hr]⟩
    obtain ⟨u,hu,k⟩ := fix_sec a t
    obtain ⟨s,hs⟩ := step u hu.small
    exact ⟨s, hs.trans (sec.ext k)⟩

end Approx

variable (p) in
theorem RawCart.ac_whiskerLeft (h : RawCart f e) (a : A.IsDivisible) :
    RawCart f (A := boxdot p A B) (boxdot.whiskerLeft p (pull f A) e) :=
  (rawCart_ac (boxdot.closed_whiskerLeft h.closed)).mpr (Approx.someMap_bij p h a)

end BSD.Moon.Box

end
end OAI.NumberTheory.BirchSwinnertonDyer
