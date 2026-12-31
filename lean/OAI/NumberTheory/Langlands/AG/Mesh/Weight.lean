module

public import OAI.NumberTheory.Langlands.AG.Mesh.Resolve

/-!
# Euler characteristics of diagrams
-/

@[expose] public noncomputable section

open CategoryTheory
open Function

namespace OAI.NumberTheory.Langlands.AG.Mesh
variable {k : Type} [CommRing k] {X : Mesh k} {M N O : MD X}

namespace MD

def image (f : M ⟶ N) : MD X where
  obj x := ModuleCat.of _ (LinearMap.range (f.app x))
  map a := LinearMap.restrict (N.map a) (by
    rintro _ ⟨v,rfl⟩
    exact ⟨_,(f.nat a v).symm⟩)
  comp a b v := Subtype.ext (N.comp a b _)

lemma image_vanish (f : M ⟶ N) (h : N.Vanish) : (image f).Vanish :=
  fun _ x _ => Subtype.ext (h x _)

lemma image_ses {f : M ⟶ N} {g : N ⟶ O} (h : ∀ ⦃A⦄ (x : X.pt A), Exact (f.app x) (g.app x)) :
    SES (image f) N (image g) := by
  refine ⟨⟨fun _ => Submodule.subtype _, fun _ _ => rfl⟩,
    ⟨fun x => (g.app x).rangeRestrict, fun a _ => Subtype.ext (g.nat a _)⟩,
    fun _ x => ⟨Subtype.val_injective, fun v => ⟨?_, ?_⟩, LinearMap.surjective_rangeRestrict _⟩⟩
  · exact fun e => ⟨⟨v, (h x v).mp (congrArg Subtype.val e)⟩, rfl⟩
  · rintro ⟨⟨_,hv⟩, rfl⟩; exact Subtype.ext ((h x _).mpr hv)

end MD

/-- Wide subcategory. -/
structure Wide (ok : MD X → Prop) : Prop where
  vanish {M : MD X} : M.Vanish → ok M
  bij {M N : MD X} {f : M ⟶ N} : MD.Bij f → (ok M ↔ ok N)
  image {M N : MD X} (f : M ⟶ N) : ok M → ok N → ok (MD.image f)
  ext {M N O : MD X} : MD.SES M N O → ok M → ok O → ok N
  left {M N O : MD X} : MD.SES M N O → ok N → ok O → ok M
  right {M N O : MD X} : MD.SES M N O → ok M → ok N → ok O

namespace CD
open BComplex

def Good (ok : MD X → Prop) (P : CD X) := Bounded P ∧ ∀ n, ok (P.H n)

variable {ok : MD X → Prop} {P Q R : CD X}

lemma QI.good {f : P ⟶ Q} (e : QI f) (w : Wide ok) : Good ok P ↔ Good ok Q := by
  have a (n) : MD.Bij (f.H n) := fun _ x => e x n
  have b (n) : Vanish P n ↔ Vanish Q n := by
    constructor
    · intro h A x v
      obtain ⟨u,rfl⟩ := (a n x).2 v; rw [h x u, map_zero]
    · exact fun h _ x v => (a n x).1 ((h x _).trans (map_zero _).symm)
  simp only [Good, Bounded, b, w.bij (a _)]


lemma Acyclic.good (p : Acyclic P) (w : Wide ok) : Good ok P :=
  ⟨⟨0,0,fun n _ => p n⟩, fun n => w.vanish (p n)⟩

lemma vanish_single {n i : ℤ} (e : i ≠ n) : Vanish (M.single n) i :=
  fun _ _ => single_vanish _ _ _ e

lemma good_single (w : Wide ok) (m : ok M) (n) : Good ok (M.single n) := by
  refine ⟨⟨n,n,fun i e => vanish_single (by omega)⟩, fun i => ?_⟩
  obtain rfl|d := eq_or_ne i n
  · exact (w.bij (M.bij_unit i)).mp m
  · exact w.vanish (vanish_single d)

lemma Triangle.good (t : Triangle P Q R) (w : Wide ok) (p : Good ok P) (r : Good ok R) :
    Good ok Q := by
  obtain ⟨f,g,h,t⟩ := t
  constructor
  · obtain ⟨a,b,p⟩ := p.1; obtain ⟨c,d,r⟩ := r.1
    refine ⟨min a c,max b d,?_⟩
    intro n e A x v
    obtain ⟨u,rfl⟩ := ((t x).les.at2 n v).mp (r n (by omega) x _)
    exact (congrArg _ (p n (by omega) x u)).trans (map_zero _)
  intro n
  have m i := w.image (h.conn i) (r.2 _) (p.2 _)
  refine w.ext (MD.image_ses (f := f.H n) (g := g.H n) (fun _ x => (t x).les.at2 n)) ?_ ?_

  · obtain ⟨n,rfl⟩ : ∃ i, n = i+1 := ⟨_,(sub_add_cancel n 1).symm⟩
    exact w.right (MD.image_ses (fun _ x => (t x).les.at1 n)) (m n) (p.2 _)
  · exact w.left (MD.image_ses (g := h.conn n) (fun _ x => (t x).les.at3 n)) (r.2 _) (m n)


end CD

variable {G : Type*} [AddCommGroup G] [Module ℚ G] {ok : MD X → Prop}

namespace MD
structure Additive (ok : MD X → Prop) (val : MD X → G) : Prop where
  vanish {M : MD X} : M.Vanish → val M = 0
  ses {M N O : MD X} : ok M → ok N → ok O → SES M N O → val N = val M + val O
  eq {M N : MD X} {f : M ⟶ N} : ok M → Bij f → val M = val N
end MD

namespace CD

structure Additive (ok : MD X → Prop) (val : CD X → G) : Prop where
  acyclic {P} : Acyclic P → val P = 0
  triangle {P Q R} : Good ok P → Good ok Q → Good ok R → Triangle P Q R →
    val Q = val P + val R
  eq {P Q} {f : P ⟶ Q} : Good ok P → QI f → val P = val Q

def alt (a : ℤ → G) := ∑ᶠ n : ℤ, (-1 : ℚ)^n • a n



lemma alt_add {a b c : ℤ → G} (hb : (support b).Finite) (hc : (support c).Finite)
    (h : ∀ n, a n = b n + c n) : alt a = alt b + alt c := by
  simp only [alt, h, smul_add]
  exact finsum_add_distrib (hb.subset (support_smul_subset_right _ _))
    (hc.subset (support_smul_subset_right _ _))


def euler (val : MD X → G) (P : CD X) := alt (fun n => val (P.H n))

omit [Module ℚ G] in
lemma finite_support {a : ℤ → G} {P : CD X} (p : P.Bounded) (h : ∀ n, P.Vanish n → a n = 0) :
    (support a).Finite := by
  obtain ⟨l,u,w⟩ := p
  refine (Set.finite_Icc l u).subset fun n hn => ?_
  have : ¬ (n < l ∨ u < n) := fun e => hn (h n (w n e))
  exact ⟨by omega, by omega⟩


lemma alt_shift (a : ℤ → G) : alt (fun n => a (n+1)) = -alt a := by
  unfold alt
  rw [← finsum_neg_distrib]
  refine Eq.trans ?_ (finsum_comp_equiv (Equiv.addRight 1))
  apply finsum_congr
  intro n
  change _ = -((-1:ℚ)^(n+1) • _)
  rw [zpow_add₀ (by simp), zpow_one, mul_neg_one, neg_smul, neg_neg]
  rfl

lemma additive_euler (w : Wide ok) {v : MD X → G} (a : MD.Additive ok v) :
    Additive ok (euler v) where
  acyclic p := by
    unfold euler alt
    simp [fun n => a.vanish (p n)]
  eq p e := congrArg alt (funext fun n =>
    a.eq (f := CD.Hom.H _ n) (p.2 n) (fun _ x => e x n))
  triangle := by
    intro P Q R p q r t
    obtain ⟨f,g,h,t⟩ := t
    let i n := v (MD.image (f.H n))
    let j n := v (MD.image (g.H n))
    let k n := v (MD.image (h.conn n))
    have fi : (support i).Finite :=
      finite_support q.1 fun _ d => a.vanish (MD.image_vanish _ d)
    have fj : (support j).Finite :=
      finite_support r.1 fun _ d => a.vanish (MD.image_vanish _ d)
    have fk : (support k).Finite := finite_support r.1 fun n d => a.vanish (by
      rintro A x ⟨_,u,rfl⟩
      exact Subtype.ext ((congrArg _ (d x u)).trans (map_zero _)))
    have oi n := w.image (f.H n) (p.2 n) (q.2 n)
    have oj n := w.image (g.H n) (q.2 n) (r.2 n)

    have ok' n := w.image (h.conn n) (r.2 n) (p.2 _)
    have l : euler v Q = alt i + alt j := alt_add fi fj fun n =>
      a.ses (oi n) (q.2 n) (oj n) (MD.image_ses (fun _ x => (t x).les.at2 n))
    have m : euler v R = alt j + alt k := alt_add fj fk fun n =>
      a.ses (oj n) (r.2 n) (ok' n) (MD.image_ses (fun _ x => (t x).les.at3 n))
    have o : -euler v P = alt k + -alt i := by
      rw [euler, ←alt_shift, ←alt_shift]
      refine alt_add fk (fi.preimage (Equiv.addRight 1).injective.injOn) fun n => ?_
      exact a.ses (ok' n) (p.2 _) (oi _) (MD.image_ses (fun _ x => (t x).les.at1 n))
    rw [l,m,neg_eq_iff_eq_neg.mp o]
    abel


lemma euler_single {v : MD X → G} (a : MD.Additive ok v) (m : ok M) :
    euler v (M.single 0) = v M := by
  unfold euler alt
  rw [finsum_eq_single _ 0 (fun i h => by dsimp only; rw [a.vanish (vanish_single h), smul_zero])]
  simpa using (a.eq m (M.bij_unit 0)).symm

open BComplex
set_option backward.isDefEq.respectTransparency.types false in
lemma triangle_shift (P : CD X) : ∃ Z, Acyclic Z ∧ Triangle P Z P.shift := by
  let M : MD X := ⟨fun {_} _ => ModuleCat.of _ Unit, fun _ => 0, fun _ _ _ => rfl⟩
  refine ⟨M.single 0, ?_, ⟨fun _ => 0,fun _ => Rel.refl _⟩,
    ⟨fun _ => 0,fun _ => rel_ext fun x => by rw [comp_m,comp_m,zero_m,zero_m]; simp⟩, 𝟙 _, ?_⟩
  · rintro n
    obtain rfl|h := eq_or_ne n 0
    · rintro A x v
      obtain ⟨a,rfl⟩ := (M.bij_unit 0 x).2 v
      exact (congrArg _ (show a = 0 by rfl)).trans (map_zero _)
    · exact vanish_single h
  · intro A x
    exact ⟨outCone _, isEqv_of_bijective
      ⟨fun _ _ h => Prod.ext rfl h, fun v => ⟨(0,v),rfl⟩⟩, Rel.refl _, Rel.refl _⟩


lemma Eqv.qi {P Q : CD X} {f : P ⟶ Q} (e : Eqv f) : QI f := fun _ x => (e x).qi

omit [Module ℚ G] in
lemma Additive.shift_single (w : Wide ok) {a : CD X → G} (ha : Additive ok a) (m : ok M) (n : ℤ) :
    a (M.single (n+1)) = -a (M.single n) := by
  obtain ⟨Z,z,t⟩ := triangle_shift (M.single (n+1))
  have e := (M.eqv_shift n).qi
  have g := (e.good w).mpr (good_single w m n)
  rw [←ha.eq g e, eq_neg_iff_add_eq_zero, ←ha.triangle (good_single w m _) (z.good w) g t]
  exact ha.acyclic z

omit [Module ℚ G] in
lemma Additive.unique (w : Wide ok) {a b : CD X → G} (ha : Additive ok a) (hb : Additive ok b)
    (h : ∀ M : MD X, ok M → a (M.single 0) = b (M.single 0))
    {P} (p : Good ok P) : a P = b P := by
  suffices Good ok P ∧ a P = b P from this.2
  refine decompose (fun P => Good ok P ∧ a P = b P) ?_ ?_ ?_ P p.1 ?_
  · intro A B f e
    rw [←e.good w]
    exact and_congr_right fun g => by rw [ha.eq g e, hb.eq g e]
  · rintro A B C t ⟨g,u⟩ ⟨j,v⟩
    have i := t.good w g j
    exact ⟨i, by rw [ha.triangle g i j t, hb.triangle g i j t, u,v]⟩
  · exact fun z => ⟨z.good w, by rw [ha.acyclic z,hb.acyclic z]⟩

  · intro n
    have m := p.2 n
    refine ⟨good_single w m _, ?_⟩
    generalize P.H n = M at *
    induction n using Int.induction_on with
    | zero => exact h _ m
    | succ _ ih => rw [ha.shift_single w m, hb.shift_single w m, ih]
    | pred n ih =>
      rw [← neg_inj, ←ha.shift_single w m, ←hb.shift_single w m, sub_add_cancel]
      exact ih


omit [Module ℚ G] in
lemma Additive.single (w : Wide ok) {a : CD X → G} (ha : Additive ok a) :
    MD.Additive ok (fun M => a (M.single 0)) where
  vanish {M} m := ha.acyclic (by
    intro n
    obtain rfl|d := eq_or_ne n 0
    · intro A x v
      obtain ⟨u,rfl⟩ := (M.bij_unit 0 x).2 v
      rw [m x u, map_zero]
    · exact vanish_single d)
  ses m n o t := by
    obtain ⟨P,t,_,e⟩ := t.triangle 0
    have g := (e.good w).mpr (good_single w o 0)
    rw [←ha.eq g e]
    exact ha.triangle (good_single w m _) (good_single w n _) g t
  eq m e := ha.eq (good_single w m _) (e.single _).qi

lemma Additive.euler (w : Wide ok) {a : CD X → G} (ha : Additive ok a) {P} (p : Good ok P) :
    a P = CD.euler (fun M => a (M.single 0)) P :=
  ha.unique w (additive_euler w (ha.single w)) (fun _ m => (euler_single (ha.single w) m).symm) p


omit [Module ℚ G] in
lemma extend (w : Wide ok) (d : ∀ ⦃P⦄, Good ok P → ∃ Q, Resolution Q P)
    (a : CD X → G)
    (iso : ∀ ⦃P Q⦄ ⦃f : P ⟶ Q⦄, Perf P → Perf Q → Good ok P → Eqv f → a P = a Q)
    (acy : ∀ ⦃P⦄, Perf P → Acyclic P → a P = 0)
    (tri : ∀ ⦃P Q R⦄, Perf P → Perf Q → Perf R → Good ok P → Good ok Q → Good ok R →
      Triangle P Q R → a Q = a P + a R) :
    ∃ b, Additive ok b ∧ ∀ ⦃P⦄, Perf P → Good ok P → b P = a P := by
  classical
  choose! R d using (fun P p => @d P p)
  have g {P} (p : Good ok P) : Good ok (R P) := by
    obtain ⟨_,_,e⟩ := d P p
    exact (e.good w).mpr p
  refine ⟨fun P => a (R P), ⟨?_,?_,?_⟩,?_⟩
  · intro P z
    obtain ⟨p,_,e⟩ := d P (z.good w)
    apply acy p
    intro n A x v
    exact ((e x) n).1 ((z n x _).trans (map_zero _).symm)
  · intro P Q T p q t h
    exact tri (d _ p).1 (d _ q).1 (d _ t).1 (g p) (g q) (g t)
      (h.resolve (d _ p) (d _ q) (d _ t))

  · intro P Q _ p e
    have q := (e.good w).mp p
    obtain ⟨_,j⟩ := ((d P p).trans e).eqv (d Q q)
    exact iso (d _ p).1 (d _ q).1 (g p) j
  · intro P u p
    obtain ⟨_,j⟩ := (d P p).eqv (resolution_self u)
    exact iso (d _ p).1 u (g p) j

end CD
end OAI.NumberTheory.Langlands.AG.Mesh
