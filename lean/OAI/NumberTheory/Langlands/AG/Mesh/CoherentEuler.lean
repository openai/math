module

public import OAI.NumberTheory.Langlands.AG.Mesh.Groth

/-!
# Euler of complexes with cohomology in a resolving subcategory

Here "resolving" will just mean closed under kernel of epimorphism
(plus replete). Like `Mesh.Weight`, but not requiring wide.
This applies e.g. to modules perfect of amplitude [0,1].

Some duplication with `Mesh.Weight`.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

namespace Mesh

open Function

variable {k : Type} [CommRing k] {X : Mesh k} {ok : MD X → Prop} {M : MD X}

structure Resolving (ok : MD X → Prop) : Prop extends Replete ok where
  left {M N O : MD X} : MD.SES M N O → ok N → ok O → ok M

lemma Wide.resolving (w : Wide ok) : Resolving ok where
  toReplete := w.replete
  left := w.left

namespace CD
open BComplex

variable {P Q : CD X}

lemma QI.good_of_replete {f : P ⟶ Q} (e : QI f) (w : Replete ok) : Good ok P ↔ Good ok Q := by
  have a (n) : MD.Bij (f.H n) := fun _ x => e x n
  have b (n) : Vanish P n ↔ Vanish Q n := by
    constructor
    · intro h A x v
      obtain ⟨u,rfl⟩ := (a n x).2 v; rw [h x u, map_zero]
    · exact fun h _ x v => (a n x).1 ((h x _).trans (map_zero _).symm)
  simp only [Good, Bounded, b, w.bij (a _)]

lemma Acyclic.good_of_replete (p : Acyclic P) (w : Replete ok) : Good ok P :=
  ⟨⟨0,0,fun n _ => p n⟩, fun n => w.vanish (p n)⟩

lemma good_single_of_replete (w : Replete ok) (m : ok M) (n) : Good ok (M.single n) := by
  refine ⟨⟨n,n,fun i e => vanish_single (by omega)⟩, fun i => ?_⟩
  obtain rfl|d := eq_or_ne i n
  · exact (w.bij (M.bij_unit i)).mp m
  · exact w.vanish (vanish_single d)

variable {G : Type*} [AddCommGroup G] [Module ℚ G]

lemma additive_euler_of_resolving (w : Resolving ok) {v : MD X → G} (a : MD.Additive ok v) :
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

    have oj' n := w.left (MD.image_ses (g := h.conn n) (f := g.H n)
      (fun _ x => (t x).les.at3 n)) (r.2 n)
    have oi' n := w.left (MD.image_ses (g := g.H n) (f := f.H n)
      (fun _ x => (t x).les.at2 n)) (q.2 n)
    have ok'' n := w.left (MD.image_ses (f := h.conn n) (g := f.H (n+1))
      (fun _ x => (t x).les.at1 n)) (p.2 _)
    have ok' n : ok (MD.image (h.conn n)) := by
      obtain ⟨_,b,bt⟩ := p.1
      suffices ∀ i : ℕ, b ≤ n + i → ok (MD.image (h.conn n)) from
        this ((b-n).toNat) (by omega)
      intro i hi
      induction i generalizing n with
      | zero => exact w.vanish (MD.image_vanish _ (bt (n+1) (.inr (by omega))))
      | succ i ih => exact ok'' n (oi' _ (oj' _ (ih (n+1) (by omega))))
    have oj n := oj' n (ok' n)
    have oi n := oi' n (oj n)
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

omit [Module ℚ G] in
lemma Additive.single_of_replete (w : Replete ok) {a : CD X → G} (ha : Additive ok a) :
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
    have g := (e.good_of_replete w).mpr (good_single_of_replete w o 0)
    rw [←ha.eq g e]
    exact ha.triangle (good_single_of_replete w m _) (good_single_of_replete w n _) g t
  eq m e := ha.eq (good_single_of_replete w m _) (e.single _).qi

omit [Module ℚ G] in
lemma Additive.shift_single_of_replete (w : Replete ok) {a : CD X → G} (ha : Additive ok a) (m : ok M) (n : ℤ) :
    a (M.single (n+1)) = -a (M.single n) := by
  obtain ⟨Z,z,t⟩ := triangle_shift (M.single (n+1))
  have e := (M.eqv_shift n).qi
  have g := (e.good_of_replete w).mpr (good_single_of_replete w m n)
  rw [←ha.eq g e, eq_neg_iff_add_eq_zero, ←ha.triangle (good_single_of_replete w m _) (z.good_of_replete w) g t]
  exact ha.acyclic z

lemma Good.trunc (p : Good ok P) (w : Replete ok) (n) :
    Good ok (P.trunc n) := by
  refine ⟨?_,fun i => ?_⟩
  · obtain ⟨l,u,v⟩ := p.1
    refine ⟨l,u,fun i hi _ x a => (P.obj x).truncIn_inj n i ?_⟩
    exact (v i hi x _).trans (v i hi x _).symm
  · rcases le_or_gt i n with l|l
    · exact (w.bij (f := (P.truncIn n).H i) (fun _ _ => truncIn_bij _ l)).mpr (p.2 i)
    · exact w.vanish (fun _ _ => trunc_vanish _ l)

omit [Module ℚ G] in
lemma Additive.unique_of_replete (w : Replete ok)
    {a b : CD X → G} (ha : Additive ok a) (hb : Additive ok b)
    (h : ∀ M : MD X, ok M → a (M.single 0) = b (M.single 0))
    (p : Good ok P) : a P = b P := by
  obtain ⟨l,u,v⟩ := p.1
  have d : QI (P.truncIn u) := fun _ x => truncIn_qi (fun i hi => v i (.inr hi) x)
  rw [← ha.eq (p.trunc w _) d,← hb.eq (p.trunc w _) d]
  suffices ∀ k : ℕ, ∀ n : ℤ, n+1 ≤ l+k → a (P.trunc n) = b (P.trunc n) from
    this (u+1-l).toNat u (by omega)
  intro k
  induction k with
  | zero =>
    intro n hn
    have z : Acyclic (P.trunc n) :=
      fun i _ x => trunc_acyclic (fun j hj => v j (.inl (by omega)) x) i
    rw [ha.acyclic z,hb.acyclic z]
  | succ k ih =>
    intro n hn
    have e : QI (P.layerQ n) := P.qi_layerQ n
    have t := P.trunc_triangle n
    have g := (e.good_of_replete w).mpr (good_single_of_replete w (p.2 n) n)
    rw [ha.triangle (p.trunc w _) (p.trunc w _) g t,hb.triangle (p.trunc w _) (p.trunc w _) g t,
      ih (n-1) (by omega),ha.eq g e,hb.eq g e]
    congr 1
    suffices ∀ M : MD X, ok M → ∀ i : ℤ, a (M.single i) = b (M.single i) from this _ (p.2 n) n
    intro M m i
    induction i using Int.induction_on with
    | zero => exact h _ m
    | succ _ ih => rw [ha.shift_single_of_replete w m,hb.shift_single_of_replete w m,ih]
    | pred _ ih =>
      rw [← neg_inj,← ha.shift_single_of_replete w m,← hb.shift_single_of_replete w m,
        sub_add_cancel]
      exact ih

lemma Additive.euler_of_resolving (w : Resolving ok) {a : CD X → G} (ha : Additive ok a)
    (p : Good ok P) : a P = CD.euler (fun M => a (M.single 0)) P :=
  ha.unique_of_replete w.toReplete
    (additive_euler_of_resolving w (ha.single_of_replete w.toReplete))
    (fun _ m => (euler_single (ha.single_of_replete w.toReplete) m).symm) p

end CD

end Mesh
end OAI.NumberTheory.Langlands.AG
