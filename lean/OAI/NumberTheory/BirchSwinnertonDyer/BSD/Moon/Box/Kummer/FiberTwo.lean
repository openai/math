module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Kummer.Class
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Kummer.Detect
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Brauer
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Power
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Edge.API

/-!
# Fiberwise effacement

Let X be finite over a projective line over a base on which p
is invertible. A degree-two class with ℤ/pⁿ coefficients on a
geometric fiber over a countable algebraically closed field can
be killed by a finite surjection and an enlargement of
coefficients to ℚₚ/ℤₚ. In `fiber_two_impl` the
finite surjection is constructed over X itself, by making the
hyperplane bundle sufficiently p-divisible.
-/

/-!
## Effacement criterion
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Moon

namespace Box.Kummer
open CategoryTheory Preadditive Land Modular.Auto

variable {p : Nat.Primes} {X Y Z : Land} {v : X.Inv p} {L : X.Pic}
  {k : Type} [Field k] [Countable k] [IsAlgClosed k]

/-- Class disappears after sufficiently dividing a line bundle. -/
def FadeAt (L : X.Pic) (z : constant X ℤ ⟶ Tate v 1) (m : ℕ) : Prop :=
  ∀ {Y} (f : Y ⟶ X), FinMap f → (∃ M, f.pic L = p.val ^ m • M) → pb f z = 0

lemma FadeAt.bc {Y' X' : Land} {z : constant X ℤ ⟶ Tate v 1} {i : Y ⟶ X}
    {m : ℕ} (h : FadeAt (i.pic L) (v := v.pull i) (pb i z) m)
    {f : X' ⟶ X} (hf : FinMap f) {j : Y' ⟶ X'} {g : Y' ⟶ Y} (b : PB g j i f)
    {n : ℕ} (le : m ≤ n) (d : ∃ M, f.pic L = p.val ^ n • M) :
    pb j (pb f z) = 0 := by
  obtain ⟨M,e⟩ := d
  have r : pb g (pb i z) = 0 := by
    apply h g (hf.bc b.flip)
    obtain ⟨_,rfl⟩ := Nat.exists_eq_add_of_le le
    rw [pic_pic,b.w,←pic_pic,e,map_nsmul,pow_add,mul_smul]
    exact ⟨_,rfl⟩
  rw [pb_pb] at r
  rw [pb_pb,pb_congr b.w.symm z,r,Limits.zero_comp,Limits.comp_zero]

def Fade (v : X.Inv p) (L : X.Pic) : Prop :=
  ∀ z : constant X ℤ ⟶ Tate v 1, Deg 2 z → Tors p z → ∃ m, FadeAt L z m

lemma Fade.duo {f : X ⟶ spec k} (hf : Ft f) {i : Y ⟶ X} {j : Z ⟶ X} (d : Duo i j)
    (a : Fade (v.pull i) (i.pic L)) (b : Fade (v.pull j) (j.pic L)) : Fade v L := by
  intro z dz t
  obtain ⟨m,h⟩ := a _ (dz.pb i) (t.map _)
  obtain ⟨n,r⟩ := b _ (dz.pb j) (t.map _)
  refine ⟨max m n,?_⟩
  intro _ g w e
  obtain ⟨_,_,_,u⟩ := d.left.ft.pb g
  obtain ⟨_,_,_,c⟩ := d.right.ft.pb g
  exact (d.bc w.lqf u c).detect (w.ft.comp hf) (rawSingle_Tate (v.pull g) _) (dz.pb g)
    (h.bc w u (le_max_left ..) e) (r.bc w c (le_max_right ..) e)

lemma Fade.points {f : X ⟶ spec k} (hf : Ft f) (h : ∀ x : X.Pt, ¬ Wild x) : Fade v L := by
  intro z dz _
  have p : Punctual (Tate v 1) := fun x w => False.elim (h x w)
  rw [gap_punctual hf (rawSingle_Tate _ _) p (by decide) z dz]
  exact ⟨0,fun _ _ _ => map_zero _⟩

lemma Fade.integral (h : BrauerZero X)
    (r : ∀ (M : X.Pic) (n : ℕ), ∃ (e : ℕ) (a : ℤ) (N : X.Pic),
      p.val ^ e • M = a • L + p.val ^ (n+e) • N) : Fade v L := by
  rintro z d ⟨n,t⟩
  obtain ⟨M,rfl⟩ := exists_dart v h d t
  obtain ⟨e,a,N,h⟩ := r M n
  refine ⟨n+e,?_⟩
  rintro _ f _ ⟨A,l⟩
  have u : f.pic (p.val ^ e • M) = p.val ^ (n+e) • (a • A + f.pic N) := by
    rw [h,map_add,map_zsmul,map_nsmul,l,smul_add,smul_comm]
  erw [← gen_nsmul p n e,map_nsmul,nsmul_comp,← comp_nsmul,← map_nsmul,
    pb_comp,pb_dart,pb_first,u,map_nsmul,comp_nsmul,← nsmul_comp,← map_nsmul,
    killed_gen.eq,map_zero,Limits.zero_comp]

end Box.Kummer
end BSD.Moon

/-!
## Curves over the ruler
-/

namespace BSD.Moon

namespace Box.Kummer
open CategoryTheory Land

variable {p : Nat.Primes} {k : Type} [Field k] [Countable k] [IsAlgClosed k]
  {X S : Land} {g : S ⟶ spec k} {x : S ⟶ ruler}

omit [IsAlgClosed k] in
lemma dim_curve (h : IsRuler g x) {f : X ⟶ S} (hf : LQF f) :
    topologicalKrullDim X.scm ≤ 1 :=
  (Common.Dimension.le_lqf f.scm).trans_eq (Edge.ruler_dim (f := g) ⟨_,h⟩)

lemma Fade.solo {T : Land} {v : X.Inv p} {L : X.Pic}
    {f : X ⟶ spec k} (hf : Ft f) {i : T ⟶ X} (hi : FinMap i)
    (e : ∀ x, Wild x → ∃! t, i t = x) (a : Fade (v.pull i) (i.pic L)) : Fade v L := by
  obtain ⟨_,j,l,d⟩ := duo_solo hi e
  exact Fade.duo hf d a (Fade.points (d.right.ft.comp hf) (fun y => False.elim (l y)))

lemma fade_finite (v : (spec k).Inv p) (h : IsRuler g x) {f : X ⟶ S} (hf : FinMap f) :
    Fade (v.pull (f ≫ g)) ((f ≫ x).pic ruler.horizon) := by
  refine components (S := S) (fun f => Fade (v.pull (f ≫ g)) ((f ≫ x).pic ruler.horizon))
    (fun _ hf => dim_curve h hf.lqf)
    (fun _ hf => Fade.points (hf.ft.comp h.ft)) ?_ ?_ _ hf
  · intro X f hf _ _ _ _ d a b
    exact Fade.duo (hf.ft.comp h.ft) d (by rw [pic_pic]; exact a) (by rw [pic_pic]; exact b)
  · intro X f hf int
    by_cases w : ∃ x : X.Pt, Wild x
    · obtain ⟨_,wx⟩ := w
      obtain ⟨_,i,_,_,hi,e,l⟩ := Edge.pic_proper h hf ⟨_,wx⟩
      have ne : (p.val : k) ≠ 0 := by simpa using (Fr.ac_unit v 1).ne_zero
      apply Fade.solo (hf.ft.comp h.ft) hi e
      rw [pic_pic]
      apply Fade.integral (brauer ((hi.comp hf).ft.comp h.ft) (dim_curve h (hi.comp hf).lqf))
      exact fun L n => l p ne n L
    · exact Fade.points (hf.ft.comp h.ft) (not_exists.mp w)

end Box.Kummer
end BSD.Moon

/-!
## Fiberwise effacement
-/

namespace BSD.Moon

namespace Box.Kummer
open CategoryTheory Preadditive Land Plate Modular.Auto

variable {p : Nat.Primes} {K : Type} [Field K] [Countable K] [IsAlgClosed K]
  {X Y F : Land}

lemma ac_tate (v : (spec K).Inv p) :
    ∃ t : U p (spec K) ⟶ Tate v 1, Deg 0 t ∧ IsIso t := by
  obtain ⟨x⟩ := Fr.point (K := K)
  obtain ⟨t,e⟩ := (ac_germ (U p _) (Tate v 1) x).2 (DG.iHom.id _)
  obtain ⟨s,h⟩ := (ac_germ (Tate v 1) (U p _) x).2 (DG.iHom.id _)
  rw [germ_apply] at e h
  have d := closed_single (rawSingle_U _ _) (rawSingle_Tate _ _) t
  refine ⟨_,d.deg_dcl,(d.qi_of_bij (RawMap.bij_of_inv s ?_ ?_)).iso⟩ <;>
    apply (ac_germ _ _ x).1 <;> rw [germ_apply,germ_apply,raw.comp_apply,e,h] <;> rfl

variable {f : X ⟶ Y} {x : spec K ⟶ Y} {i : F ⟶ X} {g : F ⟶ spec K}

lemma rootable (v : (spec K).Inv p) (h : Ribbon f) (sq : PB i g f x) :
    ∃ L, Fade (v.pull g) (i.pic L) ∧
      ∀ m : ℕ, ∃ (W : Land) (k : W ⟶ X), FinMap k ∧ Function.Surjective k ∧
        ∃ N, k.pic L = p.val ^ m • N := by
  obtain ⟨S,r,q,b,⟨l,a⟩,rfl⟩ := h
  refine ⟨(r ≫ l).pic ruler.horizon,?_,?_⟩
  · obtain ⟨_,c,d,e⟩ := a.ft.pb x
    obtain ⟨u,w,rfl⟩ := e.exists_lift (i ≫ r) g (by rw [Category.assoc,sq.w])
    rw [pic_pic,← Category.assoc,← w,Category.assoc]
    exact fade_finite v (a.bc e) (b.bc (PB.of_bot sq w.symm e))
  intro m
  obtain ⟨j,hj,z,-,u⟩ := a.powered _ (pow_pos p.property.pos m)
  obtain ⟨_,s,k,e⟩ := hj.ft.pb r
  exact ⟨_,k,hj.bc e,fun y => (e.mem_range y).mpr (z _),_,by
    rw [← pic_pic r,pic_pic,←e.w,← pic_pic,u,map_nsmul]⟩

theorem fiber_two_impl (v : Y.Inv p) (h : Ribbon f) (sq : PB i g f x)
    (n : ℕ) (z : constant F ℤ ⟶ Cyc p n F) (dz : Deg 2 z) :
    ∃ (W : Land) (k : W ⟶ X), FinMap k ∧ Function.Surjective k ∧
      ∃ (F' : Land) (c : F' ⟶ W) (d : F' ⟶ F), PB c d k i ∧
        ∃ u : (Cyc p n X).raw (U p X),
          u.Closed 0 ∧ u.Monic ∧ pb d z ≫ dcl (rp (d ≫ i) u) = 0 := by
  have tz : Tors p z := ⟨n, by
    rw [Killed,← Category.comp_id z, ← comp_nsmul,cyc_killed_id,Limits.comp_zero]⟩
  obtain ⟨t,dt,_⟩ := ac_tate (v.pull x)
  obtain ⟨L,h,e⟩ := rootable (v.pull x) h sq
  obtain ⟨m,a⟩ := h _ (dz.compR ((closed_tip p n _).deg_dcl.compR (dt.pb g))) (tz.map (post _))
  obtain ⟨_,k,hk,s,N,w⟩ := e m
  obtain ⟨_,c,d,b⟩ := hk.ft.pb i
  refine ⟨_,k,hk,s,_,c,d,b,_,closed_tip p n _,tip_monic p n _,?_⟩
  have q := a d (hk.bc b) ⟨_,by rw [pic_pic,←b.w,←pic_pic,w,map_nsmul]⟩
  rw [pb_comp,pb_comp,pb_dcl d (closed_tip ..).cyc] at q
  rw [← cancel_mono (pb d (pb g t)),Limits.zero_comp,Category.assoc]
  exact q

end Box.Kummer
end BSD.Moon

end OAI.NumberTheory.BirchSwinnertonDyer
