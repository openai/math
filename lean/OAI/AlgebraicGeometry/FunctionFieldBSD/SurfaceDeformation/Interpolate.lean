module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceDeformation.Ink

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory Limits OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD

namespace Deformation

open BFlag

variable {S T : Scheme.{0}} {k : Type} [Field k] {d : ℕ}

namespace Plane

open Polynomial hiding map

lemma poly_comp (f : T ⟶ S) {V : Scheme} (g : S ⟶ V) (P : Polynomial V.Raw) :
    P.map (f ≫ g).rawMap = (P.map g.rawMap).map f.rawMap := by
  rw [Polynomial.map_map, Scheme.Hom.comp_rawMap]

lemma poly_id (P : Polynomial S.Raw) : P.map (𝟙 S : S ⟶ S).rawMap = P := by simp

lemma plane_map_H (g : T ⟶ S) : (map g).lineMap (F S).H = (F T).H :=
  congrArg BFlag.H (map_F g)

variable (a : Side → Fin d → S.Raw)

/-- Baseline monic polynomial with given roots at corners. -/
def base : Polynomial (Plane S).Raw :=
  ∏ i, (X - C ((F S).w * (π S).rawMap (a .Y i) + (F S).y * (π S).rawMap (a .W i)))

lemma base_book {N : S.Line} (ha : ∀ b i, N.Reg (a b i)) :
    Book d (stageLine N) (base a) :=
  Book.prod_X_sub_C fun i =>
    ((F S).reg_w.mul ((ha _ i).pull _)).add ((F S).reg_y.mul ((ha _ i).pull _))

lemma base_corner (b) :
    (base a).map (corner S b).rawMap = ∏ i, (X - C (a b i)) := by
  have h := corner_axis S b
  have e := corner_other S b
  cases b <;> simp [Side.other] at h e <;>
    simp [base,Polynomial.map_prod,h,e,← raw_comp]

lemma base_map (g : T ⟶ S) :
    (base a).map (map g).rawMap = base (fun b i => g.rawMap (a b i)) := by
  simp only [base, Polynomial.map_prod, Polynomial.map_sub, map_X, map_C]
  simp only [_root_.map_add, _root_.map_mul, ← raw_comp, (sq g).w,
    ← pull_y, ← pull_w, map_F]

end Plane

open Plane

/-- Spectral endpoint. -/
structure EndData (k : Type) [Field k] (d : ℕ) where
  U : Sheet k d
  P : Polynomial (Plane (Sp k)).Raw
  book : Book d (F (Sp k)).H P
  casts : Casts (F (Sp k)).H P U.p U.u

namespace EndData

open Polynomial hiding map

variable (E : EndData k d)

def a (b i) := Sp.raw (E.U.a b i)

lemma reg (b i) : (1 : (Sp k).Line).Reg (E.a b i) :=
  fun _ => LineBundle.one_regAt.mpr ((Sp.regAt_raw ..).to𝒪)

lemma base_book : Book d (F (Sp k)).H (base E.a) := by
  simpa only [stageLine, _root_.map_one, mul_one] using Plane.base_book _ E.reg

lemma corner_eq (b) :
    E.P.map (corner (Sp k) b).rawMap = (base E.a).map (corner (Sp k) b).rawMap := by
  nontriviality (Sp k).Raw
  have p := E.book.pull (corner (Sp k) b)
  have q := E.base_book.pull (corner (Sp k) b)
  refine eq_of_monic_of_dvd_of_natDegree_le q.monic p.monic ?_ (p.deg.trans q.natDegree.ge)

  rw [base_corner]
  refine Fintype.prod_dvd_of_coprime ?_ ?_
  · intro i j ne
    refine isCoprime_X_sub_C_of_isUnit_sub ?_
    rw [a,a,← _root_.map_sub]
    exact (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr ((E.U.inj b).ne ne))).map _
  · intro i
    obtain ⟨σ,w,r⟩ := E.U.roots b i
    rw [dvd_iff_isRoot, IsRoot.def, eval_map, a, ← r, ← w]
    exact E.casts.root_pull σ

variable (s : S ⟶ Sp k) (z : S.Raw)

def lift (P : Polynomial (Plane (Sp k)).Raw) :=
  (P.map (map s).rawMap).scaleRoots ((π S).rawMap z)

lemma lift_book {N : S.Line} (hz : N.Reg z)
    {P} (h : Book d (F (Sp k)).H P) :
    Book d (stageLine N) (lift s z P) := by
  have := (h.pull (map s)).scale (hz.pull (π S))
  rw [plane_map_H] at this
  exact this

lemma lift_corner {P} (h : Book d (F (Sp k)).H P) (b) :
    (lift s z P).map (corner S b).rawMap =
      ((P.map (corner (Sp k) b).rawMap).map s.rawMap).scaleRoots z := by
  rw [lift,(h.pull _).pull_scale,← poly_comp,corner_map,poly_comp,← raw_comp,
    corner_π, Scheme.Hom.id_rawMap]
  rfl

lemma lift_eval {P} (h : Book d (F (Sp k)).H P)
    (o : Sp k ⟶ S) (w : o ≫ s = 𝟙 _) :
    (lift s z P).map (map o).rawMap = P.scaleRoots ((π _).rawMap (o.rawMap z)) := by
  have e : map o ≫ map s = 𝟙 _ := by simp [map,w]
  rw [lift,(h.pull _).pull_scale,← poly_comp,e,poly_id,← raw_comp,(sq o).w,raw_comp]

def correction := lift s z E.P - lift s z (base E.a)

lemma correction_corner (b) :
    (E.correction s z).map (corner S b).rawMap = 0 := by
  rw [correction, Polynomial.map_sub, lift_corner _ _ E.book, lift_corner _ _ E.base_book,
    E.corner_eq, sub_self]

lemma correction_eval (o : Sp k ⟶ S) (w : o ≫ s = 𝟙 _)
    (p : Prop) [Decidable p] (e : o.rawMap z = if p then 1 else 0) :
    (E.correction s z).map (map o).rawMap = if p then E.P - base E.a else 0 := by
  rw [correction, Polynomial.map_sub, lift_eval _ _ E.book _ w,
    lift_eval _ _ E.base_book _ w, e]
  split
  · rw [_root_.map_one, scaleRoots_one, scaleRoots_one]
  · rw [_root_.map_zero, E.book.scale_zero, E.base_book.scale_zero, sub_self]

end EndData

/-- Interpolate between two endpoints including marked corner roots. -/
theorem interpolate [Spectral] (s : S ⟶ Sp k)
    (o : Bool → (Sp k ⟶ S)) (w : ∀ i, o i ≫ s = 𝟙 _)
    {N : S.Line} (z : Bool → S.Raw) (hz : ∀ j, N.Reg (z j))
    (e : ∀ i j, (o i).rawMap (z j) = if i = j then 1 else 0)
    (E : Bool → EndData k d) :
    ∃ M : Family S d, ∀ i, M.Contains (o i) (E i).U := by
  let a (b j) := ∑ i, z i * s.rawMap ((E i).a b j)
  have ha (b j) : N.Reg (a b j) := LineBundle.reg_sum fun i _ => by
    simpa using (hz i).mul (((E i).reg b j).pull s)

  have ar (i b j) : (o i).rawMap (a b j) = (E i).a b j := by
    cases i <;> simp [a,e,← raw_comp,w]
  let c (i) := (E i).correction s (z i)
  let P := base a + c false + c true
  have book : Book d (stageLine N) P := by
    have hc (i) {Q} (h : Book d (stageLine N) Q) : Book d (stageLine N) (Q + c i) :=
      h.add_sub (EndData.lift_book s _ (hz i) (E i).book)
        (EndData.lift_book s _ (hz i) (E i).base_book)
    exact hc _ (hc _ (base_book a ha))
  have roots (b j) : P.eval₂ (corner S b).rawMap (a b j) = 0 := by
    rw [← Polynomial.eval_map]
    simp only [P,c, Polynomial.map_add, EndData.correction_corner, add_zero,
      base_corner, Polynomial.eval_prod]
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    simp
  obtain ⟨M,h⟩ := paint_family (E true).U.two book ha roots
  refine ⟨M, fun i => h _ _ ?_ (ar i)⟩
  have ev (j) : (c j).map (map (o i)).rawMap =
      if i = j then (E j).P - base (E j).a else 0 :=
    (E j).correction_eval s (z j) _ (w i) _ (e i j)
  have ep : P.map (map (o i)).rawMap = (E i).P := by
    simp only [P,Polynomial.map_add,base_map,ar,ev]
    cases i <;> simp
  have hn : (o i).lineMap N = 1 :=
    LineBundle.eq_one_of_reg_one (by simpa [e] using (hz i).pull (o i))

  rw [ep,stageLine,map_mul,plane_map_H,← line_comp,(sq (o i)).w,line_comp,hn,map_one,mul_one]
  exact (E i).casts

end Deformation
end OAI.AlgebraicGeometry.FunctionFieldBSD
