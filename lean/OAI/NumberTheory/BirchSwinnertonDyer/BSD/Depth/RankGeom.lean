module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.P3DepthGeom
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.RankDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.RankBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.MPath.MPathCount


@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth
noncomputable section

open CategoryTheory _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

/-! ### Monotone paths -/

variable {C : Type*}

section Monopath

variable {n : ℕ} {X : Fin (n+1) → DSeq C}
    {x : (X fstV).ι} {y : (X lastV).ι}

def MPath.Nondec (p : MPath X x y) : Prop :=
  Monotone (fun i => (X i).d (p i))

lemma MPath.Nondec.span {p : MPath X x y} (h : p.Nondec) (i : Fin (n+1)) :
    (X fstV).d x ≤ (X i).d (p i) ∧ (X i).d (p i) ≤ (X lastV).d y := by
  have h₁ := h (show fstV ≤ i from Fin.zero_le _)
  have h₂ := h (show i ≤ lastV from Fin.le_last _)
  beta_reduce at h₁ h₂
  rw [p.first] at h₁
  rw [p.last] at h₂
  exact ⟨h₁,h₂⟩

private lemma MPath.Nondec.radius {p : MPath X x y} (h : p.Nondec) :
    p.radius ≤ ((X fstV).d x).natAbs + ((X lastV).d y).natAbs := by
  rw [radius_le_iff]
  intro i
  have := h.span i
  omega

private def mEmbed : {p : MPath X x y // p.Nondec} ↪
    {p : MPath X x y // p.radius ≤ ((X fstV).d x).natAbs + ((X lastV).d y).natAbs} where
  toFun p := ⟨p.1,p.2.radius⟩
  inj' _ _ h := Subtype.ext (by have := congrArg Subtype.val h; exact this)

instance : Finite {p : MPath X x y // p.Nondec} :=
  Finite.of_injective _ mEmbed.injective

namespace Mat.Nondec

variable [Category C] [Preadditive C]
    {F : ∀ i : Fin n, Mat (X (src i)) (X (tgt i))}

lemma pathTerm_support (h : ∀ i, (F i).Nondec) :
    Function.support (pathTerm F) ⊆ {p : MPath X x y | p.Nondec} := by
  intro p hp
  apply Fin.monotone_iff_le_succ.mpr
  intro i
  exact h i (fun he => hp (pathTerm_zero _ _ i he))

variable [∀ A B : C, TopologicalSpace (A ⟶ B)]

lemma summablePath (h : ∀ i, (F i).Nondec) : SummablePath F := by
  intro y x
  let := Fintype.ofFinite {p : MPath X x y // p.Nondec}
  exact ((hasSum_subtype_iff_of_support_subset (pathTerm_support h)).mp
    (hasSum_fintype (fun p : {p : MPath X x y // p.Nondec} => pathTerm F p.1))).summable

variable [IsTopCat C]

lemma pathsOK (h : ∀ i, (F i).Nondec) : PathsOK F := by
  induction n with
  | zero => exact .nil _
  | succ n ih => exact .cons (summablePath h) (ih fun i => h (tgt i))

lemma sum_nondec [Fintype {p : MPath X x y // p.Nondec}]
    (h : ∀ i, (F i).Nondec) :
    ∑ p : {p : MPath X x y // p.Nondec}, pathTerm F p.1 = Mat.chain F y x :=
  (hasSum_fintype _).unique
    ((hasSum_subtype_iff_of_support_subset (pathTerm_support h)).mpr
      (pathsOK h y x))

end Mat.Nondec
end Monopath

lemma moderate_nondecPaths {I : Type*} {u : I → ℝ} {n : I → ℕ}
    {X : ∀ i, Fin (n i+1) → DSeq C}
    {x : ∀ i, (X i fstV).ι} {y : ∀ i, (X i lastV).ι}
    (hn : Poly u (fun i => n i))
    (hX : Format (fun p : Σ i, Fin (n i+1) => u p.1) (fun p => (X p.1 p.2).toShape))
    (hx : Moderate u (fun i => (X i fstV).d (x i)))
    (hy : Moderate u (fun i => (X i lastV).d (y i))) :
    Moderate u (fun i => Nat.card {p : MPath (X i) (x i) (y i) // p.Nondec}) := by
  let r i := ((X i fstV).d (x i)).natAbs + ((X i lastV).d (y i)).natAbs
  have hr : Moderate u (fun i => r i) := by
    simpa [r] using hx.abs.add hy.abs
  apply (((MPath.grading (X := X) hn hX x y).moderate.comp (fun i => (i,r i))).mono
    ((Poly.refl _).abs.add hr.ell)).of_le'
  intro i
  rw [abs_of_nonneg (Nat.cast_nonneg _), Nat.cast_le]
  exact Nat.card_le_card_of_injective _ mEmbed.injective

/-! ### Cost of an inner step -/

private lemma ell_inner_le {x z y : ℝ} (hx : x ≤ z) (hy : z ≤ y) :
    ell z ≤ ell x + ell y := by
  rw [← Real.exp_le_exp, Real.exp_add, exp_ell, exp_ell, exp_ell]
  have : |z| ≤ |x| + |y| := abs_le.mpr
    ⟨by linarith [neg_abs_le x, abs_nonneg y],
      hy.trans ((le_abs_self _).trans (le_add_of_nonneg_left (abs_nonneg _)))⟩
  linarith [mul_nonneg (abs_nonneg x) (abs_nonneg y)]

private lemma subcost_le (r : Regime) (u : ℝ) {x y a b : ℝ}
    (ha : x ≤ a ∧ a ≤ y) (hb : x ≤ b ∧ b ≤ y) :
    r.param (|u| + ell a + ell b) a b ≤ 2 * r.param (|u| + ell x + ell y) x y := by
  have := ell_inner_le ha.1 ha.2
  have := ell_inner_le hb.1 hb.2
  have := abs_nonneg u
  have := max_le_max (neg_le_neg ha.1) (le_refl (0 : ℝ))
  have := max_le_max hb.2 (le_refl (0 : ℝ))
  cases r <;> unfold Regime.param <;>
    linarith [le_max_right (-x) 0, le_max_right y 0]

variable [Category C] [Preadditive C] {T : TameSys C} [T.Law]
    {I J : Type} {u : I → ℝ}

private lemma path_good {n : I → ℕ} {X : ∀ i, Fin (n i + 1) → DSeq C}
    {f : ∀ i (k : Fin (n i)), Mat (X i (src k)) (X i (tgt k))}
    {x : ∀ i, (X i fstV).ι} {y : ∀ i, (X i lastV).ι}
    (p : ∀ i, MPath (X i) (x i) (y i))
    (hn : Poly u (fun i => n i)) (hp : ∀ i, 0 < n i)
    (h : T.GoodMap (fun a : Σ i, Fin (n i) => u a.1)
      (fun a => f a.1 a.2 (p a.1 (tgt a.2)) (p a.1 (src a.2)))) :
    T.GoodMap u (fun i => Mat.pathTerm (f i) (p i)) := by
  obtain ⟨c,hx,hy,he⟩ : ∃ (c : ∀ i k, (X i k).ι)
      (hx : ∀ i, c i fstV = x i) (hy : ∀ i, c i lastV = y i),
      p = fun i => MPath.mk (c i) (hx i) (hy i) :=
    ⟨fun i => (p i).coord, fun i => (p i).first, fun i => (p i).last, rfl⟩
  subst p
  obtain rfl := (funext hx).symm
  obtain rfl := (funext hy).symm
  exact TameSys.GoodMap.chain_pos
    (X := fun i k => (X i k).obj (c i k))
    (f := fun i k => f i k (c i (tgt k)) (c i (src k)))
    hn hp h

/-! ### Entry control -/

variable [RankCat C] {r : Regime} {l : I → Label} {X : I → DSeq C}
    {F : ∀ i, Mat (X i) (X i)}

private lemma repeatPos (h : RWt T r u l F) (hd : ∀ i, (F i).Nondec)
    (e : J → MEntry X X) (n : J → ℕ)
    (hn : Poly (fun j => (e j).rparam u r) (fun j => n j))
    (hpos : ∀ j, 0 < n j) :
    T.GoodMap (fun j => (e j).rparam u r)
      (fun j => (F (e j).i).repeatComp (n j) (e j).y (e j).x) := by
  let V j (_ : Fin (n j + 1)) := X (e j).i
  let G j (_ : Fin (n j)) := F (e j).i
  let P j := {p : MPath (V j) (e j).x (e j).y // p.Nondec}
  let : ∀ j, Fintype (P j) := fun _ => Fintype.ofFinite _
  have he (j) : ∑ p : P j, Mat.pathTerm (G j) p.1 =
      (F (e j).i).repeatComp (n j) (e j).y (e j).x := by
    rw [← Mat.chain_const]
    exact Mat.Nondec.sum_nondec (X := V j) (F := G j) (fun _ => hd _)
  apply TameSys.GoodMap.congr _ he
  apply TameSys.GoodMap.sum
  · have h₀ := (Entry.poly_rparam_param u r).comp e
    simp_rw [← Nat.card_eq_fintype_card]
    apply moderate_nondecPaths (X := V) hn
    · exact ((h.source.format.comp (fun j => (e j).i)).mono
        (((Entry.poly u).comp e).mono h₀)).comp Sigma.fst
    · exact ((Entry.moderate_x u).comp e).mono h₀
    · exact ((Entry.moderate_y u).comp e).mono h₀
  · apply path_good (X := fun a => V a.1) (f := fun a => G a.1)
      (fun a : Σ j, P j => a.2.1) (hn.comp Sigma.fst) (fun a => hpos _)
    let index (z : Σ a : (Σ j, P j), Fin (n a.1)) : MEntry X X :=
      ⟨(e z.1.1).i, z.1.2.1 (src z.2), z.1.2.1 (tgt z.2)⟩
    apply (h.entries.reindex index).mono
    apply ((Poly.const _ 2).mul (.refl _)).of_le'
    rintro ⟨⟨j,p⟩,k⟩
    rw [abs_of_nonneg (Entry.rparam_nonneg ..)]
    apply subcost_le
    · exact_mod_cast p.2.span (src k)
    · exact_mod_cast p.2.span (tgt k)

lemma RWt.nondec_repeat_entry (h : RWt T r u l F) (hd : ∀ i, (F i).Nondec)
    (e : J → MEntry X X) (n : J → ℕ)
    (hn : Poly (fun j => (e j).rparam u r) (fun j => n j)) :
    T.GoodMap (fun j => (e j).rparam u r)
      (fun j => (F (e j).i).repeatComp (n j) (e j).y (e j).x) := by
  apply TameSys.GoodMap.glue (fun j => n j = 0)
  · apply ((RWt.id (r := r) h.source).entries.reindex (fun j => e (Subtype.val j))).congr
    intro j; rw [j.property, Mat.repeatComp_zero]
  · exact repeatPos h hd _ _ (hn.comp Subtype.val) (fun j => Nat.pos_of_ne_zero j.property)

/-! ### Arithmetic inverse estimates -/

/-- Low-rise geometric series estimate in any regime. -/
lemma RWt.geom (h : RWt T r u l F)
    {q : ∀ i, (X i).ι → ℝ}
    (hq : ∀ i, (F i).Raises (q i))
    (hp : LowRise (Entry.rparam u r) q) :
    RWt T r u (fun _ => Label.basic) (fun i => (F i).geom) := by
  refine ⟨h.source,h.target,?_,?_⟩
  · have he : ∀ e : MEntry X X,
        (∑ n : Fin (LowRise.len q e), (F e.i).repeatComp n.val e.y e.x) =
        (F e.i).geom e.y e.x := fun e => ((hq e.i).geom_apply_fin ..).symm
    apply TameSys.GoodMap.congr _ he
    apply TameSys.GoodMap.sum
    · simpa using hp.poly_len.moderate
    exact h.nondec_repeat_entry (fun i => (hq i).nondec) _ _ hp.poly_index
  · apply Charged.of_literal (.const _ 0)
    intro e hn
    rw [Label.phi_eq_zero, neg_zero]
    rw [Label.s_basic]
    exact_mod_cast (hq e.i).nondec_geom hn

lemma RWt.geom_double (h : RWt T r u l F)
    (hd : ∀ i y x, F i y x ≠ 0 → 1 ≤ (X i).d x ∧ 2 * (X i).d x ≤ (X i).d y) :
    RWt T r u (fun _ => Label.basic) (fun i => (F i).geom) :=
  h.geom (fun i => Mat.raises_of_double _ (hd i))
    ((LowRise.scaled_ell ..).mono (Entry.poly_rparam_param u r))

lemma LowRise.depth_G {S : I → Shape} (u : I → ℝ) :
    LowRise (Entry.rparam (S := S) u .G) (fun i x => (S i).d x) := by
  apply (Poly.refl _).of_le'
  intro e
  change |max ((e.dy : ℝ) - e.dx) 0| ≤ _
  rw [abs_of_nonneg (le_max_right _ _)]
  refine max_le ?_ (Entry.rparam_nonneg ..)
  unfold Entry.rparam Regime.param
  linarith [le_max_left (-(e.dx : ℝ)) 0, le_max_left (e.dy : ℝ) 0, Entry.param_nonneg u e]

lemma RWt.geom_strict (h : RWt T .G u l F)
    (hd : ∀ i y x, F i y x ≠ 0 → (X i).d x < (X i).d y) :
    RWt T .G u (fun _ => Label.basic) (fun i => (F i).geom) :=
  h.geom (fun i => Mat.raises_of_strict _ (hd i)) (.depth_G _)

lemma RBound.geom_double {X : DSeq C} {F : Mat X X} {l}
    (h : RBound T r l F) (hd : ∀ y x, F y x ≠ 0 → 1 ≤ X.d x ∧ 2 * X.d x ≤ X.d y) :
    RBound T r Label.basic F.geom :=
  RWt.geom_double h (fun _ => hd)

lemma IsRMap.geom_double {X : DSeq C} {F : Mat X X}
    (h : IsRMap T r F) (hd : ∀ y x, F y x ≠ 0 → 1 ≤ X.d x ∧ 2 * X.d x ≤ X.d y) :
    IsRMap T r F.geom := by
  obtain ⟨l,h⟩ := h
  exact ⟨_,RBound.geom_double h hd⟩

lemma RBound.geom_strict {X : DSeq C} {F : Mat X X} {l}
    (h : RBound T .G l F) (hd : ∀ y x, F y x ≠ 0 → X.d x < X.d y) :
    RBound T .G Label.basic F.geom :=
  RWt.geom_strict h (fun _ => hd)

lemma IsRMap.geom_strict {X : DSeq C} {F : Mat X X}
    (h : IsRMap T .G F) (hd : ∀ y x, F y x ≠ 0 → X.d x < X.d y) :
    IsRMap T .G F.geom := by
  obtain ⟨l,h⟩ := h
  exact ⟨_,RBound.geom_strict h hd⟩

end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth
