module

public import OAI.NumberTheory.BSD.C11.D.Display.ZMatrix
public import OAI.NumberTheory.BSD.MRP.Parity.Defs
import OAI.NumberTheory.BSD.C11.D.Random.Row
import OAI.NumberTheory.BSD.Cat.Mat.Scalars

noncomputable section
open Function OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage OAI.NumberTheory.ShaFiniteness.Stage.Obj OAI.NumberTheory.HeckeWeil.AR
set_option autoImplicit false

-- Save synthesis time; not using complex modules.
attribute [-instance]
  IntermediateField.instSMulSubtypeMem IntermediateField.instMulActionSubtypeMem
  IntermediateField.instDistribMulActionSubtypeMem IntermediateField.instSMulWithZeroSubtypeMem
  IntermediateField.instMulActionWithZeroSubtypeMem IntermediateField.instModuleSubtypeMem
  IntermediateField.instAlgebraSubtypeMem Subsemiring.instModuleSubtypeMem

namespace OAI.NumberTheory.BSD.C11.D.Grading

variable {C : Stage} {V : C.Obj} {ι S T W D : Type}

section Through

-- Scalar codes of finite length D, including the top and bottom cases;
-- cut requiring all coordinates in Y.
variable (g : Display V ι S) [Fintype D]
variable (L : Code Kalg (Site ι S) D)

private def source (Y : V.Cut) : (g.grid.obj L).Cut :=
  (Hom.pi (g.grid.eval L)).comap (Cut.pi fun _ => Y)

private theorem mem_source {Y : V.Cut} {v : g.grid.obj L} :
    v ∈ source g L Y ↔ ∀ d, g.grid.eval L d v ∈ Y := Iff.rfl

private theorem source_full (h : ∀ p c, c ∈ L p) (Y : V.Cut) :
    Fintype.card D * len Y ≤ len (source g L Y) := by
  classical
  let f := Hom.pi (g.grid.eval L)
  have hf : Surjective f := by
    intro v
    let s (d : D) : L.Sec := fun p => ⟨Pi.single d 1, h p _⟩
    refine ⟨∑ d, g.grid.col L (s d) (v d), funext fun d => ?_⟩
    change g.grid.eval L d _ = _
    rw [map_sum, Finset.sum_eq_single d]
    · rw [Grid.eval_col, show L.coeff (s d) d = 1 from
          by ext; simp [Code.coeff, s], map_one, Hom.one_apply]
    · intro i _ hi
      rw [Grid.eval_col, show L.coeff (s i) d = 0 from
          funext fun _ => Pi.single_eq_of_ne (Ne.symm hi) _, map_zero, Hom.zero_apply]
    · simp
  have hl : (Cut.pi fun _ : D => Y) ≤ f.map (source g L Y) := by
    intro v hv
    obtain ⟨w,rfl⟩ := hf v
    exact ⟨w,hv,rfl⟩
  simpa [Cut.len_pi] using (len_mono hl).trans (f.len_map_le _)

private theorem source_nil (h : ∀ p c, c ∈ L p → c = 0) (Y : V.Cut) :
    len (source g L Y) = 0 := by
  have z (v : g.grid.obj L) : v = 0 := by
    induction v using g.grid.induction L with
    | col s =>
      have hs : s = 0 := funext fun p => Subtype.ext (h _ _ (s p).prop)
      simp [hs]
    | add a b ha hb => rw [ha,hb,zero_add]
  have e : source g L Y ≤ ⊥ := fun v _ => z v
  rw [le_bot_iff.mp e]
  simp

end Through

section Family

variable (g : Display V ι S) [Fintype D]

-- Scalar values for one coordinate i and site p.
private def scalar (a : T → D → Kalg) :
    (D → Kalg) →ₗ[Kalg] (T → Kalg) where
  toFun c t := ∑ d, a t d * c d
  map_add' c c' := funext fun _ => by simp [mul_add, Finset.sum_add_distrib]
  map_smul' c r := funext fun _ => by simp [Finset.mul_sum, mul_left_comm]

-- Vector values at one t.
private def tuple (a : Site ι S → T → D → Kalg) (t : T) (v : D → V) : V :=
  ∑ d, g.ρ (fun p => a p t d) (v d)

private theorem tuple_add (a : Site ι S → T → D → Kalg) (t : T) (v w : D → V) :
    tuple g a t (v+w) = tuple g a t v + tuple g a t w := by
  simp [tuple, Finset.sum_add_distrib]

private theorem tuple_col (a : Site ι S → T → D → Kalg) (t : T)
    (L : Code Kalg (Site ι S) D) (s : L.Sec) (v : V) :
    tuple g a t (fun d => g.grid.eval L d (g.grid.col L s v)) =
      g.ρ (fun p => scalar (a p) (s p).val t) v := by
  simp only [tuple, Grid.eval_col, Display.grid_act, ← Hom.mul_apply,
    ← map_mul, ← Hom.sum_apply, ← map_sum]
  congr 2
  funext p
  rw [Finset.sum_apply]; rfl

private theorem tuple_zero (a : Site ι S → T → D → Kalg)
    (L : Code Kalg (Site ι S) D) (h : ∀ p c, c ∈ L p → scalar (a p) c = 0)
    (v : g.grid.obj L) (t : T) : tuple g a t (fun d => g.grid.eval L d v) = 0 := by
  induction v using g.grid.induction L with
  | col s =>
    rw [tuple_col]
    simp_rw [h _ _ (s _).prop]
    change g.ρ 0 _ = _
    rw [map_zero]; rfl
  | add v w hv hw =>
    simp_rw [map_add]
    exact (tuple_add g a t (fun d => g.grid.eval L d v) (fun d => g.grid.eval L d w)).trans
      (by rw [hv,hw,zero_add])

private theorem tuple_eval (a : Site ι S → T → D → Kalg)
    (L : Code Kalg (Site ι S) D) (K : Code Kalg (Site ι S) T)
    (h : ∀ p c, c ∈ L p → scalar (a p) c ∈ K p)
    (v : g.grid.obj L) (t : T) :
    g.grid.eval K t (g.grid.map L K (fun p => (scalar (a p)).restrict (h p)) v) =
      tuple g a t (fun d => g.grid.eval L d v) := by
  induction v using g.grid.induction L with
  | col =>
    rw [tuple_col, Grid.map_col, Grid.eval_col]
    rfl
  | add v w hv hw =>
    simp only [map_add,hv,hw]
    exact (tuple_add ..).symm

variable [C.Full]

-- Drop one coordinate.
private theorem source_step
    (x : T → ι → Tors) (a : Site ι S → T → D → Kalg)
    (L₀ L : Code Kalg (Site ι S) D) (K : Code Kalg (Site ι S) T)
    (h : ∀ p c, c ∈ L p → scalar (a p) c ∈ K p)
    (h₀ : ∀ p c, c ∈ L₀ p ↔ c ∈ L p ∧ scalar (a p) c = 0)
    (Y Z : V.Cut)
    (hY : ∀ v ∈ source g L Y, ∀ t,
      g.shift (-x t) (tuple g a t (fun d => g.grid.eval L d v)) ∈ Z) :
    len (source g L Y) ≤ len ((g.render K x).thru Z) + len (source g L₀ Y) := by
  let ι₀ (p) : L₀ p →ₗ[Kalg] L p :=
    Submodule.inclusion fun c hc => ((h₀ p c).mp hc).1
  let incl := g.grid.map L₀ L ι₀
  let q (p) := (scalar (a p)).restrict (h p)
  let proj := g.grid.map L K q
  have hex : Exact incl proj := by
    apply Grid.map_exact
    intro p c
    constructor
    · intro hz
      exact ⟨⟨c, (h₀ p c).mpr ⟨c.prop, congrArg Subtype.val hz⟩⟩, rfl⟩
    · rintro ⟨c,rfl⟩
      exact Subtype.ext ((h₀ p c).mp c.prop).2

  rw [← proj.rank]
  apply add_le_add
  · apply len_mono
    refine (g.render K x).le_thru.mpr ?_
    rintro t _ ⟨_,⟨v,hv,rfl⟩,rfl⟩
    change g.shift _ (g.grid.eval _ _ (g.grid.map _ _ _ v)) ∈ Z
    rw [tuple_eval g a L K h]
    exact hY v hv t
  · refine (len_mono ?_).trans (incl.len_map_le _)
    rintro v ⟨hv,hz⟩
    obtain ⟨u,rfl⟩ := (hex v).mp hz
    refine ⟨u, (mem_source g L₀).mpr fun d => ?_,rfl⟩
    have e : g.grid.eval L d (incl u) = g.grid.eval L₀ d u := by
      simpa only [map_one, Hom.one_apply] using
        g.grid_eval_map ι₀ (t := d) (t' := d) (a := 1) (fun _ _ => (one_mul _).symm) u
    rw [← e]
    exact (mem_source g L).mp hv d

variable (x : T → ι → Tors) (a : W → Site ι S → T → D → Kalg)

/-- Subcode for those arrays supported on I after coordinate change. -/
private def level (I : Finset W) : Code Kalg (Site ι S) D where
  fiber p :=
    { carrier := {c | ∀ i ∉ I, scalar (a i p) c = 0}
      zero_mem' := fun _ _ => map_zero _
      add_mem' := fun h h' i hi => by rw [map_add, h i hi, h' i hi, zero_add]
      smul_mem' := fun _ _ h i hi => by rw [map_smul, h i hi, smul_zero] }
  detect := ⟨Finset.univ, fun _ _ _ h => funext fun d => h d (Finset.mem_univ _)⟩

variable [Fintype W] [LinearOrder W]
variable (K : W → Code Kalg (Site ι S) T)
variable (Y : V.Cut) (Z : W → V.Cut)

private theorem sum_level
    (hzero : ∀ p c, (∀ i, scalar (a i p) c = 0) → c = 0)
    (hgrade : ∀ p c i, (∀ j, i < j → scalar (a j p) c = 0) →
      scalar (a i p) c ∈ K i p)
    (hvector : ∀ (v : D → V), (∀ d, v d ∈ Y) → ∀ t i,
      (∀ j, i < j → tuple g (a j) t v = 0) →
        g.shift (-x t) (tuple g (a i) t v) ∈ Z i) :
    Fintype.card D * len Y ≤ ∑ i, len ((g.render (K i) x).thru (Z i)) := by
  refine (source_full g (level a Finset.univ) (fun p c i hi => (hi (Finset.mem_univ i)).elim) Y).trans ?_
  generalize (Finset.univ : Finset W) = I
  induction I using Finset.induction_on_max with
  | empty =>
    rw [Finset.sum_empty, source_nil]
    exact fun p c hc => hzero _ _ (fun i => hc i (Finset.notMem_empty i))
  | insert i I h ih =>
    have hi : i ∉ I := fun hi => lt_irrefl _ (h i hi)
    rw [Finset.sum_insert hi]
    refine le_trans ?_ (add_le_add le_rfl ih)
    have hn : ∀ j, i < j → j ∉ insert i I := by
      intro j hj hj'
      exact lt_asymm hj (h j ((Finset.mem_insert.mp hj').resolve_left (Ne.symm (ne_of_lt hj))))
    apply source_step g x (a i)
    · exact fun p c hc => hgrade _ _ _ (fun j hj => hc j (hn j hj))
    · intro p c
      constructor
      · exact fun hc =>
          ⟨fun j hj => hc j (fun hj' => hj (Finset.mem_insert_of_mem hj')), hc i hi⟩
      · rintro ⟨hc,hci⟩ j hj
        by_cases e : j = i
        · subst j; exact hci
        · exact hc j (by simp [e,hj])
    · intro v hv t
      apply hvector _ ((mem_source g _).mp hv)
      intro j hj
      exact tuple_zero g _ (level a (insert i I)) (fun p c hc => hc j (hn j hj)) v t

end Family

variable (g : Display V ι S)
variable (x : T → ι → Tors) (U : Site ι S → Matrix W W Kalg)
variable [Fintype W]

/-- Change of coordinates at each path argument. -/
@[expose] public def coord (p : Site ι S) (s : W → T → Kalg) (i : W) (t : T) : Kalg :=
  (U (Site.move (x t) p)).mulVec (fun j => s j t) i

/-- Change of coordinates with V-valued coefficients. -/
@[expose] public def act (v : W → V) (i : W) : V :=
  ∑ j, g.ρ (fun p => U p i j) (v j)

section Basis

variable {J : Type} {H : Submodule Kalg (T → Kalg)} (b : Module.Basis J Kalg H)

private def recipe (i : W) (p : Site ι S) (t : T) (d : W × J) : Kalg :=
  U (Site.move (x t) p) i d.1 * (b d.2).val t

variable [Fintype J]

private def sectionOf (c : W × J → Kalg) (w : W) : H :=
  ∑ j, c (w,j) • b j

private theorem scalar_recipe (i : W) (p : Site ι S) (c : W × J → Kalg) :
    scalar (recipe x U b i p) c =
      coord x U p (fun w => (sectionOf b c w).val) i := by
  funext t
  change ∑ d, recipe x U b i p t d * c d =
    ∑ w, U (Site.move (x t) p) i w * (sectionOf b c w).val t
  simp only [Fintype.sum_prod_type, recipe, sectionOf, Submodule.coe_sum,
    Finset.sum_apply, Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun j _ =>
    by rw [mul_assoc, mul_comm _ (c _)]

private def sample (t : T) (v : W × J → V) (w : W) : V :=
  ∑ j, g.scal.map V ((b j).val t) (g.shift (-x t) (v (w,j)))

private theorem shift_recipe (i : W) (t : T) (v : W × J → V) :
    g.shift (-x t) (tuple g (recipe x U b i) t v) =
      act g U (sample g x b t v) i := by
  simp only [tuple, Fintype.sum_prod_type, act, sample, map_sum, Display.shift_act]
  refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← g.constant, ← Hom.mul_apply _ (g.ρ _), ← map_mul]
  congr 2
  funext p
  simp [recipe, Site.move_apply]

end Basis

/--
Grading inequality. `U` changes coordinates at a site, and `Z` are bounds
for grades of the repeated cut `Y` in these coordinates. `H` is a scalar
code; change coordinates on arrays of `H` along each path, with grades
landing in codes `K`. Then through the cuts, sum of lengths is bounded
below by the evident repeated length times code dimension.
-/
public theorem length_le [LinearOrder W] [C.Full]
    (H : Submodule Kalg (T → Kalg)) [Module.Finite Kalg H]
    (K : W → Code Kalg (Site ι S) T)
    (Y : V.Cut) (Z : W → V.Cut)
    (hinj : ∀ p, Injective (U p).mulVec)
    (hgrade : ∀ p s, (∀ w, s w ∈ H) → ∀ i,
      (∀ j, i < j → coord x U p s j = 0) → coord x U p s i ∈ K i p)
    (hY : ∀ b v, v ∈ Y → g.shift b v ∈ Y)
    (hZ : ∀ v, (∀ w, v w ∈ Y) → ∀ i,
      (∀ j, i < j → act g U v j = 0) → act g U v i ∈ Z i) :
    Fintype.card W * (Module.finrank Kalg H : ℝ) * len Y ≤
      ∑ i, len ((g.render (K i) x).thru (Z i)) := by
  let b := Module.finBasis Kalg H
  refine le_trans ?_ (sum_level g x (recipe x U b) K Y Z ?_ ?_ ?_)
  · simp
  · intro p c h
    simp only [scalar_recipe] at h
    have hz (t : T) : (fun w => (sectionOf b c w).val t) = 0 := by
      apply hinj (Site.move (x t) p)
      rw [Matrix.mulVec_zero]
      exact funext fun i => congrFun (h i) t
    funext d
    have hz' : sectionOf b c d.1 = 0 :=
      Subtype.ext (funext fun t => congrFun (hz t) d.1)
    exact Fintype.linearIndependent_iff.mp b.linearIndependent (fun j => c (d.1,j)) hz' d.2
  · intro p c i
    simp only [scalar_recipe]
    exact hgrade _ _ (fun w => Subtype.prop _) i
  · intro v hv t i h
    rw [shift_recipe]
    apply hZ
    · intro w
      exact sum_mem (S := Y.sg) fun j _ => g.scal.map_mem _ (hY _ _ (hv _))
    · intro j hj
      rw [← shift_recipe, h j hj, map_zero]

end OAI.NumberTheory.BSD.C11.D.Grading

namespace OAI.NumberTheory.BSD.C11.AuxGeom
open AG

variable {X : Shape} [Good X] [Basic] {L N : Line X.sp}
variable {I : Type*}

/-- If there are no common zeros, divide the family by the common factor. -/
public theorem Γ.divide (g : I → X.K → Kalg) (hg : ∀ i, g i ∈ Γ' L)
    (hn : ∀ x, ∃ i, g i x ≠ 0)
    {f : X.T → Kalg}
    (h : ∀ i, (fun t => g i (X.pt t) * f t) ∈ Γ (L + N)) :
    f ∈ Γ N := by
  choose a ha ea using fun i => ΓOn.mem_iff.mp (hg i)
  choose b hb eb using fun i => ΓOn.mem_iff.mp (h i)
  have ka (i) (x) : atK x (a i) = g i x := congrFun (ea i) x
  have kb (i) (t) : atK (X.pt t) (b i) = g i (X.pt t) * f t := congrFun (eb i) t
  have cross (i j) : a i * b j = a j * b i := by
    apply atK_ext_tors ((ha i).mul (hb j)) ((ha j).mul (hb i))
    intro t
    rw [map_mul, map_mul, ka, ka, kb, kb, mul_left_comm]
  have cover (p : Point X.sp) : ∃ i, IsUnit (a i p.x) := by
    have ho : IsOpen {p : Point X.sp | ∃ i, IsUnit (a i p.x)} := by
      apply isOpen_iff_mem_nhds.mpr
      rintro q ⟨i, hi⟩
      exact ((ha i q).eventually_unit hi).mono fun _ hu => ⟨i,hu⟩
    refine (Basic.dense X).subset isOpen_univ ho ?_ (Set.mem_univ p)
    rintro _ ⟨-,x,rfl⟩
    obtain ⟨i, hi⟩ := hn x
    refine ⟨i, show IsUnit (atK x (a i)) from ?_⟩
    rwa [ka, isUnit_iff_ne_zero]
  have aux (p : Point X.sp) : ∃ r : p.R, ∀ i, a i p.x * r = b i p.x := by
    obtain ⟨j,hj⟩ := cover p
    refine ⟨b j p.x * Ring.inverse (a j p.x), fun i => ?_⟩
    have he : a i p.x * b j p.x = a j p.x * b i p.x :=
      congrArg (Val.eval p.x) (cross i j)
    rw [← mul_assoc, he, mul_comm _ (b i p.x), mul_assoc,
      Ring.mul_inverse_cancel _ hj, mul_one]
  choose r hr using aux
  let s : Val X.sp := ⟨fun x => r ⟨_,x⟩⟩
  refine ⟨s, fun p => ?_, funext fun t => ?_⟩
  · obtain ⟨i, hi⟩ := cover p
    have : N.RegAt p ((a i).inv * b i) := by
      simpa only [neg_add_cancel_left] using ((ha i p).inv hi).mul (hb i p)
    apply this.congr
    refine ((ha i p).eventually_unit hi).mono fun q hq => ?_
    change Ring.inverse (a i q.x) * b i q.x = r q
    rw [← hr, ← mul_assoc, Ring.inverse_mul_cancel _ hq, one_mul]
  · obtain ⟨i,hi⟩ := hn (X.pt t)
    apply mul_left_cancel₀ hi
    rw [← kb, ← ka]
    exact hr (X.point (X.pt t)) i

end OAI.NumberTheory.BSD.C11.AuxGeom

namespace OAI.NumberTheory.BSD.C11.D.Pencil
open AG AuxGeom MRP.Parity

local notation "Bit" => ZMod 2

variable {X Y : Shape}

/-- Basis change splitting a pencil, in terms of just the entries we use. -/
public structure Splitting (L : Line X.sp) (T : X.T → GLbit Kalg) : Prop where
  kernel : ∃ g : Bit → X.K → Kalg, (∀ b, g b ∈ Γ' L) ∧
    (∀ x, ∃ b, g b x ≠ 0) ∧ ∀ t b, (T t).val b 0 = g b (X.pt t)
  quotient (b : Bit) : (fun t => ((T t)⁻¹).val 1 b) ∈ Γ L

public theorem Splitting.pull {L : Line X.sp} {T : X.T → GLbit Kalg} (h : Splitting L T)
    {f : Map Y X} {q} (hq : f.Acts q) : Splitting (L.pull f.hom) (fun t => T (q t)) where
  kernel := by
    obtain ⟨g,hg,hn,he⟩ := h.kernel
    exact ⟨fun b x => g b (f x), fun _ => Γ'.pull (hg _) _, fun _ => hn _,
      fun t b => by rw [he, ← hq t]⟩
  quotient _ := Γ.pull (h.quotient _) hq

variable {ι : Type}

/-- Test contraction. Apply quotient rows on the plus slots. -/
private def test (T : ι → GLbit Kalg) (d : Bits ι) (i : ι) : Matrix Bit Bit Kalg :=
  if d i = 0 then 1 else Matrix.of fun _ b => ((T i)⁻¹).val 1 b


private theorem test_plus (T : ι → GLbit Kalg) (d : Bits ι) (i : ι) (h : d i ≠ 0) (a b : Bit) :
    (test T d i * (T i).val) a b = if d i = b then 1 else 0 := by
  have h1 : d i = 1 := by
    exact (show ∀ x : Bit, x ≠ 0 → x = 1 by decide) _ h
  rw [test, ite_eq_right h, h1]
  change (((T i)⁻¹).val * (T i).val) 1 b = _
  rw [← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_apply]

variable [Fintype ι] [DecidableEq ι]

-- If w = Tz, contraction at d when z vanishes in higher coordinates.
private theorem test_mulVec
    (T : ι → GLbit Kalg) (d : Bits ι) (w z : Bits ι → Kalg)
    (hw : (kron fun i => (T i).val).mulVec z = w)
    (hz : ∀ e, key d < key e → z e = 0) (r : Bits ι) :
    (kron (test T d)).mulVec w r =
      (∏ i, if d i = 0 then (T i).val (r i) 0 else 1) * z d := by
  rw [← hw, Matrix.mulVec_mulVec, ← kron_mul]
  simp only [Matrix.mulVec, dotProduct, kron_apply, Pi.mul_apply]
  rw [Finset.sum_eq_single d]
  · congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases h : d i = 0
    · simp [test, h]
    · rw [test_plus T d i h, ite_eq_left rfl, ite_eq_right h]
  · intro e _ he
    by_cases h : ∀ i, d i ≠ 0 → d i = e i
    · have hle : key d ≤ key e := by
        apply key_mono
        intro i
        by_cases hi : d i = 0
        · simp [hi]
        · exact le_of_eq (congrArg _ (h i hi))
      rw [hz e (hle.lt_of_ne (Ne.symm (key.injective.ne he))), mul_zero]
    · push Not at h
      obtain ⟨i,hi,he⟩ := h
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (by rw [test_plus T d i hi, ite_eq_right he]),
        zero_mul]
  · simp

-- The scalar grading.
private theorem section_grade [Good X] [Basic]
    (L : ι → Line X.sp) (T : X.T → ι → GLbit Kalg)
    (hs : ∀ i, Splitting (L i) (fun t => T t i))
    (H : Line X.sp) (d : Bits ι) (w z : Bits ι → X.T → Kalg)
    (hw : ∀ e, w e ∈ Γ H)
    (he : ∀ t, (basis T t).mulVec (fun e => z e t) = fun e => w e t)
    (hz : ∀ e, key d < key e → z e = 0) :
    z d ∈ Γ ((∑ i, sign (d i) • L i) + H) := by
  choose g hg hn ek using fun i => (hs i).kernel
  let s (i : ι) (b : Bit) := if d i = 0 then g i b else 1
  let A (i) := if d i = 0 then L i else 0
  let B (i) := if d i = 0 then 0 else L i
  apply Γ.divide (L := ∑ i, A i) (fun r : Bits ι => ∏ i, s i (r i))
  · intro r
    apply ΓOn.prod
    intro i _
    unfold s A
    split
    · exact hg i _
    · exact ΓOn.one _
  · intro x
    choose r hr using fun i => hn i x
    refine ⟨r, ?_⟩
    rw [Finset.prod_apply]
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    unfold s
    split
    · exact hr i
    · exact one_ne_zero
  · intro r
    have e : (∑ i, A i) + ∑ i, sign (d i) • L i = ∑ i, B i := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      by_cases h : d i = 0 <;> simp [A,B,sign,h]
    rw [← add_assoc, e]
    have e' : (fun t => (∏ i, s i (r i)) (X.pt t) * z d t) =
        ∑ e : Bits ι, (∏ i, (fun t => test (T t) d i (r i) (e i))) * w e := by
      funext t
      simp only [Finset.sum_apply, Pi.mul_apply, Finset.prod_apply]
      change _ = (kron (test (T t) d)).mulVec (fun e => w e t) r
      rw [test_mulVec _ _ _ _ (he t) (fun e h => congrFun (hz e h) t)]
      congr 1
      apply Finset.prod_congr rfl
      intro i _
      unfold s
      split
      · exact (ek i t _).symm
      · rfl
    rw [e']
    refine Submodule.sum_mem _ fun e _ => ΓOn.mul ?_ (hw e)
    apply ΓOn.prod
    intro i _
    by_cases h : d i = 0
    · simp only [test, B, ite_eq_left h]
      exact ΓOn.const ..
    · simp only [test, B, ite_eq_right h, Matrix.of_apply]
      exact (hs i).quotient _

variable {C : Stage} [C.Full] {V : C.Obj} {κ S : Type} [Fintype κ] [Finite S]

private theorem basis_leftInverse {U : Type} (T : U → ι → GLbit Kalg) (p : U) :
    LeftInverse (basis T p).mulVec (basis T⁻¹ p).mulVec := by
  intro v
  rw [Matrix.mulVec_mulVec, ← Pi.mul_apply, ← basis_mul, mul_inv_cancel,
    basis_one, Pi.one_apply, Matrix.one_mulVec]

/-- Splitting the pencils attached to the slots, with signed line sums A. -/
@[expose] public def Attached
    (T : Site κ S → ι → GLbit Kalg) (A : Bits ι → Lines κ S) : Prop :=
  ∀ s, ∃ L : ι → Line (pow κ).sp,
    (∀ i, Splitting (L i) (fun p => T (s,p) i)) ∧
    (∀ d, (A d).line s = ∑ i, sign (d i) • L i)

/-- The first grading inequality for pencils, at each twist. -/
public theorem first_grading [Basic] [AtlasGap]
    (g : Display V κ S) (T : Site κ S → ι → GLbit Kalg) (A : Bits ι → Lines κ S)
    (ha : Attached T A) (hA : ∀ d, (A d).Good)
    (x : κ → ℤ) (H : ℤ × Tors) (Y : V.Cut)
    (hY : ∀ b v, v ∈ Y → g.shift b v ∈ Y) :
    Fintype.card (Bits ι) * (Module.finrank Kalg (Γ (twist H)) : ℝ) * len Y ≤
      ∑ d, len ((g.row (A d) x H).thru (firstCut g.ρ T d Y)) := by
  let : LinearOrder (Bits ι) := keyOrder
  refine Grading.length_le g (stepBy x) (basis T⁻¹) (Γ (twist H))
    (fun d => (A d).code x H) Y (fun d => firstCut g.ρ T d Y)
    (fun p => (basis_leftInverse T p).injective) ?_ hY ?_
  · intro p w hw d hz
    obtain ⟨L,hs,hL⟩ := ha p.1
    have e : (A d).path x p = ∑ i, sign (d i) • (L i).pull (pathMap x p.2).hom := by
      rw [Lines.path, hL]
      change (Line.pullHom (pathMap x p.2).hom) _ = _
      simp only [map_sum, map_zsmul]; rfl
    rw [(hA d).fiber_code, e]
    refine section_grade (X := M) (fun i => (L i).pull (pathMap x p.2).hom) (fun t => T (Site.move (stepBy x t) p))
      ?_ (twist H) d w
      (Grading.coord (stepBy x) (basis T⁻¹) p w) hw
      ?_ hz
    · exact fun i => (hs i).pull (pathMap_acts x p.2)
    · intro t
      exact basis_leftInverse T (Site.move (stepBy x t) p) (fun e => w e t)
  · intro v hv d hz
    have he (e) : basisEnd g.ρ T⁻¹ v e = Grading.act g (basis T⁻¹) v e :=
      rack_apply ..
    exact mem_coordinate.mpr ⟨basisEnd g.ρ T⁻¹ v, ⟨v,hv,rfl⟩,
      mem_headCut.mpr (fun e h => (he e).trans (hz e h)), he d⟩

end OAI.NumberTheory.BSD.C11.D.Pencil
