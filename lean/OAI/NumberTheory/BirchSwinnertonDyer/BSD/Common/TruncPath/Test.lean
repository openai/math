module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TruncPath.GoodFil
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TruncPath.Splitting
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TruncPath.Stage

/-!
# Holomorphic projections on the scene

Their size on explorations is polynomial in word length, cusp depth,
and initial loop length.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory AlgebraicGeometry

namespace BSD.Common.TruncPath
open scoped Analytic
open BSD.P4.Interp Propagation
variable {X : Sch ℚ} [X.IsAffineCurve] {d : ℕ} {a b : X.pts ℚ} {e f : Emb}

/-- Test data, with a chosen big cell splitting. -/
structure Test (X : Sch ℚ) (d : ℕ) (a : X.pts ℚ) where
  F : Flag d (cx X a)
  good : GoodFil (X.bc incQ) d _ F
  K : Submodule ℂ (RatP X ℂ d a a)
  split : Split length K (F (cx X a))

namespace Test
variable (T : Test X d a)
  {z : X.pt incQ}
omit [X.IsAffineCurve] in
lemma exists_eq {F : Flag d (cx X a)}
    (h : GoodFil (X.bc incQ) d _ F) :
    ∃ T : Test X d a, T.F = F := by
  obtain ⟨K,k⟩ := Split.exists_split finFil (F (cx X a))
  exact ⟨⟨F,h,K,k⟩,rfl⟩

def op (p : Arc (cx X a) z) : Module.End ℂ (RatP X ℂ d a a) :=
  Split.pr T.K (T.F.view p)


section
omit [X.IsAffineCurve]

lemma split_view (p : Arc (cx X a) z) : Split length T.K (T.F.view p) :=
  T.split.vary finFil (T.good.graded _ p)

/-- Vanishing on initial columns. -/
lemma kill (p : RatArc X a a) :
    T.op p (cls _ d p.symm) = 0 := by
  apply (T.split_view p).right finFil
  change append p (cls ℂ d p.symm) ∈ T.F _
  rw [append_cls]; simp; exact T.good.unit

/-- Recover an output functional by the test. -/
lemma read (p : Arc (cx X a) z)
    (l : Module.Dual ℂ (P ℂ d (cx X a) z)) (h : T.F z ≤ LinearMap.ker l)
    (x : RatP X ℂ d a a) :
    l (append p x) = l (append p (T.op p x)) := by
  rw [← sub_eq_zero, ← map_sub, ← map_sub]
  exact h ((T.split_view p).sub finFil x)

lemma cast {w : X.pt incQ} (p : Arc (cx X a) z) (h : w = z) :
    T.op (p.cast rfl h) = T.op p := by subst w; simp

lemma congr {p q : Arc (cx X a) z} (h : cls ℂ d p = cls ℂ d q) :
    T.op p = T.op q := by
  have k : T.F.view p = T.F.view q := by
    ext x; change comp x (cls _ _ p) ∈ T.F z ↔ comp x (cls _ _ q) ∈ T.F z; rw [h]
  rw [op,op,k]


lemma prefix_mem (p : Arc (cx X a) z) (g : Loop (cx X a)) {x} (hx : x ∈ T.F.view p) :
    append (Loop.arc g⁻¹) x ∈ T.F.view (g • p) := by
  change append p x ∈ T.F z at hx
  change append (g • p) _ ∈ T.F z
  rw [append_apply,append_apply,comp_assoc,comp_cls]
  simpa [smul_def,append_apply] using hx

end

lemma prefix_modest {I : Type*} {r : I → ℝ}
    {z : I → X.pt incQ} {p : ∀ i, Arc (cx X a) (z i)}
    (h : Modest r (fun i => T.op (p i)))
    {g : I → Loop (cx X a)} (L : Gauge (Loop (cx X a)))
    (hg : Slow r (fun i => L.size (g i))) :
    Modest r (fun i => T.op (g i • p i)) := by
  have k := (modest_arc L d).along (fun i => (g i)⁻¹) (s:=r)
    (by simpa only [Gauge.size,L.inv] using hg)
  refine Split.reg_change finFil
    (L := fun i => (append (Loop.arc (g i)⁻¹)).toLinearMap)
    (fun i => T.split_view (p i)) (fun i => T.split_view _)
    (fun i _ hx => T.prefix_mem _ _ hx) ?_ ?_ h
  · intro i n x hx
    change x - append (Loop.arc (g i)⁻¹) x ∈ length _
    rw [← neg_sub]
    exact Submodule.neg_mem _ (append_sub _ n x hx)
  · exact Reg.of_apply fun x => k.map (comp x)


omit [X.IsAffineCurve] in
lemma analytic {U : Set ℂ} (ho : IsOpen U) (p : Family (cx X a))
    (hx : ∀ z ∈ U, X.AnalyticPtAt p.x z)
    (hp : p.Flat U) (z) (hz : z ∈ U) :
    Reg (holAt z) (fun w => T.op (p.q w)) :=
  T.good.interior U ho p hx hp T.K T.split z hz

omit [X.IsAffineCurve] in
lemma cusp {I : Type*} {r : I → ℝ} (p : Family (cx X a))
    (hx : Cusp (X.bc incQ) (Real.exp 1) p.x)
    (hp : p.Flat (halfPlane (Real.exp 1)))
    (z : I → ℂ) (hz : ∀ i, (z i).re ≤ 0) (k : Slow r (fun i => ‖z i‖)) :
    Modest r (fun i => T.op (p.q (z i))) := by
  exact (T.good.cusp p hx hp T.K T.split).along (fun i => ⟨z i,hz i⟩) k

variable (S : Slice X d a b) {C : Scene S.B.T}




/-- Moving test on a scene, prefixed by x. -/
def run (x : Loop (cx X a)) (z : C.D) := T.op (S.pose x z)

def family (x : Loop (cx X a)) (q : ℂ → C.D) : Family (cx X a) :=
  ⟨S.mark C ∘ q, fun z => S.pose x (q z)⟩

lemma flat (x) {q : ℂ → C.D} {s} (hq : ContinuousOn q s) :
    (family S x q).Flat s := by
  refine ⟨(S.mark C).continuous.comp_continuousOn hq, fun z w r => ?_⟩
  change (S.pose x (q z)).trans (r.map ((S.mark C).comp ⟨_,hq.domRestrict⟩)) = _
  rw [Path.Homotopic.Quotient.map_comp]
  exact S.pose_cont x _ _ _

lemma hol (x) (l : Module.Dual ℂ (Module.End ℂ (RatP X ℂ d a a))) :
    C.Hol (l ∘ T.run S x) := by
  intro q s h z hz
  exact mem_holAt.mp (T.analytic h.isOpen (family S x q)
    (fun w hw => Sch.AnalyticPtAt.app (X:=S.B.T.O.bc C.τ) (f:=.id ℂ)
      (x:=C.π ∘ q) (a:=w) (h.an w hw) (targetMorph S.proj _ ≫ Slice.adjust X)) (flat S x h.cont) z hz l)


lemma cusp_family (q : C.cusps) (x) :
    Cusp (X.bc incQ) (Real.exp 1) (family S x q.1).x := by
  obtain ⟨v,hv,h⟩ := C.cusps_extend q.1 q.2
  refine ⟨_,_,S.B.T.j.bc C.τ,targetMorph S.proj C.τ ≫ Slice.adjust X,v,
    Sch.IsCurve.exists_model, ?_, hv,
    fun z hz => ⟨_,h z ((mem_half z).mpr hz), rfl⟩⟩
  exact MorphismProperty.of_isPullback (Sch.isPullback_bcProj _ _).flip S.B.T.j_open

lemma cusp_flat (q : C.cusps) (x) :
    (family S x q.1).Flat (halfPlane (Real.exp 1)) :=
  flat S x ((C.cusps_plot _ q.2).cont.mono fun z => (mem_half z).mpr)


variable {I : Type*} {r : I → ℝ}

lemma core_modest {z : I → C.D} (h : ∀ i, z i ∈ C.core) :
    Modest r (fun i => T.run S 1 (z i)) :=
  Modest.compact C.compact (fun l => (T.hol S 1 l).continuous.continuousOn) h

lemma cusp_modest {z : I → C.D} {R : I → ℝ} (hr : Slow r R)
    (q : C.cusps)
    (h : ∀ i, ∃ w : ℂ, w.re ≤ 0 ∧ ‖w‖ ≤ R i ∧ q.1 w = z i) :
    Modest r (fun i => T.run S 1 (z i)) := by
  choose w hw k eq using h
  simp_rw [← eq]
  exact T.cusp _ (cusp_family S q 1) (cusp_flat S q 1) w hw (hr.mono k)

lemma fixed_modest {z : I → C.D} {R : I → ℝ} (hr : Slow r R)
    (h : ∀ i, z i ∈ C.core ∨ ∃ q ∈ C.cusps, ∃ w : ℂ,
      w.re ≤ 0 ∧ ‖w‖ ≤ R i ∧ q w = z i) :
    Modest r (fun i => T.run S 1 (z i)) := by
  refine Modest.cover (fun q : Option C.cusps => fun i => q.elim (z i ∈ C.core)
    (fun q => ∃ w : ℂ, w.re ≤ 0 ∧ ‖w‖ ≤ R i ∧ q.1 w = z i)) ?_ ?_
  · intro i
    rcases h i with k | ⟨q,hq,k⟩
    · exact ⟨none,k⟩
    · exact ⟨some ⟨q,hq⟩,k⟩
  rintro (_|q)
  · exact T.core_modest S (fun i => i.2)
  · exact T.cusp_modest S (hr.comp Subtype.val) q (fun i => i.2)

lemma act (x) (l : C.Word) (z : C.D) :
    T.run S x (C.act l z) = T.run S (x*S.turn l) z := by
  unfold run; rw [S.pose_act,T.cast]

lemma congr_run {x y} (e : cls ℂ d (Loop.arc x) = cls ℂ d (Loop.arc y)) :
    T.run S (C:=C) x = T.run S y := by
  funext z
  apply T.congr
  simp only [Slice.pose,smul_def,← comp_cls,e]

lemma modest (L : Gauge (Loop (cx X a))) {x : I → Loop (cx X a)}
    (hx : Slow r (fun i => L.size (x i))) {R : I → ℝ} (hr : Slow r R)
    {z : I → C.D} (hz : ∀ i, z i ∈ C.explore (R i)) :
    Modest r (fun i => T.run S (x i) (z i)) := by
  choose l hl w eq k using hz
  simp_rw [← eq,T.act]
  obtain ⟨b,hb,m⟩ := S.turn_bound L C
  have ht : Slow r (fun i => L.size (S.turn (l i))) :=
    ((Slow.const b).mul (hr.mono hl) (fun _ => by positivity)).mono (fun i => m _)
  have hxt : Slow r (fun i => L.size (x i * S.turn (l i))) :=
    (hx.add ht).mono fun i => by exact_mod_cast L.mul _ _
  have h := T.fixed_modest S hr k
  simp only [run,Slice.pose,one_smul] at h
  exact T.prefix_modest h L hxt


lemma bound (L : Gauge (Loop (cx X a))) (C : Scene S.B.T)
    {J : Type*} [Finite J] (l : J → Module.Dual ℂ (Module.End ℂ (RatP X ℂ d a a))) :
    ∃ k : ℕ, ∀ (R : ℝ) (x : Loop (cx X a)), L.size x ≤ R →
      ∀ z ∈ C.explore R, ∀ j, ‖l j (T.run S x z)‖ ≤ max 2 R ^ k := by
  let D := {t : ℝ × Loop (cx X a) × C.D // L.size t.2.1 ≤ t.1 ∧ t.2.2 ∈ C.explore t.1}
  have h := T.modest S L (I:=D) (x:=fun t => t.1.2.1) (z:=fun t => t.1.2.2)
    (r:=fun t => t.1.1) (Slow.self.mono fun t => t.2.1) Slow.self (fun t => t.2.2)
  obtain ⟨k,hk⟩ := Slow.uniform fun j => h.bound (l j)
  exact ⟨k,fun r x hx z hz j => hk j ⟨(r,x,z),hx,hz⟩⟩

lemma run_at (x : Loop (cx X a)) (z : C.D) {w} (h : w = S.mark C z) :
    T.op (S.poseAt x z w) = T.run S x z := by
  rw [S.poseAt_eq _ h,T.cast]; rfl

end Test
end BSD.Common.TruncPath

end OAI.NumberTheory.BirchSwinnertonDyer
