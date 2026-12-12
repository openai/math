import OAI.CategoryTheory.BigradedDG.FreeCategory
import OAI.CategoryTheory.BigradedDG.Subquotient

/-!
Closed morphisms invertible in cohomology give a path object for differential graded categories.
-/

namespace OAI.CategoryTheory.DGCat.PathObject

noncomputable section
open OAI.Algebra.BigradedComplex BigradedDG Function
section

variable {k M : Type} [Field k] [AddCommGroup M] [Module k M]

def shiftedGrading (A : Grading k M) : Grading k M where
 proj i := A.proj (i-step)
 proj_idempotent _ := A.proj_idempotent _
 proj_orthogonal i j x e := A.proj_orthogonal _ _ x (by simpa using e)
 spans p a c x := A.spans p (@a) (fun i x e => c (i+step) x (by rwa [add_sub_cancel_right])) x

lemma mem_shiftedGrading (A : Grading k M) (i y) :
    y ∈ (shiftedGrading A).component i ↔ y ∈ A.component (i-step) := Iff.rfl

open BigradedDG.Cochain LinearMap
variable {A B C : DGCategory}

section window

variable {X Y Z : Cochain} (f : Hom X Z) (g : Hom Y Z)

@[implicit_reducible] def homotopyPullback : Cochain where
 V := X.V × Y.V × Z.V
 cx := { Grading.prod X.cx.toGrading (Y.cx.toGrading.prod (shiftedGrading Z.cx.toGrading)) with
  d := (X.d ∘ₗ LinearMap.fst ℂ X.V _).prod
           ((Y.d ∘ₗ LinearMap.fst ℂ Y.V Z.V ∘ₗ LinearMap.snd ℂ X.V _).prod
            ((- Z.d ∘ₗ LinearMap.snd ℂ Y.V Z.V ∘ₗ LinearMap.snd ℂ X.V _)
              + (f.map ∘ₗ LinearMap.fst ℂ X.V _) - (g.map ∘ₗ LinearMap.fst ℂ Y.V Z.V ∘ₗ LinearMap.snd ℂ X.V _)))
  d_sq := by
    rintro ⟨x, y, z⟩; change (X.d (X.d x), Y.d (Y.d y), -Z.d (-Z.d z+f x-g y)+ f (X.d x)- g (Y.d y)) = (0, 0, 0); rw [f.commute_d, g.commute_d]; simp only [map_sub, map_add, map_neg, Cochain.dd]; abel_nf
  d_mem := @fun i x g0 => by
    obtain ⟨xh, p⟩ := (Grading.mem_prod ..).mp g0
    obtain ⟨yh, zh⟩ := (Grading.mem_prod ..).mp p
    refine (Grading.mem_prod ..).mpr ⟨X.cx.d_mem xh, (Grading.mem_prod ..).mpr ⟨Y.cx.d_mem yh, ?_⟩⟩
    rw [mem_shiftedGrading, add_sub_cancel_right]
    have k := Z.cx.d_mem ((mem_shiftedGrading ..).mp zh); rw [sub_add_cancel] at k
    exact Submodule.sub_mem _ (Submodule.add_mem _ (Submodule.neg_mem _ k) (f.preservesDegree xh)) (g.preservesDegree yh) }

@[simp] lemma homotopyPullback_d (x y z) :
    (homotopyPullback f g).d (x, y, z) = (X.d x, Y.d y, - Z.d z + f x-g y) := rfl

lemma homotopyPullback_grade {i r} :
    r ∈ (homotopyPullback f g).G i ↔ r.1 ∈ X.G i ∧ r.2.1 ∈ Y.G i ∧ r.2.2 ∈ Z.G (i-step) := by
 rw [show (homotopyPullback f g).G i = (Grading.prod X.cx.toGrading _).component i from rfl,
     Grading.mem_prod, Grading.mem_prod, mem_shiftedGrading]

def fst : Hom (homotopyPullback f g) X where
 map := LinearMap.fst ..
 preservesDegree := @fun _ _ h => ((homotopyPullback_grade f g).mp h).1
 comm _ := rfl

def snd : Hom (homotopyPullback f g) Y where
 map := LinearMap.fst ℂ Y.V Z.V ∘ₗ LinearMap.snd ℂ X.V _
 preservesDegree := @fun _ _ h => ((homotopyPullback_grade f g).mp h).2.1
 comm _ := rfl

lemma surjective_fst : Surjective (fst f g) := fun x => ⟨(x, 0, 0), rfl⟩

lemma surjective_snd : Surjective (snd f g) := fun y => ⟨(0, y, 0), rfl⟩

lemma mem_cycles {i x y z} :
    (x, y, z) ∈ (homotopyPullback f g).cx.cycles i ↔ x ∈ X.cx.cycles i ∧ y ∈ Y.cx.cycles i ∧ z ∈
      Z.G (i-step) ∧ Z.d z = f x-g y := by
 rw [Complex.mem_cycles, Complex.mem_cycles, Complex.mem_cycles]
 constructor
 · rintro ⟨a, b⟩
   have m := (homotopyPullback_grade f g).mp a
   have h := congrArg (fun q => q.2.2) b
   change -Z.d z+f x-g y = 0 at h
   exact ⟨⟨m.1, congrArg Prod.fst b⟩, ⟨m.2.1, congrArg (fun q => q.2.1) b
       ⟩,m.2.2,eq_of_sub_eq_zero (by rw [show Z.d z-(f x-g y)=-(-Z.d z+f x-g y) by abel,h,neg_zero])⟩
 · rintro ⟨⟨a, b⟩, ⟨c, d⟩, p, q⟩
   refine ⟨(homotopyPullback_grade f g).mpr ⟨a, c, p⟩, ?_⟩
   change (X.d x, Y.d y, -Z.d z+f x-g y) = (0, 0, 0)
   change X.d x = 0 at b; change Y.d y = 0 at d; rw [b, d, q]; congr 2; abel

set_option pp.proofs false in
theorem quasi_fst (h : g.QuasiIso) : (fst f g).QuasiIso := by
 intro i
 constructor
 · apply ((fst f g).injective_iff i).mpr
   rintro ⟨x, y, z⟩ t u
   obtain ⟨a, b, k, c⟩ := (mem_cycles f g).mp t
   obtain ⟨x₀, p, q⟩ := X.cx.mem_boundaries.mp u
   change X.d x₀ = x at q
   have bg : g y ∈ Z.cx.boundaries i := by
     refine ⟨f x₀-z, Submodule.sub_mem _ (f.preservesDegree p) k, ?_⟩
     change Z.d (f x₀-z) = _
     rw [map_sub, ←f.commute_d, q, c]; abel
   obtain ⟨y₀, r, s⟩ := ((g.injective_iff i).mp (h i).1 y b bg)
   let u := i-step
   let Y₀ := g y₀-f x₀+z
   have Yg : Y₀ ∈ Z.cx.cycles u := by
     refine ⟨Submodule.add_mem _ (Submodule.sub_mem _ (g.preservesDegree r) (f.preservesDegree p))
         k, ?_⟩
     change Z.d (_+z) = 0
     change Y.d y₀ = y at s
     rw [map_add, map_sub, ←g.commute_d, ←f.commute_d, s, q, c]; abel
   obtain ⟨w, wg, wv⟩ := ((g.surjective_iff _).mp (h u).2 Y₀ Yg)
   obtain ⟨z₀, j, t⟩ := wv
   use (x₀, y₀-w, z₀)
   refine ⟨(homotopyPullback_grade f g).mpr ⟨p, Submodule.sub_mem _ r wg.1, j⟩, ?_⟩
   change X.d _ = _ at q; change Y.d y₀ = y at s; change Z.d z₀ = _ at t
   change (homotopyPullback f g).d _ = _
   rw [homotopyPullback_d, map_sub, s, q, show Y.d w = 0 from wg.2, t, CochainMap.map_sub, sub_zero]
   rw [show -(g w - Y₀) + f x₀ - (g y₀ - g w) = z by unfold Y₀; abel]
 · apply ((fst f g).surjective_iff i).mpr
   intro x hx; obtain ⟨y, p, t⟩ := ((g.surjective_iff _).mp (h i).2 _ (f.maps_cycles hx))
   obtain ⟨z, q, r⟩ := t
   exact ⟨(x, y, -z), (mem_cycles f g).mpr ⟨hx, p, Submodule.neg_mem _ q, by change Z.d z = _ at r; rw [map_neg, r]; abel⟩, show x-x ∈ _ from by rw [sub_self]; exact Submodule.zero_mem _⟩

end window

abbrev ClosedZero (B : DGCategory) {x y : B.Obj} (w : B.homComplex x y) :=
  w ∈ (B.homComplex x y).cx.cycles 0

def postcomp {x y : B.Obj} (z : B.Obj) (w : B.homComplex x y) (h : ClosedZero B w) :
    Hom (B.homComplex z x) (B.homComplex z y) where
 map := (B.comp z x y).e w
 preservesDegree := @fun i u p => zero_add i ▸ (B.comp z x y).deg h.1 p
 comm q := by rw [(B.comp z x y).diff h.1,show (B.homComplex x y).d w=0 from h.2, sign_zero]; simp

def precomp {x y : B.Obj} (z : B.Obj) (w : B.homComplex x y) (h : ClosedZero B w) :
    Hom (B.homComplex y z) (B.homComplex x z) where
 map := (B.comp x y z).e.flip w
 preservesDegree := @fun i u p => add_zero i ▸ (B.comp x y z).deg p h.1
 comm q := by
   change (B.comp x y z).e _ _ = (B.homComplex x z).d (((B.comp x y z).e q) w)
   rw [Pairing.deriv, show (B.homComplex x y).d w = 0 from h.2, map_zero, add_zero]

variable (R : DGFunctor A B)

structure PathObj where
 src : A.Obj
 tgt : B.Obj
 arrow : B.homComplex (R.obj src) tgt
 closed : ClosedZero B arrow
 quasi_precomp : ∀ z, (precomp z arrow closed).QuasiIso

namespace PathObj
variable {R}
variable (a b c d : PathObj R)

def postcompMap : Hom (A.homComplex a.src b.src) (B.homComplex (R.obj a.src) b.tgt) :=
  (postcomp _ b.arrow b.closed).comp (R.map a.src b.src)

abbrev homComplex : Cochain := homotopyPullback (a.postcompMap b) (precomp _ a.arrow a.closed)

private def compLinear : b.homComplex c →ₗ[ℂ] a.homComplex b →ₗ[ℂ] a.homComplex c :=
 show ((A.homComplex b.src c.src).V × (B.homComplex b.tgt c.tgt).V ×
     (B.homComplex (R.obj b.src) c.tgt).V) →ₗ[ℂ] ((A.homComplex a.src b.src).V ×
     (B.homComplex a.tgt b.tgt).V × (B.homComplex (R.obj a.src) b.tgt).V) →ₗ[ℂ]
   ((A.homComplex a.src c.src).V × (B.homComplex a.tgt c.tgt).V ×
     (B.homComplex (R.obj a.src) c.tgt).V) from
 LinearMap.mk₂ ℂ (fun f g => (((A.comp a.src b.src c.src).e f.1 g.1),
       (B.comp a.tgt b.tgt c.tgt).e f.2.1 g.2.1,
    (B.comp (R.obj a.src) (R.obj b.src) c.tgt).e f.2.2 (R.map _ _ g.1) +
      (B.comp (R.obj a.src) b.tgt c.tgt).e ((B.homComplex b.tgt c.tgt).parity f.2.1) g.2.2))
 (fun f f' g => Prod.ext (by simp) (Prod.ext (by simp) (by simp; abel)))
 (fun a b g => Prod.ext (by simp) (Prod.ext (by simp) (by simp [smul_add])))
 (fun f g g' => Prod.ext (by simp) (Prod.ext (by simp) (by simp; abel)))
 (fun _ _ _ => Prod.ext (by simp) (Prod.ext (by simp) (by simp [smul_add])))

def comp : Pairing (b.homComplex c) (a.homComplex b) (a.homComplex c) where
 e := a.compLinear b c
 deg i j f g k t := by
   obtain ⟨p, q, r⟩ := (homotopyPullback_grade ..).mp k
   obtain ⟨u, v, w⟩ := (homotopyPullback_grade ..).mp t
   refine (homotopyPullback_grade ..).mpr ⟨(A.comp ..).deg p u, (B.comp ..).deg q v, ?_⟩
   refine Submodule.add_mem _ ?_ ?_
   · rw [show i+j-step = (i-step)+j by abel]; exact (B.comp ..).deg r ((R.map _ _).preservesDegree u)
   rw [show i+j-step = i+(j-step) by abel]; rw [(B.homComplex b.tgt c.tgt).parity_G q]; exact (B.comp ..).deg (Submodule.smul_mem _ _ q) w
 diff := @fun i f k g => by
   obtain ⟨x, y, h⟩ := f; obtain ⟨x', y', h'⟩ := g
   obtain ⟨p, q, r⟩ := (homotopyPullback_grade ..).mp k
   apply Prod.ext
   · exact (A.comp a.src b.src c.src).diff p x'
   apply Prod.ext; exact (B.comp a.tgt b.tgt c.tgt).diff q y'
   let z := sign ℂ i; let F := B.homComplex b.tgt c.tgt
   have qh := (B.homComplex b.tgt c.tgt).parity_G q
   change (-(B.homComplex (R.obj a.src) c.tgt).d ((B.comp ..).e h (R.map _ _ x') +
         (B.comp ..).e (F.parity y) h') + (B.comp ..).e c.arrow (R.map _ _ ((A.comp ..).e x x')) -
       (B.comp ..).e ((B.comp ..).e y y') a.arrow) =
     ((B.comp ..).e (-(B.homComplex (R.obj b.src) c.tgt).d h + (B.comp ..).e c.arrow (R.map _ _ x) - (B.comp ..).e y b.arrow) (R.map _ _ x') + (B.comp ..).e (F.parity (F.d y)) h') +
     z • ((B.comp ..).e h (R.map _ _ ((A.homComplex a.src b.src).d x')) + (B.comp ..).e (F.parity y) (-(B.homComplex (R.obj a.src) b.tgt).d h' + (B.comp ..).e b.arrow (R.map _ _ x') - (B.comp ..).e y' a.arrow))
   change F.parity y = z • y at qh
   rw [F.parity_d, qh]
   dsimp only [F, z]
   rw [map_add, Pairing.diff _ r, map_smul (Pairing.e _) z y, LinearMap.smul_apply, map_smul,
       Pairing.diff _ q, R.map_comp]
   simp only [sign_sub, sign_step, mul_neg, mul_one, B.assoc', CochainMap.commute_d, map_smul, map_neg, map_add, map_sub, smul_neg, smul_add, neg_smul, smul_sub, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.neg_apply, smul_smul]; unfold z; simp only [sign_sq, one_smul]
   abel

lemma assoc (x y z) :
    (a.comp c d).e x ((a.comp b c).e y z) = (a.comp b d).e ((b.comp c d).e x y) z := by
 apply Prod.ext; exact A.assoc' x.1 y.1 z.1
 apply Prod.ext; exact B.assoc' x.2.1 y.2.1 z.2.1
 change (B.comp (R.obj a.src) (R.obj c.src) d.tgt).e x.2.2 (R.map _ _ ((A.comp ..).e y.1 z.1)) +
   (B.comp ..).e ((B.homComplex c.tgt d.tgt).parity x.2.1) ((B.comp ..).e y.2.2 (R.map _ _ z.1) +
     (B.comp ..).e ((B.homComplex b.tgt c.tgt).parity y.2.1) z.2.2) =
      (B.comp ..).e ((B.comp ..).e x.2.2 (R.map _ _ y.1) + (B.comp ..).e ((B.homComplex c.tgt d.tgt).parity x.2.1) y.2.2) (R.map _ _ z.1) + (B.comp ..).e ((B.homComplex ..).parity ((B.comp ..).e x.2.1 y.2.1)) z.2.2
 rw [R.map_comp, Pairing.parity_e]; simp only [map_add, LinearMap.add_apply, B.assoc']; abel

lemma unit_closed :
    (((A.unit a.src), B.unit a.tgt, (0 : B.homComplex (R.obj a.src) a.tgt)) : a.homComplex a) ∈
      (a.homComplex a).cx.cycles 0 := by
 refine (mem_cycles ..).mpr
   ⟨⟨A.unit_deg, A.unit_closed _⟩, ⟨B.unit_deg, B.unit_closed _⟩, Submodule.zero_mem _, ?_⟩
 change _ = (B.comp ..).e a.arrow (R.map a.src a.src (A.unit a.src)) - (B.comp ..).e
   (B.unit a.tgt) a.arrow
 rw [R.map_unit, B.comp_id, B.id_comp, map_zero]; exact (sub_self _).symm

theorem unit_comp x :
    (a.comp b b).e (A.unit b.src, B.unit b.tgt, (0 : B.homComplex (R.obj b.src) b.tgt)) x = x := by
 apply Prod.ext; exact A.comp_id x.1
 apply Prod.ext; exact B.comp_id x.2.1
 change (B.comp (R.obj a.src) (R.obj b.src) b.tgt).e 0 _ + (B.comp ..).e
   ((B.homComplex b.tgt b.tgt).parity (B.unit b.tgt)) x.2.2 = x.2.2
 simp only [Cochain.parity_G _ B.unit_deg, sign_zero, one_smul, DGCategory.comp_id, map_zero,
     LinearMap.zero_apply, zero_add]

lemma comp_unit x :
    (a.comp a b).e x (A.unit a.src, B.unit a.tgt, (0 : B.homComplex (R.obj a.src) a.tgt)) = x := by
 apply Prod.ext; exact A.id_comp x.1
 apply Prod.ext; exact B.id_comp x.2.1
 change (B.comp (R.obj a.src) (R.obj a.src) b.tgt).e _ (R.map _ _ (A.unit a.src))+
   (B.comp ..).e _ 0 = x.2.2
 rw [R.map_unit, map_zero, add_zero]; exact B.id_comp ..

end PathObj

end

variable {A B C : DGCategory}
variable (R : DGFunctor A B)

@[implicit_reducible] def mappingPath : DGCategory where
 Obj := PathObj R
 homComplex := PathObj.homComplex
 comp := PathObj.comp
 assoc' := @PathObj.assoc _ _ _
 units := {
  u a := (A.unit a.src, B.unit a.tgt, 0)
  deg a := a.unit_closed.1
  d a := a.unit_closed.2
  after := PathObj.unit_comp
  before := PathObj.comp_unit }

@[implicit_reducible] def source : DGFunctor (mappingPath R) A where
 obj := PathObj.src
 map _ _ := fst ..
 map_unit _ := rfl
 map_comp _ _ := rfl

def target : DGFunctor (mappingPath R) B where
 obj := PathObj.tgt
 map _ _ := snd ..
 map_unit _ := rfl
 map_comp _ _ := rfl

lemma quasi_source (a b) : ((source R).map a b).QuasiIso := quasi_fst _ _ (a.quasi_precomp _)

private lemma closedZero_unit {b : B.Obj} : ClosedZero B (B.unit b) := ⟨B.unit_deg, B.unit_closed _⟩

lemma quasi_precomp_unit {b : B.Obj} (z : B.Obj) :
    (precomp z (B.unit b) closedZero_unit).QuasiIso := by
 rw [show precomp z (B.unit b) closedZero_unit = Cochain.id _ from CochainMap.eq_of_apply_eq fun a => B.id_comp _]; exact CochainMap.quasiIso_id _

@[implicit_reducible] def constant (x : A.Obj) : PathObj R :=
  ⟨x, R.obj x, B.unit _, closedZero_unit, quasi_precomp_unit⟩

private def constantMap (a b : A.Obj) :
    Hom (A.homComplex a b) ((mappingPath R).homComplex (constant R a) (constant R b)) where
 map := show A.homComplex a b →ₗ[ℂ] ((constant R a).homComplex (constant R b)) from ((LinearMap.id : Module.End ℂ (A.homComplex a b))).prod ((R.map _ _).map.prod (0 : _ →ₗ[ℂ] _))
 preservesDegree := @fun i x h => (homotopyPullback_grade ..).mpr ⟨h, (R.map a b).preservesDegree h, Submodule.zero_mem _⟩
 comm x := by
   apply Prod.ext; rfl
   apply Prod.ext ; exact (R.map a b).comm x
   change (0 : B.homComplex (R.obj a) (R.obj b))=- (B.homComplex ..).d 0 +
     (B.comp ..).e (B.unit _) _ - (B.comp ..).e _ (B.unit _)
   rw [B.id_comp, B.comp_id, map_zero, neg_zero, zero_add]
   exact (sub_self ((R.map a b) x)).symm

@[implicit_reducible] def inclusion : DGFunctor A (mappingPath R) where
 obj := constant R
 map := constantMap R
 map_comp := @fun a b c x y => by
   apply Prod.ext; rfl
   apply Prod.ext
   · exact R.map_comp x y
   change (0 : B.homComplex (R.obj a) (R.obj c)) = (B.comp (R.obj a) (R.obj b) (R.obj c)).e 0
     (R.map a b y) + (B.comp (R.obj a) (R.obj b) (R.obj c)).e ((B.homComplex ..).parity
       (R.map b c x)) 0
   simp
 map_unit x := Prod.ext rfl (Prod.ext (R.map_unit x) rfl)

lemma target_inclusion : (target R).comp (inclusion R) = R :=
  DGFunctor.ext' rfl (fun _ _ => by apply heq_of_eq; apply CochainMap.eq_of_apply_eq; intro x; rfl)

lemma source_inclusion : (source R).comp (inclusion R) = DGFunctor.id A :=
  DGFunctor.ext' rfl (fun _ _ => by apply heq_of_eq; apply CochainMap.eq_of_apply_eq; intro x; rfl)

lemma inclusion_quasi (a b) : ((inclusion R).map a b).QuasiIso := by
 intro i
 let P := (source R).map ((inclusion R).obj a) ((inclusion R).obj b)
 have p : P.comp ((inclusion R).map a b)=CochainMap.id _ := by apply CochainMap.eq_of_apply_eq; intro x; rfl

 have h : P.QuasiIso := quasi_source R ((inclusion R).obj a) ((inclusion R).obj b)
 have t := CochainMap.cohomologyMap_comp ((inclusion R).map a b) P i
 rw [p, CochainMap.cohomologyMap_id] at t
 have w : LeftInverse (P.cohomologyMap i) (((inclusion R).map a b).cohomologyMap i) :=
   DFunLike.congr_fun t.symm
 exact ⟨w.injective, fun x => ⟨P.cohomologyMap i x, (h i).1 (w _)⟩⟩

end

end OAI.CategoryTheory.DGCat.PathObject

namespace OAI.CategoryTheory.DGCat.PathObject

noncomputable section
open BigradedDG OAI.Algebra.BigradedComplex
open Function

variable {B : DGCategory}

abbrev unitClass (x : B.Obj) := (B.homComplex x x).cl (B.unit x) (B.unit_closed x)

abbrev IsHomotopyEquiv {x y : B.Obj} (i : B.homComplex x y) (p : ClosedZero B i) : Prop :=
  ∃ w : (B.homComplex y x).coh,
    (B.comp x y x).H.e w ((B.homComplex x y).cl i p.2) = unitClass x ∧
      (B.comp y x y).H.e ((B.homComplex x y).cl i p.2) w = unitClass y

variable {x y : B.Obj} {i : B.homComplex x y} (p : ClosedZero B i)

private lemma unitClass_comp {b c : B.Obj} (x : (B.homComplex b c).coh) :
    (B.comp b c c).H.e (unitClass c) x = x := by
  obtain ⟨x, h, rfl⟩ := (B.homComplex _ _).surj x; exact (B.homComplex _ _).cl_congr (B.comp_id _)

private lemma comp_unitClass {b c : B.Obj} (x : (B.homComplex b c).coh) :
    (B.comp b b c).H.e x (unitClass b) = x := by
  obtain ⟨x, h, rfl⟩ := (B.homComplex _ _).surj x; exact (B.homComplex _ _).cl_congr (B.id_comp _)

lemma mapH_precomp (z t) :
    mapH (precomp z i p) t = (B.comp ..).H.e t ((B.homComplex x y).cl i p.2) := by
  obtain ⟨t, h, rfl⟩ := (B.homComplex _ _).surj t; rfl

lemma mapH_postcomp (z t) :
    mapH (postcomp z i p) t = (B.comp ..).H.e ((B.homComplex x y).cl i p.2) t := by
  obtain ⟨t, h, rfl⟩ := (B.homComplex _ _).surj t; rfl

lemma quasi_precomp (g : IsHomotopyEquiv i p) (z) : (precomp z i p).QuasiIso := by
 obtain ⟨a, u, v⟩ := g
 rw [quasi_iff_total]
 constructor
 · intro c d h
   rw [mapH_precomp p, mapH_precomp p] at h
   have l := congrArg ((B.comp y x z).H.e.flip a) h
   change (B.comp y x z).H.e ((B.comp x y z).H.e _ _) a = (B.comp y x z).H.e
     ((B.comp x y z).H.e _ _) a at l
   rwa [←B.toSemicategory.H_assoc, v, comp_unitClass, ← B.toSemicategory.H_assoc, v,
       comp_unitClass] at l
 intro x'
 refine ⟨(B.comp ..).H.e x' a, ?_⟩
 rw [mapH_precomp p, ←B.toSemicategory.H_assoc, u, comp_unitClass]

lemma homotopyEquiv_iff_quasi_precomp : IsHomotopyEquiv i p ↔ ∀ z, (precomp z i p).QuasiIso := by
 constructor; exact quasi_precomp p
 intro h
 obtain ⟨t, v⟩ := ((quasi_iff_total _).mp (h x)).2 (unitClass x)
 rw [mapH_precomp] at v
 refine ⟨t, v, ((quasi_iff_total _).mp (h y)).1 ?_⟩
 rw [mapH_precomp, mapH_precomp, ←B.toSemicategory.H_assoc, v, comp_unitClass, unitClass_comp]

lemma quasi_postcomp {z} (p : ClosedZero B i) (g : IsHomotopyEquiv i p) :
    (postcomp z i p).QuasiIso := by
 obtain ⟨a, u, v⟩ := g
 rw [quasi_iff_total]
 constructor
 · intro c d h
   rw [mapH_postcomp, mapH_postcomp] at h
   have e := congrArg ((B.comp ..).H.e a) h
   rwa [B.toSemicategory.H_assoc, u, unitClass_comp, B.toSemicategory.H_assoc, u,
       unitClass_comp] at e
 intro y'; refine ⟨(B.comp ..).H.e a y', ?_⟩; rw [mapH_postcomp, B.toSemicategory.H_assoc, v, unitClass_comp]

end

end OAI.CategoryTheory.DGCat.PathObject

namespace OAI.CategoryTheory.DGCat.PathObject

noncomputable section
open OAI.Algebra.BigradedComplex BigradedDG Function Submodule

open BigradedDG.FreeCategory BigradedDG.FreeCategory.Resolution BigradedDG.Cochain.Truncation
variable {A B D : DGCategory}
open TensorUnit

def scalarAlgebra : DGAlgebra ℂ ℂ where
 toComplex := scalarComplex.cx
 one_mem := mem_degree_zero _
 mul_mem := @fun _ _ _ _ h k => mul.deg h k
 leibniz := @fun _ _ h y => mul.diff h y

def scalarAction (A : DGCategory) : ScalarAction scalarAlgebra A where
 act a b := LinearMap.flip ((TensorUnit.scalarAction (A.homComplex a b)).e)
 unital a b x := one_smul ℂ x
 assoc a b x p q := by
   change q • p • x = _
   rw [smul_comm, smul_smul]; rfl
 degree_act a b {x i p j} h g := by
   simpa [add_comm i j] using (TensorUnit.scalarAction (A.homComplex a b)).deg g h
 commute a b p x := by
   change p • (A.homComplex a b).d x = (A.homComplex a b).d (p • x); rw [map_smul]
 scalar_d_zero _ := rfl
 even_scalars i p := eq_bot_iff.mpr (fun x h => Submodule.mem_bot .. |>.mpr (eq_zero_of_degree_ne_zero (by rintro rfl; exact p sign_zero) h))
 act_comp a b c y x p := by change (A.comp ..).e (p • y) x= p • _; rw [map_smul,LinearMap.smul_apply]; rfl
 comp_act a b c y x p := by change (A.comp ..).e y (p • x)= p • _; rw [map_smul]; rfl

-- Projection to A.

end

end OAI.CategoryTheory.DGCat.PathObject

namespace OAI.CategoryTheory.DGCat.PathObject.AcyclicSurjection

noncomputable section
open OAI.Algebra.BigradedComplex Function BigradedDG Submodule
open BigradedDG.Subquotient

variable {X Y Z W : Cochain}
attribute [local implicit_reducible] Subcomplex.inclusion
@[implicit_reducible] def kernel (f : Hom X Y) : Subcomplex X where
 σ := f.map.ker
 graded := by intro i x h; apply LinearMap.mem_ker.mpr; have p := hom_proj f i x; rw [show f x=0 from h,map_zero] at p; exact p
 d_mem := @fun x h=> by apply LinearMap.mem_ker.mpr; exact (f.commute_d _).trans <| Eq.trans (congrArg Y.d (show f x=0 from h)) (map_zero _)

lemma map_kernel (f : Hom X Y) (x : (kernel f).S) : f ((kernel f).inclusion x) = 0 := x.property

abbrev BoundaryLifting (f : Hom X Y) :=
  ∀ (i : Degree) (dx : X) (y : Y), dx ∈ X.cx.cycles (i+step) → y ∈ Y.G i → f dx = Y.d y → ∃ x ∈
    X.G i, f x = y ∧ X.d x = dx

lemma surjective_quasi_of_boundaryLifting (f : Hom X Y) (t : BoundaryLifting f) :
    Surjective f ∧ f.QuasiIso := by
 have z (i : Degree) (x : Y) (e : x ∈ Y.cx.cycles i) : ∃ y ∈ X.cx.cycles i, f y = x := by
   obtain ⟨u, h, v, w⟩ := t i 0 x (zero_mem _) e.1 (by rw [CochainMap.map_zero, show Y.d x = 0 from e.2]); exact ⟨u, ⟨h, w⟩, v⟩
 constructor
 · intro y
   induction y using Y.cx.toGrading.induction with
   | A y z e t=> obtain ⟨u,rfl⟩:=e; obtain ⟨v,rfl⟩:=t; exact ⟨u+v,f.map_add u v⟩
   | H i y h =>
     obtain ⟨u, e, v⟩ := z (i+step) (Y.d y) (Y.cx.d_mem_cycles rfl h)
     obtain ⟨y, h, w, _⟩ := t i u y e h v
     exact ⟨y, w⟩
 intro i
 constructor
 · apply (f.injective_iff i).mpr
   intro x h T; obtain ⟨u, e, v⟩ := T
   obtain ⟨y, h, t, w⟩ := t (i-step) x u (by rwa [sub_add_cancel]) e v.symm
   exact ⟨y, h, w⟩
 apply (f.surjective_iff i).mpr
 intro x h; obtain ⟨y, e, w⟩ := z i x h; exact ⟨y, e, by rw [w, sub_self]; exact zero_mem _⟩

lemma boundaryLifting_iff (f : Hom X Y) : BoundaryLifting f ↔ Surjective f ∧ f.QuasiIso :=
  ⟨surjective_quasi_of_boundaryLifting f,
      fun ⟨a, b⟩ _ dx y => FreeCategory.Resolution.exists_lift_of_d f a b dx y⟩
attribute [local implicit_reducible] Subcomplex.S
lemma kernel_grade (f : Hom X Y) {x : (kernel f).S} {i} (p : (kernel f).inclusion x ∈ X.G i) :
    x ∈ (kernel f).S.G i :=
  (X.cx.mem_restrict (kernel f).graded).2 p

def PreservesDegree (u : Y→ₗ[ℂ]X) (i : Degree) : Prop := ∀ x, x ∈ Y.G i → u x ∈ X.G i
attribute [local implicit_reducible] PreservesDegree

theorem exists_graded_section (f : Hom X Y) (e : Surjective f) :
    ∃ g : Y→ₗ[ℂ]X, (∀ x, f (g x) = x) ∧ ∀ i, PreservesDegree g i := by
 obtain ⟨g, T⟩ := f.map.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr e)
 refine ⟨Y.cx.sumMaps (fun i => (X.cx.proj i).comp g), fun x => ?_, ?_⟩
 · induction x using Y.cx.toGrading.induction with
   | H i x h=>
     rw [Y.cx.sumMaps_apply h, LinearMap.comp_apply, hom_proj f, show f (g x) = x from DFunLike.congr_fun T x]; exact Y.cx.mem_component.mp h
   | A x y h k=> rw [map_add,CochainMap.map_add,h,k]
 intro i x h; rw [Y.cx.sumMaps_apply h]; exact ⟨_, rfl⟩

namespace Pullback
variable {X Y U V : Cochain}
variable (a : Hom X Y) (p : Hom Y V) (b : Hom U V)
open BigradedDG.Subquotient BigradedDG.Subquotient.SquareZeroExtension
attribute [local implicit_reducible] SquareZeroExtension.sum

@[implicit_reducible] def kernelDiff : Subcomplex (SquareZeroExtension.sum Y U) :=
  kernel ((p.comp (left ..)).sub (b.comp (right ..)))

abbrev obj := (kernelDiff p b).S
attribute [local implicit_reducible] SquareZeroExtension.left SquareZeroExtension.right
@[implicit_reducible] def fst : Hom (obj p b) Y :=
  (SquareZeroExtension.left ..).comp (kernelDiff p b).inclusion

@[implicit_reducible] def snd : Hom (obj p b) U :=
  (SquareZeroExtension.right ..).comp (kernelDiff p b).inclusion

lemma ext {p : Hom Y V} {b : Hom U V} {x y : obj p b} (h : Pullback.fst p b x = Pullback.fst p b y)
    (t : Pullback.snd p b x = Pullback.snd p b y) :
    x = y :=
  (kernelDiff p b).uniq (Prod.ext h t)

lemma condition {y} : p (Pullback.fst p b y) = b (Pullback.snd p b y) :=
  sub_eq_zero.mp (map_kernel _ y)

def lift (g : Hom X U) (h : ∀ x, p (a x) = b (g x)) : Hom X (obj p b) where
 map := LinearMap.codRestrict (kernelDiff p b).σ (a.map.prod g.map) (fun x => LinearMap.mem_ker.mpr (sub_eq_zero.mpr (h x)))
 preservesDegree := @fun _ _ u => kernel_grade _ ((Grading.mem_prod ..).mpr ⟨a.preservesDegree u, g.preservesDegree u⟩)
 comm x := Subtype.ext (Prod.ext (a.comm x) (g.comm x))
attribute [local implicit_reducible] lift
variable (g : Hom X U) (h : ∀ x, p (a x) = b (g x))

lemma boundaryLifting_snd (p : Hom Y V) (Q : BoundaryLifting p) :
    BoundaryLifting (Pullback.snd p b) := by
 intro i z y k t v
 obtain ⟨x, H, e, L⟩ :=
   Q i (Pullback.fst p b z) (b y) ((Pullback.fst p b).maps_cycles k) (b.preservesDegree t)
     (by rw [condition, v, b.commute_d])
 exact ⟨⟨(x, y), sub_eq_zero.mpr e⟩, kernel_grade _ ((Grading.mem_prod ..).mpr ⟨H, t⟩), rfl,
     ext (((Pullback.fst p b).commute_d _).trans L) (((Pullback.snd p b).commute_d _).trans v.symm)⟩

lemma exists_mk (y : Y) (u : U) (h : p y = b u) :
    ∃ z : obj p b, Pullback.fst p b z = y ∧ Pullback.snd p b z = u :=
  ⟨⟨(y, u), sub_eq_zero.mpr h⟩, rfl, rfl⟩

end Pullback

end

end OAI.CategoryTheory.DGCat.PathObject.AcyclicSurjection
