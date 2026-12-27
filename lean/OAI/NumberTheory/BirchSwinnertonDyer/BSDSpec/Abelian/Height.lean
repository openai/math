module

public import Mathlib.Topology.Baire.LocallyCompactRegular
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Completions
public import Mathlib.Topology.Algebra.Group.OpenMapping
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.HeightPair
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Analytic.TopGroup
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.HeightAPI
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.BlochLogContinuous
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.ShortExact
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.BarsottiWeil
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.BlochLiftConverse

/-!
# Dual, height and regulator in the BSD specification
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian

open CategoryTheory BSD BSD.Common

variable {K : Type} [Field K]

namespace Extension

@[instance_reducible]
def group {B : Points K} {ι : Type} (E : Extension B ι) : GS K :=
  E.G.gs E.model

variable (A : AV K) {ι : Type} [Fintype ι] (E : Extension A.spec ι)

def incl : GS.splitTorus K ι ⟶ E.group := Points.homEquiv _ _ E.i

omit [Fintype ι] in
def proj : E.group ⟶ A.toGS := Points.homEquiv _ _ E.p

lemma exact_group : GS.FpqcExact (incl A E) (proj A E) where
  injective := E.injective
  exact := E.exact
  fpqcEpi := fun {_} _ {f} x => E.surjective f x


@[instance_reducible]
def ofPoint (q : ι → A.dual.pts K) : Extension A.spec ι where
  G := (A.bloch q).spec
  model := ⟨(Points.modelEquiv _).symm (A.bloch q).model⟩
  i := (Points.homEquiv _ _).symm (A.blochIncl q)
  p := (Points.homEquiv _ _).symm (A.blochProj q)
  injective := (A.bloch_smoothExact q).injective
  exact := (A.bloch_smoothExact q).exact
  surjective _ x := (A.bloch_smoothExact q).fpqc.fpqcEpi x

structure Chart where
  q : ι → A.dual.pts K
  iso : E.group ≅ A.bloch q
  left : incl A E ≫ iso.hom = A.blochIncl q
  right : iso.hom ≫ A.blochProj q = proj A E

def selfChart (q : ι → A.dual.pts K) : Chart A (ofPoint A q) where
  q := q
  iso := Iso.refl _
  left := Category.comp_id _
  right := Category.id_comp _

def chart : Chart A E :=
  Classical.choice (by
    obtain ⟨q, e, h, g⟩ := A.exists_bloch (exact_group A E).smooth
    exact ⟨q, e, h, g⟩)

lemma push_eq (F : Extension A.spec Unit) (m : ι → ℤ) :
    E.Push m F ↔ ∃ u : E.group ⟶ F.group,
      incl A E ≫ u = GS.torusMap K (fun _ => m) ≫ incl A F ∧ u ≫ proj A F = proj A E := by
  have hm {S : Type} [CommRing S] (f : K →+* S) (x : ι → Additive Sˣ) :
      (GS.torusMap K (fun _ : Unit => m)).app f x =
        (fun _ => ∑ j, m j • x j) :=
    funext fun _ => GS.torusMap_app ..
  constructor
  · rintro ⟨u, h, e⟩
    refine ⟨Points.homEquiv _ _ u, GS.hom_ext (fun f x => ?_), GS.hom_ext h⟩
    exact (e f x).trans (congrArg (F.i.app f) (hm f x).symm)
  · rintro ⟨u, e, h⟩
    refine ⟨(Points.homEquiv _ _).symm u, fun f x => congr($(h).app f x), fun f x => ?_⟩
    exact congr($(e).app f x).trans (congrArg (F.i.app f) (hm f x))


variable {A E}

lemma push_iff {F : Extension A.spec Unit}
    (c : Chart A E) (d : Chart A F) (m : ι → ℤ) :
    E.Push m F ↔ d.q () = ∑ j, m j • c.q j := by
  rw [push_eq]
  let M : Matrix Unit ι ℤ := fun _ => m
  constructor
  · rintro ⟨u, h, g⟩
    have := AV.blochLift_compat (u := c.iso.inv ≫ u ≫ d.iso.hom) (f := 𝟙 A.toGS) (M := M)
      (by rw [← c.left, Category.assoc, Iso.hom_inv_id_assoc, ← Category.assoc, h,
        Category.assoc, d.left])
      (by rw [Category.comp_id, Category.assoc, Category.assoc, d.right, g, ← c.right,
        Iso.inv_hom_id_assoc]) ()
    rw [AV.dualHom_id] at this
    exact this
  · intro h
    obtain ⟨u, e, g⟩ := (AV.existsUnique_blochLift c.q d.q M (𝟙 A.toGS)
      (by rintro ⟨⟩; rw [AV.dualHom_id]; exact h)).exists
    refine ⟨c.iso.hom ≫ u ≫ d.iso.inv, ?_, ?_⟩
    · rw [← Category.assoc, c.left, ← Category.assoc, e, Category.assoc,
        ← d.left, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    · rw [Category.assoc, Category.assoc, ← d.right, Iso.inv_hom_id_assoc,
        g, Category.comp_id, c.right]

variable {E F H : Extension A.spec Unit}

lemma same_iff (c : Chart A E) (d : Chart A F) :
    E.Same F ↔ d.q () = c.q () := by
  simp [Same, push_iff c d]

lemma plus_iff (c : Chart A E) (d : Chart A F) (b : Chart A H) :
    E.Plus F H ↔ b.q () = c.q () + d.q () := by
  constructor
  · rintro ⟨B, h, g, e⟩
    let a := chart A B
    rw [(push_iff a c _).mp h, (push_iff a d _).mp g, (push_iff a b _).mp e]
    simp [Fin.sum_univ_two]
  · intro h
    let a := selfChart A ![c.q (), d.q ()]
    refine ⟨_, (push_iff a c _).mpr ?_, (push_iff a d _).mpr ?_, (push_iff a b _).mpr ?_⟩ <;>
      simp [Fin.sum_univ_two, a, selfChart, h]

end Extension

open Extension

namespace Dual

variable (A : AV K)

def canonical : Dual A.spec where
  D := A.dual.pts K
  ext y := ofPoint A (fun _ => y)
  classifies E := by
    let c := chart A E
    exact ⟨c.q (), (same_iff c (selfChart A _)).mpr rfl,
      fun y hy => (same_iff c (selfChart A (fun _ => y))).mp hy⟩
  plus y z := (plus_iff (selfChart A _) (selfChart A _) (selfChart A _)).mpr rfl

@[no_expose]
def equiv (D : Dual A.spec) : D.D ≃+ A.dual.pts K :=
  let c y := chart A (D.ext y)
  AddEquiv.ofBijective
    (AddMonoidHom.mk' (fun y => (c y).q ()) (fun y z => (plus_iff (c y) (c z) (c _)).mp (D.plus ..)))
    ⟨fun {y z} h => (D.classifies (D.ext y)).unique
        ((same_iff (c y) (c y)).mpr rfl) ((same_iff (c y) (c z)).mpr h.symm),
      fun x => by
        obtain ⟨y, h, -⟩ := D.classifies (ofPoint A (fun _ => x))
        exact ⟨y, (same_iff (selfChart A _) (c y)).mp h⟩⟩

lemma equiv_apply (D : Dual A.spec) (x : D.D) :
    equiv A D x = (chart A (D.ext x)).q () := by rfl

end Dual

namespace Extension

variable (A : AV K) (E : Extension A.spec Unit)

/-- Rational surjectivity, also over any field. -/
lemma proj_surjective (F : Type) [Field F] (f : K →+* F) :
    Function.Surjective ((proj A E).app f) := by
  let c := chart A E
  rw [← c.right]
  exact (A.poincare.blochProj_surjective c.q f).comp (GS.isoPt c.iso f).surjective

end Extension

/-- Difference character vanishes: descend continuously to a compact group. -/
private lemma vanish {G H : Type} [AddCommGroup G] [AddCommGroup H]
    [TopologicalSpace G] [TopologicalSpace H]
    [IsTopologicalAddGroup G] [SigmaCompactSpace G]
    [ContinuousAdd H] [CompactSpace H] [T2Space H]
    (p : G →+ H) (sur : Function.Surjective p) (cp : Continuous p)
    (f : G →+ ℝ) (cf : Continuous f) (h : p.ker ≤ f.ker) (x : G) : f x = 0 := by
  obtain ⟨s, hs⟩ := sur.hasRightInverse
  let g := p.liftOfRightInverse s hs ⟨f, h⟩
  have e y : g (p y) = f y := p.liftOfRightInverse_comp_apply _ _ _ y
  have cg : Continuous g := by
    apply ((p.isOpenMap_of_sigmaCompact sur cp).isQuotientMap cp sur).continuous_iff.mpr
    rw [show g ∘ p = f from funext e]
    exact cf
  obtain ⟨a, -, ha⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty cg.continuousOn
  have l : g (a + p x) ≤ g a := ha (Set.mem_univ (a + p x))
  have r : g (a - p x) ≤ g a := ha (Set.mem_univ (a - p x))
  rw [map_add, e] at l
  rw [map_sub, e] at r
  linarith

section
open scoped BSD.Common.Analytic

variable {A : AV K} {E : Extension A.spec Unit} {L : Local K}

lemma LocalLog.continuous_log (l : LocalLog E L) :
    Continuous (fun x : E.group.pts L.F => l.log x) := by
  refine (Sch.continuous_iff_plotEval (X := E.group.space) _).mpr fun x =>
    l.continuous _ x (fun z => (ContinuousMap.evalAlgHom _ _ z).toRingHom)
      (fun _ => rfl) (fun s => s.continuous)

lemma LocalLog.unique [ProperSpace L.F] (l l' : LocalLog E L) (x : E.G.pts L.F) :
    l.log x = l'.log x := by
  let f := algebraMap K L.F
  let g : E.group.pt f →+ ℝ := l.log - l'.log
  have : E.group.FiniteType := (exact_group A E).finite_extension
  refine sub_eq_zero.mp (vanish ((proj A E).app f) (proj_surjective A E _ _)
    ((proj A E).continuous_app _) g (l.continuous_log.sub l'.continuous_log) ?_ x)
  intro y hy
  obtain ⟨u, rfl⟩ := (E.exact f y).mp hy
  have : u = fun _ => u () := funext fun _ => rfl
  rw [this]
  exact sub_eq_zero.mpr ((l.norm (u ()).toMul).trans (l'.norm _).symm)

def Extension.Chart.toLog (c : Chart A E) (L : Local K) : LocalLog E L where
  log := (Pi.evalAddMonoidHom _ ()).comp <| (A.blochLog c.q (algebraMap K L.F)).comp <|
    c.iso.hom.app _
  norm u := by
    change A.blochLog c.q _ ((incl A E ≫ c.iso.hom).app _ _) () = _
    rw [c.left]
    exact A.poincare.blochLog_incl c.q _ _ _
  continuous f x _ _ j h hc :=
    (continuous_apply _).comp <| (A.continuous_blochLog ..).comp <|
      (c.iso.hom.continuous_app _).comp (Sch.continuous_family (X := E.group.space) x j h hc)

end

variable [NumberField K]

lemma term_eq [Places K] {A : AV K} {E : Extension A.spec Unit}
    (c : Chart A E) (z : E.G.rational) (v : Place K) (l : LocalLog E (here v)) :
    l.term z = A.poincare.localLog (algebraMap K K) v
      ((c.iso.hom.app (algebraMap K K) z).frame ()) := by
  have : ProperSpace (here v).F := inferInstanceAs (ProperSpace v.Completion)
  rw [LocalLog.term, l.unique (c.toLog _), Biext.localLog, nsmul_eq_mul]
  change v.localDegree * A.blochLog c.q _
    (c.iso.hom.app _ (E.group.map (algebraMap K v.Completion) rfl z)) () = _
  rw [c.iso.hom.naturality]
  rfl

variable (C : Completions K)

lemma global_formula {A : AV K} {E : Extension A.spec Unit}
    (c : Chart A E) (l : ∀ v, LocalLog E (C.atPlace v)) (z : E.G.rational) :
    letI := C.places
    Set.Finite {v | (l v).term z ≠ 0} ∧
    A.height (algebraMap K K) (E.p.app _ z) (c.q ()) = - ∑ᶠ v, (l v).term z := by
  let := C.places
  let w := c.iso.hom.app (algebraMap K K) z
  have e v : A.poincare.localLog (algebraMap K K) v (w.frame ()) = (l (C.idx v)).term z := by
    generalize l (C.idx v) = a
    revert a
    rw [C.atPlace_idx]
    exact fun _ => (term_eq c z v _).symm
  constructor
  · refine (((A.poincare.heightFacts _).finite (w.frame ())).image C.idx).subset ?_
    intro v hv
    obtain ⟨v, rfl⟩ := C.idx.surjective v
    exact ⟨v, (e v).trans_ne hv, rfl⟩
  · have hw : w.base = E.p.app _ z := congr($(c.right).app _ z)
    have hy : (A.poincare.obj _).snd (w.frame ()) = c.q () :=
      (w.snd ()).trans (A.dual.map_id _)
    rw [AV.height, ← hw, ← hy, ← w.fst (), (A.poincare.heightFacts _).eq]
    exact congrArg Neg.neg (finsum_eq_of_bijective C.idx C.idx.bijective e)

variable (A : AV K)

lemma isHeight_iff (D : Dual A.spec) (h : A.spec.rational → D.D → ℝ) :
    letI := C.places
    IsHeight C D h ↔ h = fun x y => A.height (algebraMap K K) x (Dual.equiv A D y) := by
  let := C.places
  constructor
  · intro hh
    funext x y
    let c := chart A (D.ext y)
    let l := fun v => c.toLog (C.atPlace v)
    obtain ⟨z, rfl⟩ := proj_surjective A (D.ext y) _ (algebraMap K K) x
    exact (hh y l z).trans (global_formula C c l z).2.symm
  rintro rfl y l z
  exact (global_formula C (chart A _) l z).2

theorem heightOk : HeightOk A.spec C where
  log E _ := ⟨(chart A E).toLog _⟩
  lift E := proj_surjective A E _ _
  support E l z := (global_formula C (chart A E) l z).1
  dual := ⟨Dual.canonical A⟩
  data D :=
    letI := C.places
    ⟨⟨A.mwP, _, _, A.isMWBasis_mwP, A.isMWBasis_mwQ.map (Dual.equiv A D).symm,
      (isHeight_iff C A _ _).mpr rfl⟩⟩
  mw := A.fg _
  mwDual D := by
    have := A.dual.fg (algebraMap K K)
    exact Module.Finite.equiv (Dual.equiv A D).symm.toIntLinearEquiv
  biadditive D h hh := by
    let := C.places
    rw [(isHeight_iff C A _ _).mp hh]
    exact ⟨fun _ _ _ => A.height_add_left .., fun _ _ _ => by simp only [map_add, AV.height_add_right]⟩

theorem HeightData.regulator_eq (D : Dual A.spec) (Z : HeightData C D) :
    letI := C.places
    Z.regulator = A.regulator := by
  let := C.places
  rw [regulator, (isHeight_iff C A _ _).mp Z.height_eq]
  exact (A.regulator_eq Z.P_basis (IsMWBasis.map Z.Q_basis (Dual.equiv A D))).symm

omit [NumberField K] in
lemma dual_tors (D : Dual A.spec) : torsionOrder D.D = A.dual.torsCount :=
  card_torsion_eq (Dual.equiv A D)

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian
