module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Masks.Split
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jets.Sector.SectorPlace
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.Functor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Sheet.SheetBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pole.Pins

/-!
# Sharpening the fee

Suppose global splitting at a coarse (pin) cost is known. Also known:
detection locally, and splitting at the actual cost locally. Compare
the splitting arrow issuing from any wire to the local one issuing from
the corresponding Laurent pole. Uniqueness of the latter shows the former
lands in the subwire at the actual cost (slot by slot). Therefore we have
global splitting at the actual cost.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Masks.Deck
open _root_.CategoryTheory CategoryTheory Limits Subobject P2 Pole SharedCat P3.Jets Filter Shuttle

variable {C : Type*} [Category* C] [Abelian C] [Length C] [Length.Complete C]
  {L : ProCompletion C} {I : Type} [Finite I] (D : Deck I) (R : Theatre L)

@[instance_reducible] def tower : Shuttle C Pole I where
  obj := R.W.obj
  up := R.W.incl
  comp := R.W.incl_trans
  probe p i := R.jet p (D.j i) (D.dep i)
  push_probe le _ := push_le_iff_le_pull.mpr (R.pull_jet le _ _).ge

lemma cut_eq (p S) : (D.tower R).K p S = R.cut p (D.job S) := by
  apply eq_of_forall_le_iff
  simp only [tower, K, job, le_iInf_iff, Stage.le_cut_iff, Job.mem_family, forall_exists_index,
    forall_comm (α := JetIndex × ℝ)]
  simp

abbrev Can (S c) := (D.tower R).Can (D.tower R).all S c

lemma detects_iff :
    (D.tower R).Detects ↔ ∀ S, Disjoint (R.kernel (D.job S)) (R.kernel (D.job Sᶜ)) := by
  simp only [Detects, cut_eq, Stage.disjoint_kernel_iff]
  exact forall_comm

variable {D R} {p q c d : Pole} {S : Set I}

lemma can_of_cover (det : (D.tower R).Detects) (hc : 0 ≤ c)
    (h : ∀ p, R.W.cut (sub_le_self p hc) ≤ D.cut R p S ⊔ D.cut R p Sᶜ) :
    D.Can R S c := by
  refine .of_full_cover det hc fun q => ?_
  rw [cut_eq, cut_eq]
  simpa only [Sheet.cut_eq_image] using! h q

lemma lower (le : p ≤ q) {X : C} {x y : X ⟶ R.W.obj p}
    (h : (D.tower R).Solves S (x ≫ R.W.incl le) (y ≫ R.W.incl le)) :
    (D.tower R).Solves S x y := by
  rwa [Solves, In, In, ← Preadditive.sub_comp, image_comp, image_comp,
    push_le_iff_le_pull, push_le_iff_le_pull, cut_eq, cut_eq,
    Stage.pull_cut, Stage.pull_cut, ← cut_eq, ← cut_eq] at h

lemma split (det : (D.tower R).Detects) (can : D.Can R S c) :
    R.Split (D.job S) (D.job Sᶜ) c := by
  refine ⟨can.nonneg, (D.detects_iff R).mp det S, fun p => ?_⟩
  rw [Sheet.cut_eq_image, ← cut_eq, ← cut_eq]
  exact can.cover _ le_rfl

abbrev sector {F : Level} (z : Place F) := Sector.ofPlace F z (z.below ℚ)

/-- A drop by d, a pin, is witnessed by read slots. -/
lemma trims {F : Level} (hq : q.AtLevel F)
    (pin : d.IsPin) (hd : d.AtLevel F) (d0 : 0 ≤ d) {X : C} (y : X ⟶ R.W.obj (q+d))
    (h : ∀ z : Place F, y ≫ R.read (sector z) ((q+d).down F z) (d.down F z) (q+d) = 0) :
    ∃ y', y' ≫ R.W.incl (le_add_of_nonneg_right d0) = y := by
  suffices imageSubobject y ≤ R.W.cut (le_add_of_nonneg_right d0) by
    rwa [Sheet.cut_eq_image, imageSubobject_mono (R.W.incl _), image_le_iff, mk_factors_iff] at this
  let J := (d.downFinsupp F).support
  have hp (i : J) : (sector i.val).At (q+d) ((q+d).down F i.val) :=
    Sector.ofPlace_at _ _ (hq.add hd)
  have hh := R.iInf_kernel_read (fun _ _ ne => Sector.ofPlace_apart rfl rfl (mt Subtype.ext ne))
    hp (fun i => d.down F i.val)
  rw [R.W.cut_congr _ (le_add_of_nonneg_right d0) (sub_eq_iff_eq_add.mpr ?_)] at hh
  · rw [← hh]
    exact le_iInf fun i => image_le_kernel_iff.mpr (h i.val)
  · have pos z : (d.down F z)⁺ = d.down F z := posPart_of_nonneg (down_nonneg d0 _)
    simp only [Sector.ofPlace_pole rfl, pos, add_right_inj]
    exact (pin.pin_eq.symm.trans hd.pin_eq_ofPlaces).trans
      (J.sum_attach (fun z => d.down F z • (Cell.place F z).pole)).symm

namespace Regular

variable (r : D.Regular R) {Z : Sector} {a b t : ℝ}

lemma localize {X : C} {x y : X ⟶ R.W.obj p}
    (sol : (D.tower R).Solves S x y) (hp : Z.Below p t) :
    (r.chart Z).tower.Solves S (L.i.map x ≫ R.eval Z t p)
      (L.i.map y ≫ R.eval Z t p) := by
  have side S (x : X ⟶ R.W.obj p) (h : In x ((D.tower R).K p S)) :
      In (L.i.map x ≫ R.eval Z t p) ((r.chart Z).tower.K t S) := by
    rw [cut_eq] at h
    rw [In, image_comp, ← fmap_image]
    exact (R.view_mono _ _ h).trans (r.eval_cut hp S)
  refine ⟨?_, side _ _ sol.2⟩
  rw [← Preadditive.sub_comp, ← Functor.map_sub]
  exact side _ _ sol.1

def Bright (r : D.Regular R) (S : Set I) (Z : Sector) (w : ℝ) : Prop :=
  (r.chart Z).Detects ∧
    (r.chart Z).tower.Can (r.chart Z).tower.all S w

lemma blind {w : ℝ} (bright : r.Bright S Z w)
    (le : p ≤ q) {X : C} {x : X ⟶ R.W.obj p} {y}
    (sol : (D.tower R).Solves S (x ≫ R.W.incl le) y)
    (hp : Z.Below p a) (hq : Z.Below q b) (pay : a+w ≤ b-t) (t0 : 0 ≤ t) :
    y ≫ R.read Z b t q = 0 := by
  have loc := r.localize sol hq
  have ab := (le_add_of_nonneg_right bright.2.nonneg).trans pay
  obtain ⟨g,sol',-⟩ := bright.2.solve ab pay (L.i.map x ≫ R.eval Z a p) le_top
  have bt := sub_le_self b t0
  have up := sol'.up bt
  rw [Category.assoc, Shuttle.comp] at up
  change (r.chart Z).tower.Solves S (_ ≫ (R.run Z).incl (ab.trans bt)) _ at up
  rw [Category.assoc, R.eval_incl hp] at up
  rw [Functor.map_comp, Category.assoc, R.incl_eval le hq] at loc
  apply L.i.map_injective
  rw [Functor.map_zero, Functor.map_comp, ← R.eval_π hq, ← Category.assoc,
    loc.unique (Chart.detects_tower bright.1) up, Category.assoc]
  have : (R.run Z).incl bt ≫ (R.run Z).π b t = 0 := by
    rw [← image_le_kernel_iff, (R.run Z).image_incl bt rfl]
    exact le_rfl
  exact (congrArg (g ≫ ·) this).trans comp_zero

include r in
lemma shine (can : D.Can R S d) (pin : d.IsPin) (hc : 0 ≤ c)
    (ev : ∀ᶠ (F : Level) in atTop, ∀ z : Place F, r.Bright S (sector z) (c.down F z)) : D.Can R S c where
  nonneg := hc
  solve {p q X} le pay x _ := by
    let e := (p+d-q)⁺
    have e0 : 0 ≤ e := posPart_nonneg _
    have ei : e.IsPin := by
      intro t
      unfold e
      simp [pin t, posPart_eq_zero.mpr (sub_nonpos.mpr (le (.inr t)))]
    have dq : q ≤ q+e := le_add_of_nonneg_right e0
    obtain ⟨y,sol,-⟩ := can.solve (le.trans dq) (sub_le_iff_le_add'.mp (le_posPart _)) x le_top
    obtain ⟨F,hp,hq,hd,h⟩ := (p.eventually_atLevel.and (q.eventually_atLevel.and
      (e.eventually_atLevel.and ev))).exists
    obtain ⟨y',rfl⟩ := trims hq ei hd e0 y (fun z =>
      r.blind (h z) (le.trans dq) sol (Sector.ofPlace_at _ _ hp).below
        (Sector.ofPlace_at _ _ (hq.add hd)).below
        (by rw [down_add, add_sub_cancel_right, ← down_add]; gcongr)
        (down_nonneg e0 _))
    refine ⟨y',lower dq ?_,le_top⟩
    rw [Category.assoc]
    erw [(D.tower R).comp le dq]
    exact sol

end Regular
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Masks.Deck
