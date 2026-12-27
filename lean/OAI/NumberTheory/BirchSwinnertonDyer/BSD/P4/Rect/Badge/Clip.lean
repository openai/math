module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Badge.Rule
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Backdrop.Stile

/-! # Physical sector projector, via thick readings -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open Category Preadditive



namespace BSD.P4.Rect.Badge

open Shore Time P3.Stars MeasureTheory Filter
open scoped Classical

variable {C : Context} {Y : Primary}
variable {s : Scene} {A B : Plate} {U : Set (ℝ → ℝ)}

local notation "D" => Backdrop.nominal C
local notation "ψ" => cabinAQ C.R

abbrev region (U : Set (ℝ → ℝ)) :=
  (fun x ↦ -x) ⁻¹' U

lemma measurable_region (h : MeasurableSet U) : MeasurableSet (region U) :=
  h.preimage (Measurable.of_eval fun i => (measurable_pi_apply i).neg)

private lemma decide {S} (le : s.face ⊆ S) (hu : IsSector s.face U) :
    ∀ᵐ x ∂volume, ∃ ε > 0, ∀ t ∈ (s.focus s.face (-fill S x) ε).times,
      t ∈ U ↔ -fill S x ∈ U := by
  filter_upwards [hu.ae_decide (-fill S)] with x hx
  obtain ⟨ε,p,u⟩ := Metric.mem_nhds_iff.mp hx
  refine ⟨ε/2, half_pos p, fun t ht => ?_⟩
  let c := t s.root + fill S x s.root
  let y (i : S) := if (i : ℝ) ∈ s.face then c - t i else x i
  have e : dist y x ≤ ε/2 := by
    refine (dist_pi_le_iff (half_pos p).le).mpr fun i => ?_
    by_cases a : (i : ℝ) ∈ s.face
    · have h := s.times_focus _ le_rfl (half_pos p) ht _ a _ s.root_mem
      rw [Pi.neg_apply, fill_mem x i.property, Pi.neg_apply, abs_lt] at h
      rw [Real.dist_eq, abs_le]
      simp only [y,c,ite_eq_left a]
      constructor <;> linarith
    · simpa only [y, ite_eq_right a, dist_self] using (half_pos p).le
  refine (hu.congr_mem ?_).trans (u (Metric.mem_ball.mpr (e.trans_lt (half_lt_self p))))
  intro i hi j hj
  rw [LinearMap.neg_apply, Pi.neg_apply, Pi.neg_apply,
    fill_mem y (le hi), fill_mem y (le hj)]
  simp only [y, ite_eq_left hi, ite_eq_left hj]
  ring

/-- The focus can still read the activated box, via its old coordinates. -/
private lemma contact {x} (a : Thick Y.height s A) (ab : A ≤ B) (m : x ∈ B.set)
    {ε} (l : B.Small (ε/10)) :
    Contact Y.height (.step (s.focus s.face (-x) ε) (A.slab s.root)) (.cell B) := by
  let R := { A with slab := B.slab }
  have ar : A ≤ R := ⟨le_rfl,ab.2⟩
  have rb : R ≤ B := ⟨ab.1, fun _ _ => le_rfl⟩
  have le := a.face.le.trans ab.1
  refine .trans (.turn (.self _ (ar.2 _ (a.face ▸ s.root_mem)))) (.trans (.showCell ?_) (.act rb))
  refine ⟨a.face, fun i hi u hu v hv => ?_⟩
  change s.Leaf i at hi
  rw [Aster.wind_focus, ite_eq_left hi.1, Window.focus_eq]
  · exact (a.mono ar rfl).lt i hi u hu v hv
  · simp only [Aster.root_focus,R] at hu hv
    rw [Pi.neg_apply, Pi.neg_apply, abs_lt]
    have iB := le hi.1
    have rB := le s.root_mem
    constructor <;> linarith only [l _ iB, l _ rB, hu.1, hu.2, hv.1, hv.2,
      (m _ iB).1,(m _ iB).2,(m _ rB).1,(m _ rB).2]

/-- A thick reading obeys the wall-free rule locally after zooming in. -/
private lemma probe (hs : Here C s.face) (a : Thick Y.height s A)
    (hu : IsSector s.face U) :
    ∀ᶠ z in zoom A,
      ((D).stile Y hs _).cut U ≫ (ψ).map ((D).showCell Y a) ≫ act C Y z.le =
        if z.x ∈ region U then (ψ).map ((D).showCell Y a) ≫ act C Y z.le else 0 := by
  intro S le
  filter_upwards [decide (a.face.le.trans le) hu] with x ⟨ε,p,u⟩
  refine ⟨ε/10, by positivity, fun T ab _ l m => ?_⟩
  let t := s.focus s.face (-fill S x) ε
  have ht : Here C t.face := hs
  have b := ((D).clipFocus s (-fill S x) ε).toShrink
  have w := (Backdrop.shrinkElem b).pass (le_refl (A.slab s.root))
  have c := contact a ab m l
  have e : (ψ).map ((D).showCell Y a) ≫ act C Y ab =
      (ψ).map ((D).turn Y w) ≫ (ψ).map ((D).go Y c) := by
    unfold act Backdrop.act Backdrop.showCell Backdrop.turn
    rw [← Functor.map_comp, ← Functor.map_comp, Backdrop.go_go, Backdrop.go_go]
  rw [e, ← (D).shrink_cut_assoc Y hs ht b _ hu]
  split
  · next h =>
    rw [((D).stile_supported Y ht _).cover hu (fun _ v => (u _ v).mpr h),
      ((D).stile Y ht _).univ, id_comp]
  · next h =>
    rw [(D).stile_supported Y ht _ hu
      (Set.disjoint_left.mpr fun _ v r => h ((u _ r).mp v)), zero_comp, comp_zero]

private def liftWind (w : Window) (I J : Slab) (n : ℕ) : Window :=
  let v := Window.plateau (I.lo-J.hi) (I.hi-J.lo) 1
  { toFun := fun x => w x + (2*n*Real.exp J.hi + 1) * v x
    smooth' := w.smooth.add (contDiff_const.mul v.smooth)
    compact' := w.compact.add v.compact.mul_left
    nonneg' := fun x => add_nonneg (w.nonneg x) (mul_nonneg (by positivity) (v.nonneg x)) }

private abbrev liftStar (s : Scene) (A : Plate) (n : ℕ) : Scene :=
  { s with wind := fun i g => liftWind (s.wind i g) (A.slab s.root) (A.slab i) n }

private lemma thickLift (e : s.face = A.face) (n : ℕ) :
    Thick n (liftStar s A n) A := by
  refine ⟨e, fun i _ u hu v hv => ?_⟩
  simp only [liftWind]
  rw [Window.plateau_one one_pos ⟨sub_le_sub hu.1 hv.2, sub_le_sub hu.2 hv.1⟩, mul_one]
  apply lt_add_of_nonneg_of_lt ((s.wind i ()).nonneg _)
  exact lt_add_of_le_of_pos (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hv.2) (by positivity))
    one_pos

private lemma shrinkLift (s : Scene) (A : Plate) (n : ℕ) :
    ((D).ribbon (liftStar s A n)).Shrink ((D).ribbon s) := by
  refine ⟨rfl,rfl,rfl,rfl,rfl,fun i _ g x => le_add_of_nonneg_right ?_⟩
  exact mul_nonneg (by positivity) (Window.nonneg _ _)

private lemma exists_thick (A : Plate) (n : ℕ) : ∃ s, Thick n s A := by
  obtain ⟨r,hr⟩ := A.nonempty
  exact ⟨_,thickLift (s := ⟨A.face,r,hr,fun _ _ => 0⟩) rfl n⟩

variable (C Y)

private lemma exists_sector (hu : IsSector A.face U) :
    ∃ p : pane C Y A ⟶ pane C Y A, Acts (region U) p := by
  have m := measurable_region hu.measurableSet
  by_cases h : Here C A.face
  · obtain ⟨s,a⟩ := exists_thick A Y.height
    rw [← a.face] at h hu
    have := (D).show_splitEpi Y a
    obtain ⟨e⟩ := (show IsSplitEpi ((ψ).map ((D).showCell Y a)) from inferInstance).exists_splitEpi
    refine ⟨e.section_ ≫ ((D).stile Y h _).cut U ≫ (ψ).map ((D).showCell Y a), m, ?_⟩
    filter_upwards [probe h a hu] with z hz
    rw [assoc, assoc, hz]
    split
    · exact e.id_assoc _
    · rw [comp_zero]
  · refine ⟨0,m,.of_forall fun _ => ?_⟩
    exact ((ψ).map_isZero ((D).K_out Y (.cell A) h)).eq_of_src _ _

private def sector (A : Plate) (U) :=
  if h : IsSector A.face U then (exists_sector C Y h).choose else 0

private lemma acts_sector (hu : IsSector A.face U) :
    Acts (region U) (sector C Y A U) := by
  rw [sector,dite_eq_left hu]; exact (exists_sector C Y hu).choose_spec

private lemma sector_univ :
    sector C Y A Set.univ = 𝟙 _ :=
  (acts_sector C Y .univ).unique Acts.univ

/-- Sector action on physical plate. -/
@[no_expose] def badge (A : Plate) : SectorProj A.face (pane C Y A) where
  cut := sector C Y A
  univ := sector_univ C Y
  empty := (acts_sector C Y .empty).unique Acts.empty
  inter hu hv := (acts_sector C Y (hu.inter hv)).unique
    ((acts_sector C Y hu).inter (acts_sector C Y hv))
  compl hu := by
    rw [sector_univ]
    exact (acts_sector C Y hu.compl).unique (acts_sector C Y hu).compl

lemma action (hu : IsSector A.face U) :
    Acts (region U) ((badge C Y A).cut U) :=
  acts_sector C Y hu

variable {C Y}

@[reassoc] lemma read (hs : Here C s.face) (a : Thick Y.height s A)
    (hu : IsSector s.face U) :
    ((D).stile Y hs _).cut U ≫ (ψ).map ((D).showCell Y a) =
      (ψ).map ((D).showCell Y a) ≫ (badge C Y A).cut U := by
  apply ext
  filter_upwards [probe hs a hu,(action C Y (A := A) (a.face ▸ hu)).rule] with z p r
  rw [assoc, assoc, p,r]
  split
  · rfl
  · rw [comp_zero]

@[reassoc] lemma skim (hs : Here C s.face) (g : Gen s A)
    (hu : IsSector s.face U) :
    (badge C Y A).cut U ≫ (ψ).map ((D).skim Y g) =
      (ψ).map ((D).skim Y g) ≫ ((D).stile Y hs _).cut U := by
  let t := liftStar s A Y.height
  have ht : Here C t.face := hs
  have p := shrinkLift (C := C) s A Y.height
  have l := (Backdrop.shrinkElem p).pass (le_refl (A.slab s.root))
  have a := thickLift g.face Y.height
  have e : (ψ).map ((D).showCell Y a) ≫ (ψ).map ((D).skim Y g) =
      (ψ).map ((D).turn Y l) := by
    unfold Backdrop.showCell Backdrop.skim
    rw [← Functor.map_comp, Backdrop.go_go]
  have := (D).show_splitEpi Y a
  rw [← cancel_epi ((ψ).map ((D).showCell Y a)), ← read_assoc ht a hu,
    reassoc_of% e, e]
  exact ((D).shrink_cut Y ht hs p _ hu).symm

/-- Skimming uses leaf frequencies only in
`[I.lo-T, I.hi)` on the indicated sector. -/
lemma sharp_skim (Y : Primary) (hs : Here C s.face) (g : Gen s A)
    {T} (ab : A ≤ B) (e : A.face = B.face)
    (root : A.slab s.root = B.slab s.root)
    (cover : ∀ i, s.Leaf i → B.slab i ≤ ⟨(A.slab s.root).lo-T, (A.slab s.root).hi⟩)
    (hu : IsSector s.face U)
    (sector : ∀ t ∈ U, ∀ i, s.Leaf i → t i - t s.root ∈ Set.Icc 0 T) :
    ∃ f, (ψ).map ((D).skim Y g) ≫ ((D).stile Y hs _).cut U =
      act C Y ab ≫ f := by
  have incl : ∀ x ∈ A.set, x ∈ region U → x ∈ B.set := by
    intro x hx m i hi
    have r := hx _ (g.face ▸ s.root_mem)
    rcases eq_or_ne i s.root with rfl | ne
    · rw [← root]; exact r
    have v : s.Leaf i := ⟨(g.face.trans e).symm ▸ hi,ne⟩
    apply Slab.set_anti (cover i v)
    have w := sector _ m i v
    simp only [Pi.neg_apply] at w
    constructor <;> dsimp <;> linarith only [w.1,w.2,r.1,r.2]
  have u : IsSector A.face U := g.face ▸ hu
  rw [← skim hs g hu, ← ((action C Y u).absorbed (acts_box ab e)
    (.of_forall fun _ => incl _)).2, assoc, assoc]
  exact ⟨_,rfl⟩

end BSD.P4.Rect.Badge

end OAI.NumberTheory.BirchSwinnertonDyer
