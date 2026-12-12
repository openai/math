import OAI.Algebra.ArcAlgebra.GradedCategory
import OAI.Geometry.ExoticSphere.JetBounds.Corner

/-!
Glued planar matchings determine a finite set of circles. Dot assignments give characters of the
space of colorings and a filtration on their span.
-/

namespace OAI.Algebra.ArcAlgebra

noncomputable section

open OAI.Geometry.Skein.SignedDisk OAI.Geometry.Skein.Lee
open scoped Classical OAI.CategoryTheory.BigradedDG.Morita

/-- Balanced boundary sector. -/
structure MatchingBoundary (n : ℕ) (r s : BoundaryList) : Prop where
  size : size r + size s = 2*n
  charge : charge r = charge s

namespace MatchingBoundary

variable {n : ℕ} {r s : BoundaryList} (F : MatchingBoundary n r s)
variable {i k : ℕ} {p : Word}

lemma strip (n : ℕ) : MatchingBoundary n [] (Geometry.ExoticSphere.JetBounds.strip n) := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    have e := ih.size
    have c := ih.charge
    constructor
    · simp [Geometry.Skein.SignedDisk.size, Geometry.ExoticSphere.JetBounds.strip,
          Geometry.ExoticSphere.JetBounds.pair] at e ⊢
      have :
          (List.filter SignedPoint.isSingle [SignedPoint.single true,
                SignedPoint.single false]).length = 2 := rfl
      omega
    · simpa [Geometry.Skein.SignedDisk.charge, Geometry.ExoticSphere.JetBounds.strip, Geometry.ExoticSphere.JetBounds.pair,
          SignedPoint.charge] using c

private def flipN (x : Geometry.Skein.SignedDisk.PlanarMatching r s) (i : ℕ) : ℕ :=
  if h : i < Geometry.Skein.SignedDisk.size r + Geometry.Skein.SignedDisk.size s then (x.mate ⟨i, h⟩).val else i

private lemma flip_fin (x : Geometry.Skein.SignedDisk.PlanarMatching r s) (i : Endpoint r s) :
    flipN x i.val = (x.mate i).val := by rw [flipN,dite_eq_left i.isLt]

def planarMatching (F : MatchingBoundary n r s) (x : Geometry.Skein.SignedDisk.PlanarMatching r s) :
    ArcAlgebra.PlanarMatching n where
  mate := flipN x
  fixed k := by
    have := F.size
    unfold flipN; split
    next h =>
      exact iff_of_false (fun e => x.free _ (Fin.ext e)) (by omega)
    next => exact iff_of_true rfl (by omega)
  inv k := by
    by_cases h : k < Geometry.Skein.SignedDisk.size r + Geometry.Skein.SignedDisk.size s
    · nth_rw 2 [flipN]
      rw [dite_eq_left h, flip_fin, x.symm]
    · simp [flipN, h]
  planar j k := by
    unfold flipN; split
    next h =>
      split
      next g => exact x.planar ⟨_, h⟩ ⟨_, g⟩
      next => omega
    next => omega

def dyck (F : MatchingBoundary n r s) (x : Geometry.Skein.SignedDisk.PlanarMatching r s) : Dyck n :=
  ⟨(F.planarMatching x).word, (F.planarMatching x).dyckPath⟩

lemma endpoint_lt (F : MatchingBoundary n r s) (i : Endpoint r s) : i.val < 2*n :=
  lt_of_lt_of_eq i.isLt F.size

lemma dyck_bij : Function.Bijective F.dyck := by
  constructor
  · intro x y e
    have eq := (F.planarMatching x).inj (F.planarMatching y) (congrArg FamilyWord.val e)
    have mates : x.mate = y.mate := by
      funext i
      have h := congrArg (fun z => z.mate i.val) eq
      exact Fin.ext (by simpa only [planarMatching, flip_fin] using h)
    cases x; cases y; cases mates; rfl
  · intro y
    obtain ⟨A, h⟩ := PlanarMatching.exists_of y.mem
    let x : Geometry.Skein.SignedDisk.PlanarMatching r s := {
      ok := F.charge
      mate := fun i => ⟨A.mate i.val, lt_of_lt_of_eq (A.bound (F.endpoint_lt i)) F.size.symm⟩
      symm := fun i => Fin.ext (A.inv i.val)
      free := fun i e =>
        (F.endpoint_lt i).not_ge ((A.fixed i.val).mp (congrArg Fin.val e))
      planar := fun i j => A.planar i.val j.val }
    have eq : F.planarMatching x = A := by
      ext k
      change flipN x k = A.mate k
      unfold flipN; split
      · rfl
      · exact ((A.fixed _).mpr (by have := F.size; omega)).symm
    exact ⟨x, FamilyWord.ext (by simpa [dyck, eq])⟩

def equiv : Dyck n ≃ Geometry.Skein.SignedDisk.PlanarMatching r s :=
  (Equiv.ofBijective F.dyck F.dyck_bij).symm

variable {x y : Geometry.Skein.SignedDisk.PlanarMatching r s}

abbrev siteColors (p : Word) : Colors (Endpoint r s) := fun i => color p i.val

lemma admissibleLabel_iff :
    AdmissibleLabel n (F.dyck x).val p ↔ Terminates (2*n) p ∧ compatible x (siteColors p) := by
  rw [admissibleLabel_dyckPath (F.dyck x).mem]
  change CompatibleLabel n (F.planarMatching x).word p ↔ _
  rw [compatibleLabel_word]
  constructor
  · rintro ⟨h, g⟩
    exact ⟨h, fun i => by simpa [planarMatching, flip_fin] using (g i.val).symm⟩
  · rintro ⟨h, g⟩
    refine ⟨h, fun k => ?_⟩
    change color p k = color p (flipN x k)
    unfold flipN; split
    next e => exact (g ⟨_, e⟩).symm
    next => rfl

def dotWord (d : Dots y x) : Word := fun k =>
  if h : k < Geometry.Skein.SignedDisk.size r + Geometry.Skein.SignedDisk.size s then
    alternate k (d (prCircle y x ⟨k, h⟩))
  else false

lemma color_dotWord (d : Dots y x) (i : Endpoint r s) :
    color (dotWord d) i.val = d (prCircle y x i) := by
  simp [color, dotWord, alternate]; split <;> simp

lemma siteColors_dotWord (d : Dots y x) : siteColors (dotWord d) = d ∘ prCircle y x :=
  funext fun _ => color_dotWord d _

abbrev compatibleWord (F : MatchingBoundary n r s)
    (x y : Geometry.Skein.SignedDisk.PlanarMatching r s) :=
  CommonLabel n (F.dyck x).val (F.dyck y).val

lemma commonLabel_dotWord (d : Dots y x) : F.compatibleWord x y (dotWord d) := by
  have h : Terminates (2*n) (dotWord d) := by
    intro k hk; rw [dotWord, dite_eq_right (by have := F.size; omega)]
  unfold compatibleWord CommonLabel
  rw [F.admissibleLabel_iff, F.admissibleLabel_iff, siteColors_dotWord]
  exact ⟨⟨h, fun i => congrArg d (Quot.sound (.inr rfl)).symm⟩,
    h, fun i => congrArg d (Quot.sound (.inl rfl)).symm⟩

lemma dotWord_exists (hp : F.compatibleWord x y p) : ∃ d : Dots y x, p = dotWord d := by
  obtain ⟨h, g⟩ := F.admissibleLabel_iff.mp hp.1
  have f := (F.admissibleLabel_iff.mp hp.2).2
  let d : Dots y x := Quot.lift (siteColors p) (by
    rintro i _ (rfl|rfl)
    · exact (f i).symm
    · exact (g i).symm)
  refine ⟨d, funext fun k => ?_⟩
  unfold dotWord; split
  · change p k = alternate k (color p k)
    unfold color alternate; split <;> simp
  · exact h k (by have := F.size; omega)

def dotWords (x y : Geometry.Skein.SignedDisk.PlanarMatching r s) :
    Dots y x ≃ BasisArrow n (F.dyck x).val (F.dyck y).val :=
  Equiv.ofBijective (fun d => ⟨_, F.commonLabel_dotWord d⟩) (by
    constructor
    · intro a b h
      have e : dotWord a = dotWord b := congrArg BasisArrow.p h
      funext c
      exact Quot.inductionOn c fun i => (color_dotWord a i).symm.trans (by rw [e, color_dotWord])
    · intro k
      obtain ⟨d, e⟩ := F.dotWord_exists k.commonLabel
      exact ⟨d, BasisArrow.ext e.symm⟩)

abbrev above (F : MatchingBoundary n r s) (x y : Geometry.Skein.SignedDisk.PlanarMatching r s) :=
  circleColors n (F.dyck x).val (F.dyck y).val

lemma compatibleWord_iff :
    F.compatibleWord x y p ↔ CommonMatchingLabel n (F.dyck x).val (F.dyck y).val p :=
  and_congr (admissibleLabel_dyckPath (F.dyck x).mem) (admissibleLabel_dyckPath (F.dyck y).mem)

lemma circleColor_dotWord (d : Dots y x) (i : Endpoint r s) :
    circleColor n (F.dyck x).val (F.dyck y).val i.val (dotWord d) = d (prCircle y x i) := by
  rw [circleColor, ite_eq_left (F.compatibleWord_iff.mp (F.commonLabel_dotWord d)), color_dotWord]

open Finset

def circleToColor (F : MatchingBoundary n r s) (x y : Geometry.Skein.SignedDisk.PlanarMatching r
      s) :
    Circles y x → F.above x y :=
  Quot.lift
    (fun i => ⟨_, mem_image.mpr ⟨i.val, mem_range.mpr (F.endpoint_lt i), rfl⟩⟩)
    (by
      intro i j h
      have e : prCircle y x i = prCircle y x j := Quot.sound h
      apply Subtype.ext
      change circleColor n (F.dyck x).val (F.dyck y).val i.val =
        circleColor n (F.dyck x).val (F.dyck y).val j.val
      funext p
      by_cases hp : F.compatibleWord x y p
      · obtain ⟨_, rfl⟩ := F.dotWord_exists hp
        rw [F.circleColor_dotWord, F.circleColor_dotWord, e]
      · rw [F.compatibleWord_iff] at hp
        simp [circleColor, hp])

lemma circleToColor_dotWord (d : Dots y x) (c) : (F.circleToColor x y c).val (dotWord d) = d c :=
  Quot.inductionOn c fun i => F.circleColor_dotWord d i

lemma circleToColor_bij (x y : Geometry.Skein.SignedDisk.PlanarMatching r s) :
    Function.Bijective (F.circleToColor x y) := by
  constructor
  · intro a b h
    by_contra! ne
    have e : ∀ d : Dots y x, d a = d b := by
      intro d; rw [←F.circleToColor_dotWord d a, ←F.circleToColor_dotWord d b, h]
    simpa [ne] using e (fun c => decide (c = b))
  · rintro ⟨_, h⟩
    obtain ⟨k, hk, rfl⟩ := mem_image.mp h
    exact ⟨prCircle _ _ ⟨k, lt_of_lt_of_eq (mem_range.mp hk) F.size.symm⟩, rfl⟩

lemma productWeight_dotWord (d : Dots y x) :
    productWeight (F.above x y) (dotWord d) = ∏ c, leeRoot (d c) := by
  let e := Equiv.ofBijective _ (F.circleToColor_bij x y)
  rw [productWeight, ←prod_attach]
  exact (Fintype.prod_equiv e _ _ (fun c => congrArg leeRoot
        (F.circleToColor_dotWord d c).symm)).symm

include F in
lemma field_dotWord (d : Dots y x) :
    siteWeight n (dotWord d) = ∏ i : Sites r s, leeRoot (d (prCircle y x i.val)) := by
  rw [siteWeight, ←prod_filter]
  symm
  refine prod_bij (fun (i : Sites r s) _ => i.val.val) ?_ ?_ ?_ ?_
  · exact fun i _ => mem_filter.mpr ⟨mem_range.mpr (F.endpoint_lt i.val), i.property⟩
  · exact fun _ _ _ _ h => Subtype.ext (Fin.ext h)
  · intro k hk
    obtain ⟨h, h'⟩ := mem_filter.mp hk
    exact ⟨⟨⟨k, lt_of_lt_of_eq (mem_range.mp h) F.size.symm⟩, h'⟩, mem_univ _, rfl⟩
  · exact fun i _ => congrArg leeRoot (color_dotWord d i.val).symm

lemma field_card (F : MatchingBoundary n r s) : Fintype.card (Sites r s) = n := by
  have := F.size
  let f (i : Fin n) : Sites r s := ⟨⟨2*i.val, by omega⟩, by dsimp; omega⟩
  have b : Function.Bijective f := by
    constructor
    · intro i j h
      have e : 2*i.val = 2*j.val :=
        congrArg (fun k : Sites r s => k.val.val) h
      exact Fin.ext (by omega)
    · rintro ⟨i, h⟩
      refine ⟨⟨i.val/2, by omega⟩, Subtype.ext (Fin.ext ?_)⟩
      change 2*(i.val/2) = i.val; omega
  rw [←Fintype.card_congr (Equiv.ofBijective _ b), Fintype.card_fin]

lemma base_dotWord (d : Dots y x) :
    baseFunction n (F.dyck x).val (F.dyck y).val (dotWord d) =
      colorVector (prCircle y x ∘ (Subtype.val : Sites r s → _)) (fun _ => false) d := by
  have hp := F.commonLabel_dotWord d
  rw [baseFunction, ite_eq_left hp, (width_and_weight_of_dyck hp (F.dyck x).mem (F.dyck y).mem).2,
    matchingWeight, F.field_dotWord, show circleColors n (F.dyck x).val (F.dyck y).val = F.above x y from rfl, F.productWeight_dotWord]
  simp [colorVector, monomial, div_eq_mul_inv]

abbrev dotDegree (d : Dots y x) := colorDegree (Sites r s) d

lemma dotDegree_blank (x y : Geometry.Skein.SignedDisk.PlanarMatching r s) :
    MatchingBoundary.dotDegree (fun _ : Circles y x => false) = extendedWidth n (F.dyck x).val
      (F.dyck y).val := by
  have hp := F.commonLabel_dotWord (fun _ : Circles y x => false)
  have e : Fintype.card (Circles y x) = (F.above x y).card := by
    rw [Fintype.card_congr (Equiv.ofBijective _ (F.circleToColor_bij x y))]
    simp
  rw [(width_and_weight_of_dyck hp (F.dyck x).mem (F.dyck y).mem).1]
  simp [MatchingBoundary.dotDegree, colorDegree, degree, Geometry.Skein.Lee.dotDegree, F.field_card,
      e, width, above, sub_eq_add_neg]

open BigradedComplex OAI.CategoryTheory.BigradedDG

private def toggle (d : Dots y x) (c : Circles y x) : Dots y x :=
  fun j => if j = c then !(d j) else d j

private lemma toggle_sq (d : Dots y x) (c) : toggle (toggle d c) c = d := by
  funext j; by_cases j = c <;> simp [toggle, *]

private lemma toggle_dotDegree (d : Dots y x) (c) :
    MatchingBoundary.dotDegree (toggle d c) = MatchingBoundary.dotDegree d +
      if d c then -2 else 2 := by
  have v (d : Dots y x) :
      MatchingBoundary.dotDegree d = Fintype.card (Sites r s) +
      ((∑ j ∈ univ.erase c, Geometry.Skein.Lee.dotDegree (d j)) + Geometry.Skein.Lee.dotDegree (d c)) := by
    rw [sum_erase_add _ _ (mem_univ _)]
    rfl
  have e : (∑ j ∈ univ.erase c, Geometry.Skein.Lee.dotDegree (toggle d c j)) =
      ∑ j ∈ univ.erase c, Geometry.Skein.Lee.dotDegree (d j) :=
    sum_congr rfl fun j hj => by simp [toggle,(mem_erase.mp hj).1]
  rw [v, v, e]
  cases h : d c <;> simp [toggle, h, Geometry.Skein.Lee.dotDegree] <;> omega

private lemma character_toggle (d : Dots y x) (c) (g : Sites r s → Circles y x) (p) :
    colorVector g (toggle d c) p = Geometry.Skein.Lee.sign (p c) * colorVector g d p := by
  have v (d : Dots y x) :
      monomial d p =
      (∏ j ∈ univ.erase c, factor (d j) (p j)) * factor (d c) (p c) := by
    rw [prod_erase_mul _ _ (mem_univ _)]
    rfl
  have e : (∏ j ∈ univ.erase c, factor (toggle d c j) (p j)) =
      ∏ j ∈ univ.erase c, factor (d j) (p j) :=
    prod_congr rfl fun j hj => by simp [toggle,(mem_erase.mp hj).1]
  have t : factor (toggle d c c) (p c) = Geometry.Skein.Lee.sign (p c) * factor (d c) (p c) := by
    cases h : d c <;> simp [toggle, h, div_eq_mul_inv, ←mul_assoc]
  rw [colorVector, colorVector, v, v, e, t]; ring

abbrev matchingHom (D : FormalSector) (x y : Geometry.Skein.SignedDisk.PlanarMatching r s) :=
  (D.cell r s).cohomology (D.matching y) (D.matching x)

def evaluateColor (_F : MatchingBoundary n r s) (D : FormalSector)
    (x y : Geometry.Skein.SignedDisk.PlanarMatching r s) :
    matchingHom D x y →ₗ[ℂ] Raw where
  toFun a p := if Terminates (2*n) p then D.colorEval y x a (siteColors p) else 0
  map_add' _ _ := by funext p; by_cases h : Terminates (2*n) p <;> simp [h]
  map_smul' _ _ := by funext p; by_cases h : Terminates (2*n) p <;> simp [h]

variable (D : FormalSector)

lemma evaluateColor_supp (a : matchingHom D x y) (h : ¬ F.compatibleWord x y p) :
    F.evaluateColor D x y a p = 0 := by
  by_contra! e
  change (if Terminates (2*n) p then D.colorEval y x a (siteColors p) else 0) ≠ 0 at e
  split at e
  next g =>
    obtain ⟨u, v⟩ := D.colorEval_supp _ _ _ _ e
    exact h ⟨F.admissibleLabel_iff.mpr ⟨g, v⟩, F.admissibleLabel_iff.mpr ⟨g, u⟩⟩
  next => contradiction

lemma evaluateColor_mul {z} (a : matchingHom D x y) (b : matchingHom D y z) :
    F.evaluateColor D x z (a ⋄ b) = F.evaluateColor D x y a * F.evaluateColor D y z b := by
  funext p
  by_cases Terminates (2*n) p <;> simp [evaluateColor, *, D.colorEval_mul]

lemma evaluateColor_one (x : Geometry.Skein.SignedDisk.PlanarMatching r s) :
    F.evaluateColor D x x ((D.cell r s).one _) = baseFunction n (F.dyck x).val (F.dyck x).val := by
  funext p
  by_cases h : F.compatibleWord x x p
  · rw [baseFunction_self h.1]
    obtain ⟨g, e⟩ := F.admissibleLabel_iff.mp h.1
    exact (ite_eq_left g).trans (D.colorEval_id _ _ e)
  · exact (F.evaluateColor_supp D _ h).trans (ite_eq_right h).symm

lemma evaluateColor_dotWord (d : Dots y x) (m) (l : Dots y x) :
    F.evaluateColor D x y (D.dottedBasis y x (d, m)) (dotWord l) =
    colorVector (prCircle y x ∘ (Subtype.val : Sites r s → _)) d l := by
  have hp := F.commonLabel_dotWord (x := x) (y := y) l
  simp only [evaluateColor, LinearMap.coe_mk, AddHom.coe_mk, ite_eq_left hp.1.balanced.1,
      siteColors_dotWord, D.colorEval_dottedBasis]

lemma evaluateColor_base (x y : Geometry.Skein.SignedDisk.PlanarMatching r s) (m) :
    F.evaluateColor D x y (D.dottedBasis y x ((fun _ => false), m)) =
    baseFunction n (F.dyck x).val (F.dyck y).val := by
  funext p
  by_cases h : F.compatibleWord x y p
  · obtain ⟨_, rfl⟩ := F.dotWord_exists h
    rw [F.evaluateColor_dotWord, F.base_dotWord]
  · exact (F.evaluateColor_supp D _ h).trans (ite_eq_right h).symm

private lemma evaluateColor_toggle (d : Dots y x) (i : Endpoint r s) (m) :
    F.evaluateColor D x y (D.dottedBasis y x (toggle d (prCircle y x i), m)) =
    colorSign i.val * F.evaluateColor D x y (D.dottedBasis y x (d, m)) := by
  funext p; rw [Pi.mul_apply]
  by_cases h : F.compatibleWord x y p
  · obtain ⟨_, rfl⟩ := F.dotWord_exists h
    rw [F.evaluateColor_dotWord, F.evaluateColor_dotWord, character_toggle, colorSign,
        color_dotWord]
  · rw [F.evaluateColor_supp D _ h, F.evaluateColor_supp D _ h, mul_zero]

abbrev Filtered (F : MatchingBoundary n r s) (x y : Geometry.Skein.SignedDisk.PlanarMatching r s) :=
  ArcAlgebra.Filtered n (F.dyck x).val (F.dyck y).val

lemma evaluateColor_grid (d : Dots y x) (m) :
    F.Filtered x y (MatchingBoundary.dotDegree d) (F.evaluateColor D x y
        (D.dottedBasis y x (d, m))) := by
  suffices h : ∀ s : Finset (Circles y x), ∀ d : Dots y x,
      (∀ c, d c = true → c ∈ s) →
      F.Filtered x y (MatchingBoundary.dotDegree d) (F.evaluateColor D x y (D.dottedBasis y x (d, m))) from
    h univ d fun _ _ => mem_univ _
  intro s
  refine strongInductionOn s ?_
  intro s ih d hd
  by_cases e : ∃ c, d c = true
  · obtain ⟨c, hc⟩ := e
    obtain ⟨i, rfl⟩ := Quot.exists_rep c
    let c := prCircle y x i
    have he : ∀ j, toggle d c j = true → j ∈ s.erase c := by
      intro j g
      by_cases ne : j = c
      · rw [ne, toggle, ite_eq_left rfl, hc] at g; contradiction
      · rw [toggle, ite_eq_right ne] at g
        exact mem_erase.mpr ⟨ne, hd _ g⟩
    have step := Filtered.dot i.val (ih _ (erase_ssubset (hd c hc)) _ he)
    change d c = true at hc
    rwa [←F.evaluateColor_toggle, toggle_sq, toggle_dotDegree, ite_eq_left hc,
      show MatchingBoundary.dotDegree d + -2 + 2 = MatchingBoundary.dotDegree d by omega] at step
  · have : d = fun _ => false := funext fun j => by
      cases g : d j
      · rfl
      · exact (e ⟨_, g⟩).elim
    rw [this, F.dotDegree_blank, F.evaluateColor_base]
    exact .base le_rfl

abbrev atGrid (F : MatchingBoundary n r s) (D : FormalSector)
    (x y : Geometry.Skein.SignedDisk.PlanarMatching r s) (d : Dots y x) :=
  F.evaluateColor D x y (D.dottedBasis y x (d, 0))

private def filteredSpan (F : MatchingBoundary n r s) (D : FormalSector)
    (x y : Geometry.Skein.SignedDisk.PlanarMatching r s) (q : ℤ) :=
  Submodule.span ℂ {f | ∃ d, MatchingBoundary.dotDegree d ≤ q ∧ f = F.atGrid D x y d}

private lemma finite_dot {q} (d : Dots y x) (h : MatchingBoundary.dotDegree d ≤ q) (k) :
    colorSign k * F.atGrid D x y d ∈ filteredSpan F D x y (q+2) := by
  rcases lt_or_ge k (Geometry.Skein.SignedDisk.size r + Geometry.Skein.SignedDisk.size s) with e|e
  · refine Submodule.subset_span ⟨_, ?_, (F.evaluateColor_toggle D d ⟨k, e⟩ 0).symm⟩
    rw [toggle_dotDegree]; split <;> omega
  · rw [F.size] at e
    have eq :
        colorSign k * F.atGrid D x y d = Geometry.Skein.Lee.sign (alternate k false) • F.atGrid D x
          y d := by
      funext p; rw [Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hp : F.compatibleWord x y p
      · rw [colorSign, color, hp.1.balanced.1 _ e]
      · rw [atGrid, F.evaluateColor_supp D _ hp, mul_zero, mul_zero]
    rw [eq]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨d, by omega, rfl⟩)

private lemma mem_filteredSpan {q f} (h : F.Filtered x y q f) : f ∈ filteredSpan F D x y q := by
  induction h with
  | zero => exact Submodule.zero_mem _
  | add _ _ ih ig => exact Submodule.add_mem _ ih ig
  | smul _ _ ih => exact Submodule.smul_mem _ _ ih
  | base le =>
    exact Submodule.subset_span ⟨_, by rwa [F.dotDegree_blank], (F.evaluateColor_base D x y 0).symm⟩
  | @dot q f k _ ih =>
    suffices filteredSpan F D x y q ≤
        (filteredSpan F D x y (q+2)).comap (LinearMap.mulLeft ℂ (colorSign k)) from this ih
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨d, hd, rfl⟩
    exact F.finite_dot D d hd k

lemma filtered_induct {q f} (h : F.Filtered x y q f) (P : Raw → Prop)
    (base : ∀ d, MatchingBoundary.dotDegree d ≤ q → P (F.atGrid D x y d))
    (zero : P 0)
    (add : ∀ f g, P f → P g → P (f + g))
    (smul : ∀ (z : ℂ) f, P f → P (z • f)) : P f := by
  refine Submodule.span_induction (p := fun f _ => P f) ?_ zero
    (fun f g _ _ => add f g) (fun z f _ => smul z f) (F.mem_filteredSpan D h)
  rintro _ ⟨_, le, rfl⟩; exact base _ le

end MatchingBoundary

end

end OAI.Algebra.ArcAlgebra
