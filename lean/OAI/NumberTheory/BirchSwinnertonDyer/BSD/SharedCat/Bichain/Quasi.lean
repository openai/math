module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.BiBasic
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.TotalComplexSymmetry
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.FM.Homology
import Mathlib.Tactic.Abel

/-!
# Quasi-isomorphisms on total complexes

A bounded-below double complex can be totalized using finite sums.
The totalization of a quasi-iso on rows (or on columns) is a quasi-iso.
Proof: chase a cycle, solving in leading coordinates.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits HomologicalComplex

namespace BSD.SharedCat.Bichain
variable {C : Type*} [Category* C] [Abelian C]

attribute [local instance] Abelian.hasFiniteBiproducts

public abbrev row (j : ℤ) : Bichain C ⥤ CochainComplex C ℤ :=
  (eval C _ j).mapHomologicalComplex _

namespace Chase

open BSD.SharedCat.FM

section
variable {A B : CochainComplex C ℤ}

def Solves (f : A ⟶ B) (p m n : ℤ) (x : El (A.X n)) (y : El (B.X m)) : Prop :=
  ∃ (a : El (A.X m)) (b : El (B.X p)),
    ap (A.d m n) a = x ∧ ap (f.f m) a - ap (B.d p m) b = y


lemma quasi_iff (f : A ⟶ B) :
    QuasiIso f ↔
    ∀ p m n, p+1=m → m+1=n → ∀ x y,
      ap (A.d n (n+1)) x = 0 → ap (f.f n) x = ap (B.d m n) y →
      Solves f p m n x y := by
  constructor
  · intro hf p m n hpm hmn x y hx hy
    have hb := (mono_homologyMap_iff f n).mp inferInstance x
      ((isCycle_iff A n (n+1) (by simp) x).mpr hx)
      ((isBoundary_iff B m n (by subst n; simp) _).mpr ⟨y, hy.symm⟩)
    obtain ⟨a,ha⟩ := (isBoundary_iff A m n (by subst n; simp) _).mp hb
    obtain ⟨a',ha',e⟩ := (epi_homologyMap_iff f m).mp inferInstance
      (y - ap (f.f m) a)
      ((isCycle_iff B m n (by simp [hmn]) _).mpr (by rw [map_sub, ap_comm, ha, hy, sub_self]))
    obtain ⟨b,hb⟩ := (isBoundary_iff B p m (by subst m; simp) _).mp e
    exact ⟨a+a', b, by simp [ha, ha' n], by rw [map_add,hb]; abel⟩
  · intro h
    constructor
    intro n
    rw [quasiIsoAt_iff_el]
    constructor
    · intro x hx hb
      obtain ⟨y,hy⟩ := (isBoundary_iff B (n-1) n (by simp) _).mp hb
      obtain ⟨a,_,ha,_⟩ := h (n-2) (n-1) n (by omega) (by omega) x y (hx _) hy.symm

      exact (isBoundary_iff A (n-1) n (by simp) _).mpr ⟨a,ha⟩
    · intro y hy
      obtain ⟨a,b,ha,hb⟩ :=
        h (n-1) n (n+1) (by omega) rfl 0 y (map_zero _) (by rw [map_zero, hy])
      exact ⟨a, (isCycle_iff A n (n+1) (by simp) _).mpr ha,
        (isBoundary_iff B (n-1) n (by simp) _).mpr ⟨b, by rw [← hb]; abel⟩⟩

lemma adjust (f : A ⟶ B) (p m n : ℤ) (x : El (A.X n)) (y : El (B.X m))
    (u : El (A.X m)) (v : El (B.X p))
    (h : Solves f p m n (x - ap (A.d m n) u)
      (y - (ap (f.f m) u - ap (B.d p m) v))) :
    Solves f p m n x y := by
  obtain ⟨a,b,ha,hb⟩ := h
  refine ⟨a+u,b+v, by rw [map_add, ha]; abel, ?_⟩
  rw [map_add, map_add, add_sub_add_comm, hb, sub_add_cancel]

end


variable (K : Bichain C) [K.Lower]

/-- Vanishing of components of vertical degree less than t. -/
def Cut (t : ℤ) {n : ℤ} (x : El (K.tot.X n)) : Prop :=
  ∀ i j h, j < t → ap (K.π i j n h) x = 0

lemma cut_next {t n : ℤ} {x : El (K.tot.X n)} (h : Cut K t x)
    (i : ℤ) (e : i+t=n) (z : ap (K.π i t n e) x = 0) : Cut K (t+1) x := by
  intro a b w hb
  rcases lt_or_eq_of_le (show b ≤ t by omega) with hb'|rfl
  · exact h a b w hb'
  · obtain rfl : a=i := by omega
    exact z

lemma cut_sub {t n : ℤ} {x y : El (K.tot.X n)} (hx : Cut K t x) (hy : Cut K t y) :
    Cut K t (x-y) := by
  intro i j w hj
  rw [map_sub, hx i j w hj, hy i j w hj, sub_self]

lemma cut_left {t n : ℤ} (x : El (K.tot.X n))
    (h : ∀ i j, j < t → IsZero ((K.X i).X j)) :
    Cut K t x :=
  fun i j _ hj ↦ (FM.isZero_iff _).mp (h i j hj) _

lemma cut_right {t n : ℤ} (x : El (K.tot.X n)) (hx : Cut K t x)
    (h : ∀ i j, i ≤ n-t → IsZero ((K.X i).X j)) : x = 0 := by
  rw [← ap_id x, ← (K.parts n).total_support, ap_sum]
  apply Finset.sum_eq_zero

  rintro ⟨⟨i,j⟩,w⟩ _
  rw [ap_comp]
  suffices a : ap (K.π i j n w) x = 0 by exact (congrArg (ap _) a).trans (map_zero _)
  by_cases hj : j < t
  · exact hx i j w hj
  · exact (FM.isZero_iff _).mp (h i j (by change i+j=n at w; omega)) _

lemma realize (i j n : ℤ) (w : i+j=n) (a : El ((K.X i).X j)) :
    ∃ x, Cut K j x ∧ ap (K.π i j n w) x = a := by
  refine ⟨ap (K.ι i j n w) a, ?_, by rw [← ap_comp, ι_π, ap_id]⟩
  intro p q wp hq
  rw [← ap_comp, ι_π_ne _ _ _ _ _ _ (by omega), ap_zero]

lemma lead_d {t m : ℤ} {x : El (K.tot.X m)} (hx : Cut K t x)
    (n i i' j : ℤ) (hm : i+j=m) (hn : i'+j=n) (h : m+1=n) (hj : j ≤ t) :
    ap (K.π i' j n hn) (ap (K.tot.d m n) x) =
      ap ((K.d i i').f j) (ap (K.π i j m hm) x) := by
  rw [← ap_comp, d_π' K _ _ _ _ (show i+1=i' by omega) (show j-1+1=j by omega) h,
    ap_add, ap_comp, ← Preadditive.comp_zsmul, ap_comp, hx i' (j-1) _ (by omega), map_zero, add_zero]


lemma cut_d {t m : ℤ} {x : El (K.tot.X m)} (hx : Cut K t x)
    (n : ℤ) (h : m+1=n) : Cut K t (ap (K.tot.d m n) x) := by
  intro i j w hj
  rw [lead_d K hx n (i-1) i j (by omega) _ h hj.le, hx _ _ _ hj, map_zero]

variable {K} {L : Bichain C} [L.Lower] (f : K ⟶ L)

lemma lead_map {n : ℤ} (x : El (K.tot.X n)) (i j : ℤ) (w : i+j=n) :
    ap (L.π i j n w) (ap ((map f).f n) x) =
      ap ((f.f i).f j) (ap (K.π i j n w) x) := by
  rw [← ap_comp, map_π, ap_comp]

lemma cut_map {t n : ℤ} {x : El (K.tot.X n)} (hx : Cut K t x) :
    Cut L t (ap ((map f).f n) x) := by
  intro i j w hj
  rw [lead_map, hx i j w hj, map_zero]

def Goal (p m n t : ℤ) : Prop :=
  ∀ x y, Cut K t x → Cut L t y →
    ap (K.tot.d n (n+1)) x = 0 → ap ((map f).f n) x = ap (L.tot.d m n) y →
    Solves (map f) p m n x y


lemma step {p m n t : ℤ} (hpm : p+1=m) (hmn : m+1=n)
    (hf : QuasiIso ((row t).map f))
    (ih : Goal f p m n (t+1)) :
    Goal f p m n t := by
  intro x y cx cy hx hy
  let i := n-t
  let j := m-t
  let k := p-t
  have hi : i+t=n := sub_add_cancel ..
  have hj : j+t=m := sub_add_cancel ..
  have hk : k+t=p := sub_add_cancel ..
  have h1 : ap ((K.d i (i+1)).f t) (ap (K.π i t n hi) x) = 0 := by
    rw [← lead_d K cx (n+1) _ _ _ hi (by omega) rfl le_rfl, hx, map_zero]
  have h2 : ap ((f.f i).f t) (ap (K.π i t n hi) x) =
      ap ((L.d j i).f t) (ap (L.π j t m hj) y) := by
    rw [← lead_map, hy, lead_d L cy n j i t hj hi hmn le_rfl]
  obtain ⟨a,b,ha,hb⟩ := (quasi_iff _).mp hf k j i (by omega) (by omega)
    (ap (K.π i t n hi) x) (ap (L.π j t m hj) y) h1 h2
  obtain ⟨u,cu,eu⟩ := realize K j t m hj a
  obtain ⟨v,cv,ev⟩ := realize L k t p hk b
  apply adjust _ _ _ _ _ _ u v
  apply ih
  · apply cut_next K (cut_sub K cx (cut_d K cu n hmn)) i hi
    rw [map_sub, lead_d K cu n j i t hj hi hmn le_rfl, eu]
    exact sub_eq_zero.mpr ha.symm

  · apply cut_next L
      (cut_sub L cy (cut_sub L (cut_map f cu) (cut_d L cv m hpm))) j hj
    rw [map_sub, map_sub, lead_map, lead_d L cv m k j t hk hj hpm le_rfl, eu, ev]
    exact sub_eq_zero.mpr hb.symm
  · rw [map_sub, hx, ap_d_d, sub_self]
  · rw [map_sub, hy, map_sub, map_sub, ap_d_d, sub_zero, ap_comm]


end Chase

variable {K L : Bichain C} [K.Lower] [L.Lower] (f : K ⟶ L)

open Chase in
/-- A quasi-iso on each horizontal row induces a quasi-iso of totals. -/
public theorem quasiIso_row (hf : ∀ j, QuasiIso ((row j).map f)) : QuasiIso (map f) := by
  obtain ⟨a,b,hK⟩ := Lower.bound (K := K)
  obtain ⟨c,d,hL⟩ := Lower.bound (K := L)
  rw [quasi_iff]
  intro p m n hpm hmn
  let hi := max (n-a) (m-c) + 1
  let lo := min (min b d) hi
  have aux (t : ℤ) (ht : t ≤ hi) : Goal f p m n t := by
    induction t,ht using Int.leInductionDown with
    | base =>
      intro x y cx cy _ _
      rw [cut_right K x cx (fun i j h ↦ hK i j (.inl (by unfold hi at h; omega))),
          cut_right L y cy (fun i j h ↦ hL i j (.inl (by unfold hi at h; omega)))]
      exact ⟨0,0,map_zero _,by simp⟩
    | pred t _ ih =>
      exact step f hpm hmn (hf _) (by rwa [sub_add_cancel])
  intro x y
  exact aux lo (min_le_right _ _) x y
    (cut_left K x (fun i j h ↦ hK i j (.inr (by unfold lo at h; omega))))
    (cut_left L y (fun i j h ↦ hL i j (.inr (by unfold lo at h; omega))))

/-- A horizontal quasi-iso induces a quasi-iso of totals. -/
public theorem quasiIso_horizontal (hf : QuasiIso f) : QuasiIso (map f) :=
  quasiIso_row f (fun _ ↦ inferInstance)


section

abbrev turn (K : Bichain C) : Bichain C := K.flip

local instance : Lower (turn K) := by
  obtain ⟨a,b,h⟩ := Lower.bound (K := K)
  exact ⟨⟨b,a,fun i j w ↦ h j i w.symm⟩⟩

omit [K.Lower] [L.Lower] in
def turnMap : turn K ⟶ turn L :=
  (HomologicalComplex₂.flipFunctor C _ _).map f

def turnIso (K : Bichain C) [K.Lower] : (turn K).tot ≅ K.tot :=
  K.totalFlipIso _

@[reassoc]
lemma ι_turn (j i n : ℤ) (w : j+i=n) :
    (turn K).ι j i n w ≫ (turnIso K).hom.f n =
      ComplexShape.σ (.up ℤ) (.up ℤ) (.up ℤ) i j • K.ι i j n (by omega) :=
  K.ιTotal_totalFlipIso_f_hom (.up ℤ) i j n w

set_option backward.isDefEq.respectTransparency false in
lemma turn_natural :
    (turnIso K).hom ≫ map f = map (turnMap f) ≫ (turnIso L).hom := by
  ext n
  apply ι_ext
  intro j i w
  rw [comp_f, comp_f, ι_turn_assoc, Linear.units_smul_comp, ι_map, ι_map_assoc,
      ι_turn, Linear.comp_units_smul]
  rfl


/-- A quasi-iso on each vertical column induces a quasi-iso of totals. -/
public theorem quasiIso_vertical (hf : ∀ i, QuasiIso (f.f i)) : QuasiIso (map f) := by
  have := quasiIso_row (turnMap f) (fun i ↦ hf i)
  have : QuasiIso ((turnIso K).hom ≫ map f) := by
    rw [turn_natural]
    infer_instance
  exact quasiIso_of_comp_left (turnIso K).hom _

end

end BSD.SharedCat.Bichain

end OAI.NumberTheory.BirchSwinnertonDyer
