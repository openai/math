module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Key
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.Voyage

/-!
# Comparing length and divisibility statements

See `Screen.afford_iff_pay`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P6.Length

open Function IsDiscreteValuationRing Patch

variable {R : Type} [CommRing R] (T : Submonoid R)
  [IsDomain (Localization T)] [IsDiscreteValuationRing (Localization T)]

local notation "ι" => algebraMap R (Localization T)

theorem pay_iff_toll (hinj : Injective ι) {U : Type} (x y : U → R)
    (cross : ∀ u v, y u * x v = y v * x u)
    {u} (hx : toll T (x u) ≠ ⊤) :
    Pay T x y ↔ toll T (y u) ≤ toll T (x u) := by
  constructor
  · rintro ⟨a, ha, b, h⟩
    have e := congrArg (toll T) (h u)
    rw [toll_mul, toll_mul, toll_free T ha, zero_add] at e
    exact le_add_self.trans_eq e.symm
  · rw [toll_eq, Ne, addVal_eq_top_iff] at hx
    rw [toll_eq, toll_eq, addVal_le_iff_dvd]
    rintro ⟨b, hb⟩
    have hy : ι (y u) ≠ 0 := left_ne_zero_of_mul (hb ▸ hx)
    obtain ⟨⟨c, a⟩, eq⟩ := IsLocalization.surj T b
    refine ⟨_, a.property, c, fun v => hinj ?_⟩
    rw [map_mul, map_mul, ← eq]
    apply mul_left_cancel₀ hy
    rw [mul_left_comm, ← map_mul ι (y u), cross, map_mul, hb]
    ring

theorem Bill.iff {p d w v : ℕ∞} (B : Bill p d w v) (hw : w ≠ ⊤) :
    d ≤ p ∧ p ≠ ⊤ ↔ v ≤ w := by
  constructor
  · rintro ⟨h, f⟩
    exact (B (.inr ⟨(h.trans_lt (lt_top_iff_ne_top.mpr f)).ne, hw⟩)).2.2.le.mp h
  · intro h
    have e := (B (.inl (h.trans_lt (lt_top_iff_ne_top.mpr hw)).ne)).2.2
    exact ⟨e.le.mpr h, e.credit.mpr hw⟩

theorem Bill.zero {p d w v : ℕ∞} (B : Bill p d w v) (hw : w = 0)
    (h : d ≤ p ∧ p ≠ ⊤) : d = 0 ∧ p = 0 := by
  subst w
  have fp := (h.1.trans_lt (lt_top_iff_ne_top.mpr h.2)).ne
  have a := (B (.inr ⟨fp, by simp⟩)).2.1
  exact ⟨le_zero_iff.mp (h.1.trans a), le_zero_iff.mp a⟩

end BSD.P6.Length
namespace BSD.P6.Patch.Screen

open Length Function

variable {R : Type} [CommRing R] {U I : Type} (D : Screen R U) (T : Submonoid R)

abbrev margin (y : I → D.space R) :=
  gauge T ((D.space R) ⧸ Submodule.span R (Set.range y))

/-- The columns are accepted and at this localization the finite length of
the quotient by the columns dominates that of the defect module. -/
def Afford (cols : I → U → R) : Prop :=
  ∃ y : I → D.space R, (∀ i, (y i).val = cols i) ∧
    gauge T (D.Defect R) ≤ D.margin T y ∧ D.margin T y ≠ ⊤

variable {cols : I → U → R}

theorem afford_iff_gauge (y : I → D.space R) (hy : ∀ i, (y i).val = cols i) :
    D.Afford T cols ↔ gauge T (D.Defect R) ≤ D.margin T y ∧ D.margin T y ≠ ⊤ := by
  refine ⟨?_, fun h => ⟨y,hy,h⟩⟩
  rintro ⟨z,hz,h⟩
  rwa [show y = z from funext fun i => Subtype.ext ((hy i).trans (hz i).symm)]

variable [Fintype I] [IsDomain (Localization T)] [IsDiscreteValuationRing (Localization T)]

theorem afford_iff_pay (hinj : Injective (algebraMap R (Localization T)))
    (hs : D.Size (Fintype.card I)) (acc : ∀ i, D.Accepts (cols i))
    (hne : ∃ u, wedge cols u ≠ 0) :
    D.Afford T cols ↔ Pay T (wedge cols) D.psi := by
  let y : I → D.space R := fun i => ⟨_,acc i⟩
  obtain ⟨u,hu⟩ := hne
  have f := (toll_short T hinj).mpr hu
  rw [D.afford_iff_gauge T y (fun _ => rfl),
    pay_iff_toll T hinj _ _ (D.exchange acc) f]
  exact (D.bill_local T hs y (fun _ => rfl) u).iff f

theorem afford_zero (hs : D.Size (Fintype.card I))
    (y : I → D.space R) (hy : ∀ i, (y i).val = cols i)
    (ha : D.Afford T cols) (h : ∃ u, wedge cols u ∈ T) :
    gauge T (D.Defect R) = 0 ∧ D.margin T y = 0 := by
  obtain ⟨u,hu⟩ := h
  exact (D.bill_local T hs y hy u).zero (toll_free T hu)
    ((D.afford_iff_gauge T y hy).mp ha)

end BSD.P6.Patch.Screen

namespace BSD.P6.Length

/-- Ratio data representing a credit/debt excess in valuation language;
k, c are valuations of numerator and denominator. -/
def Quote (p d k c : ℕ∞) : Prop :=
  p+c = d+k ∧ (d = ⊤ → c = ⊤)

variable {p d k c p' d' k' c' : ℕ∞}

theorem Quote.convert (h : Quote p d k c) (e : Converts p d p' d') :
    Quote p' d' k c :=
  ⟨(e _ _).mp h.1,fun hd => h.2 (by_contra fun f => e.debt.mp f hd)⟩

theorem Quote.tax (h : Quote p d k c) (b) :
    Quote p (d+b) k (b+c) := by
  refine ⟨?_, ?_⟩
  · rw [add_comm b c, ← add_assoc, h.1, add_right_comm]
  · simp only [ENat.add_eq_top]
    exact Or.symm ∘ Or.imp h.2 id

theorem Quote.cross (h : Quote p d k c) (j : Quote p' d' k' c')
    (e : Converts p d p' d') :
    k+c' = k'+c := by
  have j := j.convert e.symm
  by_cases hd : d = ⊤
  · simp [h.2 hd, j.2 hd]
  suffices d + (k+c') = d + (k'+c) from WithTop.add_left_cancel hd this
  rw [← add_assoc, ← h.1, add_right_comm, j.1, add_assoc]

theorem Bill.quote {w v : ℕ∞} (B : Bill p d w v) (hw : w ≠ ⊤)
    (eq : c+w = k+v) : Quote p d k c := by
  by_cases hd : d = ⊤
  · have hv : v = ⊤ := by_contra fun f => (B (.inl f)).2.2.debt.mpr f hd
    rw [hv, add_top, ENat.add_eq_top] at eq
    rw [eq.resolve_right hw, hd]
    simp [Quote]
  · refine ⟨((B (.inr ⟨hd,hw⟩)).2.2 _ _).mpr ?_, fun h => (hd h).elim⟩
    rw [add_comm, eq, add_comm]

end BSD.P6.Length

end OAI.NumberTheory.BirchSwinnertonDyer
