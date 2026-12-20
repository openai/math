module

public import OAI.NumberTheory.HeckeWeil.Prism.Shot.Face

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Prism

open MeasureTheory Insertion
open T Bell MvPolynomial

variable {K : Type} [Field K] {T : Tariff K} [Quiet T]
variable {P : Price Site T}
variable {A B : Type} [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
variable {Y : Type} [Fintype Y]

/-- Generalized mask. -/
structure Shot (Y : Type) where
  /-- Main tile. -/
  head : Tile
  /-- Masking-variable tiles. -/
  side : Y → Tile
  /-- Root pair per variable. -/
  root : Y → Pair Site

namespace Shot

variable (s : Shot Y)

/-- Clause profiles. -/
def sky (i : Option Y) : PL Site := i.elim s.head.page fun j => (s.side j).page

/-- Shot profile. -/
def page : PL Site := finInf s.sky

lemma below : s.page ≤ s.head.page := finInf_le s.sky none

lemma le_side (i) : s.page ≤ (s.side i).page := finInf_le s.sky (some i)

lemma le_page (p : Site) {v : ℝ} (hh : v ≤ s.head.page p) (hs : ∀ i, v ≤ (s.side i).page p) :
    v ≤ s.page p := by
  rw [page, PL.finInf_apply]
  apply le_finInf; rintro (_ | i)
  · exact hh
  · exact hs i

/-- Side tiles each top-rooted and higher than head at zero. -/
structure Good : Prop where
  top : ∀ i, (s.side i).Top (s.root i)
  high : ∀ i, s.head.page 0 < (s.side i).page 0

/-- Head normalization. -/
def liftCost : ℝ := ∫ p, s.head.page p - s.page p ∂bose 0

/-- Side normalization. -/
def base : ℝ := ∑ i, (s.side i).rate (s.root i)

open Filter Topology

variable {s}

lemma Good.near (h : s.Good) : s.page =ᶠ[𝓝 0] s.head.page := by
  have k : ∀ᶠ p in 𝓝 0, ∀ i, s.head.page p < (s.side i).page p :=
    eventually_all.mpr fun i => PL.persist (h.high i)
  exact k.mono fun p hp => le_antisymm (s.below p) (s.le_page p le_rfl fun i => (hp i).le)

lemma Good.integrable [KernelAPI] (h : s.Good) :
    Integrable (fun p => s.head.page p - s.page p) (bose 0) :=
  (s.head.page - s.page).integrable_bose (h.near.mono fun _ e => sub_eq_zero.mpr e.symm) 0

lemma Good.zero (h : s.Good) : s.page 0 = s.head.page 0 := h.near.self_of_nhds

open scoped Classical in
/-- Add head endpoints to a side tile. -/
def upgrade (s : Shot Y) (i : Y) : Shot Y :=
  { s with side := fun j => if i = j then (s.side j).join s.head else s.side j }

omit [Fintype Y] in
lemma Good.upgrade (h : s.Good) (i : Y) : (s.upgrade i).Good := by
  refine ⟨fun j => ?_, fun j => ?_⟩
  · by_cases e : i = j
    · simpa only [Shot.upgrade, ite_eq_left e] using (h.top j).join (h.high j)
    · simpa only [Shot.upgrade, ite_eq_right e] using h.top j
  · by_cases e : i = j
    · simp only [Shot.upgrade, ite_eq_left e, Tile.page_join]
      exact (h.high j).trans_le (le_max_left ..)
    · simpa only [Shot.upgrade, ite_eq_right e] using h.high j

lemma Good.base_upgrade [KernelAPI] (h : s.Good) (i : Y) :
    (s.upgrade i).base = s.base + excess s.head.page (s.side i).page := by
  classical
  have e (j) : ((s.upgrade i).side j).rate ((s.upgrade i).root j) =
      (s.side j).rate (s.root j) + (if i = j then excess s.head.page (s.side i).page else 0) := by
    simp only [Shot.upgrade]
    split
    · subst j; exact (h.top i).rate_join (h.high i)
    · exact (add_zero _).symm
  simp [base, e, Finset.sum_add_distrib]

lemma page_upgrade (s : Shot Y) (i : Y) (p) :
    s.page p = min ((s.upgrade i).page p) ((s.side i).page p) := by
  apply le_antisymm
  · refine le_min ((s.upgrade i).le_page p (s.below p) fun j => ?_) (s.le_side i p)
    simp only [upgrade]; split
    · rw [Tile.page_join]; exact (s.le_side j p).trans (le_max_left ..)
    · exact s.le_side j p
  · refine s.le_page p (min_le_of_left_le ((s.upgrade i).below p)) fun j => ?_
    by_cases e : i = j
    · subst j; exact min_le_right ..
    · apply min_le_of_left_le
      simpa only [upgrade, ite_eq_right e] using (s.upgrade i).le_side j p

private lemma wedge {H U S : ℝ} (le : U ≤ H) :
    H - U + (H - S)⁺ = H - min U S + (H - max U S)⁺ := by
  rcases le_total U S with e | e
  · rw [min_eq_left e, max_eq_right e]
  · rw [min_eq_right e, max_eq_left e,
      posPart_eq_self.mpr (sub_nonneg.mpr (e.trans le)), posPart_eq_self.mpr (sub_nonneg.mpr le)]
    ring

lemma Good.lift_upgrade [KernelAPI] (h : s.Good) (i : Y) :
    (s.upgrade i).liftCost + excess s.head.page (s.side i).page =
      s.liftCost + excess s.head.page ((s.upgrade i).page ⊔ (s.side i).page) := by
  have hi : s.head.page 0 < ((s.upgrade i).page ⊔ (s.side i).page) 0 :=
    (h.high i).trans_le (le_max_right ..)
  rw [liftCost, liftCost, excess, excess, ← integral_add (h.upgrade i).integrable
    (PL.integrable_excess (h.high i) 0), ← integral_add h.integrable (PL.integrable_excess hi 0)]
  apply integral_congr_ae; refine .of_forall fun p => ?_
  dsimp only
  rw [page_upgrade s i p]
  exact wedge ((s.upgrade i).below p)

variable (s) [SaleAPI]

/-- Side play in auxiliary ring. -/
def innerStem (P : Price Site T) (A : Type) [CommRing A] [Algebra K A] :
    Bell P (MvPolynomial Y A) :=
  ∏ i, (s.side i).play P (X i)

/-- Sum of auxiliary variables. -/
def sumX (Y A : Type) [Fintype Y] [CommRing A] : MvPolynomial Y A := ∑ i, X i

/-- Full play in auxiliary ring. -/
def gunpowder (P : Price Site T) (y : A) :=
  s.innerStem P A * s.head.play P (C y + sumX Y A)

/-- After normalization. -/
def load (P : Price Site T) (y : A) :=
  s.gunpowder P y * cash (-(s.base + s.liftCost))

/-- Final play after billing side variables. -/
def play (P : Price Site T) (y : A) :=
  bill s.root (s.load P y)

lemma play_send (y : A) (g : A →ₐ[K] B) :
    (s.play P y).send g = s.play P (g y) := by
  have h (i : Y) : mapAlgHom g (X i) = X i := map_X ..
  have hc : mapAlgHom (σ := Y) g (C y) = C (g y) := map_C ..
  simp only [play, load, gunpowder, innerStem, ← bill_map, send_mul, send_cash, send_prod,
    Tile.play_send, sumX, map_add, map_sum, h, hc]

lemma innerTapped (i : Y) :
    (s.innerStem P A).Tapped (X i) (s.side i).page := by
  classical
  rw [innerStem, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  exact ((s.side i).tapped (X i)).stay _

lemma gunHead (y : A) :
    (s.gunpowder P y).Tapped (C y + sumX Y A) s.head.page :=
  (s.head.tapped _).right _

lemma gunSide (y : A) (i : Y) :
    (s.gunpowder P y).Tapped (X i) (s.side i).page :=
  (s.innerTapped i).stay _

lemma gun_upgrade (s : Shot Y) (i : Y) (y : A) :
    (s.upgrade i).gunpowder P y =
      s.gunpowder P y * s.head.play P (X i) := by
  classical
  have e : (s.upgrade i).innerStem P A =
      s.innerStem P A * s.head.play P (X i) := by
    have e (j) : ((s.upgrade i).side j).play P (X (R := A) j) =
        (s.side j).play P (X j) * (if i = j then s.head.play P (X i) else 1) := by
      simp only [upgrade]; split
      · subst j; exact Tile.play_join _ _ _
      · exact (mul_one _).symm
    simp only [innerStem, e, Finset.prod_mul_distrib]
    simp
  rw [gunpowder, gunpowder, e, mul_right_comm]
  rfl

variable {s} [WidthRules] [Price.ScoreRules] [KernelAPI]

lemma Good.base_eq (h : s.Good) :
    bill s.root (s.innerStem P A) = cash s.base :=
  Tile.bill_many h.top

lemma Good.pay (h : s.Good) {x : Bell P A} {y : A} {f}
    (r : Bare x y f) (lt : s.page 0 < f 0) :
    x * s.play P y ≤ x * cash (excess s.page f) := by
  let k (i : Option Y) := i.elim f fun j => (s.side j).page
  let g := finInf k
  have gf : g ≤ f := finInf_le k none
  have gi (i) : g ≤ (s.side i).page := finInf_le k (some i)
  have lt' : s.head.page 0 < g 0 := by
    rw [PL.finInf_apply, lt_finInf_iff]
    rintro (_ | i)
    · exact h.zero ▸ lt
    · exact h.high i
  have inf_eq (p) : min (s.head.page p) (g p) = min (s.page p) (f p) := by
    apply le_antisymm
    · exact le_min (s.le_page p (min_le_left ..) fun i => min_le_of_right_le (gi i p))
        (min_le_of_right_le (gf p))
    · refine le_min (min_le_of_left_le (s.below p)) ?_
      rw [PL.finInf_apply]
      apply le_finInf; rintro (_ | i)
      · exact min_le_right ..
      · exact min_le_of_left_le (s.le_side i p)
  have eqn : excess s.head.page g = s.liftCost + excess s.page f := by
    rw [liftCost, excess, excess, ← integral_add h.integrable (PL.integrable_excess lt 0)]
    apply integral_congr_ae; refine .of_forall fun p => ?_
    have aux (u v : ℝ) : (u - v)⁺ = u - min u v := by
      rcases le_total u v with e | e
      · rw [min_eq_left e, sub_self]; exact posPart_eq_zero.mpr (sub_nonpos.mpr e)
      · rw [min_eq_right e]; exact posPart_eq_self.mpr (sub_nonneg.mpr e)
    dsimp only
    rw [aux, inf_eq, aux]
    abel
  have rr : Bare (s.innerStem P A * x.send (includeC K A Y)) (C y + sumX Y A) g :=
    ((r.mono gf).send (includeC K A Y) |>.right _).add_same
      (Bare.sum _ _ (fun i _ => ((s.innerTapped i).bare.mono (gi i)).stay _))
  have k := bill_mono s.root (s.head.add rr lt')
  rw [mul_right_comm, bill_mul, bill_cash, bill_mul, h.base_eq, eqn] at k
  rw [play, load, bill_cash, ← mul_assoc, mul_comm x (bill _ _)]
  refine (mul_le_mul_left k _).trans ?_
  rw [mul_comm (cash s.base), mul_assoc x, mul_assoc x]
  rw [← cash_add, ← cash_add,
    show s.base + (s.liftCost + excess s.page f) + -(s.base + s.liftCost) =
    excess s.page f by ring]

lemma Good.load_upgrade (h : s.Good) (i : Y) :
    (s.upgrade i).load P (0 : A) ≤ s.load P (0 : A) := by
  classical
  let x := s.gunpowder P (0 : A)
  have sum : Bare x (sumX Y A) (s.upgrade i).page := by
    have e := (s.gunHead (P := P) (0 : A)).bare
    rw [map_zero, zero_add] at e
    exact e.mono (s.upgrade i).below
  have r : Bare x (X i) (s.upgrade i).page := by
    have e : sumX Y A - ∑ j ∈ Finset.univ.erase i, X j = X i :=
      sub_eq_iff_eq_add.mpr (Finset.add_sum_erase _ _ (Finset.mem_univ _)).symm
    rw [← e]
    refine sum.sub_same (Bare.sum _ _ fun j hj => ((s.gunSide 0 j).bare.mono ?_))
    simpa only [Shot.upgrade, ite_eq_right (Finset.mem_erase.mp hj).1.symm] using (s.upgrade i).le_side j
  have k := s.head.add (r.sup (s.gunSide 0 i).bare)
    ((h.high i).trans_le (le_max_right ..))
  rw [load, gun_upgrade, load]
  refine (mul_le_mul_left k _).trans ?_
  rw [mul_assoc, ← cash_add, h.base_upgrade,
    add_assoc, add_comm (_root_.OAI.NumberTheory.HeckeWeil.Prism.excess _ (s.side i).page), h.lift_upgrade,
    ← add_assoc, neg_add_rev, ← add_assoc, add_neg_cancel, zero_add]

lemma Good.play_zero (h : s.Good) : 1 ≤ s.play P (0 : A) := by
  classical
  suffices ∀ t : Finset Y, (∀ i ∉ t, s.head.page ≤ (s.side i).page) → 1 ≤ s.play P (0 : A) from
    this Finset.univ (by simp)
  intro t
  induction t using Finset.induction_on generalizing s with
  | empty =>
    intro hall
    have p : s.page = s.head.page := le_antisymm s.below fun x =>
      s.le_page x le_rfl fun i => hall i (by simp) x
    have z : s.liftCost = 0 := by simp [liftCost, p]
    rw [play, load, z, add_zero, bill_cash]
    have k : s.innerStem P A ≤ s.gunpowder P 0 :=
      (mul_one _).ge.trans (mul_le_mul_right (s.head.ge _) _)
    refine le_trans ?_ (mul_le_mul_left (bill_mono _ k) _)
    rw [h.base_eq, ← cash_add, add_neg_cancel, cash_zero]
  | insert i t _ ih =>
    intro hall
    refine (ih (h.upgrade i) ?_).trans (bill_mono s.root (h.load_upgrade i))
    intro j hj
    simp only [Shot.upgrade]; split
    · rw [Tile.page_join]; exact le_sup_right
    · rename_i ne; exact hall j (by simp [Ne.symm ne, hj])

lemma Good.ge (h : s.Good) (y : A) : 1 ≤ s.play P y := by
  refine (h.play_zero (A := A)).trans ?_
  simp only [play, load, bill_cash]
  apply mul_le_mul_left
  rw [gunpowder, map_zero, zero_add]
  exact bill_vertex _ _ _ (.sum _ _ _ (fun i _ => isHomogeneous_X ..)) _

end Shot

end OAI.NumberTheory.HeckeWeil.Prism
