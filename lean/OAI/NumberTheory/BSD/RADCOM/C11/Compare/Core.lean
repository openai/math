module

public import OAI.NumberTheory.BSD.RADCOM.C11.World.Compare
public import OAI.NumberTheory.BSD.RADCOM.C05.Energy.Bundles
import OAI.NumberTheory.BSD.RADCOM.C05.Energy.Perturb

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Deg
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness Filter Topology

variable {L : Type*} [RankLat L] {d h : Deg L ℝ} {vis : Set L} {β c : ℝ}

namespace Compare

variable (q : d.Compare h vis β c)
include q

lemma congr {d' h'} (hd : d.Same d') (hh : h.Same h') :
    d'.Compare h' vis β c := by
  intro A T H hA hT hH t ε ht ht' hε
  have a := hd.finReg.mpr hA
  have g := hh.finReg.mpr hH
  obtain ⟨P,r,u⟩ := q a hT g ht ht' hε
  exact ⟨P, hd.finReg.mp r, by
    rw [← a.fd_congr (fun _ => hd.eq), ← g.fd_congr (fun _ => hh.eq), ← r.fd_congr (fun _ => hd.eq)]
    exact u⟩

lemma mono {vis' : Set L} (hv : vis' ⊆ vis) : d.Compare h vis' β c :=
  fun a b => q a ⟨b.simple, fun t => hv (b.mem t)⟩

end Compare

lemma cost_obj (hd : d.EBase) (A : F L) {P : F L} (hP : d.FinReg P) :
    d.fd P - dist P A ^ 2 / 2 = (d.charge A 1).obj P - size A ^ 2 / 2 := by
  rw [obj, (hd.adm hP).fd_charge, smul_eq_mul, pair_comm]
  unfold pair
  ring

private lemma cost_iff (hd : d.EFin) (A : F L) (b : ℝ) {s : ℝ} (hs : 0 < s) :
    (∀ ε : ℝ, 0 < ε → ∃ P, d.FinReg P ∧ b - ε ≤ s * (d.fd P - dist P A ^ 2 / 2)) ↔
      b ≤ s * ((d.charge A 1).s - size A ^ 2 / 2) := by
  have hfin := hd.charge A zero_le_one
  constructor
  · intro hb
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨P,r,hP⟩ := hb ε hε
    rw [cost_obj hd.toEBase A r] at hP
    exact sub_le_iff_le_add.mp (hP.trans (mul_le_mul_of_nonneg_left
      (sub_le_sub_right (hfin.obj_le_fin r) _) hs.le))
  · intro hb ε hε
    have hε' : (b - ε) / s + size A ^ 2 / 2 < (d.charge A 1).s :=
      lt_sub_iff_add_lt.mp ((div_lt_iff₀' hs).mpr ((sub_lt_self _ hε).trans_le hb))
    obtain ⟨P,r,hP⟩ := hfin.exists_gt hε'
    refine ⟨P,r,?_⟩
    rw [cost_obj hd.toEBase A (show d.FinReg P from r)]
    exact (div_le_iff₀' hs).mp (le_sub_iff_add_le.mpr hP.le)

lemma compare_iff (hd : d.EFin) :
    d.Compare h vis β c ↔
      ∀ {A T H : F L}, d.FinReg A → SimpleOn vis T → h.FinReg H →
      ∀ {t : ℝ}, 0 < t → t < 1 →
      t * d.fd A + t * c + h.fd H - dist H T ^ 2 / (4 * β * t) -
        dist A T ^ 2 / (2 * (1-t)) ≤
      (1+t) * ((d.charge A 1).s - size A ^ 2 / 2) :=
  ⟨fun q _ _ _ a b g _ ht ht' => (cost_iff hd _ _ (add_pos zero_lt_one ht)).mp
      (fun _ => q a b g ht ht'),
   fun q _ _ _ a b g _ _ ht ht' => (cost_iff hd _ _ (add_pos zero_lt_one ht)).mpr
      (q a b g ht ht') _⟩

namespace Compare

variable (q : d.Compare h vis β c)
include q

lemma cost (hd : d.EFin) {A T H : F L}
    (a : d.FinReg A) (b : SimpleOn vis T) (g : h.FinReg H)
    {t : ℝ} (ht : 0 < t) (ht' : t < 1) :
    t * d.fd A + t * c + h.fd H - dist H T ^ 2 / (4 * β * t) -
        dist A T ^ 2 / (2 * (1-t)) ≤
      (1+t) * ((d.charge A 1).s - size A ^ 2 / 2) :=
  (compare_iff hd).mp q a b g ht ht'


lemma visible_bound (hd : d.EFin) {A T : F L}
    (a : d.FinReg A) (b : SimpleOn vis T) (g : h.FinReg T) :
    h.fd T - dist T A ^ 2 / 2 ≤ (d.charge A 1).s - size A ^ 2 / 2 := by
  have ht : Tendsto (fun t => t) (𝓝[>] (0:ℝ)) (𝓝 0) := nhdsWithin_le_nhds
  have hr := (ht.const_add 1).mul_const ((d.charge A 1).s - size A ^ 2 / 2)
  have hl := (((ht.mul_const (d.fd A)).add (ht.mul_const c)).add_const (h.fd T)).sub
    ((tendsto_const_nhds (x := dist A T ^ 2)).div ((ht.const_sub 1).const_mul 2)
      (by norm_num))
  rw [dist_comm]
  simpa using le_of_tendsto_of_tendsto hl hr (by
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 from zero_lt_one)] with t ht
    simpa using q.cost hd a b g ht.1 ht.2)

variable (hb : 0 < β) (vbot : ⊥ ∈ vis) (vtop : ⊤ ∈ vis)
include hb vbot vtop

private lemma cost_zero (hd : d.EFin) {H : F L} (g : h.FinReg H) :
    c + h.fd H - size H ^ 2 / (4 * β) ≤ 2 * d.s := by
  have v : SimpleOn vis (0 : F L) :=
    ⟨simple_zero, fun t => by rw [cut_zero]; split <;> assumption⟩
  have he : d.charge 0 1 = d := by
    cases d
    simp [charge, plus]
  have ht : Tendsto (fun t => t) (𝓝[<] (1:ℝ)) (𝓝 1) := nhdsWithin_le_nhds
  have hr := (ht.const_add 1).mul_const d.s
  have hl := ((ht.mul_const c).add_const (h.fd H)).sub
    ((tendsto_const_nhds (x := size H ^ 2)).div (ht.const_mul (4 * β)) (by positivity))
  simpa [one_add_one_eq_two] using le_of_tendsto_of_tendsto hl hr (by
    filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ) < 1 from zero_lt_one)] with t ht
    simpa [he, hd.fd_zero, size] using q.cost hd hd.finReg_zero v g ht.1 ht.2)

private lemma bound_energy (hd : d.EFin) (hh : h.EBase) :
    h.energy ≤ (((2 * d.s - c) / (2 * β) : ℝ) : EReal) := by
  have hb' : 0 < 2 * β := by positivity
  refine energy_le_coe_iff.mpr (fun H g => (le_div_iff₀' hb').mpr ?_)
  have hz := q.cost_zero hb vbot vtop hd (g.dil (2 * β))
  rw [hh.fd_dil hb'.le, smul_eq_mul, size_dil hb'.le,
    show (2 * β * size H)^2 / (4 * β) = β * size H ^ 2 by field_simp; ring] at hz
  rw [obj]
  linarith only [hz]

lemma eFin (hd : d.EFin) (hh : h.EBase) : h.EFin :=
  ⟨hh, small_of_le (q.bound_energy hb vbot vtop hd hh)⟩

lemma s_le (hd : d.EFin) (hh : h.EBase) :
    c + 2 * β * h.s ≤ 2 * d.s := by
  have he := q.bound_energy hb vbot vtop hd hh
  have hk := q.eFin hb vbot vtop hd hh
  rw [← hk.coe_s, EReal.coe_le_coe_iff] at he
  exact le_sub_iff_add_le'.mp ((le_div_iff₀' (by positivity)).mp he)

lemma energy_le (hd : d.EBase) (hh : h.EBase) :
    c + 2 * β * h.energy ≤ 2 * d.energy := by
  by_cases hs : d.energy = ⊤
  · rw [hs, EReal.mul_top_of_pos (by norm_num)]
    exact le_top
  have hd' : d.EFin := ⟨hd, hs⟩
  have hk := q.eFin hb vbot vtop hd' hh
  have he := EReal.coe_le_coe_iff.mpr (q.s_le hb vbot vtop hd' hh)
  simpa [EReal.coe_mul, hk.coe_s, hd'.coe_s, ← one_add_one_eq_two] using he

end Compare

section Limit

variable {ι : Type*} {M : ι → Type*} [∀ i, RankLat (M i)]
    {D K : ∀ i, Deg (M i) ℝ} {V : ∀ i, Set (M i)} {C : ι → ℝ}
    {l : Filter ι} [l.NeBot]

lemma compare_limit
    (R : (∀ i, F (M i)) → F L → Prop)
    (zero : R 0 0)
    (lim : ∀ {xs ys x y}, R xs x → R ys y →
      Tendsto (fun i => dist (xs i) (ys i)) l (𝓝 (dist x y)))
    (recA : ∀ x, d.FinReg x → ∃ xs, R xs x ∧ (∀ᶠ i in l, (D i).FinReg (xs i)) ∧
      Tendsto (fun i => (D i).fd (xs i)) l (𝓝 (d.fd x)) ∧
      Tendsto (fun i => ((D i).charge (xs i) 1).s) l (𝓝 (d.charge x 1).s))
    (recT : ∀ x, SimpleOn vis x → ∃ xs, R xs x ∧ ∀ᶠ i in l, SimpleOn (V i) (xs i))
    (recH : ∀ x, h.FinReg x → ∃ xs, R xs x ∧ (∀ᶠ i in l, (K i).FinReg (xs i)) ∧
      Tendsto (fun i => (K i).fd (xs i)) l (𝓝 (h.fd x)))
    (lc : Tendsto C l (𝓝 c))
    (hd : d.EFin) (hD : ∀ᶠ i in l, (D i).EFin)
    (q : ∀ᶠ i in l, (D i).Compare (K i) (V i) β (C i)) :
    d.Compare h vis β c := by
  refine (compare_iff hd).mpr ?_
  intro A T H hA hT hH t ht ht'
  obtain ⟨a,ra,ea,da,sa⟩ := recA A hA
  obtain ⟨s,rs,es⟩ := recT T hT
  obtain ⟨g,rg,eg,dg⟩ := recH H hH
  have hl := (((((da.const_mul t).add (lc.const_mul t)).add dg).sub
    (((lim rg rs).pow 2).div_const (4*β*t))).sub
    (((lim ra rs).pow 2).div_const (2*(1-t))))
  have hr := (sa.sub (((lim ra zero).pow 2).div_const 2)).const_mul (1+t)
  refine le_of_tendsto_of_tendsto hl hr ?_
  filter_upwards [q,hD,ea,es,eg] with i qi fin ha hs hg
  exact qi.cost fin ha hs hg ht ht'

end Limit
end OAI.NumberTheory.BSD.RADCOM.Deg
