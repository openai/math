module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Shift
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SecLevel

/-!
# Taylor expansion at a tuple of points
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Sec

open PowerSeries

variable {ι : Type} [Fintype ι] {P : ι → Pencil} (x : ∀ i, (P i).Point)

def tay (α : ι → ℕ) : Sec P →ₗ[Qbar] Qbar :=
  eval P (fun i m ↦ PowerSeries.coeff (α i) ((P i).term (x i) m))

lemma tay_mon (α m) :
    tay x α (ofMon P m) = ∏ i, PowerSeries.coeff (α i) ((P i).term (x i) (m i)) :=
  eval_ofMon ..

lemma AtLevel.tay {F : Level} {s : Sec P} (hs : s.AtLevel F)
    (hx : ∀ i, (P i).GoodPoint (x i) F) (α) :
    tay x α s ∈ F.toIntermediateField := by
  rw [Sec.tay,eval_apply]
  exact sum_mem fun _ _ ↦ mul_mem (hs _) (prod_mem fun i _ ↦ (hx i).term _ _)

lemma tay_tensor (α v) :
    tay x α (tensor P v) =
    ∏ i, PowerSeries.coeff (α i) ((P i).expansion (x i) (v i)) := by
  rw [tay,eval_tensor]
  simp [PencilData.expansion,Finsupp.linearCombination_apply,Finsupp.sum]

/-- Taylor convolution index pairs. -/
def cuts (α : ι → ℕ) : Finset ((ι → ℕ) × (ι → ℕ)) := by
  classical
  exact (Fintype.piFinset (fun i ↦ Finset.antidiagonal (α i))).map
    ⟨fun f ↦ (fun i ↦ (f i).1,fun i ↦ (f i).2),by
      intro f g h
      exact funext fun i ↦ Prod.ext (congrArg (fun p ↦ p.1 i) h) (congrArg (fun p ↦ p.2 i) h)⟩

lemma mem_cuts {α : ι → ℕ} {p} : p ∈ cuts α ↔ p.1+p.2 = α := by
  classical
  rw [cuts,Finset.mem_map]
  constructor
  · rintro ⟨_,h,rfl⟩
    exact funext fun i ↦ Finset.mem_antidiagonal.mp (Fintype.mem_piFinset.mp h i)
  · rintro rfl
    exact ⟨fun i ↦ (p.1 i,p.2 i),by simp,rfl⟩

lemma tay_mul (α) (s t : Sec P) :
    tay x α (s*t) = ∑ p ∈ cuts α, tay x p.1 s * tay x p.2 t := by
  classical
  induction s using induction_on with
  | zero => simp
  | add _ _ h h' => simp_rw [add_mul,map_add,h,h',add_mul,Finset.sum_add_distrib]
  | smul _ _ h => rw [smul_mul_assoc,map_smul,h,Finset.smul_sum]; simp [mul_assoc]
  | mon m =>
    induction t using induction_on with
    | zero => simp
    | add _ _ h h' => simp_rw [mul_add,map_add,h,h',mul_add,Finset.sum_add_distrib]
    | smul _ _ h => simp_rw [mul_smul_comm,map_smul,h,Finset.smul_sum,mul_smul_comm]
    | mon n =>
      rw [ofMon_mul_ofMon,tay_tensor]
      simp_rw [Pencil.expansion_times,PowerSeries.coeff_mul]
      rw [Finset.prod_univ_sum,cuts,Finset.sum_map]
      refine Finset.sum_congr rfl fun _ _ ↦ ?_
      rw [tay_mon,tay_mon,Finset.prod_mul_distrib]
      rfl

lemma tay_jet [DecidableEq ι] {i} {α} (h : α i = 0) (r s) :
    tay x α (PowerSeries.coeff r (jet P i (x i) s)) =
    tay x (Function.update α i r) s := by
  induction s using induction_on with
  | zero => simp
  | add _ _ h h' => simp [h,h']
  | smul _ _ h => simp [h]
  | mon m =>
    rw [coeff_jet_ofMon,single_eq_smul,map_smul,tay_mon,tay_mon]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),h,MMon.put_apply_self,
      Pencil.term_mOne,PowerSeries.coeff_one,_root_.ite_eq_left rfl,one_mul,smul_eq_mul,
      Function.update_self]
    congr 1
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    simp [(Finset.mem_erase.mp hj).1]

lemma order_le_of_tay {α s} (h : tay x α s ≠ 0) (i) :
    s.order i (x i) ≤ α i := by
  classical
  by_contra! high
  rw [← order_jet] at high
  have e := tay_jet x (Function.update_self i 0 α) (α i) s
  simp [PowerSeries.coeff_of_lt_order _ high,Ne.symm h] at e

lemma Pure.tay_exists {d} {s : Sec P} (hs : s.Pure d) (hne : s ≠ 0) :
    ∃ α, tay x α s ≠ 0 := by
  classical
  suffices ∀ (T : Finset ι) {d} {s : Sec P}, s.Pure d → s ≠ 0 → (∀ i ∉ T, d i = 0) →
      ∃ α, tay x α s ≠ 0 ∧ ∀ i ∉ T, α i = 0 from
    (this Finset.univ hs hne (by simp)).imp fun _ h ↦ h.1
  intro T
  induction T using Finset.induction with
  | empty =>
    intro d s hs hne deg
    obtain rfl : d = 0 := funext fun i ↦ deg i (by simp)
    obtain ⟨m,hm⟩ := exists_coeff_ne_zero hne
    obtain rfl : m = MMon.one P := (MMon.weight_eq_zero ..).mp (hs m hm)
    refine ⟨0,?_,by simp⟩
    rw [tay, eval_apply,Finset.sum_eq_single_of_mem _ ((s.mem_support _).mpr hm)]
    · simp [hm]
    · exact fun b hb ne ↦ (ne ((MMon.weight_eq_zero ..).mp
        (hs b ((s.mem_support b).mp hb)))).elim
  | @insert i T hi ih =>
    intro d s hs hne deg
    have lim := hs.order_le hne i (x i)
    rw [← order_jet] at lim
    obtain ⟨α,h,ha⟩ := ih (hs.coeff_jet i (x i) _) (PowerSeries.coeff_order
      (by intro eq; rw [eq,PowerSeries.order_zero] at lim; exact lim.not_gt (WithTop.coe_lt_top _))) (by
        intro j hj
        rcases eq_or_ne j i with rfl|ne
        · simp
        · rw [Function.update_of_ne ne,deg j (by simp [ne,hj])])
    rw [tay_jet x (ha i hi)] at h
    refine ⟨_,h,fun j hj ↦ ?_⟩
    simp only [Finset.mem_insert,not_or] at hj
    rw [Function.update_of_ne hj.1,ha j hj.2]

variable [LinearOrder ι]

structure Leads (α : ι → ℕ) (s : Sec P) : Prop where
  nonzero : tay x α s ≠ 0
  least {β} : tay x β s ≠ 0 → toLex α ≤ toLex β

lemma Pure.leads {s : Sec P} {d} (hs : s.Pure d) (hne : s ≠ 0) :
    ∃ α, Leads x α s := by
  have : WellQuasiOrderedLE (Lex (ι → ℕ)) := ⟨fun f ↦ by
    obtain ⟨i,j,lt,le⟩ := wellQuasiOrdered_le (fun i ↦ ofLex (f i))
    exact ⟨i,j,lt,Pi.toLex_monotone le⟩⟩
  obtain ⟨α,h⟩ := hs.tay_exists x hne
  obtain ⟨β,hb,min⟩ := wellFounded_lt.has_min {β | tay x (ofLex β) s ≠ 0} ⟨toLex α,h⟩
  exact ⟨_,hb,fun {γ} hc ↦ le_of_not_gt (min (toLex γ) hc)⟩

variable {x} {α β : ι → ℕ} {s t : Sec P}

lemma Leads.coeff_mul (h : Leads x α s) (g : Leads x β t) :
    tay x (α+β) (s*t) = tay x α s * tay x β t := by
  rw [tay_mul,Finset.sum_eq_single_of_mem (α,β) (mem_cuts.mpr rfl)]
  rintro ⟨i,j⟩ hp ne
  have e : toLex i + toLex j = toLex α + toLex β := congrArg toLex (mem_cuts.mp hp)
  by_contra nz
  obtain ⟨ni,nj⟩ := mul_ne_zero_iff.mp nz
  rcases (h.least ni).eq_or_lt with eq|lt
  · obtain rfl : α = i := toLex.injective eq
    exact ne (Prod.ext rfl (toLex.injective (add_left_cancel e)))
  · exact (add_lt_add_of_lt_of_le lt (g.least nj)).ne' e

lemma Leads.mul (h : Leads x α s) (g : Leads x β t) : Leads x (α+β) (s*t) where
  nonzero := by rw [h.coeff_mul g]; exact mul_ne_zero h.nonzero g.nonzero
  least {γ} nz := by
    rw [tay_mul] at nz
    obtain ⟨p,hp,h'⟩ := Finset.exists_ne_zero_of_sum_ne_zero nz
    obtain ⟨ni,nj⟩ := mul_ne_zero_iff.mp h'
    rw [← mem_cuts.mp hp]
    exact add_le_add (h.least ni) (g.least nj)

lemma Leads.smul (h : Leads x α s) {a : Qbar} (ha : a ≠ 0) : Leads x α (a • s) where
  nonzero := by simpa [ha] using h.nonzero
  least nz := h.least (by simpa [ha] using nz)

lemma leads_mon (m : MMon P) (ho : ∀ i, (ofMon P m).order i (x i) = α i) :
    Leads x α (ofMon P m) where
  least nz := Pi.toLex_monotone fun i ↦ by simpa [ho] using order_le_of_tay x nz i
  nonzero := by
    simp_rw [order_ofMon] at ho
    rw [tay_mon]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ (PowerSeries.order_eq_nat.mp (ho i)).1

omit [LinearOrder ι] in
lemma tay_one (x : ∀ i, (P i).Point) : tay x 0 1 = 1 := by
  simp [one_def,tay_mon]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Sec
