module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Primary.Adapt.Orders
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Primary.Adapt.Temper
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pencil.Lens.Pack


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Primary.Adapt

open Matrix Filter Real Grid Pencil Lens PowerSeries
open scoped Classical

variable {P : Pencil} {d : ℕ} {e : P.Lens}

def extract (a : e.View) (d : ℕ) : Square P d :=
  of fun i m ↦ coeff (rung a.x.val i) (a.series d (P.uMon m.1))

lemma extract_read (a : e.View) (i) (c : Row P d) :
    (extract a d *ᵥ c) i = coeff (rung a.x.val i) (a.series d (assemble P d c)) := by
  rw [assemble_eq_sum,map_sum,map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul,map_smul,smul_eq_mul,mul_comm]; rfl

lemma extract_flag (a : e.View) (d) : Flag a.x.val (extract a d) := by
  refine ⟨fun r c ↦ ?_⟩
  simp only [extract_read]
  constructor
  · intro h i hi
    exact coeff_of_lt_order _ (by rw [a.order]; exact (Nat.cast_lt.mpr hi).trans_le h)
  · intro h
    by_contra hv
    have hc : c ≠ 0 := fun e ↦ hv (by simp [van_iff,e])
    obtain ⟨j,hj,he⟩ := has_hit (x := a.x.val) hc
    obtain ⟨i,rfl⟩ := (mem_hits.mp hj).exists_rung
    rw [van,he,Nat.cast_le,not_le] at hv
    exact (order_eq_nat.mp ((a.order ..).trans he)).1 (h i hv)

/-- Field required by the coordinates of the very ample image. -/
def home (x : P.Point) : IntermediateField ℚ Qbar :=
  IntermediateField.adjoin ℚ (Set.range fun ij : P.Ray × P.Ray ↦
    P.embeddingVec x ij.1 / P.embeddingVec x ij.2)

lemma home_le {x : P.Point} {L : Level} (h : P.Based x L) :
    home x ≤ L.toIntermediateField :=
  IntermediateField.adjoin_le_iff.mpr (Set.range_subset_iff.mpr
    (fun _ ↦ div_mem (h.embeddingVec _) (h.embeddingVec _)))

lemma coord_home (x : P.Point) (v : AbsPlace) (i) : P.coord v x i ∈ home x := by
  obtain ⟨j,hj⟩ := P.coord_one v x
  apply IntermediateField.subset_adjoin
  refine ⟨(i,j),?_⟩
  dsimp
  rw [P.embedding_coord v,P.embedding_coord v,hj,mul_one]
  exact mul_div_cancel_left₀ _ (pow_ne_zero _ (P.normalizer_ne v x))

private def Prepared (x : P.Point) (K : IntermediateField ℚ Qbar) (q : Pole) :=
  ∀ v : AbsPlace, ∃ (e : P.Lens) (a : e.View),
    a.x.val = x ∧ e.Normal a.x v ∧ a.Valid v (q (.inl v)) K


private lemma prepare_prices (full : P.IsFull) :
    ∃ (q : Pole), q.IsPin ∧ 0 ≤ q.width ∧ ∃ E : Level,
      ∀ x : P.Point, ∀ K ≥ E.toIntermediateField ⊔ home x, Prepared x K q := by
  let g := fun e : P.Lens ↦ (guide e full).some
  obtain ⟨q,nq,h⟩ := sharp g
  obtain ⟨E,hE⟩ := h.exists
  refine ⟨q.pin,q.isPin_pin,Pole.width_nonneg (Pole.pin_nonneg nq),E,
    fun x K hk v ↦ ?_⟩
  obtain ⟨e,hx,norm⟩ := exists_normal v x
  obtain ⟨i,hi⟩ := (g e).pick ⟨x,hx⟩ v
  let a : e.View := ⟨⟨x,hx⟩,i,(g e).regular full hi.1⟩
  refine ⟨e,a,rfl,norm,hE K (le_sup_left.trans hk) e a v (fun j ↦ ?_) norm hi⟩
  rw [(show e.Normal a.x v from norm).c_eq]
  exact hk ((show home x ≤ _ from le_sup_right) (coord_home x v j))

open Pole (H isPin_H)

private def localCost (d j : ℕ) (q : Pole) (δ : ℝ) :=
  q + (j:ℝ) • (q - log δ • H) + (d:ℝ) • (δ • H)

private def fiber (x : P.Point) (d j : ℕ) :=
  (d:ℝ) • P.baseGrow x + (j:ℝ) • P.beta x


def logRank (P : Pencil) (d : ℕ) := log (Fintype.card (P.HMon d))

variable {x : P.Point} {q : Pole} {K : IntermediateField ℚ Qbar} {δ : ℝ}

private lemma intrinsic (hp : Prepared x K q) (hδ : δ ∈ Set.Ioc (0:ℝ) 1)
    (v : AbsPlace) (i : P.HMon d) (c : Row P d)
    (b : ∀ m, v.abs (c m) ≤ 1) (hc : van x (rung x i) c) :
    let j := rung x i
    v.abs (P.uJet x j (assemble P d c)) ≤
      exp ((fiber x d j + (localCost d j q δ + logRank P d • H)) (.inl v)) := by
  obtain ⟨e,a,rfl,h,ha⟩ := hp v
  intro j
  rw [a.lead d _ j hc,map_mul,Pole.add_apply,exp_add]
  refine mul_le_mul ?_ ?_ (v.abs.nonneg _) (exp_nonneg _)
  · rw [View.factor,map_mul,map_pow,map_pow,fiber,Pole.add_apply,Pole.smul_apply,Pole.smul_apply,
      P.baseGrow_inl,← h,exp_add,exp_nat_mul,exp_nat_mul,exp_log (v.abs.pos (e.ne_scale _))]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (v.abs.nonneg _) (h.deriv_le _) _) (pow_nonneg (v.abs.nonneg _) _)
  have bound (m) :
      v.abs (extract a d i m * c m) ≤ exp (localCost d j q δ (.inl v)) := by
    rw [map_mul]
    refine (mul_le_of_le_one_right (v.abs.nonneg _) (b m)).trans ?_
    simpa [extract,localCost,j,add_assoc] using (ha δ hδ d j m).2

  rw [← extract_read]
  rw [Pole.add_apply,Pole.smul_apply,Pole.H_inl]
  split
  · have : Nonempty (P.HMon d) := ⟨i⟩
    rw [mul_one, exp_add, logRank, exp_log (by positivity), mul_comm,
      ← Finset.card_univ, ← nsmul_eq_mul, ← Finset.sum_const]
    exact (v.abs.sum_le ..).trans (Finset.sum_le_sum fun m _ ↦ bound m)
  · rw [mul_zero,add_zero]
    exact AbsPlace.abs_sum_le_of_not_isArch ‹_› (exp_nonneg _) fun m _ ↦ bound m

/-- Principal part of the upper bound for jet rows through order t. -/
def principal (x : P.Point) (C : ℝ) (d : ℕ) (t δ : ℝ) :=
  (d:ℝ) * P.deg * P.ht x + t * ((P.omegaHt x)⁺ + C - log δ) + (d:ℝ) * δ

private lemma fee (a : e.View) (pin : q.IsPin) (nq : 0 ≤ q.width)
    (hp : Prepared a.x.val K q) (hδ : δ ∈ Set.Ioc (0:ℝ) 1)
    (i : P.HMon d) {t : ℝ} (hi : rung a.x.val i ≤ t) :
    rowFee (extract a d) (rung a.x.val) i
      (principal a.x.val q.width d t δ + logRank P d + q.width) := by
  let x := a.x.val
  let j := rung x i
  refine ⟨fiber x d j + (localCost d j q δ + logRank P d • H) - Pole.growth (a.factor d j),
    ?_,?_,fun v c b hc ↦ ?_⟩
  · have f : (fiber x d j).IsPin :=
      ((P.baseGrow_pin x).smul _).add ((P.pin_beta x).smul _)
    have g : (localCost d j q δ).IsPin :=
      (pin.add ((pin.sub (isPin_H.smul _)).smul _)).add ((isPin_H.smul _).smul _)
    exact (f.add (g.add (isPin_H.smul _))).sub (Pole.isPin_growth _)
  · have u : (j:ℝ) * (P.omegaHt x + q.width - log δ) ≤
        t * ((P.omegaHt x)⁺ + q.width - log δ) := by
      have : 0 ≤ (P.omegaHt x)⁺ + q.width - log δ :=
        sub_nonneg.mpr ((log_nonpos hδ.1.le hδ.2).trans (add_nonneg (posPart_nonneg _) nq))

      refine (mul_le_mul_of_nonneg_left
        (sub_le_sub_right (add_le_add (le_posPart _) le_rfl) _) (Nat.cast_nonneg _)).trans
          (mul_le_mul_of_nonneg_right hi this)
    simp [fiber,localCost,principal,P.baseGrow_width]
    rw [← omegaHt]
    linarith
  · have vc := ((extract_flag a d).ker ..).mpr hc
    rw [Pole.sub_apply, Pole.growth_inl, exp_sub,
      exp_log (v.abs.pos (a.factor_ne d j)), le_div_iff₀' (v.abs.pos (a.factor_ne d j)),
      extract_read, ← map_mul, ← a.lead d _ _ vc]
    exact intrinsic hp hδ v i c b vc


/-- Full finite-scale conclusion: every prefix, with denominator. Size
in archimedean sup norm, charging against the cotangent height. -/
structure Engraved (x : P.Point) (C : ℝ) {F : Shire} (S : Finset (FPlace F))
    (D : ℕ) (R : ℝ) (J : Square P d) : Prop extends Robust S D J, Flag x J where
  price (i m : P.HMon d) (v : AbsPlace) (hv : v.IsArch)
      (t : ℝ) (hi : rung x i ≤ t) (δ : ℝ) (hδ : δ ∈ Set.Ioc (0:ℝ) 1) :
      v.abs (J i m) ≤ exp (principal x C d t δ + 2 * logRank P d + R)

structure Etalon (P : Pencil) (E : Level) (C : ℝ) : Prop where
  nonneg : 0 ≤ C
  engrave (F : Shire) (S : Finset (FPlace F)) :
    ∃ (D : ℕ) (R : ℝ), 0 < D ∧ ∀ x : P.Point,
      E.toIntermediateField ⊔ home x ≤ F.K →
      ∀ d, ∃ J : Square P d, Engraved x C S D R J


theorem prices (full : P.IsFull) : ∃ E C, Etalon P E C := by
  obtain ⟨q,pin,nq,E,hp⟩ := prepare_prices full
  refine ⟨E,q.width,nq,fun F S ↦ ?_⟩
  obtain ⟨D,pos,R,burn⟩ := temper S
  refine ⟨D,q.width + R,pos,fun x hk d ↦ ?_⟩
  specialize hp x F.K hk
  obtain ⟨e,a,rfl,_,ha⟩ := hp Classical.ofNonempty
  have base : Defined F.K (extract a d) :=
    fun _ m ↦ (ha 1 ⟨zero_lt_one,le_rfl⟩ d _ m).1
  obtain ⟨J,hJ⟩ := burn _ _ base (extract_flag a d).ne (rung_injective a.x.val)
  refine ⟨J,hJ.toRobust,?_,?_⟩
  · obtain ⟨U,hU,rfl⟩ := hJ.lower
    exact (extract_flag a d).change hU hJ.ne
  · intro i m v hv t hi δ hδ
    have p := hJ.bound i m _ (fun j le ↦ fee a pin nq hp hδ j ((Nat.cast_le.mpr le).trans hi)) v hv
    exact p.trans (le_of_eq (by unfold logRank; ring_nf))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Primary.Adapt
