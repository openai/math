module
public import OAI.NumberTheory.BSD.C04.Additivity.Guarantee
import OAI.NumberTheory.BSD.C04.Additivity.Pass
import OAI.NumberTheory.BSD.C04.Additivity.Pencil
import OAI.NumberTheory.BSD.C04.Cells.Basic
import OAI.NumberTheory.BSD.C04.E.JetAlg
import OAI.NumberTheory.BSD.C02.Tape.Price
import OAI.NumberTheory.ShaFiniteness.Green.Defined

noncomputable section
namespace OAI.NumberTheory.BSD.C04.Additivity

open C02 Capacity Filter HeckeWeil.AR RankCircuits RankCircuits.EC

open Matrix Real

private lemma transport {N k : ℕ} (h : k ≤ N) (J : Matrix (Fin N) (Fin N) ℂ)
    (Z : Matrix (Fin N) (Fin k) ℂ) (t : ℂ) :
    let A := J.submatrix (Fin.castLE h) id
    A * Z = t • (1 : Matrix _ _ ℂ) →
    ∃ T : Matrix (Fin N) (Fin N) ℂ,
      J * (Z*A) = T * J ∧
      (∀ i j, T i j ≠ 0 → j.val < k) ∧
      (∀ i j, i.val < k → T i j = if i=j then t else 0) := by
  intro A eq
  let B := (1 : Matrix (Fin N) (Fin N) ℂ).submatrix (Fin.castLE h) id
  refine ⟨J * (Z*B), ?_, ?_, ?_⟩
  · have : B*J = A := by
      ext i j
      exact congrFun₂ (one_mul J) (Fin.castLE h i) j
    rw [Matrix.mul_assoc, Matrix.mul_assoc, this]
  · intro i j ne
    by_contra hn
    apply ne
    rw [← Matrix.mul_assoc, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun d _ => mul_eq_zero_of_right _ ?_
    exact Matrix.one_apply_ne' (fun eq => hn ((show j = _ from eq) ▸ d.isLt))
  · suffices ∀ i j, (A * (Z*B)) i j = if Fin.castLE h i = j then t else 0 from
      fun i j hi => this ⟨i.val,hi⟩ j
    simp [← Matrix.mul_assoc, eq, B, Matrix.one_apply]

section Ax

variable {α : Type} [Fintype α] {a : α → ℝ}
    {s : Scale} {X : Coord s} (l : Layout X a) (n : ℕ+) (d : α)

private abbrev Mat := Matrix (Fin (l.d n d)) (Fin (l.d n d)) ℂ

open Classical in
private def liftM (A : Mat l n d) :=
  l.prod n (Function.update (fun _ => 1) d A)

open Classical in
private lemma liftM_apply (A : Mat l n d) (i j : X n) :
    liftM l n d A i j =
      if (l.idx n i).1 = (l.idx n j).1 ∧
          (∀ e, e ≠ d → (l.idx n i).2 e = (l.idx n j).2 e)
      then A ((l.idx n i).2 d) ((l.idx n j).2 d) else 0 := by
  rw [liftM, l.prod_apply, ← Finset.mul_prod_erase _ _ (Finset.mem_univ d),
    Function.update_self]
  rw [Finset.prod_congr rfl (g := fun e => if (l.idx n i).2 e = (l.idx n j).2 e then (1 : ℂ) else 0)
    (fun e he => by rw [Function.update_of_ne (Finset.mem_erase.mp he).1, Matrix.one_apply])]
  simp [Finset.prod_ite_zero, ← ite_and]

private lemma liftM_transport (A T : Mat l n d) (J : ∀ e, Mat l n e)
    (e : J d * A = T * J d) :
    l.prod n J * liftM l n d A = liftM l n d T * l.prod n J := by
  rw [liftM, liftM, l.prod_mul_prod, l.prod_mul_prod]
  refine congrArg _ (funext fun b => ?_)
  obtain rfl|ne := eq_or_ne b d
  · simpa only [Function.update_self] using e
  · simp [ne]

open Classical in
private def Split (J : Tbl X X ℂ) (S : LowerSet (Age α))
    (t : ℂ) (M : Matrix (X n) (X n) ℂ) : Prop :=
  ∀ D u x,
    (l.ann J S u n x → l.ann J (S ⊔ D) u n (M *ᵥ x)) ∧
    (l.ann J D u n x → l.ann J (S ⊔ D) u n ((Matrix.diagonal (fun _ => t) - M) *ᵥ x))

private lemma liftM_split (J : Tbl X X ℂ) (A T : Mat l n d)
    (h : J n * liftM l n d A = liftM l n d T * J n)
    {S : LowerSet (Age α)} {k : ℕ} {t : ℂ}
    (hs : ∀ u i, (u, l.y n i) ∈ S ↔ ((l.idx n i).2 d).val < k)
    (pre : ∀ i j, T i j ≠ 0 → j.val < k)
    (scalar : ∀ i j, i.val < k → T i j = if i=j then t else 0) :
    Split l n J S t (liftM l n d A) := by
  classical
  intro D u x
  constructor
  · intro hx i _
    rw [mulVec_mulVec, h, ← mulVec_mulVec]
    refine Finset.sum_eq_zero fun j _ => mul_eq_zero.mpr (or_iff_not_imp_left.mpr fun ne => ?_)
    dsimp only at ne
    rw [liftM_apply] at ne
    split at ne
    · exact hx j ((hs _ _).mpr (pre _ _ ne))
    · contradiction
  · intro hx i hi
    have commute : J n * diagonal (fun _ => t) = diagonal (fun _ => t) * J n := by
      ext; rw [mul_diagonal, diagonal_mul, mul_comm]
    rw [mulVec_mulVec, Matrix.mul_sub, h, commute, ← Matrix.sub_mul, ← mulVec_mulVec]
    refine Finset.sum_eq_zero fun j _ => mul_eq_zero.mpr ?_
    dsimp only
    rw [Matrix.sub_apply, sub_eq_zero, liftM_apply, diagonal_apply]
    obtain (lt | ge) := lt_or_ge ((l.idx n i).2 d).val k
    · left
      rw [scalar _ _ lt, ← ite_and]
      refine if_congr ⟨by rintro rfl; simp, ?_⟩ rfl rfl
      rintro ⟨⟨eq,same⟩,e⟩
      exact (l.idx n).injective (Prod.ext eq (funext fun b => by
        obtain rfl|ne := eq_or_ne b d
        · exact e
        · exact same b ne))
    have hi' : (u, l.y n i) ∈ D := Or.resolve_left hi (mt (hs _ _).mp ge.not_gt)
    obtain rfl|ne := eq_or_ne i j
    · exact .inr (hx _ hi')
    rw [ite_eq_right ne]
    split
    next same =>
      refine or_iff_not_imp_left.mpr fun hn => hx j (D.lower ?_ hi')
      refine ⟨le_rfl, fun b => l.y_le_y ?_⟩
      obtain rfl|ne' := eq_or_ne b d
      · exact Fin.le_def.mpr ((pre _ _ (Ne.symm hn)).le.trans ge)
      · exact (same.2 b ne').ge
    exact .inl rfl

end Ax

private lemma trunc {q : ℝ} (hq : q ∈ Set.Ioo 0 1) :
    ∃ R : ℕ, ∀ᶠ N : ℕ in atTop,
      let k := ⌈q * N - 1/2⌉₊
      k < N ∧ 2*k ≤ R*(N-k) := by
  have hp := sub_pos.mpr hq.2
  obtain ⟨R,hR⟩ := exists_nat_gt (4/(1-q))
  refine ⟨R, ?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (2/(1-q)))] with N hN
  intro k
  have hk : (k:ℝ) < q * N + 1 := lt_of_le_of_lt
    (Nat.cast_le.mpr (Nat.ceil_mono (sub_le_self _ (by positivity))))
    (Nat.ceil_lt_add_one (mul_nonneg hq.1.le (Nat.cast_nonneg _)))
  rw [div_le_iff₀ hp] at hN
  have lt : (k:ℝ) < N := by linarith
  refine ⟨Nat.cast_lt.mp lt, ?_⟩
  apply (Nat.cast_le (α := ℝ)).mp
  push_cast [Nat.cast_lt.mp lt |>.le]
  have gap : (1-q)*N ≤ 2*((N:ℝ)-k) := by linarith
  linarith [mul_le_mul_of_nonneg_left gap (Nat.cast_nonneg R),
    mul_le_mul_of_nonneg_right ((div_lt_iff₀ hp).mp hR).le (Nat.cast_nonneg N)]

open Topology

private lemma small_integral {K : NF} {S : ℝ} {x : ℂ} (h : Pencil.Small K.field S x) :
    IsIntegral ℤ x := by
  let y : K := ⟨x,h.mem⟩
  suffices hy : IsIntegral ℤ y from hy.map K.field.val
  refine integral_of_fin fun p σ => ?_
  let v : K.Pl := ⟨p,σ⟩
  change ‖v.2 y‖ ≤ 1
  rw [← v.lift_coe]
  exact h.fin _

private lemma price {s : Scale} {X : Coord s} {K : NF} {t : ℝ} (ht : 0 ≤ t) (p : Nat.Primes)
    {S : ℕ+ → ℝ} (lim : Tendsto (fun n => S n / n) divF (𝓝 t))
    {A : Tbl X X ℂ}
    (h : ∀ᶠ n in divF, ∀ i j,
      Pencil.Small K.field ((Modulus.radix p t).val n + exp (S n)) (A n i j)) :
    A.Price K t := by
  refine ⟨⟨h.mono (fun n hn i j => (hn i j).mem), h.mono (fun n hn i j => small_integral (hn i j))⟩,
    ht, fun ε hε => ?_⟩
  have he := half_pos hε
  filter_upwards [h, (Modulus.radix p t).eventually_upper he,
    lim.eventually (ge_mem_nhds (lt_add_of_pos_right _ he)), eventually_const_exp 2 he]
    with n hn hr hs h2 i j σ
  rw [Modulus.radix_w, max_eq_left ht] at hr
  apply ((hn i j).arch σ).trans
  apply (add_le_add hr (exp_le_exp.mpr ((div_le_iff₀ (by positivity)).mp hs))).trans
  rw [← two_mul]
  apply (mul_le_mul_of_nonneg_right h2 (exp_pos _).le).trans
  rw [← exp_add, exp_le_exp]
  exact le_of_eq (by ring)

section Jets
variable [AG.UnaryBasisAPI] [AG.JetMatAPI]

private lemma stepExists {E : Geo} {α : Type} [Fintype α] {a : α → ℝ} {P : α → Pt} {F : NF}
    (ha : ∀ i, 0 < a i) (hP : ∀ i, P i ∈ ShaFiniteness.Defined E F.field)
    (p₀ : Nat.Primes) (z : Probe α) :
    ∃ t : ℝ, 0 ≤ t ∧
      ∀ {s : Scale} {X : Coord s} (l : Layout X a) (p : Nat.Primes),
        ∃ M : Tbl X X ℂ, M.Price F t ∧
          ∀ᶠ n in divF, Split l n (l.jet E F P p₀) (splitSet a z)
            ((Modulus.radix p t).val n) (M n) := by
  classical
  let d := z.1
  obtain ⟨R,hR⟩ := trunc z.2.property
  obtain ⟨C,hC,proj⟩ := Pencil.projector (hP d) p₀ R
  let t := C * a d
  have ht : 0 ≤ t := mul_nonneg hC (ha d).le
  refine ⟨t, ht, ?_⟩
  intro s X l p
  let r := (Modulus.radix p t).val
  obtain ⟨v,hv,tr⟩ := eventually_iff_exists_mem.mp ((l.tendsto_d_atTop d).eventually hR)
  have ex (n) (hn : n ∈ v) :
      ∃ M : Matrix (X n) (X n) ℂ,
        (∀ i j, Pencil.Small F.field (r n + exp (C * l.d n d)) (M i j)) ∧
        Split l n (l.jet E F P p₀) (splitSet a z) (r n) M := by
    let J e := AG.jetMat E (l.d n e) F.field (P e) p₀
    obtain ⟨hk,bnd⟩ := tr n hn
    let A := AG.jetRows E _ F.field (P d) p₀ hk.le
    obtain ⟨Z,inv,sm⟩ := proj _ _ hk bnd (r n)
    refine ⟨liftM l n d (Z*A), fun i j => ?_, ?_⟩
    · rw [liftM_apply]
      split
      · exact sm _ _
      · exact ⟨F.field.zero_mem, by simp, fun g => by rw [map_zero,norm_zero]; positivity⟩
    obtain ⟨T,e,pre,scalar⟩ := transport hk.le (J d) Z _ inv
    refine liftM_split l n d _ _ T (liftM_transport l n d _ _ J e) ?_ pre scalar
    intro u i
    change l.y n i d < (z.2.val:ℝ) * a d ↔ _
    rw [Layout.y, Nat.lt_ceil, lt_sub_iff_add_lt, div_lt_iff₀ (Nat.cast_pos.mpr (l.pos_d n i d)),
      mul_comm _ (a d), mul_assoc, mul_lt_mul_iff_right₀ (ha d)]
  choose! M hM split using ex
  refine ⟨M, price ht p (S := fun n => C * l.d n d) ?_ (mem_of_superset hv hM), mem_of_superset hv split⟩
  simpa only [mul_div_assoc] using (l.tendsto d).const_mul C

private lemma jets (E : Geo) (α : Type) [Fintype α] (a : α → ℝ) (P : α → Pt) (F : NF)
    (ha : ∀ i, 0 < a i) (hP : ∀ i, P i ∈ ShaFiniteness.Defined E F.field) :
    ∃ (t : ℝ) (step : Probe α → ℝ),
      0 ≤ t ∧ (∀ z, 0 ≤ step z) ∧
      ∀ {s : Scale} {X : Coord s} (l : Layout X a), Works F l (l.jet E F P) t step := by
  classical
  choose step hs h using stepExists ha hP ⟨2,Nat.prime_two⟩
  refine ⟨max (jetShift E a P a) 0, step, le_max_right .., hs, fun l =>
    ⟨(l.jet_price hP _).mono (le_max_left ..), .of_forall (l.jet_mulVec_injective hP _), ?_⟩⟩
  intro z p D _
  obtain ⟨M,hM,h'⟩ := h z l p
  exact ⟨M,hM,h'.mono fun n hn u x => by
    rw [Pi.sub_apply,Tbl.radix_apply]
    exact hn D u x⟩

end Jets

private lemma floorExists (B : Box) : ∃ lo, FloorAt B lo := by
  let p := Hub.cellTwo
  let lo := max B.m (B.h * logp p)
  refine ⟨lo, le_max_left .., fun w hw => ?_⟩
  obtain ⟨d,hd⟩ := exists_gt (w * B.band.upper)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop d)]
    with n hn C s K H c hc X B' hb hh
  have act : B'.h * logp p ≤ lo :=
    (mul_le_mul_of_nonneg_right hh (logp_pos p).le).trans (le_max_right ..)
  let U := H.cell X w B' c
  have eq : len ((H.rad X w lo p).map U) = len U := by
    rw [H.cell_rad_aux X p B' hc hw, H.cell_len_active X hc act,
      H.cell_len_active X hc (act.trans hw)]
  refine H.le_reg_prime n ((Tbl.radix X ℂ p (w-lo)).write K w lo) U p hn ?_
  intro v hv
  rw [H.loss_of_bot _ U v d eq, ← hv, ← hb]
  rw [← hv] at act
  obtain ⟨k,he⟩ := (eventually_enough v.1 B' d).exists
  have hd' : (w-lo + B'.h * logp v.1) * B'.band.upper < d := by
    rw [hb]
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right ?_ B.band.upper_pos.le) hd
    exact (add_le_add le_rfl act).trans_eq (sub_add_cancel _ _)
  refine le_trans (le_of_eq ?_)
    (H.loss_here _ hw (act.trans hw) he hd' (H.send_slot_le_aux X w hc he))
  rw [Coord.mass, Coord.vol, Tint.card_colors, ← B'.m_mul_avg]
  ring

private theorem Works.mono {s : Scale} {X : Coord s} {F K : NF}
    {α : Type} {a : α → ℝ} {l : Layout X a} {J : Tbl X X ℂ} {t step}
    (g : Works F l J t step) (h : F ≤ K) :
    Works K l J t step where
  price := g.price.extend h
  inj := g.inj
  split z p D := (g.split z p D).imp fun _ q => ⟨q.1.extend h,q.2⟩

variable [Hub.VDownAPI] [Hub.DownAPI] [Hub.RepAPI] [Hub.CellAPI]

public theorem addProof [AG.UnaryBasisAPI] [AG.JetMatAPI] : AddAPI := by
  classical
  constructor
  intro E C hC
  choose lo hlo using floorExists
  choose! t step ht hs works using jets E
  choose! T hT using fun (α : Type) [Fintype α] (a : α → ℝ) (P : α → Pt) (F : NF) B ha hP =>
    costAdd F ha hC (hlo B) (ht α a P F ha hP) (hs α a P F ha hP)
  refine ⟨jetBound C E, jetBound_nonneg ..,
    fun {α} [_] a P => Function.extend NF.field (T α a P) 0, ?_⟩
  intro ι u _ k K s H X w V M hv α _ a l B c P hw hP
  constructor
  · intro x d hx hd D hD
    refine M.ht_le_of₁ ((M.r₁.tendsto_len _).mul_const _).wt ?_
    filter_upwards [M.exhausts c.F] with i hi
    rw [mul_assoc, WithTop.coe_mul]
    refine WT.mul_le (M.k_pos i).le ?_
    rw [(H i).ht_ca]
    exact (H i).vdown_cost (l i) hw hi (fun j => ShaFiniteness.Defined.mono hi (hP j))
      hC x d hx hd D hD
  · have ha := (l u.nonempty_of_neBot.some).pos
    have hj := (M.exhausts c.F).mono
      (fun i hi => (works α a P c.F ha hP (l i)).mono hi)
    have eq : M.r₁.down (fun i => (H i).vdown E (l i) w B c P) =
        M.r₁.down (fun i => (H i).down (l i) w B c ((l i).jet E c.F P)) := by
      refine M.r₁.down_congr ?_
      filter_upwards [M.exhausts c.F, hj] with i hi ji
      ext D : 2
      exact ((H i).vdown_repr' (l i) hw hi (fun j => ShaFiniteness.Defined.mono hi (hP j)) hP _ D).eq
        ((H i).down_repr (l i) hw hi ji.inj ⟨_,ji.price⟩ D)
    have e : Function.Injective NF.field := fun _ _ h => NF.ext h
    dsimp only
    rw [eq, e.extend_apply]
    exact hT α a P c.F B ha hP M l _ hj hv rfl

end OAI.NumberTheory.BSD.C04.Additivity
