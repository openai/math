module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Homogeneous.Section
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Canvas.Level
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Canvas.Frame

/-!
# Redeeming certificates in the factorial section model
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Homogeneous

open _root_.CategoryTheory CategoryTheory _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Count CountCat Filter Real
open scoped NNReal Classical

variable {ι : Type} {P : ι → Pencil}

/-- Setup with rescaling factor r. -/
structure Lab (P : ι → Pencil) where
  C : Canvas
  a : ι → ℚ
  p : Pole
  r : ℝ
  pos : 0 < r
  high : ∀ i, (P i).AtLevel C.F
  valid : p.Valid C.F

namespace Lab

variable (L : Lab P)

abbrev deg := Canvas.degrees P L.a

def K (n : ℕ) : ℝ≥0 := ⟨n.factorial * L.r, mul_nonneg (by positivity) L.pos.le⟩

lemma K_pos (n) : 0 < (L.K n : ℝ) := mul_pos (by exact_mod_cast n.factorial_pos) L.pos

abbrev rows (I : Index) := ∀ n, I n → Sec P

abbrev restrict (I : Index) (s : rows (P := P) I) : Lists I (Canvas.Box P L.a) :=
  fun n j ↦ Canvas.restrict P (L.deg n) (s n j)

/-- Sublinear error on fixed support (the total log budget, compared to
the lab rate p). -/
def Fair (q : ℕ → Pole) (b : ℕ → ℝ) : Prop :=
  ∃ R ≥ (0 : Pole), ∀ ε : ℝ, 0 < ε → ∀ᶠ n in L.C.u.f,
    q n + b n • Pole.H ≤ (n.factorial : ℝ) • (L.p + ε • R)

section
variable [Finite ι] {L} {q : ℕ → Pole} {b : ℕ → ℝ}
  {I : Index} {s : rows (P := P) I} {e : Term (Marker P)} {t : ℝ}

lemma Fair.fine {D : Pole} (hf : L.Fair q b)
    (hs : ∀ᶠ n in L.C.u.f, ∀ j,
      Fine L.C.F (L.deg n) (q n - (n.factorial : ℝ) • D) (b n) (s n j)) :
    BB (L.C.scale ι) L.C.F (L.p-D) (L.restrict I s) := by
  obtain ⟨R,hR,hf⟩ := hf
  have rate (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ n in L.C.u.f, ∀ j m (v : AbsPlace), v.abs (L.restrict I s n j m) ≤
        exp (n.factorial * (L.p-D+ε • R) (.inl v)) := by
    filter_upwards [hs,hf ε hε] with n hs h j m v
    refine (Ops.Mixed.coeff_le_norm v (s n j) _).trans (((hs j).norm v).trans
      (exp_le_exp.mpr ?_))
    rw [sub_add_eq_add_sub,sub_add_eq_add_sub,← Pole.smul_apply,smul_sub]
    exact (sub_le_sub_right h _) _
  refine ⟨hs.mono (fun _ h j ↦ (h _).high L.high _),?_,?_⟩
  · intro v ε hε
    have h := add_pos_of_nonneg_of_pos (hR (.inl v)) zero_lt_one
    change 0 < R _ + _ at h
    filter_upwards [rate _ (div_pos hε h)] with n h' j
    refine (h' _ _ v).trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ (by positivity)))
    rw [Pole.add_apply,Pole.smul_apply]
    exact add_le_add le_rfl (by rw [div_mul_eq_mul_div,div_le_iff₀ h]; nlinarith)
  · let d := L.p-D+(1:ℝ) • R
    refine ⟨d.finite_baseSupport.toFinset,?_⟩
    filter_upwards [rate 1 zero_lt_one] with n h j v hv
    have z : d (.inl v) = 0 := by
      by_contra vne
      exact hv ((Set.Finite.mem_toFinset _).mpr ⟨v,vne,rfl⟩)
    exact (h _ _ v).trans (by rw [show L.p-D+_ = d from rfl,z,mul_zero,exp_zero])

def Paid (L : Lab P) (q : ℕ → Pole) (b : ℕ → ℝ) (e : Term (Marker P)) (t : ℝ)
    (s : rows (P := P) I) : Prop :=
  ∀ᶠ n in L.C.u.f, ∀ j, Bill (mark L.C.F) e (L.deg n,L.K n,q n) (b n) (L.K n*t) (s n j)

lemma Paid.bb (h : L.Paid q b e t s) (hf : L.Fair q b) :
    BB (L.C.scale ι) L.C.F L.p (L.restrict I s) := by
  rw [← sub_zero L.p]
  apply hf.fine
  filter_upwards [h] with n h j
  rw [smul_zero,sub_zero]
  exact (h j).fine

end

variable [Fintype ι] [DecidableEq ι]

abbrev obj := L.C.obj P L.a L.p

def sensor (m : Marker P) : Score (Subobject L.obj) := (L.C.mark P L.a L.p m).scale L.r⁻¹

lemma sensor_level (m : Marker P) (t) :
    (L.sensor m).level t = (L.C.mark P L.a L.p m).level (L.r*t) := by
  rw [sensor,Score.level_scale _ (inv_pos.mpr L.pos),div_inv_eq_mul,mul_comm]

abbrev Records {I : Index} (s : rows (P := P) I) (U : Subobject L.obj) :=
  In (L.C.read P L.a L.p I (L.restrict I s)) U

variable {L} {q : ℕ → Pole} {b : ℕ → ℝ}
  {I : Index} {s : rows (P := P) I} {e : Term (Marker P)} {t : ℝ}

private lemma records_sum {κ : Type} [Fintype κ]
    {y : κ → Lists I (Canvas.Box P L.a)} {x : Lists I (Canvas.Box P L.a)}
    {U : Subobject L.obj}
    (hx : BB (L.C.scale ι) L.C.F L.p x)
    (eq : ∀ᶠ n in L.C.u.f, ∀ j, ∑ i, y i n j = x n j)
    (hy : ∀ i, BB (L.C.scale ι) L.C.F L.p (y i) ∧ In (L.C.read P L.a L.p I (y i)) U) :
    In (L.C.read P L.a L.p I x) U := by
  have aux (S : Finset κ) : BB (L.C.scale ι) L.C.F L.p (∑ i ∈ S, y i) ∧
      In (L.C.read P L.a L.p I (∑ i ∈ S, y i)) U := by
    induction S using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty,Canvas.read,roomRead_zero L.valid]
      exact ⟨BB.zero,zero_in⟩
    | @insert i _ hi ih =>
      rw [Finset.sum_insert hi,Canvas.read_add L.valid (hy i).1 ih.1]
      exact ⟨(hy i).1.add ih.1,(hy i).2.add ih.2⟩
  obtain ⟨hb,hi⟩ := aux Finset.univ
  refine ((Canvas.read_eq L.valid hb hx).mpr ((cost_congr ?_).trans (cost_zero _))) ▸ hi
  filter_upwards [eq] with n h
  funext j
  simp [Finset.sum_apply,h]

private lemma redeem_const {c : ℝ} (h : L.Paid q b (.const c) t s) (hf : L.Fair q b) :
    L.Records s ((Score.const c).level t) := by
  rw [Score.level_const]
  split
  · exact in_top
  next ht =>
    refine in_bot.mpr ((roomRead_eq_zero L.valid (h.bb hf)).mpr
      ((cost_congr ?_).trans (cost_zero _)))
    filter_upwards [h] with n h
    funext j
    have hs := (Bill.const.mp (h j)).2.resolve_left
      (mt ((mul_le_mul_iff_right₀ (L.K_pos n)).mp) ht)
    simp [restrict,hs]

omit [Fintype ι] [DecidableEq ι] in
lemma cut (L : Lab P) (n : ℕ) (t : ℝ) (d : Pole) :
    (n.factorial : ℝ) • ((L.r*t)⁺ • d) = (L.K n*t)⁺ • d := by
  change _ = ((n.factorial : ℝ)*_*t)⁺ • d
  rw [smul_smul,mul_assoc]
  simp [posPart,mul_max_of_nonneg _ _ (Nat.cast_nonneg _)]

variable [∀ i, (P i).IsArith]

private lemma redeem_leaf {m : Marker P} (h : L.Paid q b (.atom m) t s)
    (hf : L.Fair q b) (hm : m.AtLevel L.C.F) :
    L.Records s ((L.sensor m).level t) := by
  have rd := (Canvas.in_mark L.valid (h.bb hf) hm (L.r*t)).mpr
  cases m with
  | jet =>
    rw [sensor_level]
    refine rd ⟨_,by rw [sub_self,cost_zero], h.bb hf, ?_⟩
    filter_upwards [h] with n h j
    rw [Canvas.vanish_iff_order,restrict,Canvas.inflate_restrict _ _ (h j).fine.clean]
    refine le_trans ?_ (h j).2
    rw [Canvas.rows,← mul_assoc]
    exact_mod_cast Nat.floor_le_ceil _
  | pin d =>
    simp only [Canvas.leaf] at rd
    by_cases hd : d.IsPin ∧ 0 < d
    · rw [_root_.ite_eq_left hd] at rd
      rw [sensor_level]
      refine rd ⟨L.restrict I s,by rw [sub_self,cost_zero],hf.fine ?_⟩
      filter_upwards [h] with n h j
      rw [L.cut]
      have := h j
      rw [Bill.atom,mark,_root_.dite_eq_left hd] at this
      exact this
    rw [sensor,Canvas.mark,pinScore_eq_zero hd,Score.zero_scale]
    refine redeem_const ?_ hf
    filter_upwards [h] with n h j
    have := h j
    rw [Bill.atom,mark,_root_.dite_eq_right hd] at this
    exact this

/-- Redeem arbitrary finite bills, on a list, with fair total budget.
To redeem at a limit of thresholds, apply together with left continuity. -/
theorem Paid.redeem (h : L.Paid q b e t s) (hf : L.Fair q b)
    (he : ∀ m ∈ e.vars, m.AtLevel L.C.F) : L.Records s ((e.eval L.sensor).level t) := by
  induction e generalizing s t with
  | atom => exact redeem_leaf h hf (he _ (by simp))
  | const => exact redeem_const h hf
  | inf e f i j =>
    refine in_inf.mpr ⟨i ?_ (fun m hm ↦ he m (by simp [hm])),j ?_ (fun m hm ↦ he m (by simp [hm]))⟩
    · filter_upwards [h] with _ h a; exact (h a).1
    · filter_upwards [h] with _ h a; exact (h a).2
  | shift e c i =>
    rw [Term.eval,Score.level_shift]
    refine i ?_ he
    filter_upwards [h] with _ h j
    rw [mul_sub]
    exact h j
  | scale e c i =>
    rw [Term.eval]
    obtain hc|hc := lt_or_ge 0 c
    · rw [Score.level_scale _ hc]
      refine i ?_ he
      filter_upwards [h] with _ h j
      rw [← mul_div_assoc]
      exact (Bill.scale hc).mp (h j)
    rw [Score.scale_of_nonpos _ hc]
    refine redeem_const ?_ hf
    filter_upwards [h] with _ h j
    exact (Bill.scale_zero hc).mp (h j)
  | add e f i j =>
    rw [Term.eval,Score.left]
    unfold Records
    simp only [in_iInf]
    intro z hz
    obtain ⟨S,hS,tiles⟩ := unpack (u:=mark L.C.F) (fun m ↦ free m) e f hz
    choose! y hy hy' using fun n (a : I n)
      (h : Bill (mark L.C.F) (e.add f) (L.deg n,L.K n,q n) (b n) (L.K n*t) (s n a)) ↦
        tiles (L.K_pos n) h
    refine records_sum (y:=fun p : S ↦ L.restrict I (y · · p)) (h.bb hf) ?_ (fun p ↦ ?_)
    · filter_upwards [h] with n h a
      simp only [restrict,← map_sum,hy n a (h a)]
    · have pe : L.Paid q b e p.val.1 (y · · p) := by
        filter_upwards [h] with n h a; exact (hy' n a (h a) p).1
      have pf : L.Paid q b f p.val.2 (y · · p) := by
        filter_upwards [h] with n h a; exact (hy' n a (h a) p).2
      exact ⟨pe.bb hf,(in_inf.mpr ⟨i pe (fun m hm ↦ he m (by simp [hm])),
        j pf (fun m hm ↦ he m (by simp [hm]))⟩).mono
          (Score.inf_le_level_add (hS _ p.prop).le)⟩

theorem limit (h : ∀ z < t, L.Paid q b e z s) (hf : L.Fair q b)
    (he : ∀ m ∈ e.vars, m.AtLevel L.C.F) :
    cost (L.C.scale ι) s ≤ ENNReal.ofReal (SharedCat.size ((e.eval L.sensor).level t)) := by
  have hin : L.Records s ((e.eval L.sensor).level t) := by
    rw [Score.left]
    unfold Records
    simp only [in_iInf]
    exact fun z hz ↦ (h z hz).redeem hf he
  obtain ⟨z,hz⟩ := exists_lt t
  refine le_trans ?_ (In.charge_le hin)
  rw [Canvas.charge_read L.valid ((h z hz).bb hf)]
  refine le_trans ?_ (cost_map_le _ _ (fun n ↦ Canvas.inflate P (L.deg n)))
  refine (cost_congr ?_).le
  filter_upwards [h z hz] with n h
  funext j
  exact (Canvas.inflate_restrict _ _ (h j).fine.clean).symm

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Homogeneous.Lab
