module
public import OAI.NumberTheory.BirchSwinnertonDyer.ABasic

/-! Exact direct-sum law by histogram decomposition, adapting
TF Diagonal and DirectSum. First we check that every stack
really contains the canonical direct sum via a box embedding. -/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.H BSD.Flat

variable {E L M K : Type} {s : Finset E}

namespace BSD.Flat.Box.Blocks

variable {b : L → Box E} {c : Box E} (B : Blocks s b c) [Finite L]

theorem exists_dsum_emb :
    ∃ e : Emb (dsum s b) c,
      (∀ z, e (dsumIndex s b z) = B.index z) ∧
      ∀ p ∈ s, ∀ x, ∃ z, c.fmt.agrees p (e x) (B.index z) := by
  let d := dsumBlocks B.ne b B.on_src
  have localize (p : s) (x : (dsum s b).I) :
      ∃ z, (dsum s b).fmt.agrees p x (d.index z) := by
    obtain ⟨⟨l,j⟩, h⟩ : ∃ z : Σ l, (b l).alphabet p, x p = z := ⟨_,rfl⟩
    obtain ⟨i,rfl⟩ := (b l).fmt.coord_surjective p j
    exact ⟨⟨l,i⟩, fun q hq => by rw [show q = p from Subtype.ext hq]; exact h⟩
  let a := dsum s b
  have h (p : s) (z z') :
      c.coord p (B.index z) = c.coord p (B.index z') ↔
      a.coord p (d.index z) = a.coord p (d.index z') := by
    obtain ⟨l,i⟩ := z
    obtain ⟨m,j⟩ := z'
    rw [coord_eq, coord_eq]
    by_cases e : l = m
    · subst m
      exact (B.emb l).agrees_iff.trans (d.emb l).agrees_iff.symm
    · exact iff_of_false (fun g => e (B.disjoint p.2 g)) (fun g => e (d.disjoint p.2 g))
  choose z hz using localize
  have match_x (x : a.I) :
      ∃ i, ∀ p : s, c.coord p i = c.coord p (B.index (z p x)) := by
    obtain ⟨p,hp⟩ := B.ne
    have : Nonempty c.I := ⟨B.index (z ⟨p,hp⟩ x)⟩
    obtain ⟨i,hi⟩ := c.fmt.surject s.finite_toSet (fun p => c.coord p (B.index (z p x)))
    exact ⟨i, congrFun hi⟩
  choose f hf using match_x
  have ha x (p : s) : a.coord p x = a.coord p (d.index (z p x)) :=
    coord_eq.mpr (hz p x)
  refine ⟨⟨f,?_⟩, ?_, fun p hp x => ⟨_,coord_eq.mp (hf x ⟨p,hp⟩)⟩⟩
  · intro p x y
    by_cases hp : p ∈ s
    · let q : s := ⟨p,hp⟩
      rw [← coord_eq, ← coord_eq]
      change c.coord q (f x) = c.coord q (f y) ↔ a.coord q x = a.coord q y
      rw [hf, hf, h, ← ha, ← ha]
    · exact iff_of_true (B.on _ hp ..) (d.on _ hp x y)
  · intro w
    apply Format.On.inject B.on
    funext p
    change c.coord p (f (d.index w)) = c.coord p (B.index w)
    rw [hf, h, ← ha]

end BSD.Flat.Box.Blocks

namespace BSD.Flat.Ten.IsStack

variable [Zero K] {t : L → Ten E K} {u : Ten E K}

theorem extend_dsum [Finite L] (h : IsStack s t u) :
    ∃ e : Box.Emb (dsum s t).toBox u.toBox, e.extend (dsum s t).val = u.val := by
  obtain ⟨B,g⟩ := h
  let d := Box.dsumBlocks B.ne _ B.on_src
  obtain ⟨e,f,_⟩ := B.exists_dsum_emb
  change ∀ z, e (d.index z) = B.index z at f
  refine ⟨e,?_⟩
  rw [g, dsum_val B.ne _ B.on_src]
  apply B.eq_stack
  · intro l i
    change e.extend _ (B.index ⟨l,i⟩) = _
    rw [← f, e.extend_apply]
    exact d.stack_index _ _
  · intro j hj
    by_cases hr : j ∈ Set.range e
    · obtain ⟨x,rfl⟩ := hr
      rw [e.extend_apply]
      exact d.stack_of_not_mem _ (by rintro ⟨z,rfl⟩; exact hj ⟨z,(f z).symm⟩)
    · exact e.extend_of_not_mem _ hr

theorem read_dsum (h : IsStack s t u) [Finite M] (p : M ↪ L) :
    let v := dsum s (fun m => t (p m))
    ∃ e : Box.Emb v.toBox u.toBox, (fun i => u.val (e i)) = v.val := by
  obtain ⟨B,g⟩ := h
  let C := B.reindex p p.injective
  let d := Box.dsumBlocks C.ne _ C.on_src
  obtain ⟨e,f,h⟩ := C.exists_dsum_emb
  change ∀ z, e (d.index z) = C.index z at f
  dsimp only
  refine ⟨e,?_⟩
  rw [g, dsum_val C.ne _ C.on_src]
  apply d.eq_stack
  · intro m i
    change B.stack _ (e (d.index ⟨m,i⟩)) = _
    rw [f]; exact B.stack_apply _ _ _
  · intro x hx
    apply B.stack_of_not_mem
    rintro ⟨⟨l,i⟩,hl⟩
    obtain ⟨q,hq⟩ := B.ne
    obtain ⟨⟨m,j⟩,he⟩ := h q hq x
    rw [← hl] at he
    have : l = p m := B.disjoint hq he
    subst l
    exact hx ⟨⟨m,i⟩,e.injective ((f _).trans hl)⟩

end BSD.Flat.Ten.IsStack

namespace BSD.Ad.Price

variable [PseudoMetricSpace E] {lam : ℝ} (P : Price E lam)

theorem stack_eq_dsum [Finite L] {t : L → Ten E ℂ} {u : Ten E ℂ}
    (hu : Ten.IsStack s t u) : P u = P (Ten.dsum s t) := by
  obtain ⟨e,he⟩ := hu.extend_dsum
  exact (P.apply_mk_congr he.symm).trans (P.apply_extend ..)

theorem stack_eq [Finite L] {t : L → Ten E ℂ} {u v : Ten E ℂ}
    (hu : Ten.IsStack s t u) (hv : Ten.IsStack s t v) : P u = P v := by
  rw [P.stack_eq_dsum hu, P.stack_eq_dsum hv]

theorem substack_le [Finite M] {t : L → Ten E ℂ} {u v : Ten E ℂ}
    (hv : Ten.IsStack s t v) (f : M ↪ L)
    (hu : Ten.IsStack s (fun m => t (f m)) u) : P u ≤ P v := by
  rw [P.stack_eq_dsum hu]
  obtain ⟨e,h⟩ := hv.read_dsum f
  exact (P.apply_mk_congr h.symm).trans_le (P.read_le _ _ e.injective e.morph)

theorem real_le {t u : Ten E ℂ} (ht : t.NZ) (h : P t ≤ P u) : P.real t ≤ P.real u := by
  have hu := (P.ne_bot_iff u).mp (ne_bot_of_le_ne_bot ((P.ne_bot_iff t).mpr ht) h)
  rwa [← WithBot.coe_le_coe,P.coe_real ht,P.coe_real hu]


theorem entry_le (t : Ten E ℂ) (i : t.I) :
    fee lam ‖t.val i‖ ≤ P t :=
  (fee_mono P.pos.le (l2_apply_le t.val i)).trans (P.frob_le t)

section
variable (s : Finset E) (L : Type) [Finite L] [Nonempty L]

theorem diag_nonneg : 0 ≤ P (Ten.diag ℂ s L) := by
  simpa using P.entry_le (Ten.diag ℂ s L) (fun _ => Classical.ofNonempty)

theorem width_nonneg : 0 ≤ P.width s := by
  refine div_nonneg ?_ log_two_pos.le
  rw [← WithBot.coe_le_coe,P.coe_real (Ten.diag_nz _ _)]
  exact P.diag_nonneg ..


private theorem real_diag_empty : P.real (Ten.diag ℂ ∅ L) = 0 := by
  let t := Ten.diag (P := E) ℂ ∅ L
  apply WithBot.coe_eq_coe.mp
  rw [P.coe_real (Ten.diag_nz _ _)]
  let i : t.I := fun _ => Classical.ofNonempty
  let e : Box.Emb (Box.unit E) t.toBox := .point i
  have h : e.extend (1 : Ten E ℂ).val = t.val := by
    funext j
    rw [show j = e () from funext isEmptyElim, e.extend_apply]
    exact (Ten.diag_const _ _ _).symm
  exact (P.apply_mk_congr h.symm).trans ((P.apply_extend ..).trans P.apply_one)

end

@[simp] theorem width_empty : P.width ∅ = 0 := by simp [width, real_diag_empty]

private theorem sandwich {x y t w : ℝ} (hy : 0 ≤ y) (ht : 0 < t) (hw : 0 ≤ w)
    (lo : ∀ m n : ℕ, m * t ≤ n * y → m * (w*t) ≤ n * x)
    (hi : ∀ m n : ℕ, n * y ≤ m * t → n * x ≤ m * (w*t)) :
    x = w*y := by
  apply sub_eq_zero.mp
  refine eq_zero_of_nat_bound (b := w*t) fun n => ?_
  let m := ⌊n*y/t⌋₊
  have ha : (m:ℝ) * t ≤ n*y := (le_div_iff₀ ht).mp (Nat.floor_le (by positivity))
  have hb : n*y ≤ ((m:ℝ)+1)*t := (div_le_iff₀ ht).mp (Nat.lt_floor_add_one _).le
  have hlo := lo _ _ ha
  have hhi := hi (m+1) n (by simpa)
  push_cast at hhi
  exact abs_le.mpr ⟨by linarith only [hlo,mul_le_mul_of_nonneg_left hb hw],
    by linarith only [hhi,mul_le_mul_of_nonneg_left ha hw]⟩

private theorem diag_sandwich (hs : s.Nonempty)
    (L M : Type) [Finite L] [Finite M] [Nonempty L] [Nonempty M] (m n : ℕ)
    (h : m * Real.log (Nat.card L) ≤ n * Real.log (Nat.card M)) :
    m * P.real (Ten.diag ℂ s L) ≤ n * P.real (Ten.diag ℂ s M) := by
  rw [← real_pow,← real_pow]
  have hL := Nat.card_pos (α := L)
  have hM := Nat.card_pos (α := M)
  have e : (Nat.card L : ℝ)^m ≤ (Nat.card M : ℝ)^n := by
    rwa [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  have ec : Nat.card (Fin m → L) ≤ Nat.card (Fin n → M) := by
    simp only [Nat.card_fun, Nat.card_fin]
    exact_mod_cast e
  obtain ⟨f⟩ := embedding_of_card_le ec
  exact P.real_le ((Ten.diag_nz _ _).pow m) <|
    P.substack_le (((Ten.isStack_diag ℂ hs M).pow n).ofIso (fun _ => .piOne E ℂ _)) f
      (((Ten.isStack_diag ℂ hs L).pow m).ofIso (fun _ => .piOne E ℂ _))

theorem real_diag (s : Finset E) (L : Type) [Finite L] :
    P.real (Ten.diag ℂ s L) = P.width s * Real.log (Nat.card L) := by
  cases isEmpty_or_nonempty L
  · rw [real_eq_zero _ (by simp [Ten.diag_nz_iff]; assumption)]
    simp
  rcases s.eq_empty_or_nonempty with rfl|hs
  · rw [width_empty,zero_mul]
    exact P.real_diag_empty _
  have h2 : Real.log (Nat.card Bool) = Real.log 2 := by simp [Nat.card_eq_fintype_card]
  have he : P.width s * Real.log 2 = P.real (Ten.diag ℂ s Bool) :=
    div_mul_cancel₀ _ log_two_pos.ne'
  apply sandwich (log_card_nonneg _) log_two_pos (P.width_nonneg s)
  · intro m n h; rw [he]
    exact P.diag_sandwich hs _ _ _ _ (by rwa [h2])
  · intro m n h; rw [he]
    exact P.diag_sandwich hs _ _ _ _ (by rwa [h2])

theorem diag (s : Finset E) (L : Type) [Finite L] [Nonempty L] :
    P (Ten.diag ℂ s L) = ↑(P.width s * Real.log (Nat.card L)) := by
  rw [← real_diag, P.coe_real (Ten.diag_nz _ _)]

section

variable [Finite L] {u : Ten E ℂ}

theorem repeat_stack {v : Ten E ℂ} (hu : Ten.IsStack s (fun _ : L => v) u) :
    P u = lse (P.width s) (fun _ : L => P v) := by
  cases isEmpty_or_nonempty L
  · rw [lse_empty,eq_bot_iff,hu.nz_iff]
    simp
  rw [P.stack_eq hu (Ten.isStack_repeat hu.ne v (hu.on_src Classical.ofNonempty) _),
    P.mul, P.diag, lse_const L (P.width_nonneg s)]

private theorem grouped {M : L → Type} [∀ l, Finite (M l)]
    (t : L → Ten E ℂ) (hu : Ten.IsStack s (fun z : Σ l, M l => t z.1) u)
    (n : ℕ) (hn : Nat.card L = 2^n)
    (C : ℝ) (hC : ∀ b : Box E, b.On s → ∀ x y : b.I → ℂ,
      P (b.tensor (x+y)) ≤ max (P (b.tensor x)) (P (b.tensor y)) + C) :
    let z := lse (P.width s) (fun x : Σ l, M l => P (t x.1))
    P u ≤ z + ↑(n*C) ∧ z ≤ P u + ↑(P.width s * (n * Real.log 2)) := by
  obtain ⟨k,_,hs,he⟩ := hu.partition ⊤
  dsimp only
  rw [lse_sigma]
  simp only [← show ∀ l, P (u.tensor ((k l).act u.val)) =
    lse (P.width s) (fun _ : M l => P (t l)) from fun l => P.repeat_stack (hs l)]
  constructor
  · change P (u.tensor u.val) ≤ _
    exact (P.apply_mk_congr he).trans_le <|
      binary_loss (fun x => P (u.tensor x)) C (hC _ hu.on) n hn
        (fun l => le_lse _ (fun i => P (u.tensor ((k i).act u.val))) l)
  · have := lse_le (P.width_nonneg s)
      (fun l => P.substack_le hu ⟨Sigma.mk l, sigma_mk_injective⟩ (hs l))
    rwa [hn,Nat.cast_pow,Nat.cast_ofNat,Real.log_pow] at this

private theorem histogram_price (t : L → Ten E ℂ) (w : ℝ) (n : ℕ) :
    lse w (fun x : Σ m : L → Fin (n+1), Ten.WordsOf m =>
      P (Ten.pi fun l => t l ^ (x.1 l : ℕ))) =
      n • lse w (fun l => P (t l)) := by
  rw [← lse_words]
  refine lse_equiv _ _ _ (Equiv.sigmaFiberEquiv hist) (fun z => ?_)
  rw [← P.iso (Ten.Iso.histogram t z.2.1 z.1 z.2.2), P.pi, finsum_eq_sum_of_fintype]
  rfl

/-- Exact direct-sum law. -/
theorem stack {t : L → Ten E ℂ} (hu : Ten.IsStack s t u) :
    P u = lse (P.width s) (fun l => P (t l)) := by
  obtain ⟨C,hC⟩ := P.add_bound s
  let z := lse (P.width s) (fun l => P (t l))
  have both (k n : ℕ) (h : n+1 = 2^k) :
      n • P u ≤ n • z + ↑(k * (Nat.card L * C)) ∧
      n • z ≤ n • P u + ↑(k * (P.width s * (Nat.card L * Real.log 2))) := by
    have e : Nat.card (L → Fin (n+1)) = 2^(k * Nat.card L) := by
      rw [Nat.card_fun,Nat.card_fin,h,pow_mul]
    have H := P.grouped (fun m => Ten.pi fun l => t l ^ (m l : ℕ))
      (hu.histogram n) _ e C hC
    dsimp only at H
    rw [P.pow,P.histogram_price,Nat.cast_mul,mul_assoc,mul_assoc,mul_left_comm (P.width s)] at H
    exact H
  exact le_antisymm (le_of_binary_loss _ fun _ _ h => (both _ _ h).1)
    (le_of_binary_loss _ fun _ _ h => (both _ _ h).2)

theorem dsum (hs : s.Nonempty) (t : L → Ten E ℂ) (ht : ∀ l, (t l).On s) :
    P (Ten.dsum s t) = lse (P.width s) (fun l => P (t l)) :=
  P.stack (Ten.isStack_dsum hs t ht)

end

end BSD.Ad.Price

namespace BSD.Flat.Ten

/-- Recognize a stack of scalars from its support. -/
theorem isStack_points [Zero K] (u : Ten E K) (w : L → K)
    (hs : s.Nonempty) (hon : u.On s) (a : L → u.I)
    (sep : ∀ p ∈ s, ∀ i j, u.fmt.agrees p (a i) (a j) → i = j)
    (diag : ∀ i, u.val (a i) = w i)
    (off : ∀ j ∉ Set.range a, u.val j = 0) :
    IsStack s (fun i => scalar (w i)) u := by
  let B : Box.Blocks s (fun _ : L => Box.unit E) u.toBox := {
    ne := hs
    on := hon
    emb i := Box.Emb.point (a i)
    disjoint hp := sep _ hp _ _
  }
  refine ⟨B, B.eq_stack (fun i _ => diag i) ?_⟩
  exact fun j hj => off j (by rintro ⟨i,rfl⟩; exact hj ⟨⟨i,()⟩,rfl⟩)

theorem IsStack.frob_sq [Fintype L] {t : L → Ten E ℂ} {u : Ten E ℂ}
    (hu : IsStack s t u) :
    u.frob ^ 2 = ∑ l, (t l).frob ^ 2 := by
  obtain ⟨B,e⟩ := hu
  let := Fintype.ofFinite u.I
  let : ∀ l, Fintype (t l).I := fun _ => Fintype.ofFinite _
  simp only [frob, Ad.l2_sq, e]
  rw [← Fintype.sum_sigma']
  symm
  exact Fintype.sum_of_injective _ B.index_injective _ _
    (fun i hi => by simp [B.stack_of_not_mem _ hi])
    (fun z => by simp)

@[simp] theorem frob_one : (1 : Ten E ℂ).frob = 1 := (frob_scalar 1).trans (norm_one)

theorem IsStack.frob_one [Finite L] {u : Ten E ℂ}
    (hu : IsStack s (fun _ : L => 1) u) : u.frob = √(Nat.card L) := by
  let := Fintype.ofFinite L
  rw [← sq_eq_sq₀ u.frob_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity), hu.frob_sq]
  simp [Nat.card_eq_fintype_card]

theorem frob_diag (hs : s.Nonempty) (L : Type) [Finite L] :
    (diag ℂ s L).frob = √(Nat.card L) :=
  (isStack_diag ℂ hs L).frob_one

theorem frob_wire (p q : E) (L : Type) [Finite L] :
    (wire ℂ p q L).frob = √(Nat.card L) := by
  classical exact (isStack_wire ℂ p q L).frob_one

end BSD.Flat.Ten

namespace BSD.Ad.Price

variable {lam : ℝ}

section
variable [PseudoMetricSpace E] (P : Price E lam)

theorem stack_one [Finite L] [Nonempty L] {u : Ten E ℂ}
    (hu : Ten.IsStack s (fun _ : L => 1) u) :
    P u = ↑(P.width s * Real.log (Nat.card L)) :=
  (P.stack_eq hu (Ten.isStack_diag ℂ hu.ne L)).trans (P.diag s L)

theorem real_stack_one [Finite L] {u : Ten E ℂ}
    (hu : Ten.IsStack s (fun _ : L => 1) u) :
    P.real u = P.width s * Real.log (Nat.card L) := by
  rw [← P.real_diag, real, real, P.stack_eq hu (Ten.isStack_diag ℂ hu.ne L)]

theorem wire [DecidableEq E] (p q : E) (L : Type) [Finite L] [Nonempty L] :
    P (Ten.wire ℂ p q L) = ↑(P.width {p,q} * Real.log (Nat.card L)) :=
  P.stack_one (Ten.isStack_wire ℂ p q L)

theorem real_wire [DecidableEq E] (p q : E) (L : Type) [Finite L] :
    P.real (Ten.wire ℂ p q L) = P.width {p,q} * Real.log (Nat.card L) :=
  P.real_stack_one (Ten.isStack_wire ℂ p q L)

theorem real_push_diag [DecidableEq E] (s : Finset M) (L : Type) [Finite L]
    (f : M → E) (hs : s.Nonempty) :
    P.real ((Ten.diag ℂ s L).push f) = P.width (s.image f) * Real.log (Nat.card L) := by
  have h := (Ten.isStack_diag ℂ hs L).push f
  simp only [Ten.push_one] at h
  exact P.real_stack_one h

theorem width_image_le [DecidableEq E] (s : Finset M) (x y : M → E) :
    P.width (s.image y) ≤ P.width (s.image x) + ∑ q ∈ s, dist (x q) (y q) := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  have hp : 0 < Real.log (Nat.card Bool) := by
    simpa [Nat.card_eq_fintype_card] using log_two_pos
  rw [← mul_le_mul_iff_left₀ hp, add_mul, ← P.real_push_diag s _ x hs,
    ← P.real_push_diag s _ y hs]
  unfold Ten.diag
  rw [Ten.push_legs, Ten.push_legs]
  apply le_trans (P.real_legs_le (fun q : s => x q) (fun q => y q) _)
  rw [finsum_eq_sum_of_fintype, ← Finset.sum_mul, ← Finset.sum_attach s, Finset.attach_eq_univ]

theorem half_le_width (hs : s.Nonempty) : lam / 2 ≤ P.width s := by
  have h := P.frob_le (Ten.diag ℂ s Bool)
  rw [P.diag, Ten.frob_diag hs, Nat.card_eq_fintype_card, Fintype.card_bool, Nat.cast_ofNat,
    ← fee_half_sq lam (Real.sqrt_nonneg _), Real.sq_sqrt (by norm_num),
    fee_of_pos _ (by norm_num), WithBot.coe_le_coe] at h
  exact (mul_le_mul_iff_left₀ log_two_pos).mp h

theorem width_pos (hs : s.Nonempty) : 0 < P.width s :=
  P.halfPos.trans_le (P.half_le_width hs)

@[simp] theorem width_singleton (p : E) : P.width {p} = lam / 2 := by
  have hs : ({p} : Finset E).Nonempty := by simp
  have he := P.sep_eq (t := Ten.diag ℂ {p} Bool) ?_
  · rw [P.diag, Ten.frob_diag hs, Nat.card_eq_fintype_card, Fintype.card_bool, Nat.cast_ofNat,
      ← fee_half_sq lam (Real.sqrt_nonneg _), Real.sq_sqrt (by norm_num),
      fee_of_pos _ (by norm_num), WithBot.coe_eq_coe] at he
    exact mul_right_cancel₀ log_two_pos.ne' he
  · refine Format.Local.sep (p := p) fun _ _ e => congrArg _ (funext fun q => e q ?_)
    exact Finset.mem_singleton.mp q.2

theorem width_le_sum (s : Finset E) (p : E) :
    P.width s ≤ lam / 2 + ∑ q ∈ s, dist p q := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simpa using P.halfPos.le
  simpa [Finset.image_const hs] using P.width_image_le s (fun _ => p) id

theorem width_pair_le [DecidableEq E] (p q : E) :
    P.width {p,q} ≤ dist p q + lam / 2 := by
  by_cases h : p = q
  · simp [h]
  simpa [h, add_comm] using P.width_le_sum {p,q} p

end

namespace Sharp

variable [NormedAddCommGroup E] [NormedSpace ℝ E] {P : Price E lam}
variable (h : P.Sharp)
include h

theorem width_three [DecidableEq E] (p q r : E) :
    P.width {p,q,r} = (dist p q + dist q r + dist r p) / 2 + lam / 2 :=
  h _ _ _ _ (by simp) (by simp) (by simp) (by
    simp only [Finset.coe_insert, Finset.coe_singleton]
    exact subset_convexHull ..)

theorem width_pair [DecidableEq E] (p q : E) :
    P.width {p,q} = dist p q + lam / 2 := by
  simpa [dist_comm q p, add_self_div_two] using h.width_three p q q

theorem wire (p q : E) (L : Type) [Finite L] [Nonempty L] :
    P (Ten.wire ℂ p q L) = ↑((dist p q + lam / 2) * Real.log (Nat.card L)) := by
  classical rw [P.wire, h.width_pair]

theorem real_wire (p q : E) (L : Type) [Finite L] :
    P.real (Ten.wire ℂ p q L) = (dist p q + lam / 2) * Real.log (Nat.card L) := by
  classical rw [P.real_wire, h.width_pair]

end Sharp
end BSD.Ad.Price

end OAI.NumberTheory.BirchSwinnertonDyer
