module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Wire.Collapse
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Approx
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Accessor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Geometry
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.LiftAPI

/-! # Templates for wire motifs

Given integral demand wire widths and a finite menu of possible
supply widths, satisfying a wire-length inequality on all modular
geometries, we get templates at all sufficiently large multiples.
The length comparison is between **priced wire volume** (linear,
not quadratic). At this step we're on a fixed finite configuration.

The proof: apply Lift to wire tensors. Convert each ternary
restriction into a local move of the same wire widths, adding widths
across mixed choices of the supply menu. Then reduce selector count
via the grouping lemma in Collapse (there is a small surcharge in
widths on the trunk). -/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim


noncomputable section

namespace Wire

open Filter

variable {P D S : Type}

/-- Total cost of wires of widths w at metric d. -/
@[expose] public def price [Fintype D] (d : P → P → ℝ) (loc : D → Bool → P)
    (w : D → ℕ) := ∑ i, w i * d (loc i false) (loc i true)

@[instance_reducible] def bundle [Finite D] (loc : D → Bool → P) (w : D → ℕ) : Ten P ℚ :=
  Ten.wires ℚ (fun i => loc i false) (fun i => loc i true) (fun i => BitVec (w i))

theorem price_eq [Fintype D] (loc : D → Bool → P) (w) (F : TF P ℚ) :
    F (bundle loc w) = ↑(price F.dist loc w * Real.log 2) := by
  rw [bundle,Ten.wires,F.pi,finsum_eq_sum_of_fintype,price,Finset.sum_mul,WithBot.coe_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [F.wire, Nat.card_eq_fintype_card, card_bitVec, Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
  congr 1
  ring

theorem int_bundle [Finite D] (loc : D → Bool → P) (w) : (bundle loc w).Integral :=
  Ten.Integral.pi (fun _ => Ten.integral_wire _ _ _)

theorem nz_bundle [Finite D] (loc : D → Bool → P) (w) : (bundle loc w).NZ := by
  simp [bundle,Ten.wires]

/-- A local embedding of demanded wire indices with the correct target values. -/
structure Pack (loc : D → Bool → P) (w : D → ℕ) (t : Ten P ℚ) where
  send : Ends w → t.I
  agrees {x y p} : Ends.agree x loc p y → t.fmt.agrees p (send x) (send y)
  val (x) : t.val (send x) = wireId x

/-- Also exact for supply contractions: support parametrized by single-label words. -/
structure Exact (loc : D → Bool → P) (w : D → ℕ) (t : Ten P ℚ)
    extends Pack loc w t where
  inj : Function.Injective (fun y : Words w => send y.ends)
  hits (i : t.I) (h : t.val i ≠ 0) : ∃ y : Words w, send y.ends = i

theorem unit (loc : D → Bool → P) : Nonempty (Exact loc (fun _ => 0) 1) := by
  refine ⟨{ send := fun _ => (), agrees := fun _ => trivial,
            val := ?_, inj := ?_, hits := ?_ }⟩
  · intro x
    rw [wireId, _root_.ite_eq_left (fun _ => Subsingleton.elim ..)]
    rfl
  · exact fun _ _ _ => funext fun _ => Subsingleton.elim ..
  · rintro ⟨⟩ _
    exact ⟨fun _ => 0,rfl⟩

section

variable [Finite D] (loc : D → Bool → P) {m : ℕ}
    (v : Fin m → D → ℕ)

def pack {w : D → ℕ} (e : (s : D) → BitVec (w s) ↪ ((j : Fin m) → BitVec (v j s))) :
    Pack loc w (Ten.pi (fun j => bundle loc (v j))) where
  send x j s := (e s (x s false) j, e s (x s true) j)
  agrees h j s :=
    ⟨fun he => congrArg (fun z => e s z j) (h s false he),
     fun he => congrArg (fun z => e s z j) (h s true he)⟩
  val x := by
    rw [Ten.pi_val,finprod_eq_prod_of_fintype,wireId]
    split
    · rename_i h
      simp_rw [h, bundle, Ten.wires_diagonal]
      exact Finset.prod_const_one
    · rename_i h
      contrapose! h
      intro s
      apply (e s).injective
      funext j
      exact Ten.wires_diagonal_of_ne _ _ _ _ (Finset.prod_ne_zero_iff.mp h j (Finset.mem_univ _)) s

theorem can_pack {v w : D → ℕ} (hw : ∀ s, w s ≤ m * v s) :
    Nonempty (Pack loc w (bundle loc v ^ m)) := by
  have h s : Nonempty (BitVec (w s) ↪ (Fin m → BitVec (v s))) := by
    apply Function.Embedding.nonempty_of_card_le
    simpa [← pow_mul,mul_comm] using Nat.pow_le_pow_right (show 0 < 2 by decide) (hw s)
  exact ⟨pack loc (fun _ => v) (fun s => (h s).some)⟩

theorem exact_pack :
    Nonempty (Exact loc (fun s => ∑ j, v j s) (Ten.pi (fun j => bundle loc (v j)))) := by
  let e s : BitVec (∑ j, v j s) ≃ ((j : Fin m) → BitVec (v j s)) :=
    Fintype.equivOfCardEq (by simp [Finset.prod_pow_eq_pow_sum])
  refine ⟨pack loc v (fun s => (e s).toEmbedding), ?_, ?_⟩
  · intro a b h
    exact funext fun s => (e s).injective (funext fun j =>
      congrArg Prod.fst (congrFun (congrFun h j) s))
  · intro i h
    rw [Ten.pi_val,finprod_eq_prod_of_fintype] at h
    refine ⟨fun s => (e s).symm (fun j => (i j s).1), funext fun j => funext fun s => ?_⟩
    have eq := congrFun ((e s).apply_symm_apply (fun j => (i j s).1)) j
    exact Prod.ext eq (eq.trans (Ten.wires_diagonal_of_ne _ _ _ _
      (Finset.prod_ne_zero_iff.mp h j (Finset.mem_univ _)) s))

end

variable [Fintype P] [Nonempty P] [Fintype S] [DecidableEq S]
  {dem : D → Bool → P} {sup : S → Bool → P} {w : D → ℕ}
  {t : Ten P ℚ}

theorem move (a : Pack dem w t) {z} {src : Ten P ℚ} (b : Exact sup z src)
    (p : ℤ) (k : Ker src.toBox t.toBox ℚ) (hk : k.Digital) :
    ∃ f : Move dem sup w, f.width = z ∧ f.power = p ∧
      ∀ x, f.value x = 2^p * k.act src.val (a.send x) := by
  obtain ⟨g,hg,rfl⟩ := Ker.In.factor hk
  let f : Move dem sup w := {
    width := z
    power := p
    ker := fun q x y => g q (src.coord q (b.send y)) (t.coord q (a.send x))
    loc := fun hx hy =>
      congrArg₂ _ (Box.coord_eq.mpr (b.agrees hy)) (Box.coord_eq.mpr (a.agrees hx))
    digit := fun q _ _ => hg q _ _ }
  refine ⟨f,rfl,rfl,fun x => ?_⟩
  let := Fintype.ofFinite src.I
  rw [Move.value,Move.eval,Ker.act,finsum_eq_sum_of_fintype]
  apply congrArg (fun v => 2^p * v)
  refine Fintype.sum_of_injective _ b.inj _ _ ?_ ?_
  · intro i h
    rw [show src.val i = 0 from by_contra fun h' => h (b.hits i h'), zero_mul]
  · intro y
    rw [Ker.ofFactors_val,b.val,wireId,_root_.ite_eq_left (by intro; rfl),one_mul]


variable {J : Type}

theorem convertList (a : Pack dem w t) {src : J → Ten P ℚ} {z : J → S → ℕ}
    (l : Lift.ListSum t.toBox src)
    (b : ∀ j, Nonempty (Exact sup (z j) (src j))) :
    ∃ f : Fin l.n → Move dem sup w,
      (∀ i, (f i).width = z (l.sel i)) ∧ (∀ i, (f i).power = l.cost i) ∧
      ∀ x, ∑ i, (f i).value x = l.val (a.send x) := by
  choose f hw hp e using fun i =>
    move a (b (l.sel i)).some (l.cost i) (l.k i) (l.digital i)
  exact ⟨f,hw,hp,fun x => by simp [e,Lift.ListSum.val,Lift.ListSum.raw]⟩

section Join

omit [Nonempty P]

variable {n l h : ℕ} (aa : Fin n → Move dem sup w)
    (bb : Fin l → Move dem sup w) (cc : Fin h → Move dem sup w)
    {e : ℕ} (he : 0 < e)

abbrev join : Template dem sup w where
  Choice := Fin n ⊕ Fin l ⊕ Fin h
  corr := Sum.elim (fun _ => none) (Sum.elim (fun _ => some false) (fun _ => some true))
  size := e
  pos := he
  move := Sum.elim aa (Sum.elim bb cc)

omit [Fintype P] [Fintype S] [DecidableEq S] in
theorem join_card (c) : Fintype.card {i // (join aa bb cc he).corr i = c} =
    match c with | none => n | some false => l | some true => h := by
  rw [Fintype.card_subtype,Finset.card_filter]
  simp only [join,Fintype.sum_sum_type]
  rcases c with _ | (_|_) <;> simp

theorem high_of_power (x : Ends w) {k : ℤ} (hk : ∀ i, k ≤ (aa i).power) :
    High k (∑ i, (aa i).value x) :=
  High.sum fun i =>
    (High.two_zpow.mul ((aa i).intVal_eval x).high).mono (by simpa using hk i)

theorem join_valid {R : ℕ} (sum : ∀ x, (∑ i, (aa i).value x) + (∑ i, (bb i).value x) +
      (∑ i, (cc i).value x) = wireId x)
    (low : ∀ x, PowBd (-(R:ℤ)*e) (∑ i, (bb i).value x))
    (bl : ∀ i, -2*(R:ℤ)*e ≤ (bb i).power)
    (ch : ∀ i, (R:ℤ)^2*e ≤ (cc i).power) :
    (join aa bb cc he).Valid R := by
  intro x
  refine ⟨digit x,?_,?_,?_,?_⟩
  · simpa [join,Fintype.sum_sum_type,add_assoc] using sum x
  · simpa [join,Expansion.piece,Fintype.sum_sum_type] using low x
  · simpa [join,Expansion.piece,Fintype.sum_sum_type] using high_of_power cc x ch
  · simpa [join,Expansion.piece,Fintype.sum_sum_type] using high_of_power bb x bl

end Join

variable {r M R m : ℕ}

theorem low_cost_bd (hr : 0 < r) (hM : M ≤ R) :
    -2*(R:ℤ)*↑(r*m:ℕ) ≤ -(↑(R*r:ℕ)+(M:ℤ))*m := by
  have h : (M:ℤ) ≤ R*r := by exact_mod_cast hM.trans (Nat.le_mul_of_pos_right R hr)
  push_cast
  linarith only [mul_le_mul_of_nonneg_right h (show 0 ≤ (m:ℤ) from by positivity)]

theorem power_bd (hr : 0 < r) (hM : M ≤ R) (hR : 2 ≤ R) {p : ℤ}
    (h : -(↑(R*r:ℕ)+(M:ℤ))*m ≤ p) (g : p ≤ (↑(R^2*r:ℕ)+(M:ℤ))*m) :
    p.natAbs ≤ R^3*(r*m) := by
  have hlo : R ≤ R^2 := by rw [sq]; exact Nat.le_mul_of_pos_right _ (by omega)
  have l : (R*r+M)*m ≤ (R^2*r+M)*m := by gcongr
  have u : (R^2*r+M)*m ≤ R^3*(r*m) := by
    rw [← mul_assoc,pow_succ _ 2,mul_right_comm _ R r]
    calc
      _ ≤ (R^2*r + R^2*r)*m := by
        have := (hM.trans hlo).trans (Nat.le_mul_of_pos_right _ hr)
        gcongr
      _ ≤ _ := by rw [← mul_two]; gcongr
  have ll := Int.ofNat_le.mpr (l.trans u)
  have uu := Int.ofNat_le.mpr u
  apply Int.ofNat_le.mp
  push_cast at *
  rw [neg_mul] at h
  exact abs_le.mpr ⟨(neg_le_neg ll).trans h, g.trans uu⟩

section

variable [Finite D] {v : D → ℕ} {menu : J → S → ℕ}

theorem get_raw (hr : 0 < r) (hM : M ≤ R) (hR : 2 ≤ R)
    (L : Lift.Template (bundle dem v) (fun j => bundle sup (menu j))
      M (R*r) (R^2*r) m 2)
    (hm : 0 < m) (hw : ∀ d, w d ≤ m*v d) :
    ∃ u : Template dem sup w, Raw menu r M R m u := by
  obtain ⟨a⟩ := can_pack dem hw
  obtain ⟨aa,aw,ap,av⟩ := convertList a L.cheap (fun f => exact_pack sup _)
  obtain ⟨bb,bw,bp,bv⟩ := convertList a L.low (fun _ => unit sup)
  obtain ⟨cc,cw,cp,cv⟩ := convertList a L.high (fun _ => unit sup)
  refine ⟨join aa bb cc (Nat.mul_pos hr hm), rfl, join_valid _ _ _ _ ?_ ?_ ?_ ?_,
    ?_, ?_, ?_, ?_⟩
  · intro x
    rw [av,bv,cv,← a.val,L.expand]
    rfl
  · intro x
    rw [bv,PowBd,neg_mul,show (R:ℤ) * ↑(r*m:ℕ) = ↑(R*r*m:ℕ) by push_cast; ring,
        zpow_neg,zpow_natCast]
    exact L.low_small _
  · intro i
    rw [bp]
    exact (low_cost_bd hr hM).trans (L.low_cost i).1
  · intro i
    rw [cp]
    apply le_trans _ (L.high_cost i).1
    exact le_of_eq (by push_cast; ring)
  · rintro (i|i|i) <;> simp only [Sum.elim_inl, Sum.elim_inr,ap,bp,cp]
    · apply power_bd hr hM hR (L.cheap_cost i).1
      apply (L.cheap_cost i).2.le.trans
      gcongr; exact le_add_of_nonneg_right (by positivity)
    · apply power_bd hr hM hR (L.low_cost i).1
      apply (L.low_cost i).2.trans
      gcongr
      exact (neg_nonpos.mpr (by positivity)).trans (by positivity)
    · refine power_bd hr hM hR ?_ (L.high_cost i).2
      apply le_trans _ (L.high_cost i).1
      gcongr
      exact (neg_nonpos.mpr (by positivity)).trans (by positivity)
  · intro c
    rw [join_card]
    rcases c with _ | (_|_) <;> simp only [↓reduceIte, reduceCtorEq]
    · exact_mod_cast L.cheap_n
    · exact L.low_n
    · exact L.high_n
  · rintro (i|i|i) hi
    · exact ⟨_,fun s => congrFun (aw i) s⟩
    · cases hi
    · cases hi
  · rintro (i|i|i) hi
    · exact (hi rfl).elim
    · exact bw i
    · exact cw i

end

variable [Fintype D] [Finite J] [Nonempty J]

/-- For integral demand widths v and menu satisfying the wire-length condition
on every allowed spectrum point, get quality templates for widths up to m*v.
r is a free positive integral choice tuning the size (r*m), e.g. the
denominator in a fixed rational comparison. -/
public theorem templates (menu : J → S → ℕ)
    {t : S → Bool} (hc : Connected sup t) {v : D → ℕ}
    (h : ∀ d : P → P → ℝ, Allowed d → ∃ j, price d dem v ≤ price d sup (menu j))
    (hr : 0 < r) :
    ∀ᶠ M in atTop, ∀ᶠ R in atTop, ∀ᶠ m in atTop,
      ∀ w, (∀ i, w i ≤ m * v i) →
        ∃ u : Template dem sup w, Quality menu t r M R m u := by
  cases subsingleton_or_nontrivial P
  · let : Unique P := { default := Classical.ofNonempty, uniq := fun _ => Subsingleton.elim .. }
    exact .of_forall fun _ => .of_forall fun _ =>
      (eventually_gt_atTop 0).mono fun _ hm _ _ => singleton hr hm
  have dom (F : TF P ℚ) (hF : F.Modular) (_ : F.Normalized) :
      ∃ j, F (bundle dem v) ≤ F (bundle sup (menu j)) := by
    obtain ⟨j,hj⟩ := h F.dist ((allowed_iff _).mpr ⟨F,hF,rfl⟩)
    refine ⟨j,?_⟩
    rw [price_eq,price_eq,WithBot.coe_le_coe]
    exact mul_le_mul_of_nonneg_right hj log_two_pos.le
  have A := Lift.templates (int_bundle dem v) (fun j => int_bundle sup (menu j))
    (fun j => nz_bundle sup (menu j)) dom
  have ew : ∀ᶠ M in atTop, ∀ j s, menu j s + 1 ≤ M :=
    eventually_all.mpr fun _ => eventually_all.mpr fun _ => eventually_ge_atTop _
  filter_upwards [A, ew, eventually_ge_atTop (4+3*Fintype.card S)] with M hM he hd
  filter_upwards [eventually_ge_atTop 2, eventually_ge_atTop M] with R hR mr
  filter_upwards [hM 2 (by norm_num) (R*r) (R^2*r), eventually_ge_atTop M,
    eventually_ge_atTop (R^3*r)] with m L hm hm'
  intro w hw
  obtain ⟨u,hu⟩ := get_raw hr mr hR L.some (by omega) hw
  exact hu.collapse hc hd he hm hm'

end Wire
end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim
