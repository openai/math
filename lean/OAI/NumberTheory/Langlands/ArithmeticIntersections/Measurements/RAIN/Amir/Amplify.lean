module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.RAIN.Amir
import OAI.NumberTheory.Langlands.OC.MatExtra
import OAI.NumberTheory.Langlands.Tensor.Count
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal.Ops

/-!
# Recover by sectors

Project one modest sum onto each realized sector,
using a chosen tag as reference for that entire sector.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.RAIN.Amir

open Oscillator OC Literal Filter Classical

variable {p : ℕ} [Fact p.Prime] {N : Type} {c : LocalScene p N}
variable {L : Type} [Finite L] {A B : Bundle c.s} {T T₀ : Tag N}

section Sector

variable {cash : Probe c.D.data L} {n : ℕ} {limit C : ℝ} {W : Finset (Book N)}
variable {f : Entries (QpBar p) L A B T}

theorem width {m : ℕ} (hn : 0 < n) (allow : Allowance c W C cash)
    (a : A.On W) (b : B.On W) (t : T.fmt.On W)
    (hf : Valid c.budget _ _ _ f)
    {J : Type} [Finite J] (g : J → Entries (QpBar p) L A B T)
    (small : Nat.card J ≤ n^m)
    (good : ∀ j, Valid c.budget _ _ _ (g j) ∧
      (cash * c.reader.read _ _ _ (g j)).price ≤ limit)
    (sum : ∀ l u, ∀ᶠ i in c.s.U, ∀ y x, f l u i y x = ∑ᶠ j, g j l u i y x) :
    (cash * c.reader.read _ _ _ f).price ≤ ↑(limit + |C| * (m * Real.log n)) := by
  rw [c.readerLaw.congr hf sum, EReal.coe_add]
  refine (allow J g hf.grade a b t (fun j => (good j).1)).trans
    (add_le_add (iSup_le fun j => (good j).2) (EReal.coe_le_coe ?_))
  rw [← Real.log_pow]
  rcases Nat.eq_zero_or_pos (Nat.card J) with z|z
  · rw [z, Nat.cast_zero, Real.log_zero, mul_zero]
    exact mul_nonneg (abs_nonneg _) (Real.log_nonneg (one_le_pow₀ (by exact_mod_cast hn)))
  · exact mul_le_mul (le_abs_self _) (Real.log_le_log (by positivity) (by exact_mod_cast small))
      (Real.log_nonneg (by exact_mod_cast z)) (abs_nonneg _)

abbrev part (f : Entries (QpBar p) L A B T) (P : Set T.Val) :
    Entries (QpBar p) L A B T :=
  fun l t i b a => if t ∈ P then f l t i b a else 0

omit [Finite L] in
theorem valid (hf : Valid c.budget _ _ _ f) (P) :
    Valid c.budget _ _ _ (part f P) :=
  ⟨hf.grade, fun l t => (hf.runs l t).ite _⟩

theorem project {see : Fin n → T.Val → T₀.Val} {center : T.Val}
    (modest : Modest c T₀ see center cash limit f) (P : Set T.Val)
    (box : T.fmt.IsBox P)
    (fiber : ∀ t ∈ P, (fun j => see j t) ∈ T₀.fmt.sector (fun j => see j center)) :
    (cash * c.reader.read _ _ _ (part f P)).price ≤ limit := by
  obtain ⟨hf,v,ok,ν,hν,hv,cheap⟩ := modest
  let U : Tag N := { T with score := v, ok := ok }
  let d := v center - T.score center
  suffices thin : c.reader.read _ _ _ (part f P) ≤ (c.reader.read A B U f).shift (↑(-d)) by
    refine (Probe.price_mono (mul_le_mul' (le_refl cash) thin)).trans ?_
    rw [Probe.mul_shift, Probe.price_shift]
    refine (add_le_add cheap le_rfl).trans ?_
    rw [← EReal.coe_add, add_neg_cancel_right]
  let e t := if t ∈ P then some t else none
  have he t u : e t = some u ↔ t ∈ P ∧ t = u := by
    by_cases h : t ∈ P <;> simp [e,h]
  have drop t : e t = none ↔ t ∉ P := by
    by_cases h : t ∈ P <;> simp [e,h]
  refine le_trans ?_ (c.readerLaw.thin (U := T) (T := U)
    ⟨hf.grade,hf.runs⟩ (.refl A) (.refl B) e (fun _ => True) ⟨?_,?_⟩
    (fun _ _ => .of_forall fun _ _ _ _ => trivial) _ ?_)
  · apply le_of_eq
    congr 1
    funext l u i b a
    rw [finsum_eq_single _ u (fun t h => ite_eq_right fun ht => h ((he ..).mp ht).2)]
    simp only [he, and_true]
    rfl
  · intro t _ ht
    have := mt (box t) ((drop _).mp ht)
    push Not at this
    obtain ⟨x,hx⟩ := this
    exact ⟨x, fun j _ hj => (drop _).mpr fun m => hx j m hj⟩
  · intro i j _ _ k l hi hj
    rw [← ((he ..).mp hi).2, ← ((he ..).mp hj).2]
    exact fun _ => id
  · intro r hr l t u h
    obtain ⟨m,rfl⟩ := (he ..).mp h
    have eq : v t - T.score t = d := by
      unfold d; rw [hv,hv]
      simpa [finsum_eq_sum_of_fintype] using hν.sum_eq (fiber t m)
    exact .of_forall fun _ _ _ _ =>
      (add_le_add le_rfl (show T.score t ≤ v t + r by
        rw [← eq, neg_sub] at hr
        exact (sub_le_iff_le_add'.mp hr.le))).trans_eq (add_assoc ..).symm

def factor (T₀ : Tag N) (C : ℝ) : ℝ :=
  |C| * (↑(2 : ℕ) + ↑(2 * Nat.card T₀.Val : ℕ))

/-- Run the width estimate twice: inside each sector, then summing the sectors. -/
theorem recover (hn : 2 ≤ n) (allow : Allowance c W C cash)
    (a : A.On W) (b : B.On W) (t : T.fmt.On W)
    (hf : Valid c.budget _ _ _ f)
    {see : Fin n → T.Val → T₀.Val}
    (see_ok : ∀ j x u v, T.fmt.eqAt x u v → T₀.fmt.eqAt x (see j u) (see j v))
    (cheap : ∀ center : T.Val, ∃ (J : Type) (_ : Finite J)
      (g : J → Entries (QpBar p) L A B T),
      Nat.card J ≤ n^2 ∧
      (∀ j, Modest c T₀ see center cash limit (g j)) ∧
      ∀ l u, ∀ᶠ i in c.s.U, ∀ y x, f l u i y x = ∑ᶠ j, g j l u i y x) :
    (cash * c.reader.read _ _ _ f).price ≤ ↑(limit + factor T₀ C * Real.log n) := by
  have npos : 0 < n := by omega
  rw [factor, mul_assoc, add_mul, mul_add, ← add_assoc]
  let history u j := see j u
  let spy u := T₀.fmt.sector (history u)
  refine width npos allow a b t hf
    (fun s : Set.range spy => part f {u | spy u = s.val}) ?_ ?_ ?_
  · have card := T₀.fmt.card_sector_le (Fin n)
    rw [Nat.card_fin] at card
    rw [pow_mul]
    have : n + 1 ≤ n^2 := by nlinarith only [hn]
    refine le_trans ?_ (card.trans (Nat.pow_le_pow_left this _))
    exact Nat.card_mono (Set.toFinite _) (by rintro _ ⟨u,rfl⟩; exact ⟨history u,rfl⟩)
  · rintro ⟨_,u,rfl⟩
    let P := {v | spy v = spy u}
    have fiber v (e : v ∈ P) : history v ∈ spy u := by
      rw [← (show spy v = spy u from e)]
      exact T₀.fmt.mem_sector_self _
    have box : T.fmt.IsBox P := by
      intro v near
      apply Tensor.Format.sector_eq
      apply T₀.fmt.sector_isBox
      intro x
      obtain ⟨w,m,h⟩ := near x
      exact ⟨history w,fiber w m, fun j => see_ok j x v w h⟩
    have validP := valid hf P
    obtain ⟨J,fin,g,small,cost,sum⟩ := cheap u
    refine ⟨validP, width (f := part f P) npos allow a b t validP (fun j => part (g j) P) small
      (fun j => ⟨valid (cost j).1 P, project (cost j) P box fiber⟩) ?_⟩
    intro l v
    filter_upwards [sum l v] with i h y x
    by_cases hv : v ∈ P
    · simpa only [part, ite_eq_left hv] using h y x
    · simp [part, hv]
  · intro l u
    exact .of_forall fun i y x => by
      unfold part
      rw [finsum_eq_single _ ⟨spy u, u, rfl⟩]
      · simp
      · exact fun s h => ite_eq_right fun e => h (Subtype.ext (show s.val = spy u from Eq.symm e))

end Sector

/-! ### Account for the extra wire and take a limit -/

variable {f : Entries (QpBar p) L A B T}
open scoped Topology

variable {s t : ℝ}

theorem wire_finite {X : Space c.s} (lt : s < t)
    (grade : X.grade = 1) (large : ∀ᶠ i in c.s.U, c.frame.k i ≤ Nat.card (X.basis i)) :
    ∃ w : ℝ, c.reader.wire X s t 0 0 = w := by
  have m : 0 < (c.frame.m : ℝ) := by exact_mod_cast c.frame.m_pos
  have k i : 0 < (c.s.K i : ℝ) := by exact_mod_cast c.s.K_pos i
  have low : 1 / (c.frame.m : ℝ) ≤ X.rank := by
    rw [Space.rank, grade]
    simp only [pow_one]
    refine ge_of_tendsto (c.s.tendsto_lim ?_) ?_
    · obtain ⟨C,h⟩ := X.bound
      rw [grade] at h
      refine ⟨C, h.mono fun i hi => ?_⟩
      rw [abs_of_nonneg (by positivity), div_le_iff₀ (k _)]
      rw [pow_one] at hi
      exact_mod_cast hi
    · filter_upwards [large, c.frame.mul_k] with i hi eq
      rw [Nat.card_eq_fintype_card] at hi
      rw [div_le_div_iff₀ m (k _), one_mul]
      rw [← eq, mul_comm _ (c.frame.m : ℝ)]
      exact_mod_cast Nat.mul_le_mul_left c.frame.m hi
  have nz : X.rank ≠ 0 := ((one_div_pos.mpr m).trans_le low).ne'
  refine ⟨(t-s) * Real.log X.rank, ?_⟩
  rw [c.readerLaw.wire X s t lt]
  have z i x : (0 : Scores X).val i x = 0 := rfl
  rw [Space.rank] at nz ⊢
  simp [z, finsum_eq_sum_of_fintype, nz]

abbrev withWire (X : Space c.s) (s t : ℝ) (f : Entries (QpBar p) L A B T) :
    Entries (QpBar p) L (A ⊗ᵦ .leaf X s) (B ⊗ᵦ .leaf X t) T :=
  fun l u i y x => if y.2 = x.2 then f l u i y.1 x.1 else 0

theorem addWire (X : Space c.s) (lt : s < t)
    (hf : Valid c.budget _ _ _ f) :
    Valid c.budget _ _ _ (withWire X s t f) ∧
    c.reader.read _ _ _ (withWire X s t f) =
      (c.reader.read _ _ _ f).shift (c.reader.wire X s t 0 0) := by
  let idWire : Entries (QpBar p) Unit (.leaf X s) (.leaf X t) (.one (X := Book N)) :=
    fun _ _ _ y x => if y = x then 1 else 0
  have hw : Valid c.budget _ _ _ idWire :=
    .forward rfl (fun _ _ => lt.le) fun _ _ =>
      .of_bool rfl (fun _ _ _ => by unfold idWire; split <;> simp)
  let map (_ : L) : Unit := ()
  have q := hf.tensor (hw.pull map)
  rw [Probe.shift_eq,
    ← Probe.pull_scalar map (c.reader.wire _ _ _ _ _),
    show c.reader.wire X s t 0 0 = (c.reader.read _ _ _ idWire).price from rfl,
    Probe.scalar_unit_price, ← c.readerLaw.pull map hw, ← c.readerLaw.tensor hf (hw.pull map)]
  refine c.readerLaw.iso q (.refl _) (.refl _) (Equiv.prodPUnit _).symm ?_
    (fun _ => (add_zero _).symm) ?_
  · exact fun _ _ _ => ⟨fun e => ⟨e, trivial⟩, And.left⟩
  · exact fun l u => .of_forall fun i y x => by
      change (if y.2 = x.2 then _ else _) =
        f l u i y.1 x.1 * (if y.2 = x.2 then 1 else 0)
      rw [mul_ite, mul_one, mul_zero]

theorem amplify (w d k : ℝ) {a : EReal} {b : ℝ}
    (bound : ∀ᶠ n : ℕ in atTop, n • a + ↑w ≤ ↑(n * b + d + k * Real.log n)) :
    a ≤ b := by
  by_contra! h
  obtain ⟨x,bx,xa⟩ := EReal.exists_between_coe_real h
  have log : Tendsto (fun n : ℕ => Real.log n / n) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have lim : Tendsto (fun n : ℕ => ((d-w) + k * Real.log n) / n) atTop (𝓝 0) := by
    simp only [add_div, mul_div_assoc]
    simpa using
      ((tendsto_const_nhds (x := d-w)).div_atTop tendsto_natCast_atTop_atTop).add (log.const_mul k)
  have : x - b ≤ 0 := by
    refine ge_of_tendsto lim ?_
    filter_upwards [bound, eventually_gt_atTop 0] with n price hn
    replace price := (add_le_add (nsmul_le_nsmul_right xa.le n) le_rfl).trans price
    rw [← EReal.coe_nsmul, nsmul_eq_mul, ← EReal.coe_add] at price
    rw [le_div_iff₀' (by positivity), mul_sub]
    linarith only [EReal.coe_le_coe_iff.mp price]
  exact bx.not_ge (EReal.coe_le_coe (sub_nonpos.mp this))

public theorem done : Amir where
  amplifier := by
    intro p _ N c W T₀ X s t C D fst snd lt grade rank _ _ coef amp
    obtain ⟨w,hw⟩ := wire_finite lt grade rank
    refine amplify w D (factor T₀ C) ?_
    filter_upwards [eventually_ge_atTop 2, eventually_ge_atTop coef] with n hn hn'
    obtain ⟨L,fin,A,B,T,see,cash,f,a,b,u,see_ok,allow,hf,price,cheap⟩ :=
      amp n (by omega)
    obtain ⟨valid,read⟩ := addWire X lt hf
    rw [← hw, ← price, ← Probe.price_shift, ← Probe.mul_shift, ← read]
    refine recover hn allow ?_ ?_ u valid see_ok ?_
    · exact fun | .inl i => a i | .inr _ => fst
    · exact fun | .inl i => b i | .inr _ => snd
    intro center
    obtain ⟨J,fin,g,card,ok,sum⟩ := cheap center
    refine ⟨J,fin,g,card.trans ?_,ok, fun l v => ?_⟩
    · rw [sq]; exact Nat.mul_le_mul_left n hn'
    · filter_upwards [sum l v] with i hi y x
      exact (hi y.1 y.2 x.1 x.2).symm

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.RAIN.Amir
