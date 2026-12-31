module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Literal.Recognition
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Literal.Mero.Regular
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Literal.Mero.Span
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Literal.Panel.Intrinsic

/-!
# Interior comparison supplement

Rational regular matrices on the lifted chart with bounded derivative rank,
as discussed after `mixed:interior`. We don't require degree constraints,
just uniform exponential size. Use `Slow.good` also on transpose
(`Slow.twist`).

Reuses the method and parts of the proof of
`../Recognition` (`Scan.Concert.OK`).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Literal.Mero


open Filter Study BLine Reel Panel
open scoped Matrix

variable {p : ℕ} [Fact p.Prime] {S : StudyOf p} {X Y : Block}
local notation "K" => Cp p

structure Slow (V : Scan S) (b : Pin p) (G : Set (Pt V.P)) (r : ℕ) (C : ℝ)
    (M : Pt V.P → Ink X Y K) : Prop where
  guard : Guard b G
  nonneg : 0 ≤ C
  fields : ∀ᶠ E in stages p, ∀ k i j, Regular G E (fun x => M x k i j)
  bound : ∀ᶠ k in atTop, ∀ x ∈ G, Tally k (M x k) C
  rank (k) (x) : x ∈ G → (∀ i j, b.On x (fun y => M y k i j)) →
    let D := diff (fun i j => b.coef x (fun y => M y k i j))
    Dep r D ∧ Dep r Dᵀ

variable {V : Scan S} {b : Pin p} {G : Set (Pt V.P)} {r : ℕ} {C : ℝ}
  {M : Pt V.P → Ink X Y (Cp p)} (h : Slow V b G r C M)

include h

lemma Slow.twist : Slow V b G r C (fun x => (M x).transpose) where
  guard := h.guard
  nonneg := h.nonneg
  fields := h.fields.mono fun _ hh k i j => hh k j i
  bound := h.bound.mono fun _ hh x hx i j => hh x hx j i
  rank k x hx ho := (h.rank k x hx (fun i j => ho j i)).symm

private lemma onPin {x} (hx : x ∈ G) (k i j) : b.On x (fun y => M y k i j) :=
  h.fields.exists.elim fun _ hh => (hh k i j).on h.guard hx

private lemma thins : (V.fountain b G C M).Thins := by
  intro c ε he
  let δ := ε / (r+1)
  have hp : 0 < δ := by unfold δ; positivity
  obtain ⟨t,ht⟩ := rate p C (-c) hp
  simp only [neg_neg] at ht
  let d (k : ℕ) := ⌊δ*k⌋₊
  refine ⟨_,mul_pos b.pos t.pos,?_⟩
  rintro x ⟨hx,hg⟩
  change Pt V.P at x
  have len (k : ℕ) : r * d k ≤ ⌊ε*k⌋₊ := Nat.le_floor (by
    rw [Nat.cast_mul]
    calc
      _ ≤ (r+1:ℝ) * (δ*k) := by
        gcongr
        · linarith
        · exact Nat.floor_le (by positivity)
      _ = ε*k := by rw [← mul_assoc, show (r+1:ℝ)*δ = ε by unfold δ; field_simp])
  choose v sub gen using fun k => coeffSpan (h.rank k x hx (onPin h hx k)).1 (len k)
  refine ⟨Block.length ⟨ε,he⟩, fun k => Matrix.of fun i l => v k l i, le_rfl,?_,?_⟩
  · filter_upwards [h.fields,b.fieldOK V.P,stages_over hg] with E hf hE ho k i l
    change v k l i ∈ E
    rcases sub k l i with e | ⟨j,n,e⟩ <;> rw [e]
    · exact E.zero_mem
    · exact Pin.coef_mem hE ho (onPin h hx k i j)
        (fun y hd => (hf k i j).mem (h.guard hx hd)) n
  filter_upwards [h.bound,ht] with k hb ht y _ hd
  change Pt V.P at y
  change dist y x ≤ ‖b.a‖ * ‖t.a‖ at hd
  obtain ⟨u,rfl⟩ := b.exists_ball (hd.trans (mul_le_of_le_one_right b.pos.le t.lt_one.le))
  rw [b.dist_ball] at hd
  let dz := (b.ball x u).z - x.z
  have mem j :
      ∑ n ∈ Finset.range (d k), dz ^ (n+1) • (fun i => b.coef x (fun y => M y k i j) (n+1))
        ∈ Submodule.span K (Set.range (v k)) :=
    sum_mem fun n hn => Submodule.smul_mem _ _ (gen k j n (Finset.mem_range.mp hn))
  choose w hw using fun j => (Submodule.mem_span_range_iff_exists_fun _).mp (mem j)
  refine ⟨Matrix.of fun l j => w j l,fun i j => ?_⟩
  rw [Matrix.sub_apply,Matrix.sub_apply,Matrix.mul_apply,sub_sub,← dist_eq_norm]
  have hs : b.Small x (fun y => M y k i j) (Real.exp (C*k)) :=
    ⟨onPin h hx k i j,fun _ hd' => hb _ (h.guard hx hd') i j⟩
  have norm : ‖u.val‖ ^ (d k + 1) ≤ ‖t.a‖ ^ d k := by
    rw [pow_succ]
    refine (mul_le_of_le_one_right (by positivity) u.prop).trans ?_
    gcongr
    exact (mul_le_mul_iff_right₀ b.pos).mp hd
  have err := (hs.tail u (d k + 1)).trans ((mul_le_mul_of_nonneg_left norm
    (Real.exp_pos _).le).trans ht)
  rw [Finset.sum_range_succ',Pin.coef_initial hs.reg,pow_zero,mul_one,add_comm] at err
  exact le_trans (le_of_eq (congrArg (fun z => dist (M _ k i j) (M x k i j + z)) (by
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm (w _ _),
      mul_comm (dz ^ _)] using! congrFun (hw j) i))) err

theorem Slow.good {U : Region p} (hsub : U ⊆ V.dom)
    (valid : ∀ x, pt x ∈ U → V.focus x ∈ G) :
    (V.fountain b G C M).Good S U where
  self x := dist_self (α := Pt V.P) x
  symm x y := dist_comm (α := Pt V.P) x y
  triangle x y z := by change Pt V.P at x y z; exact dist_triangle_max x y z
  subset := fun _ hx => hx.1
  pos := lt_min b.pos (by norm_num)
  dense {x} hx ε hε := by
    obtain ⟨y,hy,hd⟩ := Metric.mem_closure_iff.mp (dense_good (x : Pt V.P)) _ (lt_min b.pos hε)
    erw [dist_comm,lt_min_iff] at hd
    exact ⟨y,⟨h.guard hx hd.1.le,hy⟩,hd.2.le⟩
  nonneg := h.nonneg
  bound := h.bound
  blue := by
    rintro x ⟨hx,hxg⟩
    filter_upwards [h.fields,stages_over hxg] with E hf he k i j
    exact (hf k i j).mem hx he
  thins := thins h
  thins_t := thins h.twist
  valid := valid _
  continuous hx ε he :=
    (Metric.tendsto_nhds.mp (V.continuousAt_focus (hsub hx)) ε he).mono fun _ hh => hh.le
  germs := by
    classical
    simp only [Scan.fountain,Finset.mem_insert,Finset.mem_singleton]
    rintro f (rfl|rfl)
    · exact V.reg_z.mono hsub
    · exact V.reg_u.mono hsub
  realizable := by
    classical
    intro B sub ha x δ d₀ d₁ y _ yd η he
    change Pt V.P at y
    change dist y (V.focus x) ≤ δ at yd
    change δ ≤ min ‖b.a‖ (1/2) at d₁
    filter_upwards [V.reproduce (sub.trans hsub) (ha _ (by simp [Scan.fountain]))
      (ha _ (by simp [Scan.fountain])) x d₀ (d₁.trans (min_le_right ..)) y yd he] with N hN L hL
    obtain ⟨t,tr,tf,td,tc⟩ := hN L hL
    have tv w : t w ∈ G :=
      h.guard (valid _ (sub w.2)) ((td w).trans (d₁.trans (min_le_left ..)))
    refine ⟨t,⟨tv,td,tc,?_⟩,?_,?_⟩
    · obtain ⟨r,hr,hz⟩ := L.reg_uniform tr.1 η he
      obtain ⟨s,hs,hu⟩ := L.reg_uniform tr.2 η he
      refine ⟨_,lt_min hr hs,fun v w hw => ?_⟩
      obtain ⟨⟨h₁,h₂⟩,h₃,h₄⟩ := (by simpa [Sheet.sep] using hw :
        (dist (L.z v) (L.z w) ≤ r ∧ dist (L.u v) (L.u w) ≤ r) ∧
          dist (L.z v) (L.z w) ≤ s ∧ dist (L.u v) (L.u w) ≤ s)
      exact max_le (hz v w h₁ h₂) ((mul_le_of_le_one_left dist_nonneg (by norm_num)).trans (hu v w h₃ h₄))
    · obtain ⟨_,hf⟩ := h.fields.exists
      exact fun k i j => (hf k i j).sheet h.guard tr tv
    · filter_upwards [tf,h.fields,stages_le] with E ht hf hl w hw
      exact ⟨⟨tv w,hl (ht w hw).1,hl (ht w hw).2⟩, fun k i j =>
        (hf k i j).mem (tv w) (ht w hw)⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Literal.Mero
