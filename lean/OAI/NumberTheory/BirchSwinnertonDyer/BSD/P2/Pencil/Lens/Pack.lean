module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pencil.Lens.Turn

/-!
# Uniform convergence and the coefficient estimates
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pencil.Lens

open PowerSeries Filter Real

variable {P : Pencil} {e : P.Lens}

namespace Sky

variable {g : e.Guide} (s : Sky g)

structure Primed (q : ℝ) : Prop where
  beam (k) : s.Fee (e.beam s.x k) q
  rise (k) : ∃ f, s.Fee f q ∧ g.glyph s.x s.i k = e.T s.x s.i * f

namespace Primed

variable {s} {q : ℝ} (h : s.Primed q)
include h

lemma mono {r} (hr : q ≤ r) : s.Primed r where
  beam k := (h.beam k).mono hr
  rise k := by
    obtain ⟨f,hf,ef⟩ := h.rise k
    exact ⟨_, hf.mono hr, ef⟩

lemma one (j : ℕ) : s.Pack j 1 (j*q) := by
  induction j with
  | zero =>
    simpa using s.pack_zero (f := 1) (r := 0) (by rw [map_one]; exact s.cost_one)
  | succ j ih =>
    rintro (_|⟨k,L⟩)
    · simp [word_nil,read,s.cost_zero]
    obtain ⟨f,hf,ef⟩ := h.rise k
    have hr := hf ih
    rw [mul_one] at hr
    rw [one_mul, word_cons, ef, mul_assoc, read_T, Nat.cast_succ, add_comm, add_mul, one_mul]
    exact hr L

variable {d δ : ℝ} (hδ : δ ∈ Set.Ioc (0:ℝ) 1) (hd : 0 ≤ d)
include hδ hd

lemma pow {k} (hc : s.Cost (e.c s.x k) d) (n j : ℕ) :
    s.Pack j (e.beam s.x k ^ n)
      (j * (q - log δ * s.arch) + n * (d + δ * s.arch)) := by
  induction n generalizing j with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul, add_zero]
    rw [sub_eq_add_neg]
    exact (h.one j).mono (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg
        (log_nonpos hδ.1.le hδ.2) s.arch_nonneg))) (Nat.cast_nonneg _))
  | succ n ih =>
    have b := hc.fee (ih j)
    obtain ⟨f,hf,ef⟩ := h.rise (.some k)
    have e1 : e.beam s.x k = C (e.c s.x k) + e.T s.x s.i * f := by
      rw [← ef]
      exact (add_sub_cancel ..).symm
    rw [pow_succ']
    nth_rw 1 [e1]
    rw [add_mul, mul_assoc, Nat.cast_succ, add_mul, one_mul]
    refine (b.add hδ.1 ?_).mono (by linarith)
    cases j with
    | zero =>
      exact s.pack_zero (by rw [map_mul, constant_T, zero_mul]; exact s.cost_zero _)
    | succ j =>
      exact (hf (ih j)).rise.mono (by push_cast; linarith)


lemma estimate (hd' : s.v.abs (e.c s.x e.binary) ≤ exp d)
    (n j : ℕ) (m : P.HMon n) :
    s.Cost (coeff j (s.series n (P.uMon m.1)))
      (q + (j * (q - log δ * s.arch) + n * (d + δ * s.arch))) := by
  obtain ⟨k,l,hl,eq⟩ := e.decompose m
  rw [View.series_eq, eq]
  have hc : s.Cost (e.c s.x e.binary) d := ⟨(h.beam _).constant.1, hd'⟩
  refine (h.beam k (h.pow hδ hd hc l j)).cost.mono ?_
  exact add_le_add le_rfl (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hl) (add_nonneg hd (mul_nonneg hδ.1.le s.arch_nonneg))))

end Primed

def atV (p : Pole) := p (.inl s.v)

lemma atV_add (p q) : s.atV (p+q) = s.atV p + s.atV q := rfl

structure Bright (p : Pole) : Prop where
  coord (k) : s.Cost (e.c s.x k) (s.atV p)
  back : s.v.abs (g.b s.x s.i)⁻¹ ≤ exp (s.atV p)

end Sky


namespace Guide

variable (g : e.Guide)

private lemma eval_fee {p : Pole} (hp : 0 ≤ p) (f : e.R) :
    ∃ q, ∀ᶠ F : Level in atTop, ∀ s : Sky g, F.toIntermediateField ≤ s.F → s.Bright p →
      s.Fee (e.eval s.x s.x f) (s.atV q) := by
  induction f using e.R_induction with
  | right i =>
    refine ⟨p+Pole.H, .of_forall (fun _ s _ h ↦ ?_)⟩
    have r : s.Fee (e.T s.x i) (s.atV p) := (s.fee_glyph (.some i)).mono (hp _)
    rw [eval_right, ← sub_add_cancel (e.beam s.x i) (C (e.c s.x i))]
    exact r.add (h.coord i).fee
  | left i =>
    exact ⟨p, .of_forall (fun _ s _ h ↦ (h.coord i).fee)⟩
  | scalar a =>
    refine ⟨Pole.growth a, ?_⟩
    filter_upwards [Level.eventually_mem a] with F hF s h _
    exact Sky.Cost.fee ⟨h hF, Pole.Fits.self a s.v⟩
  | add f k hf hk =>
    obtain ⟨q,hq⟩ := hf
    obtain ⟨r,hr⟩ := hk
    refine ⟨q ⊔ r + Pole.H, ?_⟩
    filter_upwards [hq, hr] with F h1 h2 s hs h
    rw [map_add, Sky.atV_add]
    exact ((h1 s hs h).mono (le_max_left ..)).add ((h2 s hs h).mono (le_max_right ..))
  | mul f k hf hk =>
    obtain ⟨q,hq⟩ := hf
    obtain ⟨r,hr⟩ := hk
    refine ⟨q+r, ?_⟩
    filter_upwards [hq, hr] with F h1 h2 s hs h
    rw [map_mul]
    exact (h1 s hs h).mul (h2 s hs h)

private lemma batch_fee {p : Pole} (hp : 0 ≤ p) {ι : Type} [Finite ι] (f : ι → e.R) :
    ∃ q, ∀ᶠ F : Level in atTop, ∀ s : Sky g, F.toIntermediateField ≤ s.F → s.Bright p →
      ∀ i, s.Fee (e.eval s.x s.x (f i)) (s.atV q) := by
  choose r hr using fun i ↦ g.eval_fee hp (f i)
  obtain ⟨q,hq⟩ := (Set.finite_range r).bddAbove
  refine ⟨q, ?_⟩
  filter_upwards [eventually_all.mpr hr] with F h1 s hs h i
  exact (h1 i s hs h).mono (hq (Set.mem_range_self i) _)


lemma prepare {p : Pole} (hp : 0 ≤ p) :
    ∃ q : Pole, 0 ≤ q ∧ ∀ᶠ F : Level in atTop, ∀ s : Sky g, F.toIntermediateField ≤ s.F → s.Bright p →
      s.Primed (s.atV q) := by
  choose w hw using fun ik : P.Ray × Option P.Ray ↦ g.glyph_eq (i := ik.1) ik.2
  obtain ⟨a, ha⟩ := g.batch_fee hp e.right
  obtain ⟨_, hb⟩ := g.batch_fee hp g.B
  obtain ⟨c, hc⟩ := g.batch_fee hp w
  let r := p + Pole.H
  let q := (a ⊔ (c+r+r))⁺
  have h1 : a ≤ q := le_sup_left.trans (le_posPart _)
  have h2 : c+r+r ≤ q := le_sup_right.trans (le_posPart _)
  refine ⟨q, posPart_nonneg _, ?_⟩
  filter_upwards [ha, hb, hc] with F ha' hb' hc' s hs h
  have fi : s.Fee (g.inv s.x s.i) (s.atV r) := by
    have hm : g.b s.x s.i ∈ s.F := (hb' s hs h s.i).constant.1
    have ht : s.Fee (-g.tail s.x s.i) 0 := (s.fee_glyph none).neg
    rw [g.inv_eq s.chosen, sub_eq_add_neg]
    have he : s.Cost (g.b s.x s.i)⁻¹ (s.atV p) := ⟨inv_mem hm, h.back⟩
    exact he.fee.mul (by simpa [Sky.arch] using s.fee_one.add ht)
  refine ⟨fun k ↦ (ha' s hs h k).mono (h1 _), fun k ↦ ?_⟩
  exact ⟨_, (((hc' s hs h (s.i,k)).mul fi).mul fi).mono (h2 _),
    hw (s.i,k) s.x s.chosen⟩

/-- Also needed: a crude all-places estimate for any one fixed parameter
from these charts (here `v` may differ from a place used to choose it). -/
lemma coarse (a : e.View) (ha : g.b a.x a.i ≠ 0) :
    ∃ p : Pole, 0 ≤ p ∧ ∃ F : Level,
      ∀ (n j : ℕ) (m : P.HMon n) (v : AbsPlace),
        coeff j (a.series n (P.uMon m.1)) ∈ F.toIntermediateField ∧
        v.abs (coeff j (a.series n (P.uMon m.1))) ≤
          exp (((j : ℝ) + n + 1) * p (.inl v)) := by
  obtain ⟨p,hp,hc,hb⟩ :
      ∃ p : Pole, 0 ≤ p ∧ (∀ k, p.Fits (e.c a.x k)) ∧ p.Fits (g.b a.x a.i)⁻¹ := by
    obtain ⟨d,hd⟩ := (Set.finite_range (fun k ↦ Pole.growth (e.c a.x k))).bddAbove
    refine ⟨(d ⊔ Pole.growth ((g.b a.x a.i)⁻¹))⁺, posPart_nonneg _, fun k ↦ ?_,
      (Pole.Fits.self _).mono (le_sup_right.trans (le_posPart _))⟩
    exact (Pole.Fits.self _).mono (((hd (Set.mem_range_self k)).trans le_sup_left).trans
      (le_posPart _))
  obtain ⟨q,hq,h⟩ := g.prepare hp
  obtain ⟨F,hF,hmem⟩ := (h.and (Level.eventually_mem_all (e.c a.x))).exists
  refine ⟨q ⊔ (p + Pole.H), hq.trans le_sup_left, F, fun n j m v ↦ ?_⟩
  let s : Sky g := ⟨a,ha,v,F.toIntermediateField⟩
  have prim := hF s le_rfl ⟨fun k ↦ ⟨hmem k, hc k v⟩, hb v⟩
  refine (prim.estimate (δ := 1) ⟨zero_lt_one,le_rfl⟩ (hp (.inl v)) (hc _ v) n j m).mono ?_
  rw [log_one, zero_mul, sub_zero, one_mul, add_mul, one_mul, add_mul]
  conv_rhs => rw [add_comm]

  exact add_le_add (le_max_left ..) (add_le_add
    (mul_le_mul_of_nonneg_left (le_max_left ..) (Nat.cast_nonneg _))
    (mul_le_mul_of_nonneg_left (le_max_right ..) (Nat.cast_nonneg _)))

/-- Regular parameter with a well-conditioned denominator. -/
def Picked (x : e.FieldOfView) (i : P.Ray) (v : AbsPlace) : Prop :=
  g.b x i ≠ 0 ∧ v.abs (g.b x i)⁻¹ ≤ exp (log (Fintype.card P.Ray) * Pole.H (.inl v))


end Guide

/-- Intrinsically sized row at a chosen place. -/
def View.Valid (a : e.View) (v : AbsPlace) (q : ℝ) (F : IntermediateField ℚ Qbar) : Prop :=
  ∀ δ ∈ Set.Ioc (0:ℝ) 1, ∀ (n j : ℕ) (m : P.HMon n),
    coeff j (a.series n (P.uMon m.1)) ∈ F ∧
    v.abs (coeff j (a.series n (P.uMon m.1))) ≤
      exp (q + (j * (q - log δ * Pole.H (.inl v)) + n * (δ * Pole.H (.inl v))))

lemma sharp (g : (e : P.Lens) → e.Guide) :
    ∃ q : Pole, 0 ≤ q ∧ ∀ᶠ E : Level in atTop,
      ∀ F ≥ E.toIntermediateField, ∀ (e : P.Lens) (a : e.View) (v : AbsPlace),
      (∀ k, e.c a.x k ∈ F) →
      e.Normal a.x v → (g e).Picked a.x a.i v → a.Valid v (q (.inl v)) F := by
  let p := P.lFee ⊔ (log (Fintype.card P.Ray) • Pole.H)
  have hp : 0 ≤ p := P.lFee_nonneg.trans le_sup_left
  choose q hq h using fun e ↦ (g e).prepare hp
  obtain ⟨d,hd⟩ := (Set.finite_range q).bddAbove
  refine ⟨d⁺, posPart_nonneg _, ?_⟩
  filter_upwards [eventually_all.mpr h] with E hF F le e a v mem normal pick δ hδ n j m
  let s : Sky (g e) := ⟨a,pick.1,v,F⟩
  have bright : s.Bright p := ⟨fun k ↦
    ⟨mem k, (normal.c_le k).trans (exp_le_exp.mpr (le_max_left ..))⟩,
    pick.2.trans (exp_le_exp.mpr (le_max_right ..))⟩
  have prim : s.Primed (d⁺ (.inl v)) :=
    (hF e s le bright).mono (((hd (Set.mem_range_self e)).trans (le_posPart _)) _)
  have hbin : s.v.abs (e.c s.x e.binary) ≤ exp 0 := by rw [exp_zero]; exact normal.binary_le
  have he := prim.estimate hδ le_rfl hbin n j m
  rw [zero_add] at he
  exact he

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pencil.Lens
