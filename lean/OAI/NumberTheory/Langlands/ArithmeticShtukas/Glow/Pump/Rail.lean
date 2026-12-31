module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow.Pump
public import OAI.NumberTheory.Langlands.LatticeModifications.Test.Pencil
import OAI.NumberTheory.Langlands.LatticeModifications.Test.Ranked.Rank
import OAI.NumberTheory.Langlands.DG.Exact
import OAI.NumberTheory.Langlands.Probe.Resolved

/-!
# Ghosts on unpaid labels, pumped from a paid Koszul rail

Fix a positive total fee a. To realize flow from width t−ar to t,
divide into N equal steps of fee e=a/N, with N chosen so large that the
small-credit hypothesis applies. Use the same rate r (unpaid width step
per fee) for the entire journey. Only one KS cube extends beyond the start.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow.Pump

open LatticeModifications DG Collapse _root_.CategoryTheory Cube

variable {ι σ : Type} {C : TriCat.{0}}

/-- Test of an unpaid width (in units H). -/
def At (S : Test ι) (H : ι → ℚ) (p : S.Packet) (t : ℚ) : Prop :=
  S.label p = t • H ∧ S.rank p = 1

/-- KS cubes with paid fee levels. No positivity assumption on the label step. -/
def Rails (S : Test ι) (n : ℕ) (H v : ι → ℚ) (r : ℚ) : Prop :=
  ∀ (x : ℚ) (e : ℚ≥0), ∃ W : Vtx (n+1) ⥤ S.Packet,
    S.null (tot W) ∧
    (∀ s, S.rank (W.obj s) = 1) ∧
    ∀ s, S.label (W.obj s) = x • H + (level s * (e:ℚ)) • (r • H - v)

structure Motor {S : Test ι} (m : ℚ≥0 → Mark S.T)
    (H v : ι → ℚ) (r : ℚ) : Prop where
  ranked : S.Ranked
  rate : 0 ≤ r
  law : Mark.Law m
  shift (d : ℚ≥0) (p : S.Packet) : S.rank p = 1 →
    ∃ q, S.label q = S.label p + (d:ℚ) • v ∧ S.rank q = 1 ∧
      Nonempty ((m d).obj (S.gen.obj p) ≅ S.gen.obj q)
  rails : ∃ n, Rails S n H v r

variable {S : Test ι} {A T : S.T.Obj ⥤ C}

/-- Small fee hypothesis for local generation.
Target evaluations are positive after paying.
Over all the widths encountered (and extending slightly to the left),
relief maps generate with the contact arrow.
-/
def Credit (P : Price C) (β : A ⟶ T) (m : ℚ≥0 → Mark S.T) (H v : ι → ℚ)
    (l t : ℚ) : Prop :=
  ∃ ε : ℚ, 0 < ε ∧
    ∀ ⦃y⦄, l ≤ y → y ≤ t → ∀ d : ℚ≥0, (d:ℚ) ≤ ε →
      ∀ q, S.label q = y • H - (d:ℚ) • v → S.rank q = 1 →
        P.High (-1/2) (T.obj (S.gen.obj q)) ∧
        Relief P β (m d) (S.gen.obj q)

variable {m : ℚ≥0 → Mark S.T} {H v : ι → ℚ} {r : ℚ} {n : ℕ}
  {P : Price C} {β : A ⟶ T}

variable [RoofLaw] [T.Additive]

private lemma single (motor : Motor m H v r) (rails : Rails S n H v r)
    (ex : TriCat.Exact (C := S.T.triCat) T)
    (x : ℚ) (e : ℚ≥0) (p q : S.Packet)
    (hp : At S H p (x + n * (e:ℚ) * r))
    (hq : At S H q (x + (n+1) * (e:ℚ) * r))
    (h : ∀ (k : ℕ), k ≤ n+1 → ∀ z,
      S.label z = (x + k * (e:ℚ) * r) • H - (k * (e:ℚ)) • v → S.rank z = 1 →
        P.High (-1/2) (T.obj (S.gen.obj z)) ∧ Relief P β (m (k • e)) (S.gen.obj z)) :
    Flow P β (m e) (S.gen.obj p) (S.gen.obj q) := by
  obtain ⟨W,hw,hr,hl⟩ := rails x e
  let U := W ⋙ S.gen
  have ribbon : Resolved (U ⋙ T) :=
    Cube.resolved_of_zero W (S.q.h ⋙ T)
      (fun _ _ _ _ _ t => ex (S.q.exact t))
      (ex.isZero (S.null_iff.mp hw))
  have source (s) :
      P.High (-1/2) (T.obj (U.obj s)) ∧
        Relief P β (m (level s • e)) (U.obj s) := by
    refine h (level s) (by have := level_add_codim s; omega) (W.obj s) ?_ (hr s)
    rw [hl, smul_sub, ← mul_smul, add_smul, add_sub_assoc]
  have lab s z (hz : At S H z (x + level s * (e:ℚ) * r)) :
      Nonempty ((m (level s • e)).obj (U.obj s) ≅ S.gen.obj z) := by
    obtain ⟨b,l,rk,⟨i⟩⟩ := motor.shift (level s • e) _ (hr s)
    refine ⟨i ≪≫ (motor.ranked.iso ?_ (rk.trans hz.2.symm)).some⟩
    rw [l,hl,hz.1]
    push_cast
    rw [nsmul_eq_mul, smul_sub, ← mul_smul, add_smul, add_assoc, sub_add_cancel]
  let t : Vtx (n+1) := fun _ => true
  have ht : level t = n+1 := by simp [t,level]
  have fin := (source t).2
  have endpoint := lab t q (by simpa [ht] using hq)
  rw [ht, succ_nsmul] at fin endpoint
  refine fin.step motor.law ribbon (fun s => (source s).1) ht ?_ endpoint.some
  intro s hs
  have mid := lab s p (by rwa [hs])
  rw [hs] at mid
  exact ⟨mid.some.symm⟩

omit [RoofLaw] in
private lemma parts (a : ℚ≥0) {ε : ℚ} (pos : 0 < ε) (k : ℕ) :
    ∃ (N : ℕ) (e : ℚ≥0),
      k ≤ N ∧ N • e = a ∧ k * (e:ℚ) ≤ ε := by
  obtain ⟨N,hN⟩ := exists_nat_gt (max (k:ℚ) (k * (a:ℚ) / ε))
  obtain ⟨hk,h⟩ := max_lt_iff.mp hN
  have hp : (0:ℚ) < N := lt_of_le_of_lt (Nat.cast_nonneg _) hk
  refine ⟨N,a/N,by exact_mod_cast hk.le, ?_, ?_⟩
  · have hp' : 0 < N := by exact_mod_cast hp
    rw [nsmul_eq_mul, mul_div_cancel₀]
    positivity
  · push_cast
    rw [← mul_div_assoc, div_le_iff₀ hp, mul_comm ε]
    exact ((div_lt_iff₀ pos).mp h).le

lemma Motor.flow (motor : Motor m H v r)
    (ex : TriCat.Exact (C := S.T.triCat) T)
    {t : ℚ} (a : ℚ≥0)
    (h : Credit P β m H v (t - 2*(a:ℚ)*r) t)
    {p q} (hp : At S H p (t - (a:ℚ)*r)) (hq : At S H q t) :
    Flow P β (m a) (S.gen.obj p) (S.gen.obj q) := by
  obtain ⟨n,rails⟩ := motor.rails
  obtain ⟨ε,pos,h⟩ := h
  obtain ⟨N,e,hN,rfl,small⟩ := parts a pos (n+1)
  push_cast at hp h
  rw [nsmul_eq_mul] at hp h
  let y (i : ℕ) := t - (N - (i:ℚ)) * e * r
  have exists_pkt (i) : ∃ c, At S H c (y i) ∧ (i = 0 → c = p) := by
    by_cases hi : i = 0
    · exact ⟨p, by simpa [hi,y] using hp, fun _ => rfl⟩
    · obtain ⟨c,hc⟩ := motor.ranked.realize (y i • H) _ zero_le_one
      exact ⟨c,hc,fun hi' => (hi hi').elim⟩
  choose c hit h0 using exists_pkt
  have hitN : At S H (c N) t := by simpa [y] using hit N
  rw [← h0 0 rfl]
  refine Flow.turn ?_ (motor.ranked.iso (hitN.1.trans hq.1.symm)
    (hitN.2.trans hq.2.symm)).some
  refine pump motor.law (x := fun i => S.gen.obj (c i)) ?_
  intro i hi
  refine single motor rails ex (y i - n * (e:ℚ) * r) e (c i) (c (i+1))
    (by rw [sub_add_cancel]; exact hit i)
    (by convert hit (i+1) using 1; simp only [y]; push_cast; ring) ?_
  intro k hk z l rz
  let x := y i - n * (e:ℚ) * r + k * (e:ℚ) * r
  have mono {u b : ℚ} (h : u ≤ b) : u * (e:ℚ) * r ≤ b * (e:ℚ) * r :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h e.2) motor.rate
  have hn : (n:ℚ) ≤ N := by exact_mod_cast (Nat.le_of_lt hN)
  have hn' : (i:ℚ)+1 ≤ N := by exact_mod_cast hi
  have hk' : (k:ℚ) ≤ n+1 := by exact_mod_cast hk
  refine h (y := x) ?_ ?_ (k • e) ?_ z ?_ rz
  · unfold x y
    linarith only [mono hn, mono (Nat.cast_nonneg i), mono (Nat.cast_nonneg k)]
  · unfold x y
    linarith only [mono hn', mono hk']
  · push_cast
    rw [nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right (show (k:ℚ) ≤ ↑(n+1) by exact_mod_cast hk) e.2).trans small
  · push_cast
    rw [nsmul_eq_mul]
    exact l

omit [RoofLaw]

lemma rails_of_pencil [Finite σ] {s : Lab.Stencil σ ι} {g : σ → ℕ}
    (p : S.Pencil g s)
    (along : ∀ x : ℚ, ∃ y, s.label y = x • H)
    {i : σ} {q : ℚ} (nq : 0 ≤ q) (dir : q • s.dir i = r • H - v) :
    Rails S (g i) H v r := by
  intro x e
  obtain ⟨y,hy⟩ := along x
  refine ⟨_, p.koszul y i (mul_nonneg e.2 nq), fun _ => p.rank _, ?_⟩
  intro t
  simp only [Functor.comp_obj, Probe.koszul_obj, p.label,
    Probe.Koszul.level_eq, nsmul_eq_mul]
  have im (a : ℚ) : s.mat (Probe.axis i a) = a • s.dir i := by
    classical
    have ed : Probe.axis i a = a • Euler.axis (k := ℚ) i := by
      ext j
      rw [Probe.axis_single, Euler.axis_eq_single]
      obtain rfl | h := eq_or_ne j i
      · simp
      · simp [h]
    rw [ed, map_smul, Lab.Stencil.mat, Euler.columns_axis]
  rw [← hy, ← dir]
  simp only [Lab.Stencil.label, map_add, im]
  rw [← mul_assoc, mul_smul, add_assoc]
  rfl

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow.Pump
