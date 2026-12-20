module
public import OAI.NumberTheory.BSD.RADCOM.C03.Clear.Defs
public import OAI.NumberTheory.BSD.RADCOM.C06.Split.Cylinder

/-!
# Quantitative descent from exact descent

Assume exact two-copy descent with unit-rank spectator. To compare `x` to a spectator-free
cut, vary a spectator and a cut; minimize lexicographically (distance, mass). Use meet/join
of two copies to deduce them equal. Apply exact descent.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Split
open Sheet Sheet.Cut Sheet.Ob OAI.NumberTheory.HeckeWeil.AR Filter
open scoped Topology

variable {W : Coh}

theorem gen_mul [W.Strict] (P A : W.C.Ob) : gen (P*A) = gen P * gen A := by
  have hs := (W.η.splits.split_on P A).src.symm
  change _ = (W.η.split P A).src at hs
  rw [Map.StrictMul.split_id P A (Map.Total.all _) (Map.Total.all _), Ob.src_id] at hs
  exact hs

structure Spectator (B : W.C.Ob) : Prop where
  neutral : W.Neutral B
  rank : W.r B = 1

def cost (P A : W.C.Ob) (x : W.G.Cut) (B : W.C.Ob) (y : W.G.Cut) : ℝ :=
  dist (x * (gen B).full) (gcyl B P A y)

/-- Exact and quantitative descent for clear cuts. -/
structure ExactDesc (W : Coh) : Prop where
  descend {P B : W.C.Ob} {y : W.G.Cut} :
    W.Neutral P → Spectator B → W.Clear (P*B) y →
    y * (gen B).full = gcyl B P B y →
      ∃ z, W.Clear P z ∧ y = z * (gen B).full

structure QuantDesc (W : Coh) : Prop where
  descend {P A : W.C.Ob} {x : W.G.Cut} :
    W.Neutral P → W.Neutral A → W.Clear (P*A) x →
    ∃ z, W.Clear P z ∧ dist x (z * (gen A).full) * W.r A ≤ cost P A x A x

/-- Compactness for cuts with unit spectator, plus basic closure and scaling. -/
structure DescLimits (W : Coh) : Prop where
  mul {P A} : W.Neutral P → W.Neutral A → W.Neutral (P*A)
  clear_bot {P} : W.Neutral P → W.Clear P ⊥
  clear_inf_sup {P x y} : W.Neutral P → W.Clear P x → W.Clear P y →
    W.Clear P (x ⊓ y) ∧ W.Clear P (x ⊔ y)
  right {P Q x} : W.Neutral P → W.Neutral Q → W.Clear P x →
    W.Clear (P*Q) (x * (gen Q).full)
  cyl {P B y} : W.Neutral P → W.Neutral B → W.Clear (P*B) y →
    W.Clear (P*B*B) (gcyl B P B y)
  scale {r : ℝ} : 0 < r → ∃ S, W.Neutral S ∧ W.r S = r
  limit {P A x} : W.Neutral P → W.Neutral A → W.Clear (P*A) x →
    ∀ (B : ℕ → W.C.Ob) (y : ℕ → W.G.Cut),
    (∀ n, Spectator (B n)) → (∀ n, W.Clear (P*B n) (y n)) →
    ∃ B' y', Spectator B' ∧ W.Clear (P*B') y' ∧
      ∃ f : Filter ℕ, f.NeBot ∧ f ≤ atTop ∧
        Tendsto (fun n => len (y n)) f (𝓝 (len y')) ∧
        Tendsto (fun n => cost P A x (B n) (y n)) f (𝓝 (cost P A x B' y'))

theorem _root_.OAI.NumberTheory.BSD.RADCOM.Coh.Clear.split_le_mul [W.Strict] {P A : W.C.Ob} {x} (hx : W.Clear (P*A) x) :
    x ≤ (gen P * gen A).full := gen_mul P A ▸ hx.le

end OAI.NumberTheory.BSD.RADCOM.Split
end
end

namespace OAI.NumberTheory.BSD.RADCOM.Split.DescProof
open Sheet Sheet.Cut Sheet.Ob OAI.NumberTheory.HeckeWeil.AR Filter
open scoped Topology

variable {W : Coh} {P A B : W.C.Ob} {x y : W.G.Cut}

private def options (P A : W.C.Ob) (x : W.G.Cut) : Set (ℝ × ℝ) :=
  {z | ∃ B y, Spectator B ∧ W.Clear (P*B) y ∧ z = (cost P A x B y, len y)}

private theorem compact (lim : DescLimits W) (hP : W.Neutral P) (hA : W.Neutral A)
    (hx : W.Clear (P*A) x) : IsCompact (options P A x) := by
  refine isCompact_iff_isSeqCompact.mpr ?_
  intro z hz
  choose b y hb hy e using hz
  obtain ⟨b', y', hb', hy', f, hf, ht, hl, hc⟩ := lim.limit hP hA hx b y hb hy
  refine ⟨_, ⟨b', y', hb', hy', rfl⟩, MapClusterPt.tendsto_subseq ?_⟩
  rw [funext e]
  exact (hc.prodMk_nhds hl).mapClusterPt.mono ht

private structure Best (P A : W.C.Ob) (x : W.G.Cut) (B : W.C.Ob) (y : W.G.Cut) : Prop where
  spec : Spectator B
  clear : W.Clear (P*B) y
  min {B' y'} : Spectator B' → W.Clear (P*B') y' → cost P A x B y ≤ cost P A x B' y'
  minor {B' y'} : Spectator B' → W.Clear (P*B') y' →
    cost P A x B' y' ≤ cost P A x B y → len y ≤ len y'

private theorem best (lim : DescLimits W) (hP : W.Neutral P) (hA : W.Neutral A)
    (hx : W.Clear (P*A) x) : ∃ B y, Best P A x B y := by
  obtain ⟨S, hS, eS⟩ := lim.scale (show (0 : ℝ) < 1 from one_pos)
  have h := compact lim hP hA hx
  obtain ⟨z, hz, hzmin⟩ := h.exists_isMinOn
    ⟨_, S, ⊥, ⟨hS, eS⟩, lim.clear_bot (lim.mul hP hS), rfl⟩ continuous_fst.continuousOn
  obtain ⟨_, ⟨⟨B, y, hB, hy, rfl⟩, hle⟩, hmin⟩ :=
    (h.inter_right (isClosed_le continuous_fst (continuous_const (y := z.1)))).exists_isMinOn
      ⟨z, hz, le_refl z.1⟩ continuous_snd.continuousOn
  change cost _ _ _ _ _ ≤ z.1 at hle
  exact ⟨B, y, hB, hy,
    fun hs hc => hle.trans (hzmin ⟨_, _, hs, hc, rfl⟩),
    fun hs hc hcst => hmin ⟨⟨_, _, hs, hc, rfl⟩, hcst.trans hle⟩⟩

variable [W.Strict]

private theorem cost_right (hx : W.Clear (P*A) x) (hy : W.Clear (P*B) y) (D : W.C.Ob) :
    cost P A x (B*D) (y * (gen D).full) = cost P A x B y * W.r D := by
  unfold cost gcyl
  rw [gen_mul, cyl_mul_right hy.split_le_mul le_rfl, full_mul, ← mul_assoc,
    dist_mul_right (mul_le_full hx.split_le_mul le_rfl) (cyl_le_full ..) le_rfl]
  rfl

private theorem cost_left (hx : W.Clear (P*A) x) (hy : W.Clear (P*B) y) (D : W.C.Ob) :
    cost P A x (D*B) (gcyl B P D y) = cost P A x B y * W.r D := by
  unfold cost gcyl
  rw [gen_mul, cyl_cyl' hy.split_le_mul, ← cyl_cyl hy.split_le_mul]
  rw [full_mul, ← mul_assoc, ← cyl_prod hx.split_le_mul le_rfl,
    dist_cyl (mul_le_full hx.split_le_mul le_rfl) (cyl_le_full ..)]
  rfl

private theorem cost_submod (A : W.C.Ob) (x : W.G.Cut) {z}
    (hy : W.Clear (P*B) y) (hz : W.Clear (P*B) z) :
    cost P A x B (y ⊓ z) + cost P A x B (y ⊔ z) ≤ cost P A x B y + cost P A x B z := by
  let : W.G.FlatRects := ProductLength.flatRects
  unfold cost gcyl
  rw [cyl_inf hy.split_le_mul hz.split_le_mul, cyl_sup]
  simp only [Cut.dist_eq]
  simpa using d1_sort (x * (gen B).full) (x * (gen B).full) (gcyl B P A y) (gcyl B P A z)

private theorem rank_mul (S T : W.C.Ob) : W.r (S*T) = W.r S * W.r T := by
  change (gen _).rk = (gen S).rk * (gen T).rk
  rw [gen_mul, Ob.rk_mul]

private theorem tie (lim : DescLimits W) (hP : W.Neutral P) (hx : W.Clear (P*A) x)
    (h : Best P A x B y) :
    y * (gen B).full = gcyl B P B y := by
  have hB := h.spec.neutral
  have sBB : Spectator (B*B) :=
    ⟨lim.mul hB hB, by rw [rank_mul, h.spec.rank, one_mul]⟩
  have hl : W.Clear (P*(B*B)) (y * (gen B).full) := by
    rw [← mul_assoc]; exact lim.right (lim.mul hP hB) hB h.clear
  have hr : W.Clear (P*(B*B)) (gcyl B P B y) := by
    rw [← mul_assoc]; exact lim.cyl hP hB h.clear
  obtain ⟨hi, hs⟩ := lim.clear_inf_sup (lim.mul hP sBB.neutral) hl hr
  have sub := cost_submod A x hl hr
  rw [cost_right hx h.clear, cost_left hx h.clear, h.spec.rank, mul_one] at sub
  have le := h.minor sBB hi (by linarith only [sub, h.min sBB hs])
  have el : len (y * (gen B).full) = len y :=
    (Cut.len_mul h.clear.le le_rfl).trans (show len y * W.r B = _ by rw [h.spec.rank, mul_one])
  have er : len (gcyl B P B y) = len y :=
    (len_cyl h.clear.split_le_mul _).trans (show len y * W.r B = _ by rw [h.spec.rank, mul_one])
  exact (eq_of_len inf_le_left (el.le.trans le)).symm.trans
    (eq_of_len inf_le_right (er.le.trans le))

/-- Quantitative descent from exact. -/
public theorem quantDesc (lim : DescLimits W) (hex : ExactDesc W) : QuantDesc W where
  descend {P A x} hP hA hx := by
    obtain ⟨B, y, h⟩ := best lim hP hA hx
    obtain ⟨z, hz, e⟩ := hex.descend hP h.spec h.clear (tie lim hP hx h)
    have c : cost P A x B y = dist x (z * (gen A).full) := by
      rw [cost, e, gcyl, cyl_prod hz.le le_rfl,
        dist_mul_right hx.split_le_mul (mul_le_full hz.le le_rfl) le_rfl]
      change _ * W.r B = _
      rw [h.spec.rank, mul_one]
    refine ⟨z, hz, ?_⟩
    rcases (show 0 ≤ W.r A from rk_nonneg _).eq_or_lt with hr|hr
    · rw [← hr, mul_zero]; exact dist_nonneg
    obtain ⟨S, hS, eS⟩ := lim.scale (inv_pos.mpr hr)
    have hs : Spectator (A*S) :=
      ⟨lim.mul hA hS, by rw [rank_mul, eS, mul_inv_cancel₀ hr.ne']⟩
    have test : W.Clear (P * (A*S)) (x * (gen S).full) := by
      rw [← mul_assoc]; exact lim.right (lim.mul hP hA) hS hx
    have le := h.min hs test
    rw [cost_right hx hx, eS, c, ← div_eq_mul_inv] at le
    exact (le_div_iff₀ hr).mp le

/-- It is enough to produce a good retention with the given spectator, in which the cut
is retained. -/
public theorem exactDesc (ret : ReturnsRetained W)
    (h : ∀ (P B : W.C.Ob) (y : W.G.Cut), W.Neutral P → Spectator B → W.Clear (P*B) y →
      y * (gen B).full = gcyl B P B y →
      ∃ R : Retention B, R.Good ∧ R.Keep P y) : ExactDesc W where
  descend {P B y} hP hB hy e := by
    obtain ⟨R, hr, hk⟩ := h P B y hP hB hy e
    obtain ⟨f, g, back, -, old, cyl, -⟩ := ret R hr hP.bundle hB.neutral.bundle
      (fun _ : Unit => y) (fun _ => hy.reg)
    have he : g (gcyl B P B y) = y := e ▸ old ()
    exact ⟨f y, ⟨back.reg hk, hP, (back.deg hk).trans hy.eq⟩, he.symm.trans (cyl _ hk)⟩

end OAI.NumberTheory.BSD.RADCOM.Split.DescProof
