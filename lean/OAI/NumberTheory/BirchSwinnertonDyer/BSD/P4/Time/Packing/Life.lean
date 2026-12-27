module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Time.Packing.Course
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Time.Packing.Sink
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.GuardBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Double.CoverM.CompactBV.Allowance
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PaddingCut

/-!
# Colors of narrow bumps

For each color at a common finite level, reproduce its strip on
all colors to make a scalar bump. Use the guard separating that
color from the others to inherit detection from the scalar bump.
The guard can be computed on the broad profiles on both sides,
hence has controlled width by P2 guard results.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.Time.Packing
open P2 BSD.Bound
open SharedCat
open scoped Cut

variable {ι : Type} {u : ι → ℝ}

lemma Saved.weaken {s h p} (k : Saved s h p) {g} (le : h ≤ g) : Saved s g p := by
  induction k with
  | zero => exact .zero
  | add _ _ r a b => exact .add (a le) (b le) r
  | split pu pv cv r pf test l save => exact .split pu pv cv r pf test (l.trans le) save
  | atom pu pq cq r a ha hb => exact .atom pu pq cq r a (ha.trans le) (hb.trans le)

/-- Target for a family of gaps relative to the initial seam. -/
def Light (u : ι → ℝ) (s p : ι → Seam) : Prop :=
  ∃ h, ExpLin u h ∧ ∀ i, Saved (s i) (h i) (p i)

/-- Small positive d, with only log cost controlled. -/
structure Narrow (u d : ι → ℝ) : Prop where
  pos : ∀ i, 0 < d i
  small : ∀ i, d i ≤ 1 / 10000
  cheap : ExpLin u (fun i => Real.log ((d i)⁻¹))

/-- Key scalar-bump estimate, proved via Müntz. -/
def Lifeline : Prop :=
  ∀ {ι : Type} {u x d : ι → ℝ} {s p : ι → Seam},
    Controlled u s → Lin u x → Narrow u d → Controlled u p →
    (∀ i, 0 ≤ p i) → (∀ i t g h, p i ⟨t, g⟩ = p i ⟨t, h⟩) →
    Light u s (fun i => bump (p i) (x i) (d i))

variable {s p : ι → Seam}

private lemma uniform {J : Type} {r : J → ι} {B : J → Seam}
    (h : Light (u ∘ r) (s ∘ r) B) :
    ∃ g, ExpLin u g ∧ ∀ j, Saved (s (r j)) (g (r j)) (B j) := by
  obtain ⟨g, hg, k⟩ := h
  obtain ⟨C, hC, b⟩ := hg.bound
  refine ⟨fun i => Real.exp (C * (1 + |u i|)), ?_, fun j => (k j).weaken (le_of_abs_le (b j))⟩
  exact (Lin.const_mul C ((Lin.const u 1).add (Lin.refl u).abs)).exp

private def copy (p : Seam) (c : GQ) : Seam :=
  .ofRaw (fun z => p ⟨z.t, c⟩)
    ⟨Classical.ofNonempty, fun x y h => by
      have ht : x.t = y.t := by simpa using congrArg TimeType.t h
      simp [ht]⟩
    (let ⟨_, ha, h⟩ := p.smooth
     ⟨_, ha, h.decay.reindex (fun _ => c)⟩)

private lemma scalar (p c F) : (copy p c).AtLevel F := by
  intro x y h
  have ht : x.t = y.t := by simpa using congrArg TimeType.t h
  change p ⟨x.t, c⟩ = p ⟨y.t, c⟩
  rw [ht]

private lemma copied (hp : Controlled u p) (c : ι → GQ) :
    Controlled u (fun i => copy (p i) (c i)) := by
  obtain ⟨_, a, ha, h⟩ := hp
  exact ⟨⟨Classical.ofNonempty, fun i => scalar _ _ _⟩, a, ha, ⟨
    fun i => (h.decay i).decay.reindex (fun _ => c i),
    fun n => Seam.expLin_norm_of_le (h.norm n)
      (fun i => (h.decay i).decay.norm_reindex (fun _ => c i) n)⟩⟩

private lemma piece_saved {s p q : Seam} {x d h}
    (hp : 0 ≤ p) (hq : 0 ≤ q) (r : apart q p) (c : q.Compact)
    {f : Pole} (pf : 0 ≤ f) (test : costEdges q p f)
    (k : Saved s h (bump (p + q) x d)) :
    Saved s (h + mass f) (bump p x d) := by
  refine .split (v := bump q x d) (bump_nonneg hp) (bump_nonneg hq)
    (Seam.subcompact c (bump_nonneg hq) (bump_le hq)) ?_ pf ?_ le_rfl ?_
  · intro z
    rcases r z with eq | eq <;> simp [bump, eq]
  · rw [Seam.costEdges_pole] at test ⊢
    exact test.weaken ⟨bump_le hq, le_rfl, le_rfl⟩ ⟨bump_le hp, le_rfl, le_rfl⟩
  · rw [← show bump (p + q) x d = bump p x d + bump q x d by ext; simp [bump, mul_add]]
    exact k

private lemma left {x d : ι → ℝ} {a b : Cut (Ctrl u Seam)}
    (ha : edge a.val) (hb : edge b.val) (r : apart b.val a.val)
    (k : Light u s (fun i => bump (a.val i + b.val i) (x i) (d i))) :
    Light u s (fun i => bump (a.val i) (x i) (d i)) := by
  obtain ⟨f, t⟩ := RefinesPole.exists_costEdges_ctrl Pole hb ha r
  obtain ⟨h, hh, k⟩ := k
  exact ⟨_, hh.add (mass f.val).expLin, fun i =>
    piece_saved (a.2 i) (b.2 i) (r i) (Seam.Short.compact hb i) (f.2 i) (t i) (k i)⟩

variable {x d : ι → ℝ}

private lemma one_color (save : Lifeline) (hs : Controlled u s)
    (hx : Lin u x) (hd : Narrow u d) (hp : Controlled u p)
    (pos : ∀ i, 0 ≤ p i) (short : Seam.Short u p)
    {F} (level : ∀ i, (p i).AtLevel F) (g : ι → F.G) :
    Light u s (fun i => bump ((p i).color F (g i)) (x i) (d i)) := by
  classical
  choose c hc using fun i => F.surjective_res (g i)
  let v i := copy (p i) (c i)
  let a : Cut (Ctrl u Seam) := ⟨⟨_, hp.seam_color F g⟩, fun i => Seam.color_nonneg (pos i) _ _⟩
  have hv : Controlled u v := copied hp c
  have sv : Seam.Short u v :=
    let ⟨L, hl, k⟩ := short
    ⟨L, hl, fun i z h => k i ⟨_, c i⟩ h⟩
  have pv : ∀ i, 0 ≤ v i := fun i z => pos i ⟨z.t, c i⟩
  have av i z : (a.val i) z = if F.res z.g = g i then v i z else 0 := by
    rw [show a.val i = (p i).color F (g i) from rfl, Seam.color_apply]
    split
    · rename_i eq
      change p i z = p i ⟨z.t, c i⟩
      apply level
      ext <;> simp [hc, eq]
    · rfl
  let b : Cut (Ctrl u Seam) := ⟨⟨_, hv.sub a.val.controlled⟩, fun i =>
    sub_nonneg.mpr (show a.val i ≤ v i from fun z => by
      rw [av]; split; exact le_rfl; exact pv i z)⟩

  have sa : Seam.Short u a.val := short.color F g
  apply left (a := a) (b := b) sa (sv.sub sa)
  · intro i z
    change v i z - (a.val i) z = 0 ∨ (a.val i) z = 0
    rw [av]
    split <;> simp
  · simp_rw [show ∀ i, a.val i + b.val i = v i from fun _ => add_sub_cancel _ _]
    exact save hs hx hd hv pv (fun _ _ _ _ => rfl)

private lemma narrow_comp (h : Narrow u d) {J : Type} (r : J → ι) :
    Narrow (u ∘ r) (d ∘ r) :=
  ⟨fun _ => h.pos _, fun _ => h.small _, h.cheap.comp r⟩

private lemma colors (save : Lifeline) (hs : Controlled u s)
    (hx : Lin u x) (hd : Narrow u d) (hp : Controlled u p)
    (pos : ∀ i, 0 ≤ p i) (short : Seam.Short u p) :
    Light u s (fun i => bump (p i) (x i) (d i)) := by
  classical
  obtain ⟨F, level⟩ := hp.seam_level
  let r : ι × F.G → ι := Prod.fst
  obtain ⟨h, hh, k⟩ := uniform (r := r) (one_color save (hs.comp r) (hx.comp r) (narrow_comp hd r)
    (hp.comp r) (fun _ => pos _) (short.reindex r (.refl _)) (fun i => level (r i)) Prod.snd)
  refine ⟨_, hh, fun i => ?_⟩
  let := Fintype.ofFinite F.G
  let B g := bump ((p i).color F g) (x i) (d i)
  have e g z : B g z = if F.res z.g = g then bump (p i) (x i) (d i) z else 0 := by
    by_cases eq : F.res z.g = g <;> simp [B, bump, eq]
  dsimp only
  rw [show bump (p i) (x i) (d i) = ∑ g, B g by ext; simp [e]]
  apply Saved.sum (f := B) _ (fun g _ => k (i, g))
  intro g _ g' _ ne z
  rw [e, e]
  by_cases eq : F.res z.g = g <;> simp [eq, ne]

lemma Fleet.light (f : Fleet u) (save : Lifeline) (hs : Controlled u s) :
    Light u s f.gap := by
  have hd : Narrow u (fun i => (f.g i).d (f.r i)) := by
    refine ⟨fun _ => Ticks.d_pos .., fun _ => Ticks.d_le_const .., ?_⟩
    simp_rw [Ticks.log_inv_d]
    exact (f.costr.abs.add f.loss).add (.const ..)
  let J := Σ i, {t // |t| ≤ f.L i + 1}
  let r : J → ι := Sigma.fst
  have hx : Lin (u ∘ r) (fun j => j.2.val) :=
    ((f.costL.add (.const ..)).comp r).of_le' (fun j => j.2.property)
  obtain ⟨_, hh, k⟩ := uniform (r := r) (colors save (hs.comp r) hx (narrow_comp hd r)
    (f.costp.comp r) (fun _ => f.hp _) (f.short.reindex r (.refl _)))
  refine ⟨_, hh, fun i => ?_⟩
  unfold Fleet.gap strips
  apply Saved.sum
  · intro n _
    by_cases e : |(f.g i).atBin n| ≤ f.L i + 1
    · exact k ⟨i, _, e⟩
    suffices eq : strip (f.g i) (f.r i) (f.p i) n = 0 by rw [eq]; exact .zero
    ext z
    change bump _ _ _ z = 0
    by_contra h
    obtain ⟨lo, hi⟩ := bump_support h
    have b := abs_le.mp ((f.rad i).bound (f.hp i) (right_ne_zero_of_mul h))
    have := hd.small i
    exact e (abs_le.mpr ⟨by linarith, by linarith⟩)
  · intro n _ m _ ne z
    by_contra! both
    exact ne ((strip_unique _ _ both.1).symm.trans (strip_unique _ _ both.2))

end BSD.P4.Time.Packing

/-!
# Cheap compensation via Müntz
-/

namespace BSD.P4.Time.Packing
open P2 _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound
open SharedCat
open scoped Cut

variable {ι : Type} {u : ι → ℝ}

open Double.CoverM Real

variable {x d : ι → ℝ} {s p : ι → Seam}

private lemma bump_cost (hd : ExpLin u (fun i => (d i)⁻¹)) (hp : Controlled u p) :
    Controlled u (fun i => bump (p i) (x i) (d i)) := by
  obtain ⟨⟨F, hF⟩, a, ha, h⟩ := hp
  have k i :
      let f := fun _ : GQ => hat (x i) (d i)
      P1.HasDecay 0 f ∧ ∀ n, P1.decayNorm 0 n f ≤ P1.plateauCost n (d i)⁻¹ (d i)⁻¹ := by
    dsimp [hat]
    convert P1.decay_trPlateau _ _ _ _ using 1
    ring_nf
  refine ⟨⟨F, fun i => bump_level (hF i)⟩, 0 + a, by simpa using ha, ⟨?_, ?_⟩⟩
  · intro i
    unfold Profile.HasDecay bump
    rw [Seam.signal_win]
    exact (k i).1.mul (h.decay i)
  · intro n
    refine Seam.expLin_norm_of_le (((ExpLin.const u (2 ^ n)).mul (hd.plateauCost hd n)).mul
      (h.norm n)) ?_
    intro i
    rw [Profile.decayNorm, bump, Seam.signal_win]
    refine ((k i).1.norm_mul (h.decay i) n).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ((k i).2 n) (by positivity))
      (P1.decayNorm_nonneg ..)

private lemma variation {p : Seam} {C} (hv : p.HasVariation C) (x d) :
    (bump p x d).HasVariation (C * 2 + 1 * C) := by
  intro g
  change VariationBound ((bump p x d).signal g) _ _
  rw [bump, Seam.signal_win]
  refine (CompactBV.plateau_variation ..).mul (hv g) zero_le_one hv.nonneg ?_ ?_
  · intro t _
    rw [Real.norm_eq_abs, abs_of_nonneg (trPlateau.nonneg ..)]
    exact trPlateau.le_one ..
  · exact fun t _ => hv.abs_bal_le ⟨t, g⟩

private lemma priced (hp : Controlled u p) :
    ∃ C, ExpLin u C ∧ ∀ i, (bump (p i) (x i) (d i)).HasVariation (C i) :=
  let h := hp.seam_decay_of_le le_rfl
  let k := (ExpLin.const u (2 / (1 / 2))).mul (h.norm 1)
  ⟨_, (k.mul (.const ..)).add ((ExpLin.const u 1).mul k), fun i =>
    variation ((h.decay i).hasVariation (by norm_num)) _ _⟩

variable {w : ι → ℝ}

private lemma budget (hd : Narrow u d) :
    ∃ w, Lin w u ∧ ExpLin u w ∧ ExpLin w (fun i => (d i)⁻¹) := by
  let w i := |u i| + |log (d i)⁻¹|
  refine ⟨w, (Lin.refl w).of_le' (fun _ => le_add_of_nonneg_right (abs_nonneg _)),
    (Lin.refl u).abs.expLin.add hd.cheap.abs, ?_⟩
  have h : Lin w (fun i => log (d i)⁻¹) :=
    (Lin.refl w).of_le' (fun _ => le_add_of_nonneg_left (abs_nonneg _))
  simpa only [exp_log (inv_pos.mpr (hd.pos _))] using h.exp

/-- Positive representative apart with cheap masses but expensive norms. -/
private def Floatable (u w : ι → ℝ) (p : ι → Seam) : Prop :=
  ∃ q, Controlled w q ∧ ExpLin u (fun i => (q i).mu) ∧ ExpLin u (fun i => (q i).nu) ∧
    ∀ i, 0 ≤ q i ∧ apart (q i) (p i) ∧ q i - p i ∈ nulls Seam

private lemma compact (hw : ExpLin u w) (hp : Controlled w p) (k : CompactBV p) :
    Floatable u w p := by
  obtain ⟨B, hB⟩ := k.support
  obtain ⟨q, h, c⟩ := CompactBV.right (p := ⟨_, hp⟩) k zero_lt_one B
  refine ⟨_, q.controlled, (ExpLin.const u 1).of_le' (fun i => ?_), ?_, fun i =>
    ⟨(h i).1, fun z => ?_, (h i).2.2.1⟩⟩
  · rw [abs_of_nonneg (Profile.mu_nonneg (h i).1)]
    exact (h i).2.2.2.2
  · obtain ⟨C, _, e⟩ := c
    exact ((ExpLin.const u C).mul ((ExpLin.const u 1).add hw.abs)).of_le' e
  · by_contra! e
    exact ((h i).2.2.2.1 z e.1).not_ge (le_of_abs_le (hB i z e.2))

private lemma shift (hu : Lin w u) (k : Floatable u w p)
    {z : ι → TimeAxis} (hz : Lin u (fun i => (z i).t)) :
    Floatable u w (fun i => (p i).U (z i)) := by
  obtain ⟨q, hq, m, n, h⟩ := k
  refine ⟨_, hq.seam_U (hu.trans hz), ?_, ?_,
    fun i => ⟨fun _ => mul_nonneg (exp_nonneg _) ((h i).1 _),
      fun x => ?_, ?_⟩⟩
  · simpa using ((hz.neg.div_const 2).exp.mul m)
  · simpa using ((hz.div_const 2).exp.mul n)
  · simpa using (h i).2.1 (x * (z i)⁻¹)
  · simpa [Seam.mem_nulls] using Profile.IsNull.U ((Seam.mem_nulls).mp (h i).2.2) (z i)

private lemma scaled (hu : Lin w u) (k : Floatable u w p) {c : ι → ℝ}
    (hc : ExpLin u c) (pos : ∀ i, 0 ≤ c i) :
    Floatable u w (fun i => c i • p i) := by
  obtain ⟨q, hq, m, n, h⟩ := k
  refine ⟨_, hq.seam_smul (hc.mono hu), ?_, ?_,
    fun i => ⟨smul_nonneg (pos i) (h i).1, fun z => ?_, ?_⟩⟩
  · simpa using hc.mul m
  · simpa using hc.mul n
  · rcases (h i).2.1 z with e|e <;> simp [e]
  · simpa [smul_sub] using Seam.smul_mem_nulls (c i) (h i).2.2

private lemma rescale (hu : Lin w u) (hw : ExpLin u w) (hp : Controlled w p)
    (hn : ∀ i, NoColor (p i)) {R} (hR : ∀ i z, p i z ≠ 0 → |z.t| ≤ R)
    {C} (hC : ExpLin u C) (v : ∀ i, (p i).HasVariation (C i)) :
    Floatable u w p := by
  have lo i : 1 ≤ C i + 1 := le_add_of_nonneg_left (v i).nonneg
  have pos i := zero_lt_one.trans_le (lo i)
  let q i := (C i + 1)⁻¹ • p i
  have hq : Controlled w q := hp.seam_smul ((ExpLin.const w 1).of_le' (fun i => by
    rw [abs_of_pos (inv_pos.mpr (pos i))]
    exact inv_le_one_of_one_le₀ (lo i)))
  have k : Floatable u w q := by
    apply compact hw hq
    refine ⟨fun i => (hn i).smul _, ⟨R, fun i z e => hR _ _ (right_ne_zero_of_mul e)⟩,
      1, fun i => ((v i).smul _).mono ?_⟩
    rw [abs_of_pos (inv_pos.mpr (pos i)), inv_mul_le_iff₀ (pos i)]
    linarith
  simpa [q, smul_smul, (pos _).ne'] using scaled hu k (hC.add (.const u 1)) (fun i => (pos i).le)

private lemma narrow (hx : Lin u x) (hd : Narrow u d) (hp : Controlled u p)
    (hn : ∀ i t g h, p i ⟨t, g⟩ = p i ⟨t, h⟩) :
    ∃ w, Floatable u w (fun i => bump (p i) (x i) (d i)) := by
  let b i := bump (p i) (x i) (d i)
  obtain ⟨w, hu, hw, h⟩ := budget hd
  have hb : Controlled w b := bump_cost h (hp.mono hu)
  obtain ⟨_, hc, v⟩ := priced (x := x) (d := d) hp
  let z i : TimeAxis := ⟨x i, 1⟩
  have k : Floatable u w (fun i => (b i).U (z i)⁻¹) := by
    refine rescale hu hw (hb.seam_U (hu.trans ?_)) (fun i => NoColor.U ?_ _) (R := 2) ?_
      hc (fun i => (v i).U _)
    · simpa [z] using hx.neg
    · exact NoColor.iff_raw.mpr fun t g r => by simp [b, bump, hn i t g r]
    · intro i y e
      obtain ⟨lo, hi⟩ := bump_support (right_ne_zero_of_mul e)
      simp [z] at lo hi
      have := hd.small i
      exact abs_le.mpr ⟨by linarith, by linarith⟩
  refine ⟨w, ?_⟩
  convert shift hu k (z := z) hx using 1; ext; simp [b]
  rw [← mul_assoc, ← exp_add, neg_div, neg_add_cancel, exp_zero, one_mul]

private lemma cheap_tail (hp : Controlled w p) :
    ∃ L : ι → ℝ, Controlled u (fun i => p i - (p i).cut (L i)) := by
  obtain ⟨⟨F, hF⟩, a, ha, h⟩ := hp
  obtain ⟨b, hb, lt⟩ := exists_between ha
  let L i := (1 + |w i|) ^ 2 / (a - b)
  refine ⟨L, ⟨F, fun i => (hF i).sub (Seam.cut_atLevel (hF i) _)⟩, b, hb,
    ⟨((h.sub (h.cut L)).mono lt.le).decay, fun k => ?_⟩⟩
  obtain ⟨C, _, m⟩ := ((ExpLin.const w (P1.cutCost k)).mul (h.norm k)).bound
  refine Seam.expLin_norm_of_le (ExpLin.const u (exp (C ^ 2))) (fun i => ?_)
  refine (Seam.cut_tail_norm (h.decay i) lt.le _ _).trans
    ((mul_le_mul_of_nonneg_left (le_of_abs_le (m i)) (exp_nonneg _)).trans ?_)
  rw [← exp_add, exp_le_exp, show (b - a) * L i = -(1 + |w i|) ^ 2 by
    rw [← neg_sub a b]
    rw [neg_mul, show L i = _ from rfl, mul_div_cancel₀ _ (sub_pos.mpr lt).ne']]
  nlinarith [sq_nonneg (C - (1 + |w i|))]

private lemma trim (hs : Controlled u s) (pos : ∀ i, 0 ≤ p i)
    (k : Floatable u w p) : Light u s p := by
  obtain ⟨q, hq, m, n, h⟩ := k
  obtain ⟨L, hL⟩ := cheap_tail (u := u) hq
  let t : Ctrl u Seam := ⟨_, hs.sub hL⟩
  obtain ⟨a, b, r⟩ := Allowance.exists_allowance t
  simp_rw [← Seam.mass_rev] at n
  refine ⟨_, (m.add a.expLin).max (n.add b.expLin), fun i => ?_⟩
  obtain ⟨pq, ap, e⟩ := h i
  refine .atom (pos i) (Seam.cut_nonneg pq (L i)) (Seam.cut_compact ..) (Seam.apart_cut ap _)
    ((show Allowance (t i) (a i) (b i) from r.map (GeoMap.eval Pole Seam u i)).congr ?_)
    (le_max_of_le_left (add_le_add_left (OrderHomClass.monotone mass (Seam.cut_le pq _)) _))
    (le_max_of_le_right (add_le_add_left (OrderHomClass.monotone mass
      (OrderHomClass.monotone rev (Seam.cut_le pq _))) _))
  change _ - (s i - (q i - (q i).cut (L i))) ∈ nulls Seam
  convert e using 1
  abel

theorem lifeline : Lifeline := by
  intro _ _ _ _ _ _ hs hx hd hp pos hn
  obtain ⟨_, k⟩ := narrow hx hd hp hn
  exact trim hs (fun i => bump_nonneg (pos i)) k

end BSD.P4.Time.Packing

end OAI.NumberTheory.BirchSwinnertonDyer
