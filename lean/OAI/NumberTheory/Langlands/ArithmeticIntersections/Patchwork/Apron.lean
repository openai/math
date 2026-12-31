module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Patchwork.Film
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Patchwork.Strand

/-! # Lower patch score errors

For P1 realization, Jensen argument: an apron is a lower half of a patch.
We use aprons modeled by interpolation formulae, with small score errors allowed. -/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Patchwork

open scoped Ac
open Filter Topology Set

variable {D : Ac.{0}}

/-- Lower panel and fan matrix. -/
structure Apron (K : Canvas D) (A : Space D) where
  panel : Panel K
  fan : Mat panel.space A

variable {K : Canvas D} {A B C : Space D}

@[instance_reducible] def Patch.apron (x : Patch K A) : Apron K A :=
  ⟨x.lower, x.fan⟩

namespace Apron

@[instance_reducible] def shift (x : Apron K A) (t : ℝ) : Apron K A :=
  ⟨x.panel.shift t, x.fan⟩

@[instance_reducible] def post (x : Apron K A) (f : Mat A B) : Apron K B :=
  ⟨x.panel, x.fan ≫ₛ f⟩

@[instance_reducible] def sum (x : Apron K A) (y : Apron K B)
    (l : Mat A C) (r : Mat B C) : Apron K C :=
  ⟨x.panel.sum y.panel, Mat.fst ≫ₛ x.fan ≫ₛ l + Mat.snd ≫ₛ y.fan ≫ₛ r⟩

@[instance_reducible] def tensor [Tensor D] (x : Apron K A) (y : Apron K B) : Apron K (A * B) :=
  ⟨x.panel * y.panel, x.fan ⊗ₛ y.fan⟩

@[instance_reducible] def replace (x : Apron K A) (g : x.panel.space.abc → ℝ) : Apron K A :=
  ⟨{x.panel with score := g}, x.fan⟩

/-- Identical up to scores, within tolerance `d`. -/
def Near (d : ℝ) (x y : Apron K A) : Prop :=
  ∃ g, (∀ i, |g i - x.panel.score i| ≤ d) ∧ x.replace g = y

namespace Near

variable {d d' : ℝ} {x y : Apron K A} {x' y' : Apron K B}

lemma refl (hd : 0 ≤ d) (x : Apron K A) : Near d x x :=
  ⟨_, fun i => by simpa using hd, rfl⟩

lemma symm (h : Near d x y) : Near d y x := by
  obtain ⟨g, hg, rfl⟩ := h
  exact ⟨_, fun i => le_trans (abs_sub_comm ..).le (hg i), rfl⟩

lemma mono (h : Near d x y) (b : d ≤ d') : Near d' x y := by
  obtain ⟨g, hg, rfl⟩ := h
  exact ⟨_, fun i => (hg i).trans b, rfl⟩

lemma good (h : Near d x y) (hx : x.panel.Good) : y.panel.Good := by
  obtain ⟨g, _, rfl⟩ := h
  exact ⟨hx.port, hx.state⟩

lemma post (h : Near d x y) (f : Mat A B) : Near d (x.post f) (y.post f) := by
  obtain ⟨g, hg, rfl⟩ := h
  exact ⟨_, hg, rfl⟩

private lemma add_err {a b c e : ℝ} (h : |a - b| ≤ d) (k : |c - e| ≤ d') :
    |(a + c) - (b + e)| ≤ d + d' := by
  rw [add_sub_add_comm]
  exact le_trans (abs_add_le ..) (add_le_add h k)

lemma shift (h : Near d x y) {s t} (hst : |t - s| ≤ d') :
    Near (d + d') (x.shift s) (y.shift t) := by
  obtain ⟨g, hg, rfl⟩ := h
  exact ⟨_, fun i => add_err (hg i) hst, rfl⟩

lemma sum (h : Near d x y) (h' : Near d x' y') (l : Mat A C) (r : Mat B C) :
    Near d (x.sum x' l r) (y.sum y' l r) := by
  obtain ⟨g, hg, rfl⟩ := h
  obtain ⟨g', hg', rfl⟩ := h'
  refine ⟨_, ?_, rfl⟩
  rintro (i | i)
  · exact hg i
  · exact hg' i

lemma tensor [Tensor D] (h : Near d x y) (h' : Near d' x' y') :
    Near (d + d') (x.tensor x') (y.tensor y') := by
  obtain ⟨g, hg, rfl⟩ := h
  obtain ⟨g', hg', rfl⟩ := h'
  exact ⟨_, fun i => add_err (hg i.1) (hg' i.2), rfl⟩

end Near
end Apron

variable [Tensor D]

def Tariff.apronPrice (T : Tariff D) (H : ℝ)
    (Y : Panel T.K) (f : Mat A Y.space) (x : Apron T.K A) : EReal :=
  T.p H ⟨x.panel, Y, x.fan ≫ₛ f⟩

lemma Apron.Near.price_le {T : Tariff D} {H : ℝ} (p : T.Lawful) (hp : 0 < H)
    {Y : Panel T.K} (hs : Y.Good) (f : Mat A Y.space)
    {x y : Apron T.K A} {d : ℝ} (h : Near d x y) (hx : x.panel.Good) :
    T.apronPrice H Y f y ≤ T.apronPrice H Y f x + d + ↑(T.toll 1) := by
  have hy := h.good hx
  obtain ⟨g, hg, rfl⟩ := h
  have w : Strand (x.replace g).panel (x.panel.shift d) (Mat.id _) := by
    apply Strand.jump p.valid hy (hx.shift _) Function.injective_id
    · simp
      rfl
    · intro i
      apply p.valid.mono _ (p.valid.id hx.port)
      change 0 ≤ x.panel.score i + d - g i
      linarith [(le_abs_self _).trans (hg i)]
  have h := p.pre hy (hx.shift _) hs w.weave (x.fan ≫ₛ f) hp
  erw [Mat.id_seq, p.shift_lower hx hs _ _ hp] at h
  exact h


namespace Film

variable {C' : Ac.{0}} [Tensor C'] {I : Type} {S : Specs I}
variable [Rows C'] {L : LabelCat C' S.sensors} [L.Law] {A B : Row L.cat}
variable (F : Film L)

/-- Type of aprons at each stage. -/
abbrev Sleeve (A : Row L.cat) (i : I) :=
  Apron (F.tariff i).K ((F.proj i).space A)

abbrev Array (A : Row L.cat) := ∀ i, F.Sleeve A i

@[instance_reducible] def shiftSleeve (i : I) (a : F.Sleeve A i)
    (t : ℝ) : F.Sleeve A i := a.shift (F.s i * t)

@[instance_reducible] def actSleeve (i : I) (e : A.Iso B)
    (a : F.Sleeve A i) : F.Sleeve B i :=
  a.post ((F.proj i).map A B e.hom)

@[instance_reducible] def mulSleeve (i : I) (a : F.Sleeve A i)
    (b : F.Sleeve B i) : F.Sleeve (A * B) i :=
  (a.tensor b).post ((F.proj i).mul A B).hom

@[instance_reducible] def sumSleeve (i : I) (e : A.Same B) (a : F.Sleeve A i)
    (b : F.Sleeve B i) : F.Sleeve e.sum i :=
  a.sum b ((F.proj i).map A e.sum bip.inl) ((F.proj i).map B e.sum bip.inr)

/-- Price vs static chart, normalized below by the usual charge. -/
def meter (y : F.charts A) (J : ℝ) (i : I) (a : F.Sleeve A i) :=
  (F.tariff i).apronPrice (F.s i * J) (y.strip.patch i).upper
    ((F.proj i).map A A (aid _) ≫ₛ (y.strip.patch i).collect) a

def scaledMeter (y : F.charts A) (J : ℝ) (i : I) (a : F.Sleeve A i) :=
  normalized (F.s i) (charge A J i) (F.meter y J i a)

variable {F}

/-- The apron array is realized by this chart up to score errors `o(s)`. -/
def Matches (x : F.charts A) (a : F.Array A) : Prop :=
  ∃ d : I → ℝ, Tendsto (fun i => d i / F.s i) F.U.f (𝓝 0) ∧
    ∀ᶠ i in F.U.f, 0 ≤ d i ∧ Apron.Near (d i) (x.strip.patch i).apron (a i)

variable {x : F.charts A} {y : F.charts B} {a : F.Array A} {b : F.Array B}

lemma Matches.exact (h : ∀ᶠ i in F.U.f, (x.strip.patch i).apron = a i) : Matches x a := by
  refine ⟨fun _ => 0, by simp, ?_⟩
  filter_upwards [h] with i hi
  rw [hi]
  exact ⟨le_rfl, Apron.Near.refl le_rfl _⟩

lemma Matches.congr (h : Matches x a) {c : F.Array A}
    (e : ∀ᶠ i in F.U.f, a i = c i) : Matches x c := by
  obtain ⟨d, d0, j⟩ := h
  refine ⟨d, d0, ?_⟩
  filter_upwards [j,e] with i w hi
  rw [← hi]
  exact w


lemma Matches.act (e : A.Iso B) (h : Matches x a) :
    Matches (F.charts.act e x) (fun i => F.actSleeve i e (a i)) := by
  obtain ⟨d, d0, j⟩ := h
  exact ⟨d, d0, j.mono fun _ w => ⟨w.1, w.2.post _⟩⟩

omit [Rows C'] [L.Law] in
private lemma add_err {d e : I → ℝ} (h : Tendsto (fun i => d i / F.s i) F.U.f (𝓝 0))
    (k : Tendsto (fun i => e i / F.s i) F.U.f (𝓝 0)) :
    Tendsto (fun i => (d i + e i) / F.s i) F.U.f (𝓝 0) := by simpa [add_div] using h.add k

lemma Matches.mul (h : Matches x a) (k : Matches y b) :
    Matches (F.charts.mul x y) (fun i => F.mulSleeve i (a i) (b i)) := by
  obtain ⟨d, d0, j⟩ := h
  obtain ⟨d', d0', j'⟩ := k
  refine ⟨_, add_err d0 d0', ?_⟩
  filter_upwards [j,j'] with i w w'
  exact ⟨add_nonneg w.1 w'.1, (w.2.tensor w'.2).post _⟩

lemma Matches.sum (e : A.Same B) (h : Matches x a) (k : Matches y b) :
    Matches (F.charts.sum e x y) (fun i => F.sumSleeve i e (a i) (b i)) := by
  obtain ⟨d, d0, j⟩ := h
  obtain ⟨d', d0', j'⟩ := k
  refine ⟨_, add_err d0 d0', ?_⟩
  filter_upwards [j,j'] with i w w'
  exact ⟨add_nonneg w.1 w'.1, (w.2.mono (le_add_of_nonneg_right w'.1)).sum
    (w'.2.mono (le_add_of_nonneg_left w.1)) _ _⟩

lemma Matches.shift (p : F.Lawful) (h : Matches x a) {t : ℝ} {g : I → ℝ}
    (k : Tendsto g F.U.f (𝓝 t)) :
    Matches (F.charts.shift x t) (fun i => F.shiftSleeve i (a i) (g i)) := by
  obtain ⟨d, d0, j⟩ := h
  have lim : Tendsto (fun i => |F.s i * g i - F.s i * t| / F.s i) F.U.f (𝓝 0) := by
    simp only [← mul_sub, abs_mul, abs_of_pos (p.scale _),
      mul_div_cancel_left₀ _ (p.scale _).ne']
    simpa using (k.sub_const t).abs
  refine ⟨_, add_err d0 lim, ?_⟩
  filter_upwards [j] with i w
  exact ⟨add_nonneg w.1 (abs_nonneg _), w.2.shift le_rfl⟩

lemma Matches.meter (p : F.Lawful) (r : F.Results) (h : Matches x a)
    (y : F.charts A) {J : ℝ} (hJ : 0 < J) :
    Tendsto (fun i => F.scaledMeter y J i (a i)) F.U.f
      (𝓝 (x.strip.val (aid _) y.strip J)) := by
  obtain ⟨d,d0,j⟩ := h
  have hx := (r.admissible x).good
  have hy := (r.admissible y).good
  refine (show nlim F.U F.s (charge A J) (fun i => F.meter y J i (a i)) =
    x.strip.val (aid _) y.strip J from ?_) ▸ nlim.tendsto ..
  apply le_antisymm
  · apply nlim.mono_of_error p.scale (add_err d0 (p.toll 1)) EventuallyEq.rfl
    filter_upwards [j, hx, hy, p.tariff] with i w h k t
    rw [EReal.coe_add, ← add_assoc]
    exact w.2.price_le t (mul_pos (p.scale _) hJ) k.upper _ h.lower
  · apply nlim.mono_of_error p.scale (add_err d0 (p.toll 1)) EventuallyEq.rfl
    filter_upwards [j, hx, hy, p.tariff] with i w h k t
    rw [EReal.coe_add, ← add_assoc]
    exact w.2.symm.price_le t (mul_pos (p.scale _) hJ) k.upper _ (w.2.good h.lower)

end Film

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Patchwork
