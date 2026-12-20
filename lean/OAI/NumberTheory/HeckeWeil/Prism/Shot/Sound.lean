module

public import OAI.NumberTheory.HeckeWeil.Prism.Shot
import OAI.NumberTheory.HeckeWeil.Prism.PL.Cvx

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Prism

open MeasureTheory Insertion
open T Bell MvPolynomial

variable {K : Type} [Field K] {T : Tariff K} [Quiet T]
variable {P : Price Site T}
variable {A B : Type} [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
variable {Y : Type} [Fintype Y]

open Filter Topology

lemma Tile.exists_page {g : PL Site} (h : g.Cvx) : ∃ t : Tile, t.page = g := by
  obtain ⟨s, hs, rfl⟩ := h
  have := hs.to_subtype
  exact ⟨⟨s, Subtype.val⟩, le_antisymm
    (finSup_le fun i => Finset.le_sup' _ i.2)
    (Finset.sup'_le _ _ fun i hi => le_env (Subtype.val (p := (· ∈ s))) ⟨i, hi⟩)⟩

private lemma side_exists {g : PL Site} (h : g.Cvx) {ε : ℝ} (hε : 0 < ε) :
    ∃ (t : Tile) (a : Pair Site),
      t.Top a ∧ t.page 0 = g 0 ∧ t.page ≤ g ∧ g - PL.const ε ≤ t.page := by
  obtain ⟨t, e⟩ := Tile.exists_page (h.sub_const ε)
  obtain ⟨a, ha, e'⟩ := h.exists_pair_le 0
  refine ⟨(Tile.one a).join t, a, (Tile.top_one a).join ?_, ?_⟩
  · rw [e, Tile.page_one]; simpa [← e'] using hε
  · rw [Tile.page_join, Tile.page_one, e]
    refine ⟨?_, sup_le ha (fun p => sub_le_self _ hε.le), le_sup_right⟩
    simp [← e', hε.le]

lemma Shot.approx (f : PL Site) {ε : ℝ} (hε : 0 < ε) :
    ∃ (I : Type) (_ : Fintype I) (s : Shot I), s.Good ∧
      s.page ≤ f ∧ s.page 0 < f 0 ∧ f - PL.const ε ≤ s.page := by
  obtain ⟨u, hu, h, e⟩ := f.exists_inf'_cvx
  choose side root top at0 le lo using fun i : u => side_exists (h i i.2) hε
  obtain ⟨g, hg, g0⟩ : ∃ g ∈ u, f 0 = g 0 := by
    rw [e, PL.inf'_apply]
    exact Finset.exists_mem_eq_inf' hu _
  have low : ∀ t ∈ u, f ≤ t := by rw [e]; exact fun _ ht => Finset.inf'_le id ht
  obtain ⟨head, he⟩ := Tile.exists_page ((h g hg).sub_const ε)
  have h0 : head.page 0 < f 0 := by rw [he, g0]; exact sub_lt_self _ hε
  let s : Shot u := ⟨head, side, root⟩
  have good : s.Good := ⟨top, fun i => h0.trans_le ((low i i.2 0).trans_eq (at0 i).symm)⟩
  refine ⟨u, inferInstance, s, good, ?_, good.zero.trans_lt h0, ?_⟩
  · exact (Finset.le_inf' hu id (fun g hg => (s.le_side ⟨g, hg⟩).trans (le _))).trans_eq e.symm
  · intro p
    refine s.le_page p ?_ fun i => (sub_le_sub (low i i.2 p) le_rfl).trans (lo i p)
    change _ ≤ head.page p
    rw [he]; exact sub_le_sub (low g hg p) le_rfl

variable [SaleAPI]

namespace Bell

/-- Possible costlessly uncovered sum of tapped signals. -/
def Splits (x : Bell P A) (y : A) (f : PL Site) :=
  ∃ (I : Type) (_ : Fintype I) (z : I → A) (g : I → PL Site),
    y = ∑ i, z i ∧ ∀ i, x.Tapped (z i) (g i) ∧ f ≤ g i

/-- Would pay at most excess to add any shot (when strict). -/
def Sound (x : Bell P A) (y : A) (f : PL Site) :=
  ∀ (I : Type) [Fintype I] (s : Shot I), s.Good → s.page 0 < f 0 →
    x * s.play P y ≤ x * cash (excess s.page f)

variable {x : Bell P A} {y z : A} {f g : PL Site}

lemma Splits.bare (h : x.Splits y f) : Bare x y f := by
  obtain ⟨_, _, _, _, rfl, h⟩ := h; exact Bare.sum _ _ fun i _ => (h i).1.bare.mono (h i).2

lemma Splits.product (h : x.Splits y f) (k : x.Splits z g) {p : PL Site}
    (le : ∀ a b, p (a + b) ≤ f a + g b) : Bare x (y * z) p := by
  obtain ⟨_, _, _, u, rfl, h⟩ := h
  obtain ⟨_, _, _, v, rfl, k⟩ := k
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  refine Bare.sum _ _ fun i _ => Bare.sum _ _ fun j _ => ?_
  obtain ⟨_, t, lt⟩ := (h i).1.mul (k j).1 (p := p) fun a b =>
    (le a b).trans (add_le_add ((h i).2 a) ((k j).2 b))
  exact t.bare.mono lt

lemma Tapped.send (h : x.Tapped y f) (g : A →ₐ[K] B) : (x.send g).Tapped (g y) f :=
  ⟨h.1, fun a ha => (h.2 a ha).send g⟩

lemma Splits.extend (h : x.Splits y f) (g : A →ₐ[K] B) (w : Bell P B) :
    (w * x.send g).Splits (g y) f := by
  obtain ⟨I, _, u, v, rfl, h⟩ := h
  exact ⟨I, inferInstance, g ∘ u, v, map_sum ..,
    fun i => ⟨((h i).1.send g).right _, (h i).2⟩⟩

lemma Sound.extend (h : x.Sound y f) (g : A →ₐ[K] B) (w : Bell P B) :
    (w * x.send g).Sound (g y) f := by
  intro I _ s good lt
  rw [mul_assoc, mul_assoc]
  apply mul_le_mul_right
  have := send_mono g (h _ s good lt)
  rwa [send_mul, Shot.play_send, send_mul, send_cash] at this

omit [SaleAPI] in
lemma excess_zero (le : f ≤ g) : excess f g = 0 := by
  rw [excess]
  have e : (fun p => (f p - g p)⁺) = fun _ => 0 :=
    funext fun p => posPart_eq_zero.mpr (sub_nonpos.mpr (le p))
  rw [e, integral_zero]

lemma sound_step (s : Shot Y) {g : PL Site} (le : g ≤ s.page)
    (h : ∀ {A' : Type} [CommRing A'] [Algebra K A'] (i : A →ₐ[K] A') (w : Bell P A'),
      (w * x.send i).Splits (i y) g → (w * x.send i).Sound (i z) f) :
    (x * s.play P y).Sound z f := by
  let i := includeC K A Y
  let k (j : Option Y) := j.elim (i y + Shot.sumX Y A) (fun u => -X u)
  let w := s.load P y
  have hh : (w * x.send i).Splits (i y) g := by
    refine ⟨Option Y, inferInstance, k, s.sky, ?_, ?_⟩
    · simp [Fintype.sum_option, k, Shot.sumX]
    · rintro (_ | j)
      · exact ⟨((s.gunHead y).stay _).stay _, le.trans s.below⟩
      · exact ⟨((s.gunSide y j).neg.stay _).stay _, le.trans (s.le_side j)⟩
  intro I _ t good lt
  have k := bill_mono s.root (h i w hh _ t good lt)
  have e : bill s.root (w * x.send i) = x * s.play P y := (bill_mul ..).trans (mul_comm _ _)
  have e' : t.play P (i z) = (t.play P z).send (includeC K A Y) := (t.play_send z i).symm
  rwa [e', bill_mul, bill_cash, e] at k

variable [WidthRules] [Price.ScoreRules] [KernelAPI]

lemma _root_.OAI.NumberTheory.HeckeWeil.Prism.Insertion.Bare.sound (h : Bare x y f) : x.Sound y f :=
  fun _ _ _ hs lt => hs.pay h lt

lemma sound_shot (s : Shot Y) : (x * s.play P y).Sound y s.page :=
  sound_step s le_rfl fun _ _ h => h.bare.sound

lemma Sound.reduce (hy : x.Sound y g) {ε : ℝ} (hε : 0 < ε)
    (h : ∀ {A' : Type} [CommRing A'] [Algebra K A'] (i : A →ₐ[K] A') (w : Bell P A'),
      (w * x.send i).Splits (i y) (g - PL.const ε) → (w * x.send i).Sound (i z) f) :
    x.Sound z f := by
  obtain ⟨_, _, s, good, le, lt, lo⟩ := Shot.approx g hε
  have k := hy _ s good lt
  rw [excess_zero le, cash_zero, mul_one] at k
  rw [← le_antisymm k ((mul_one x).ge.trans (mul_le_mul_right (good.ge y) x))]
  exact sound_step s lo h

omit [WidthRules] [Price.ScoreRules] in
lemma sound_approx (h : ∀ ε : ℝ, 0 < ε → x.Sound y (f - PL.const ε)) : x.Sound y f := by
  intro I _ s good lt
  apply le_def.mpr; intro u
  rw [eval_cash, excess]
  refine ge_of_tendsto (tendsto_excess (x.eval u) lt 0) ?_
  have e : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < f 0 - s.page 0 :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (sub_pos.mpr lt))
  filter_upwards [self_mem_nhdsWithin, e] with ε hε he
  have k := le_def.mp (h ε hε _ s good (show s.page 0 < f 0 - ε from lt_sub_comm.mp he)) u
  rwa [eval_cash, excess] at k

lemma Sound.reduce₂ (hy : x.Sound y f) (hz : x.Sound z g) {v : A} {p}
    {ε : ℝ} (hε : 0 < ε)
    (h : ∀ {A' : Type} [CommRing A'] [Algebra K A'] (i : A →ₐ[K] A') (w : Bell P A'),
      w.Splits (i y) (f - PL.const ε) → w.Splits (i z) (g - PL.const ε) →
      Bare w (i v) p) :
    x.Sound v p :=
  hy.reduce hε fun i w sy => (hz.extend i w).reduce hε fun j w' sz =>
    (h (j.comp i) _ (sy.extend j w') sz).sound

lemma sound_infers {r : A → PL Site → Prop} (h : Infers (shade T) r y f)
    (base : ∀ v p, r v p → x.Sound v p) : x.Sound y f := by
  induction h with
  | basic h => exact base _ _ h
  | lower _ le h =>
    exact sound_approx fun _ hε => h.reduce hε fun _ _ sy =>
      (sy.bare.mono (sub_le_sub le le_rfl)).sound
  | zero => exact Bare.zero.sound
  | sup _ _ h k =>
    exact sound_approx fun _ hε => h.reduce₂ k hε fun _ _ sy sz =>
      (sy.bare.sup sz.bare).mono (fun _ => (max_sub_sub_right ..).ge)
  | neg _ h =>
    exact sound_approx fun _ hε => h.reduce hε fun _ _ sy => by
      rw [map_neg]; exact sy.bare.neg.sound
  | smul _ hc h =>
    exact sound_approx fun _ hε => h.reduce hε fun _ _ sy => by
      rw [map_smul, ← sub_add_eq_add_sub]; exact (sy.bare.smul hc).sound
  | add _ _ h k =>
    exact sound_approx fun _ hε => h.reduce₂ k hε fun _ _ sy sz => by
      rw [map_add]; exact sy.bare.add_same sz.bare
  | @mul y z f g p _ _ le h k =>
    exact sound_approx fun ε hε => h.reduce₂ k (half_pos hε) fun _ _ sy sz => by
      rw [map_mul]
      refine sy.product sz fun a b => ?_
      change p (a + b) - ε ≤ f a - ε / 2 + (g b - ε / 2)
      rw [sub_add_sub_comm, add_halves]; exact sub_le_sub (le a b) le_rfl

end Bell

end OAI.NumberTheory.HeckeWeil.Prism
