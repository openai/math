module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.Cellar

/-!
# Triangle bound

One-sided ladder proof. Use source X of age b, target Y of age a. For
0 ≤ d < a we work through depth (d+b)k. Form a ladder x inside X(b)
by joining, for mesh t from 0 to b, X(b-t) through depth (d+t)k.
Put z = x joined with Y(a) (at full depth).

* x starts with X(b) through depth d k.
* For a small mesh step s→t:
  - the layer of x between depths (d+s)k and (d+t)k contains X(b-t);
  - the layer of z between depths s k and t k lies in Y(a+b-t)
    (since every generator does on the suffix after s k).
  Thus the gain by x over base ≥ the gain by z over Y(a).
* z has no more gain after b k.

Thus x meet Y(a) contains (in length) the base plus that initial
rectangle of depth d k and age b. Pass d→a.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.Cellar

variable {F : GField} (C : Cellar F) (e : C.E)
  {p q H : ℝ} {f : Profile F.G}

lemma layer_bound (hp : 0 ≤ p) (hpq : p ≤ q) (hq : q ≤ H)
    {z : C.L} (hz : z ≤ C.S H f ⊔ C.cap p) :
    C.val e (z ⊓ C.cap q) - C.val e (z ⊓ C.cap p) ≤
      C.val e (C.S q f) - C.val e (C.S p f) := by
  have m := (C.val e).mod (C.cap p) (z ⊓ C.cap q)
  rw [← sup_inf_assoc_of_le _ (C.cap_mono hpq), inf_comm (C.cap p) (_ ⊓ _),
    inf_assoc, inf_eq_right.mpr (C.cap_mono hpq)] at m
  have m' := (C.val e).mod (C.S q f) (C.cap p)
  rw [C.inf_cap hp hpq, sup_comm] at m'
  have h : (C.cap p ⊔ z) ⊓ C.cap q ≤ C.cap p ⊔ C.S q f := by
    apply le_trans (inf_le_inf (sup_le le_sup_right hz) le_rfl)
    rw [sup_comm, sup_inf_assoc_of_le _ (C.cap_mono hpq), C.inf_cap (hp.trans hpq) hq]
  linarith only [m,m',(C.val e).mono h]

lemma layer_growth (hp : 0 ≤ p) (hpq : p ≤ q) {x : C.L} (hx : x ≤ C.cap p) (f) :
    C.val e (C.S q f) - C.val e (C.S p f) ≤ C.val e (C.S q f ⊔ x) - C.val e x := by
  rw [← C.inf_cap hp hpq, ← Subrank.gap, ← Subrank.gap_eq]
  exact (C.val e).gap_mono le_rfl hx

private lemma steps {b δ : ℝ} (hb : 0 ≤ b) (hδ : 0 < δ) (P : ℝ → Prop) (zero : P 0)
    (step : ∀ s t, 0 ≤ s → s ≤ t → t ≤ b → t-s ≤ δ → P s → P t) :
    P b := by
  have h (n : ℕ) : P (min b (n*δ)) := by
    induction n with
    | zero => rwa [Nat.cast_zero,zero_mul,min_eq_right hb]
    | succ n ih =>
      rw [Nat.cast_succ,add_mul,one_mul]
      exact step _ _ (by positivity) (min_le_min le_rfl (by linarith))
        (min_le_left ..) (by
          rw [sub_le_iff_le_add', ← min_add_add_right]
          exact min_le_min (by linarith) le_rfl) ih
  obtain ⟨n,hn⟩ := exists_nat_gt (b/δ)
  exact min_eq_left ((div_lt_iff₀ hδ).mp hn).le ▸ h n

/-- Two families and a one-way crossing rule. -/
structure Ladder (f : Profile F.G) (X Y : ℝ → Profile F.G) (a b k m : ℝ) : Prop where
  ha : 0 ≤ a
  hb : 0 ≤ b
  hk : 0 ≤ k
  source {u} (hu : 0 ≤ u) (hu' : u ≤ b) :
    X u ≤ X b ∧ (X u).mass = u*m ∧ (f + X u).mass ≤ C.w
  target {v} (hv : a ≤ v) (hv' : v ≤ a+b) :
    Y a ≤ Y v ∧ (Y v).mass = v*m ∧ (f + Y v).mass ≤ C.w
  cross {u v H} (hu : 0 ≤ u) (hu' : u ≤ b) (hv : a ≤ v)
    (hv' : v ≤ a+b) (huv : u ≤ v) (h : 0 ≤ H) (hh : H ≤ (v-u)*k) :
    C.S H (f + X u) ≤ C.S H (f + Y v)

namespace Ladder

variable {C} {X Y : ℝ → Profile F.G} {a b k m d t : ℝ}
  (g : C.Ladder f X Y a b k m)
include g


def Bound (_g : C.Ladder f X Y a b k m) (d : ℝ) (z : C.L) : Prop :=
  ∀ s t, 0 ≤ s → s ≤ t → t ≤ b → t-s ≤ a-d →
    z ≤ C.S ((d+b)*k) (f + Y (a+b-t)) ⊔ C.cap (s*k)

lemma bound_gen {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ b) :
    g.Bound d (C.S ((d+u)*k) (f + X (b-u))) := by
  intro s t hs hst ht hδ
  rcases le_total (d+u) s with h|h
  · exact (C.upper ..).trans
      ((C.cap_mono (mul_le_mul_of_nonneg_right h g.hk)).trans le_sup_right)
  have hp := mul_nonneg hs g.hk
  have hq := mul_le_mul_of_nonneg_right h g.hk
  apply le_trans _ (sup_le_sup (C.S_mono (hp.trans hq)
    (mul_le_mul_of_nonneg_right (add_le_add le_rfl hu') g.hk) _) le_rfl)
  apply le_trans le_sup_left
  rw [C.sup_cap hp hq, C.sup_cap hp hq]
  refine (C.lift _).monotone (g.cross (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith) (sub_nonneg.mpr hq) ?_)
  rw [← sub_mul]
  exact mul_le_mul_of_nonneg_right (by linarith) g.hk

lemma ladder (hd : 0 ≤ d) (hd' : d < a) :
    ∃ x ≤ C.S ((d+b)*k) (f + X b), g.Bound d x ∧
      ∀ z, g.Bound d z →
        C.r*k*(d*(f.mass + b*m) - b*(a*m)) ≤ C.val e x - C.val e (z ⊓ C.cap (b*k)) := by
  refine steps g.hb (sub_pos.mpr hd')
    (fun t => ∃ x ≤ C.S ((d+t)*k) (f + X b), g.Bound d x ∧
      ∀ z, g.Bound d z →
        C.r*k*(d*(f.mass + b*m) - t*(a*m)) ≤ C.val e x - C.val e (z ⊓ C.cap (t*k))) ?_ ?_
  · refine ⟨_, le_rfl, by simpa using g.bound_gen (d := d) le_rfl g.hb, fun z _ => ?_⟩
    obtain ⟨_,he,hw⟩ := g.source g.hb le_rfl
    rw [add_zero,zero_mul,zero_mul,C.val_of_mass _ (mul_nonneg hd g.hk) hw,
      Profile.mass_add,he]
    have hz := (C.val e).mono (show z ⊓ C.cap 0 ≤ _ from inf_le_right)
    have hc : C.val e (C.cap 0) = 0 := by
      rw [← C.S_zero f,C.val_S _ le_rfl,zero_mul]
    rw [hc] at hz
    linarith only [hz]

  · rintro s t hs hst ht hδ ⟨x,hx,hb,ih⟩
    have hp := mul_nonneg hs g.hk
    have hpq := mul_le_mul_of_nonneg_right hst g.hk
    have hp' := mul_nonneg (add_nonneg hd hs) g.hk
    have hpq' := mul_le_mul_of_nonneg_right (add_le_add (le_refl d) hst) g.hk
    obtain ⟨hle,he,hw⟩ := g.source (sub_nonneg.mpr ht) (sub_le_self _ (hs.trans hst))
    refine ⟨_, sup_le (C.mono _ (add_le_add le_rfl hle)) (hx.trans (C.S_mono hp' hpq' _)),
      fun s t' h i j l => sup_le (g.bound_gen (hs.trans hst) ht s t' h i j l) (hb s t' h i j l),
      fun z hz => ?_⟩
    have up := C.layer_bound e hp hpq
      (mul_le_mul_of_nonneg_right (ht.trans (le_add_of_nonneg_left hd)) g.hk)
      (hz s t hs hst ht hδ)
    obtain ⟨_,he',hw'⟩ := g.target (v := a+b-t) (by linarith) (by linarith)
    rw [C.val_of_mass _ hp hw', C.val_of_mass _ (hp.trans hpq) hw',
      Profile.mass_add,he'] at up
    have lo := C.layer_growth e hp' hpq' (hx.trans (C.upper ..)) (f + X (b-t))
    rw [C.val_of_mass _ hp' hw, C.val_of_mass _ (hp'.trans hpq') hw,
      Profile.mass_add,he] at lo
    linarith only [lo,up, ih z hz]

lemma lower_approx (hd : 0 ≤ d) (hd' : d < a) :
    C.r*(d*b*m*k) ≤ C.excess e ((d+b)*k) f (X b) (Y a) := by
  have hp := mul_nonneg g.hb g.hk
  have hpq := mul_le_mul_of_nonneg_right (show b ≤ d+b from le_add_of_nonneg_left hd) g.hk
  have hq := hp.trans hpq
  obtain ⟨x,hx,hb,hl⟩ := g.ladder e hd hd'
  let y := C.S ((d+b)*k) (f + Y a)
  have hz : g.Bound d (x ⊔ y) := by
    intro s t hs hst ht h
    refine sup_le (hb s t hs hst ht h) (le_trans ?_ le_sup_left)
    exact C.mono _ (add_le_add le_rfl (g.target (by linarith) (by linarith)).1)
  have up := C.layer_bound e hp hpq le_rfl (hz b b g.hb le_rfl le_rfl (by linarith))
  rw [inf_eq_left.mpr (sup_le (hx.trans (C.upper ..)) (C.upper ..)), add_sub_cancel_right] at up
  obtain ⟨_,he,hw⟩ := g.target le_rfl (le_add_of_nonneg_right g.hb)
  have hf := (Profile.mass_le_mass (le_add_of_nonneg_right bot_le)).trans hw
  rw [C.val_of_mass _ hp hw,Profile.mass_add,he] at up
  rw [excess,C.val_of_mass _ hq hf]
  apply le_trans _ (sub_le_sub ((C.val e).mono (inf_le_inf hx le_rfl)) le_rfl)
  linarith only [up, hl _ hz, (C.val e).mod x y]

open Filter Topology

lemma lower (h : (a+b)*k ≤ H) :
    C.r*(a*b*m*k) ≤ C.excess e H f (X b) (Y a) := by
  rcases g.ha.eq_or_lt with h₀|ha
  · simpa [← h₀] using C.excess_nonneg e H f (X b) (Y a)
  have ht : Tendsto (fun d => C.r*(d*b*m*k)) (𝓝[<] a) (𝓝 (C.r*(a*b*m*k))) :=
    tendsto_const_nhds.mul
      (((tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).mul_const b).mul_const m |>.mul_const k)
  apply le_of_tendsto ht
  filter_upwards [Ioo_mem_nhdsLT ha] with d hd
  exact (g.lower_approx e hd.1.le hd.2).trans
    (C.excess_mono e (mul_nonneg (add_nonneg hd.1.le g.hb) g.hk)
      ((mul_le_mul_of_nonneg_right (add_le_add hd.2.le le_rfl) g.hk).trans h) ..)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.Cellar.Ladder
