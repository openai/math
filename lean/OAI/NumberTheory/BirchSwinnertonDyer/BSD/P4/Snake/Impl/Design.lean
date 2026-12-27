module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Snake.Theme

/-!
# Link windows, joint existence proof

The positive and negative lists can be more than one triple.
Give each vertex a colour (sign).
Each vertex has optionally one target vertex of opposite colour;
make its edge there critical and put zero to earlier vertices
of opposite colour. All other edges are huge.
Order edges: earlier tail dominates, then same-colour
dominates; for same-colour earlier head dominates, otherwise later head dominates.
This total priority even assigns guards outside the needed triangles.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Snake.Impl

open P3.Stars
open scoped NNReal

namespace Design

/-- Rank on pairs in a finite ordered vertex set, with colour-dependent ties. -/
def rank (K : Finset ℝ) (c : ℝ → Bool) (x y : ℝ) : ℕ :=
  let m := K.card + 1
  (m - idx K x) * (2*m + 1) +
    (if c x = c y then m + (m - idx K y) else idx K y)

variable {K : Finset ℝ} {x y z : ℝ}

lemma tail_lt (c : ℝ → Bool) (hx : x ∈ K) (h : x < y) (v w : ℝ) :
    rank K c y v < rank K c x w := by
  have he : K.card + 1 - idx K y + 1 ≤ K.card + 1 - idx K x := by
    have := idx_strict hx h; have := idx_le_card K y; omega
  have hm := Nat.mul_le_mul_right (2*(K.card+1)+1) he
  rw [Nat.add_mul, one_mul] at hm
  dsimp [rank]
  have := idx_le_card K v
  split_ifs <;> omega

lemma same_lt {c : ℝ → Bool} (hy : y ∈ K) (lt : y < z) (h : c x = c y) :
    rank K c x z < rank K c x y := by
  have := idx_strict hy lt; have := idx_le_card K z
  dsimp [rank]
  rw [_root_.ite_eq_left h]; split <;> omega

lemma diff_lt {c : ℝ → Bool} (hy : y ∈ K) (lt : y < z) (h : c x ≠ c y) :
    rank K c x y < rank K c x z := by
  have := idx_strict hy lt; have := idx_le_card K z
  dsimp [rank]
  rw [_root_.ite_eq_right h]; split <;> omega

lemma rank_le (K : Finset ℝ) (c : ℝ → Bool) (x y : ℝ) :
    rank K c x y ≤ (K.card+1)*(2*(K.card+1)+1) + 2*(K.card+1) := by
  refine add_le_add (Nat.mul_le_mul_right _ (Nat.sub_le ..)) ?_
  have := idx_le_card K y
  split <;> omega

/-- Bump of specified mass (zero legal) or huge plateau. -/
lemma bump (d b : ℝ) (want : Prop) {r H : ℝ}
    (hr : 0 < r) (hH : 0 < H) (hb : 0 ≤ b) (big : b < r*H) :
    ∃ w : Window, (∀ t, w t ≤ H ∧ (0 < w t → |t-d| ≤ 2*r)) ∧
      (want → w.mass = b) ∧
      (¬ want → b < w.mass ∧ ∀ t, |t-d| ≤ r → H ≤ w t) := by
  let p := Window.plateau (d-r) (d+r) r
  have pm := p.area_le_mass (show d-r ≤ d+r by linarith)
    (fun _ h => (Window.plateau_one hr (Set.Ioo_subset_Icc_self h)).ge)
  have pin : r ≤ p.mass := by linarith
  have pp : 0 < p.mass := hr.trans_le pin
  have gp : b < H * p.mass := by rw [mul_comm]; exact big.trans_le (by gcongr)
  have bound (a : ℝ≥0) (ha : (a:ℝ) ≤ H) (t : ℝ) :
      (a • p) t ≤ H ∧ (0 < (a • p) t → |t-d| ≤ 2*r) := by
    rw [Window.smul_apply]
    refine ⟨(mul_le_of_le_one_right a.coe_nonneg (Window.plateau_le_one ..)).trans ha, ?_⟩
    intro ht
    obtain ⟨l,u⟩ := (Window.plateau_pos hr).mp (pos_of_mul_pos_right ht a.coe_nonneg)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  by_cases hw : want
  · let k : ℝ≥0 := ⟨b/p.mass, by positivity⟩
    refine ⟨k • p,
      bound k ((div_lt_iff₀ pp).mpr gp).le, fun _ => ?_, fun f => (f hw).elim⟩
    rw [Window.mass_smul]
    exact div_mul_cancel₀ b pp.ne'
  · let k : ℝ≥0 := ⟨H,hH.le⟩
    refine ⟨k • p, bound k le_rfl, fun f => (hw f).elim,
      fun _ => ⟨by rw [Window.mass_smul]; exact gp, ?_⟩⟩
    intro t ht
    obtain ⟨l,u⟩ := abs_le.mp ht
    rw [Window.smul_apply, show p t = 1 from Window.plateau_one hr
      ⟨by linarith, by linarith⟩, mul_one]
    exact le_rfl

lemma packet (d b a y : ℝ) (same : Prop) {r H : ℝ}
    (hr : 0 < r) (hH : 0 < H) (hb : 0 ≤ b) (big : b < r*H) :
    ∃ w : Window, (∀ t, w t ≤ H ∧ (0 < w t → |t-d| ≤ 2*r)) ∧
      (¬ same → a = y → w.mass = b) ∧
      (∀ t, 0 < w t → same ∨ a ≤ y) ∧
      (same ∨ a < y → b < w.mass ∧ ∀ t, |t-d| ≤ r → H ≤ w t) := by
  by_cases h : same ∨ a ≤ y
  · obtain ⟨w,bnd,m,p⟩ := bump d b (¬ same ∧ a = y) hr hH hb big
    exact ⟨w, bnd, fun n e => m ⟨n,e⟩, fun _ _ => h, fun g => p fun ⟨n,e⟩ =>
      g.elim n (fun lt => lt.ne e)⟩
  · refine ⟨0, by simp [hH.le], fun _ e => (h (.inr e.le)).elim, by simp, ?_⟩
    rintro (g|g)
    · exact (h (.inl g)).elim
    · exact (h (.inr g.le)).elim

structure Spec (K : Finset ℝ) (c : ℝ → Bool) (a : ℝ → ℝ) (b bw : ℝ)
    (T : Tempo) : Prop where
  horn {x y z : ℝ} : x ∈ K → y ∈ K → z ∈ K → x < y → y < z →
    c x = c y → T.Horn x y z
  span {x y z : ℝ} : x ∈ K → y ∈ K → z ∈ K → x < y → y < z →
    c x ≠ c y → T.Span x y z
  mass {x y : ℝ} : x ∈ K → y ∈ K → x < y →
    c x = c y ∨ a x < y → b < (T.W x y).mass
  critical {x y : ℝ} : x ∈ K → y ∈ K → x < y →
    c x ≠ c y → a x = y → (T.W x y).mass = b
  tile : ∃ r : ℝ → Bar, (∀ x, (r x).large T.τ bw) ∧
    ∀ ⦃x y t u⦄, x ∈ K → y ∈ K → x < y → c x = c y →
      t ∈ (r x).times → u ∈ (r y).times →
      (r x).height + Real.exp (u-t) * (r y).height ≤ T.W x y (t-u)

/-- Clock centres in a short interval. -/
lemma clocks (K : Finset ℝ) {τ : ℝ} (hτ : 0 < τ) :
    ∃ δ : ℝ, 0 < δ ∧ δ < τ ∧ ∃ f : ℝ → ℝ, ∀ ⦃x y⦄, x ∈ K → x < y →
      3 * δ ≤ f x - f y ∧ f x - f y + 2*δ ≤ τ := by
  let δ := τ / (3*(K.card+1))
  have p : 0 < δ := by unfold δ; positivity
  have e : δ * (3*(K.card+1)) = τ := div_mul_cancel₀ _ (by positivity)
  have a : 0 ≤ K.card * δ := by positivity
  refine ⟨δ, p, by linarith, fun x => -(idx K x:ℝ)*(3*δ), ?_⟩
  intro x y hx lt
  have xy : (idx K x:ℝ) + 1 ≤ idx K y := by exact_mod_cast idx_strict hx lt
  have ub : (idx K y:ℝ) ≤ K.card := by exact_mod_cast idx_le_card K y
  have nn : 0 ≤ (idx K x:ℝ)*δ := by positivity
  constructor <;> linarith [mul_le_mul_of_nonneg_right xy p.le, mul_le_mul_of_nonneg_right ub p.le]

lemma radii (m : ℕ) {δ : ℝ} (p : 0 < δ) :
    ∃ r : ℕ → ℝ, Monotone r ∧ (∀ i, 0 < r i) ∧ r m ≤ δ ∧
      ∀ ⦃i j⦄, i < j → 4 * r i ≤ r j := by
  let r (i : ℕ) := (4:ℝ)^i * δ / 4^m
  have mono : Monotone r := by intro _ _ h; unfold r; gcongr; norm_num
  refine ⟨r, mono, fun _ => by unfold r; positivity, ?_, ?_⟩
  · exact (div_le_iff₀ (by positivity)).mpr (mul_comm ..).le
  intro i j lt
  rw [show 4 * r i = r (i+1) by unfold r; rw [pow_succ]; ring]
  exact mono lt

lemma heights (b bw : ℝ) {r : ℝ} (p : 0 < r) :
    ∃ H : ℕ → ℝ, Monotone H ∧ (∀ i, 0 < H i) ∧
      b < r * H 0 ∧ bw < r * (H 0 / 2) ∧
      ∀ ⦃i j⦄, i < j → 6 * H i ≤ H j := by
  let h := 2 * (|b| + |bw| + 1) / r
  have hp : 0 < h := by unfold h; positivity
  let H (i : ℕ) := (6:ℝ)^i * h
  have mono : Monotone H := by intro _ _ g; unfold H; gcongr; norm_num
  have eq : H 0 * r = 2 * (|b| + |bw| + 1) := by
    simp only [H, pow_zero, one_mul]; exact div_mul_cancel₀ _ p.ne'
  refine ⟨H, mono, fun _ => by unfold H; positivity, ?_, ?_, ?_⟩
  · linarith [le_abs_self b, abs_nonneg bw, abs_nonneg b]
  · linarith [le_abs_self bw, abs_nonneg b]
  intro i j lt
  rw [show 6 * H i = H (i+1) by unfold H; rw [pow_succ]; ring]
  exact mono lt

/-- Geometric estimates package. -/
structure Drawing (K : Finset ℝ) (c : ℝ → Bool) (a : ℝ → ℝ) (b bw : ℝ) (T : Tempo) where
  r : ℕ → ℝ
  H : ℕ → ℝ
  rm : Monotone r
  hm : Monotone H
  rs : ∀ ⦃i j⦄, i < j → 4 * r i ≤ r j
  hs : ∀ ⦃i j⦄, i < j → 6 * H i ≤ H j
  rp : 0 < r 0
  hp : ∀ i, 0 < H i
  short : r 0 < T.τ
  area : bw < r 0 * (H 0 / 2)
  f : ℝ → ℝ
  bound : ∀ x y t, T.W x y t ≤ H (rank K c x y) ∧ (0 < T.W x y t →
    |t-(f x - f y)| ≤ 2*r (rank K c x y))
  critical : ∀ ⦃x y⦄, x ∈ K → x < y →
    c x ≠ c y → a x = y → (T.W x y).mass = b
  active : ∀ ⦃x y t⦄, 0 < T.W x y t → c x = c y ∨ a x ≤ y
  plateau : ∀ ⦃x y⦄, x ∈ K → x < y →
    c x = c y ∨ a x < y → b < (T.W x y).mass ∧
      ∀ t, |t-(f x - f y)| ≤ r (rank K c x y) → H (rank K c x y) ≤ T.W x y t

lemma draw (K : Finset ℝ) (c : ℝ → Bool) (a : ℝ → ℝ) {b ℓ : ℝ}
    (hb : 0 < b) (hl : 0 < ℓ) (bw : ℝ) :
    ∃ T : Tempo, T.τ ≤ ℓ ∧ Nonempty (Drawing K c a b bw T) := by
  let τ := min ℓ (1/10)
  obtain ⟨δ,p,d,f,clock⟩ := clocks K (show 0 < τ by unfold τ; positivity)
  let m := (K.card+1)*(2*(K.card+1)+1) + 2*(K.card+1)
  obtain ⟨r,rm,rp,rb,rs⟩ := radii m p
  obtain ⟨H,hm,hp,mass,area,hs⟩ := heights b bw (rp 0)
  have big (n) : b < r n * H n :=
    mass.trans_le (mul_le_mul (rm (Nat.zero_le n)) (hm (Nat.zero_le n)) (hp _).le (rp _).le)
  have pack (x y) :
      ∃ w : Window, (∀ t, w t ≤ H (rank K c x y) ∧ (0 < w t →
        |t-(f x - f y)| ≤ 2*r (rank K c x y))) ∧
      (∀ t, 0 < w t → c x = c y ∨ a x ≤ y) ∧
      (∀ t, 0 < w t → t ∈ Set.Icc δ τ) ∧
      (x ∈ K → x < y →
        (c x ≠ c y → a x = y → w.mass = b) ∧
        (c x = c y ∨ a x < y → b < w.mass ∧
          ∀ t, |t-(f x-f y)| ≤ r (rank K c x y) → H (rank K c x y) ≤ w t)) := by
    by_cases h : x ∈ K ∧ x < y
    · obtain ⟨w,bnd,cr,act,g⟩ := packet (f x-f y) b (a x) y (c x = c y)
        (rp _) (hp _) hb.le (big (rank K c x y))
      refine ⟨w,bnd,act,fun t ht => ?_,fun _ _ => ⟨cr,g⟩⟩
      obtain ⟨l,u⟩ := abs_le.mp ((bnd t).2 ht)
      obtain ⟨l',u'⟩ := clock h.1 h.2
      have e := (rm (rank_le K c x y)).trans rb
      constructor
      · linarith only [l,l',e]
      · linarith only [u,u',e]
    · exact ⟨0, by simpa using (hp (rank K c x y)).le, by simp, by simp,
        fun hx lt => (h ⟨hx,lt⟩).elim⟩
  choose W bnd act s g using pack
  exact ⟨⟨W,δ,τ,p,d.le,min_le_right ..,s⟩, min_le_left .., ⟨⟨r,H,rm,hm,rs,hs,rp _,hp,
    ((rm (Nat.zero_le m)).trans rb).trans_lt d, area, f, bnd,
    fun x y hx lt => (g x y hx lt).1, fun x y t => act x y t,
    fun x y hx lt => (g x y hx lt).2⟩⟩⟩

variable {c : ℝ → Bool} {a : ℝ → ℝ} {b bw : ℝ} {T : Tempo}
namespace Drawing
variable (d : Drawing K c a b bw T)

lemma low {n : ℕ} (h : rank K c x y < n) {t : ℝ} (p : 0 < T.W x y t) :
    6 * T.W x y t ≤ d.H n ∧
    -(d.r n)/2 ≤ t - (d.f x - d.f y) ∧
    t - (d.f x - d.f y) ≤ d.r n / 2 := by
  obtain ⟨bnd,e⟩ := d.bound x y t
  obtain ⟨l,u⟩ := abs_le.mp (e p)
  have := d.rs h
  exact ⟨by linarith [d.hs h], by linarith, by linarith⟩

lemma pos {t} (p : d.H (rank K c x y) ≤ T.W x y t) : 0 < t :=
  T.pos.trans_le (T.support x y t ((d.hp _).trans_le p)).1

include d

lemma horn (hx : x ∈ K) (hy : y ∈ K)
    (xy : x < y) (yz : y < z) (h : c x = c y) : T.Horn x y z := by
  intro t u p q
  obtain ⟨b₁,l₁,u₁⟩ := d.low (same_lt hy yz h) p
  obtain ⟨b₂,l₂,u₂⟩ := d.low (tail_lt c hx xy z y) q
  have e := (d.plateau hx xy (.inl h)).2 (t-u)
    (abs_le.mpr (by constructor <;> linarith))
  have f : Real.exp (u-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [d.pos e])
  linarith [mul_le_of_le_one_left q.le f]

lemma span (hx : x ∈ K) (hy : y ∈ K)
    (xy : x < y) (yz : y < z) (h : c x ≠ c y) : T.Span x y z := by
  intro t u p q
  obtain ⟨b₁,l₁,u₁⟩ := d.low (diff_lt hy yz h) p
  obtain ⟨b₂,l₂,u₂⟩ := d.low (tail_lt c hx xy z z) q
  have lt := ((d.active p).resolve_left h).trans_lt yz
  have e := (d.plateau hx (xy.trans yz) (.inr lt)).2 (t+u)
    (abs_le.mpr (by constructor <;> linarith))
  have f : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr
    (neg_nonpos.mpr (T.pos.le.trans (T.support _ _ _ p).1))
  linarith [mul_le_of_le_one_left q.le f]

lemma spec : Spec K c a b bw T := by
  refine ⟨fun hx hy _ => d.horn hx hy,
    fun hx hy _ => d.span hx hy,
    fun hx _ xy h => (d.plateau hx xy h).1,
    fun hx _ => d.critical hx,
    ?_⟩
  have hp := d.hp 0
  let r (x) : Bar := ⟨d.f x,d.f x+d.r 0,d.H 0/2,by linarith [d.rp],by positivity⟩
  refine ⟨r, ?_, ?_⟩
  · intro x
    simpa [Bar.large,Bar.area,r] using And.intro d.short d.area
  intro x y t u hx _ xy h p q
  obtain ⟨lt,ut⟩ : d.f x < t ∧ t < d.f x + d.r 0 := p
  obtain ⟨lu,uu⟩ : d.f y < u ∧ u < d.f y + d.r 0 := q
  show d.H 0/2 + Real.exp (u-t)*(d.H 0/2) ≤ _
  have e := (d.plateau hx xy (.inl h)).2 (t-u)
    ((show |t-u - (d.f x - d.f y)| ≤ d.r 0 from
      abs_le.mpr (by constructor <;> linarith)).trans (d.rm (Nat.zero_le _)))
  have f : Real.exp (u-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [d.pos e])
  refine le_trans ?_ ((d.hm (Nat.zero_le _)).trans e)
  linarith [mul_le_of_le_one_left (by positivity : 0 ≤ d.H 0 / 2) f]

end Drawing

lemma realise (K : Finset ℝ) (c : ℝ → Bool) (a : ℝ → ℝ) {b ℓ : ℝ}
    (hb : 0 < b) (hl : 0 < ℓ) (bw : ℝ) :
    ∃ T : Tempo, T.τ ≤ ℓ ∧ Spec K c a b bw T := by
  obtain ⟨T,h,⟨d⟩⟩ := draw K c a hb hl bw
  exact ⟨T,h,d.spec⟩

variable {I J : Finset ℝ}

/-- Assignment of two vertices after the first |J| in I to each vertex of J. -/
structure Reserve (I J : Finset ℝ) (a : ℝ → ℝ) : Prop where
  free : ∀ ⦃x⦄, x ∈ I → idx I x < J.card → a x = x
  pair : ∀ ⦃y⦄, y ∈ J → ∃ x ∈ I, ∃ z ∈ I, x ≠ z ∧ a x = y ∧ a z = y

lemma Reserve.congr {a' : ℝ → ℝ} (h : Reserve I J a)
    (e : ∀ x ∈ I, a' x = a x) : Reserve I J a' := by
  refine ⟨fun x hx n => (e x hx).trans (h.free hx n), ?_⟩
  intro y hy
  obtain ⟨x,hx,z,hz,n,r,s⟩ := h.pair hy
  exact ⟨x,hx,z,hz,n,(e x hx).trans r,(e z hz).trans s⟩

lemma reserve (q : 3*J.card ≤ I.card) : ∃ a, Reserve I J a := by
  have f (n : ℕ) : ∃ y, ∀ ⦃z⦄, z ∈ J → idx J z = n → y = z := by
    by_cases hn : n < J.card
    · obtain ⟨y,hy,h⟩ := idx_surj J hn
      exact ⟨y, fun z hz e => (idx_eq_iff hy hz).mp (h.trans e.symm)⟩
    · exact ⟨0, fun z hz e => (hn (e ▸ idx_lt_card hz)).elim⟩
  choose g hg using f
  let a x := if idx I x < J.card then x else g ((idx I x - J.card) / 2)
  refine ⟨a, fun x _ h => _root_.ite_eq_left h, ?_⟩
  intro y hy
  have := idx_lt_card hy
  obtain ⟨x,hx,h⟩ := idx_surj I (show J.card + idx J y * 2 < I.card by omega)
  obtain ⟨z,hz,k⟩ := idx_surj I (show J.card + idx J y * 2 + 1 < I.card by omega)
  refine ⟨x,hx,z,hz,by rintro rfl; omega,?_,?_⟩ <;>
    unfold a <;> rw [_root_.ite_eq_right (by omega)] <;> exact hg _ hy (by omega)

namespace Spec

variable (s : Spec K c a b bw T)
include s

lemma bridge (u : I ⊆ K) (v : J ⊆ K) (h : Ahead I J) (g : Reserve I J a)
    (p : Bool) (cp : ∀ x ∈ I, c x = p) (cj : ∀ y ∈ J, c y ≠ p) : T.Bridge b I J := by
  have d : ∀ x ∈ I, ∀ y ∈ J, c x ≠ c y := by
    intro x hx y hy
    rw [cp x hx]
    exact (cj _ hy).symm
  refine ⟨fun hx hy xy hz => s.horn (u hx) (u hy) (v hz) xy (h hy hz)
      ((cp _ hx).trans (cp _ hy).symm),
    fun hx hy hz yz => s.span (u hx) (v hy) (v hz) (h hx hy) yz (d _ hx _ hy),
    fun hx n hy => s.mass (u hx) (v hy) (h hx hy) (.inr (by rw [g.free hx n]; exact h hx hy)), ?_⟩
  intro y hy
  obtain ⟨x,hx,z,hz,e,r,t⟩ := g.pair hy
  exact ⟨x,hx,z,hz,e,s.critical (u hx) (v hy) (h hx hy) (d _ hx _ hy) r,
    s.critical (u hz) (v hy) (h hz hy) (d _ hz _ hy) t⟩

lemma tuned (u : I ⊆ K) (p : Bool) (cp : ∀ x ∈ I, c x = p) : T.Tuned I :=
  fun _ _ _ hx hy hz xy yz => s.horn (u hx) (u hy) (u hz) xy yz
    ((cp _ hx).trans (cp _ hy).symm)

lemma thick (u : I ⊆ K) (p : Bool) (cp : ∀ x ∈ I, c x = p) : T.Thick b I :=
  fun _ _ hx hy xy => s.mass (u hx) (u hy) xy (.inl ((cp _ hx).trans (cp _ hy).symm))

lemma firm (u : I ⊆ K) (p : Bool) (cp : ∀ x ∈ I, c x = p) : T.Firm I bw := by
  obtain ⟨r,large,tile⟩ := s.tile
  refine ⟨s.tuned u p cp,r,fun x _ => large x,?_⟩
  intro S w hw
  refine ⟨fun i hi => (hw i hi).2.1,?_⟩
  rintro x ⟨(hx : x ∈ S.val),n⟩
  let y := S.val.max' S.property.2
  have hy : y ∈ S.val := Finset.max'_mem ..
  have xy : x < y := lt_of_le_of_ne (Finset.le_max' _ _ hx) n
  have e : c x = c y :=
    (cp _ (S.property.1 hx)).trans (cp _ (S.property.1 hy)).symm
  exact (add_lt_add (hw x hx).2.2
    (mul_lt_mul_of_pos_left (hw y hy).2.2 (Real.exp_pos _))).trans_le
      (tile (u (S.property.1 hx)) (u (S.property.1 hy)) xy e (hw x hx).1 (hw y hy).1)

end Spec

lemma assign {n : ℕ} (C : Fin (n+1) → Finset ℝ) (A : Fin n → Finset ℝ)
    (q : ∀ i : Fin n, Trio (C i.castSucc) (A i) (C i.succ)) :
    ∃ (c : ℝ → Bool) (a : ℝ → ℝ),
      (∀ i, ∀ x ∈ C i, c x = true) ∧
      ∀ i : Fin n, (∀ x ∈ A i, c x = false) ∧
        Reserve (C i.castSucc) (A i) a ∧ Reserve (A i) (C i.succ) a := by
  induction n with
  | zero => exact ⟨fun _ => true,id,fun _ _ _ => rfl, fun i => Fin.elim0 i⟩
  | succ n ih =>
    have h0 := q 0
    let L := C (Fin.castSucc 0)
    obtain ⟨l,hl⟩ := reserve h0.longL
    obtain ⟨m,hm⟩ := reserve h0.longA
    obtain ⟨c,a,pos,rest⟩ := ih (fun i => C i.succ) (fun i => A i.succ) (fun i => q i.succ)
    have after (i) : Ahead (A 0) (C (Fin.succ i)) := by
      induction i using Fin.induction with
      | zero => exact h0.ab
      | succ i hi => exact hi.trans (q i.succ).lb (q i.succ).neL
    let c' (x) := if x ∈ L then true else if x ∈ A 0 then false else c x
    let a' (x) := if x ∈ L then l x else if x ∈ A 0 then m x else a x
    have neg (x) (hx : x ∈ A 0) : c' x = false ∧ a' x = m x := by
      have : x ∉ L := fun g => lt_irrefl x (h0.la g hx)
      simp [c',a',this,hx]
    have unchanged {S : Finset ℝ} (h : Ahead (A 0) S) (x) (hx : x ∈ S) :
        c' x = c x ∧ a' x = a x := by
      have f : x ∉ A 0 := fun g => lt_irrefl x (h g hx)
      have g : x ∉ L := fun g => lt_irrefl x ((h0.la.trans h h0.neA) g hx)
      simp [c',a',f,g]
    refine ⟨c',a',Fin.forall_fin_succ.mpr ⟨?_,?_⟩, Fin.forall_fin_succ.mpr ⟨?_,?_⟩⟩
    · exact fun x (hx : x ∈ L) => _root_.ite_eq_left hx
    · exact fun i x hx => (unchanged (after i) x hx).1.trans (pos i x hx)
    · exact ⟨fun x hx => (neg x hx).1, hl.congr fun x (hx : x ∈ L) => _root_.ite_eq_left hx,
        hm.congr fun x hx => (neg x hx).2⟩
    · intro i
      have p : Ahead (A 0) (C i.succ.castSucc) := after i.castSucc
      have q' := p.trans (q i.succ).la (q i.succ).neL
      exact ⟨fun x hx => (unchanged q' x hx).1.trans ((rest i).1 x hx),
        (rest i).2.1.congr fun x hx => (unchanged p x hx).2,
        (rest i).2.2.congr fun x hx => (unchanged q' x hx).2⟩
end Design

theorem design {n : ℕ} (C : Fin (n+1) → Finset ℝ) (A : Fin n → Finset ℝ)
    (q : ∀ i : Fin n, Trio (C i.castSucc) (A i) (C i.succ))
    {b ℓ : ℝ} (hb : 0 < b) (hl : 0 < ℓ) (bw : ℝ) :
    ∃ T : Tempo, T.τ ≤ ℓ ∧ T.Firm (Finset.univ.biUnion C) bw ∧
      ∀ i : Fin n, T.For b (C i.castSucc) (A i) (C i.succ) := by
  obtain ⟨c,a,pos,rest⟩ := Design.assign C A q
  let P := Finset.univ.biUnion C
  have u (i) : C i ⊆ P := fun _ hx => Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hx⟩
  have cp (x) (hx : x ∈ P) : c x = true := by
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hx
    exact pos i x hi
  let K := P ∪ Finset.univ.biUnion A
  have p : P ⊆ K := Finset.subset_union_left
  obtain ⟨T,le,s⟩ := Design.realise K c a hb hl bw
  have f := s.firm p true cp
  refine ⟨T,le,f,?_⟩
  intro i
  have l := (u i.castSucc).trans p
  have m : A i ⊆ K := fun _ hx =>
    Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hx⟩)
  have r := (u i.succ).trans p
  have sub := Finset.union_subset (u i.castSucc) (u i.succ)
  obtain ⟨neg,rl,rr⟩ := rest i
  refine ⟨q i,hb,f.tuned.sub sub,s.tuned m false neg,(s.thick p true cp).sub sub,
    s.thick m false neg,
    s.bridge l m (q i).la rl true (pos _) (fun y hy => by simp [neg y hy]),
    s.bridge m r (q i).ab rr false neg (fun y hy => by simp [pos _ y hy]), ?_⟩
  intro x y z hx hy hz
  exact s.span (l hx) (m hy) (r hz) ((q i).la hx hy) ((q i).ab hy hz)
    (by simp [pos _ x hx,neg y hy])

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Snake.Impl
