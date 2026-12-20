module

public import OAI.NumberTheory.BSD.C09.Width.Bellman
public import OAI.NumberTheory.BSD.C08.Diag.Cost
public import OAI.NumberTheory.BSD.C08.Diag.Profile
import OAI.NumberTheory.BSD.C09.Width.Cells
import OAI.NumberTheory.BSD.C08.Diag.Exhaust
import OAI.NumberTheory.BSD.C09.Wave.ProfileExtra

/-!
From profile slots and diagonal increments to the matching and depletion
hypotheses of the Bellman bound.
-/

noncomputable section

namespace OAI.NumberTheory.BSD.C09.Width

open Filter Topology HeckeWeil.AR

variable {G : PhaseGroup} {C : Cost G}

variable {L R W : Type*} [RankLat L] [RankLat R] [RankLat W]

@[expose] public section

/--
An early net in Z. We can take a single ultrafilter.
-/
structure Early (G : PhaseGroup) where
  f : Filter (Z G)
  neBot : f.NeBot
  tends : Tendsto Z.t f atBot

attribute [instance] Early.neBot

structure Port (C : Cost G) (e : Early G) (K : Profile G → L) (good : L → Prop) : Prop where
  inf : ∀ {x y}, good x → good y → good (x ⊓ y)
  zero : K 0 = ⊤
  sup (p q : Profile G) : K (p ⊔ q) = K p ⊓ K q
  goodK {p} : C.Regular p → good (K p)
  generic {p x} : C.Regular p → good x →
    ∃ d, ∀ z, Tendsto (fun t => gap x (K (p.tr (z * t)))) e.f (𝓝 d)

/-- A mass budget: spending this much on top of some existing slot
will exhaust a given cut. -/
def Budget (C : Cost G) (K : Profile G → L) (x : L) (a : ℝ) : Prop :=
  ∃ r, C.Regular r ∧ x ≤ K r ∧
    ∀ p, C.Regular p → r ≤ p → r.mass + a ≤ p.mass → x ⊓ K p = ⊥

/-- The rectangle increment rule we need when taking a left step.
-/
def Increment (C : Cost G) (r : Rect L R W) (K : Profile G → L) (N : Profile G → R)
    (d : W) (f : Profile G) : Prop :=
  ∀ (a b q : Profile G), C.Regular a → C.Regular b → C.Regular q →
    a ≤ b → f.Rect (b - a) q →
    d ⊓ r.left (K a) ≤ r.cross (K b) (N q)

end

/-! ## Saturating the early net -/

namespace Early

variable (e : Early G)

/-- The offsets need not fix the early net: just use the supremum filter
of all translates, which inherits genericity since we will only use
common-limits. -/
def sat := ⨆ z : Z G, Filter.map (z * ·) e.f

instance : e.sat.NeBot :=
  (Filter.map_neBot (m := ((1 : Z G) * ·)) (f := e.f)).mono (le_iSup (fun z =>
    Filter.map (z * ·) e.f) 1)

lemma offset (z : Z G) : Tendsto (z * ·) e.sat e.sat := by
  refine tendsto_iSup.mpr fun t => tendsto_map'_iff.mpr ?_
  simp only [Function.comp_def, ← mul_assoc]
  exact le_iSup (fun z => Filter.map (z * ·) e.f) (z * t)

lemma early : Tendsto Z.t e.sat atBot := by
  refine tendsto_iSup.mpr fun t => tendsto_map'_iff.mpr ?_
  simp only [Function.comp_def, Z.t_mul]
  exact tendsto_atBot.mpr fun b => (e.tends.eventually
    (eventually_le_atBot (b - t.t))).mono fun _ h => le_sub_iff_add_le'.mp h

lemma mass (r p : Profile G) :
    ∀ᶠ z in e.sat, (r ⊔ p.tr z).mass = r.mass + p.mass := by
  obtain ⟨b, hb⟩ := r.disjoint_tr_early p
  filter_upwards [e.early.eventually (eventually_le_atBot b)] with z hz
  simpa [show r ⊓ p.tr z = 0 from (hb z hz).eq_bot] using r.mass_sup_add_mass_inf (p.tr z)

end Early

variable {e : Early G} {K : Profile G → L} {N : Profile G → R}
variable {good : L → Prop} {ok : R → Prop}

namespace Port

lemma anti (l : Port C e K good) : Antitone K := by
  intro a b hab
  have eq := l.sup a b
  rw [sup_eq_right.mpr hab] at eq
  exact eq.le.trans inf_le_left

def slots (l : Port C e K good) (hc : C.Good) {p} (hp : C.Regular p) : Slots L where
  Good := good
  inf := l.inf
  f := Filter.map (fun z => K (p.tr z)) e.sat
  neBot := Filter.map_neBot
  eventually_good := eventually_map.mpr (.of_forall fun z =>
    l.goodK (hc.regular_tr hp z))
  generic x hx := by
    obtain ⟨d, hd⟩ := l.generic hp hx
    exact ⟨d, tendsto_map'_iff.mpr (tendsto_iSup.mpr fun z =>
      tendsto_map'_iff.mpr (hd z))⟩

lemma kills (l : Port C e K good) (hc : C.Good) {p} (hp : C.Regular p)
    {x a} (b : Budget C K x a) {k : ℕ} (hk : a ≤ k * p.mass) :
    Kills (l.slots hc hp).f k x := by
  induction k generalizing x a with
  | zero =>
    obtain ⟨r, hr, hxr, hb⟩ := b
    simpa only [Kills, inf_eq_left.mpr hxr] using hb r hr le_rfl (by simpa using hk)
  | succ k ih =>
    obtain ⟨r, hr, hxr, hb⟩ := b
    rw [Kills]
    apply eventually_map.mpr
    filter_upwards [e.mass r p] with z hz
    refine ih ⟨r ⊔ p.tr z, hc.regular_sup hr (hc.regular_tr hp z), ?_, ?_⟩ le_rfl
    · rw [l.sup]
      exact inf_le_inf hxr le_rfl
    · intro q hq le hm
      apply bot_unique ((inf_le_inf inf_le_left le_rfl).trans
        (hb q hq (le_sup_left.trans le) ?_).le)
      push_cast at hk
      linarith only [hm, hk, hz]

variable {r : Rect L R W} {d : W} {f : Profile G}

/-- To match left slots for any regular p, it suffices that right slots are
for a profile q compactly inside f. Use an increment chain from zero to p:
each increment is thin around some fixed center, thus brings along a right
slot at that fixed offset. These right slots may all be required generic. -/
lemma match_slots (l : Port C e K good) (n : Port C e N ok)
    (hc : C.Good) (inc : Increment C r K N d f)
    {p q} (hp : C.Regular p) (hq : C.Regular q) (h : q.Inside f) :
    Matches r d (l.slots hc hp).f (n.slots hc hq).f := by
  obtain ⟨ε, hε, rect⟩ := h.rect
  intro s hs
  have hg : ∀ᶠ z in e.sat, N (q.tr z) ∈ s := hs
  apply eventually_map.mpr
  have chain := hc.chain hc.regular_zero hp bot_le hε
  clear hp
  induction chain with
  | refl =>
    apply Eventually.of_forall
    intro z
    simp [l.zero]
    exact .refl
  | @tail a b _ step ih =>
    obtain ⟨ga, gb, le, u, -, thin⟩ := step
    filter_upwards [ih, (e.offset u).eventually hg] with z iz uz
    have le' : a.tr z ≤ b.tr z := by simpa
    refine iz.tail ⟨l.anti le', _, uz, inc _ _ _
      (hc.regular_tr ga _) (hc.regular_tr gb _) (hc.regular_tr hq _) le' ?_⟩
    simpa using (rect thin).tr z

/-! ## Choosing matching trims and depletion counts -/

lemma choose (hc : C.Good) {a : ℝ} (ha : 0 ≤ a)
    (h : f.Lsc) (pos : 0 < f.mass) :
    ∃ (k : ℕ) (p : Profile G), 1 ≤ (k : ℝ) ∧
      (k - 1 : ℝ) * f.mass ≤ a ∧ C.Regular p ∧ p.Inside f ∧ a ≤ k * p.mass := by
  let k := ⌊a / f.mass⌋₊ + 1
  refine ⟨k, ?_⟩
  have le : (k - 1 : ℝ) * f.mass ≤ a := by
    simp only [k, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
    exact (le_div_iff₀ pos).mp (Nat.floor_le (div_nonneg ha pos.le))
  have lt : a < k * f.mass := by
    rw [← div_lt_iff₀ pos]
    simpa only [k, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (a / f.mass)
  obtain ⟨q, reg, inside, -, pt⟩ := hc.exhaust h
  have tend := Profile.tendsto_mass (Profile.tendsto_of_dominated f
    (.of_forall fun i => (inside i).le) pt)
  obtain ⟨i, hi⟩ := ((tend.const_mul (k : ℝ)).eventually (le_mem_nhds lt)).exists
  exact ⟨_, by simp [k], le, reg i, inside i, hi⟩

lemma round {a b n m k l U D : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hn : 0 ≤ n) (hm : 0 ≤ m)
    (hk : 1 ≤ k) (hl : 1 ≤ l)
    (h1 : (k - 1) * n ≤ a) (h2 : (l - 1) * m ≤ b)
    (hU : 0 ≤ U) (hD : (k + l - 1) * U ≤ k * l * D) :
    (a * m + b * n + n * m) * U ≤ (a + n) * (b + m) * D := by
  have kpos := lt_of_lt_of_le zero_lt_one hk
  have lpos := lt_of_lt_of_le zero_lt_one hl
  have aux : (a + n) * (k - 1) * ((b + m) * (l - 1)) ≤ a * k * (b * l) := by
    exact mul_le_mul (by linarith only [h1]) (by linarith only [h2])
      (mul_nonneg (by positivity) (sub_nonneg.mpr hl)) (by positivity)
  apply le_of_mul_le_mul_left _ (mul_pos kpos lpos)
  linarith only [mul_le_mul_of_nonneg_right aux hU, mul_le_mul_of_nonneg_left hD
    (show 0 ≤ (a + n) * (b + m) by positivity)]

/--
Reduce the target estimate to an estimate with explicit matching slots
and integer depletion counts (to be discharged using the slope mesh and
Bellman lemma).

Think of a,b as remaining widths on each side; m,n the mass and comass
of f. The target lower bound for drop D relative to starting value U
is the factor

    1 - a/(a+n) * b/(b+m).

Choose k natural so that k slots (even for a slight trim of f) will
exhaust the left, while a/(a+n) ≥ (k−1)/k. Similarly l on right.
Bellman gives us

    D ≥ (k+l−1)/(kl) U

and this suffices. We write everything without divisions.
-/
public theorem match_bound (l : Port C e K good) (n : Port C e N ok)
    (hc : C.Good) (hf : f.Lsc) (pos : 0 < f.mass)
    (inc : Increment C r K N d f) (inc' : Increment C r.swap N K d (star f))
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    {x : L} (bx : Budget C K x a) {y : R} (by' : Budget C N y b)
    {U D : ℝ} (hU : 0 ≤ U)
    (test : ∀ (S : Slots L) (T : Slots R), S.Good = good → T.Good = ok →
      Matches r d S.f T.f → Matches r.swap d T.f S.f →
      ∀ (k j : ℕ), 1 ≤ (k : ℝ) → 1 ≤ (j : ℝ) →
      Kills S.f k x → Kills T.f j y →
      (k + j - 1 : ℝ) * U ≤ (k : ℝ) * j * D) :
    (a * f.mass + b * f.comass + f.comass * f.mass) * U ≤
      (a + f.comass) * (b + f.mass) * D := by
  have ne : f ≠ 0 := by
    rintro rfl
    simp at pos
  have pos' := hf.comass_pos ne
  obtain ⟨k, p, hk, hk1, hp, ip, pay⟩ := choose hc ha hf.star (by simpa)
  obtain ⟨j, q, hj, hj1, hq, iq, qay⟩ := choose hc hb hf pos
  rw [Profile.mass_star] at hk1
  refine round ha hb pos'.le pos.le hk hj hk1 hj1 hU ?_
  exact test (l.slots hc hp) (n.slots hc hq) rfl rfl
    (l.match_slots n hc inc hp hq iq) (n.match_slots l hc inc' hq hp ip) k j hk hj
    (l.kills hc hp bx pay) (n.kills hc hq by' qay)

end Port
end OAI.NumberTheory.BSD.C09.Width
