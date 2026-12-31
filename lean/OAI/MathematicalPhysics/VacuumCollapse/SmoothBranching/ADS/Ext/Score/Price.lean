module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Score.Core

/-!
# Pricing the score

The price estimates for formal runs. Costs can be individual to each
multi-index, or built from tag allowances. As usual the estimates
emphasize the quadratic gain in corrections, work for differences too,
and don't incur costs adding over the number of eliminated axes.
By manipulating costs, we can also use this for degree support
calculations.

Also defines auxiliary series from the score:
* the optical generator and flux at each step;
* density and Hamiltonian with linear parts subtracted (`reaction`,
  `trailing`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Score

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Set ZoomCalc Raw

variable [Zoom] {t : Tune} {σ β ρ : Type}

/-! ## Linearized Hamiltonian -/

def DQ (g Y : MF) : OH :=
  fun z => form (-(g z.1)⁻¹ * Y z.1 * (g z.1)⁻¹) z.2

def dq {Θ : Type} (g : MF) (Y : Profile Θ) : Avg.Wave Θ :=
  fun p => DQ g (freeze Y p.1) p.2

/-! ## Auxiliary outputs -/

section
variable [Finite σ] (s : Score t) (k : Ink t σ)

/-- Density with linear part subtracted; intended in positive degrees. -/
def reaction (u : Set t.Note) : Logic.Meter σ t.key :=
  s.e k u - (s.h k u).map (lin s.Λ k.lead)

/-- Hamiltonian with linear part subtracted; intended in positive degrees. -/
def trailing (u : Set t.Note) : Series σ (GO t.key) :=
  s.ham k u - (s.h k u).map (dq k.lead)

def focusedHam (a : t.Note) (θ : Clocks t.key) : Series σ (OP (t.key a)) :=
  Avg.focusS a (s.ham k (Iio a)) θ

def focusedGen (a : t.Note) (θ : Clocks t.key) : ℕ → Series σ (OP (t.key a)) :=
  (s.pipe a θ).device.gen (s.focusedHam k a θ)

/-- The `ℓ`-th time coefficient of the generator at an averaging step. -/
def generator (a : t.Note) (ℓ : ℕ) : Series σ (GO t.key) :=
  ⟨fun n p => s.focusedGen k a p.1 ℓ n (p.1 a, p.2)⟩

/-- The (`ℓ+1`)-st time coefficient of the mean gain in that step. -/
def flux (a : t.Note) (ℓ : ℕ) : Series σ (GO t.key) :=
  ⟨fun n p => Avg.flux (s.focusedHam k a p.1) (s.focusedGen k a p.1) ℓ n p.2⟩

end

/-! ## Output comparisons -/

section
variable [Finite σ]

/-- Compare outputs at a grade.
`V` compares vacuum fields and `O` optical fields.
For price estimates:
* the prices can be at par (metric fields),
* low (costs of differentiation etc.),
* high (quadratic gain). -/
structure Contrast (s : Score t) (k k' : Ink t σ) (n : MI σ) (low par high : ℝ)
    (V : ℝ → GM t.key → GM t.key → Prop)
    (O : ℝ → GO t.key → GO t.key → Prop) : Prop where
  wave (a) : V par (s.wave k a n) (s.wave k' a n)
  h {u} : IsLowerSet u → V par (s.h k u n) (s.h k' u n)
  e {u} : IsLowerSet u → V low (s.e k u n) (s.e k' u n)
  ham {u} : IsLowerSet u → O low (s.ham k u n) (s.ham k' u n)
  generator (a ℓ) : O low (s.generator k a ℓ n) (s.generator k' a ℓ n)
  reaction {u} : IsLowerSet u → V high (s.reaction k u n) (s.reaction k' u n)
  trailing {u} : IsLowerSet u → O high (s.trailing k u n) (s.trailing k' u n)
  corr : V high (s.corr k n) (s.corr k' n)
  flux (a ℓ) : O high (s.flux k a ℓ n) (s.flux k' a ℓ n)

section
variable (s : Score t)

/-- Price bounds. -/
abbrev Cost (k : Ink t σ) (Ω : Avg.Port) (n : MI σ) (low par high : ℝ) :=
  s.Contrast k k n low par high (fun p f _ => Price p f) (fun p f _ => Above Ω p f)

/-- Price bounds on the difference. -/
abbrev Delta (k k' : Ink t σ) (Ω : Avg.Port) (n : MI σ) (low par high : ℝ) :=
  s.Contrast k k' n low par high (fun p f g => Price p (f-g)) (fun p f g => Above Ω p (f-g))

/-- Vanishing. -/
abbrev Rest (k : Ink t σ) (Ω : Avg.Port) (n : MI σ) :=
  s.Contrast k k n 0 0 0 (fun _ f _ => f = 0) (fun _ f _ => EqOn f 0 (Avg.over Ω))

end

variable {s : Score t} {k k' : Ink t σ} {n : MI σ} {l p h l' p' h' : ℝ} {Ω : Avg.Port}

namespace Contrast

variable {V : ℝ → GM t.key → GM t.key → Prop} {O : ℝ → GO t.key → GO t.key → Prop}

theorem mono (r : s.Contrast k k' n l p h V O)
    (mv : ∀ ⦃p q f g⦄, V p f g → q ≤ p → V q f g)
    (mo : ∀ ⦃p q f g⦄, O p f g → q ≤ p → O q f g)
    (hl : l' ≤ l) (hp : p' ≤ p) (hh : h' ≤ h) :
    s.Contrast k k' n l' p' h' V O where
  wave a := mv (r.wave a) hp
  h u := mv (r.h u) hp
  e u := mv (r.e u) hl
  ham u := mo (r.ham u) hl
  generator a ℓ := mo (r.generator a ℓ) hl
  reaction u := mv (r.reaction u) hh
  trailing u := mo (r.trailing u) hh
  corr := mv r.corr hh
  flux a ℓ := mo (r.flux a ℓ) hh

theorem fabric (r : s.Contrast k k' n l p h V O) :
    V p (s.fabric k n) (s.fabric k' n) := by
  rw [← h_empty, ← h_empty]
  exact r.h isLowerSet_empty

theorem dens (r : s.Contrast k k' n l p h V O) :
    V l (s.dens k n) (s.dens k' n) := by
  rw [← e_empty, ← e_empty]
  exact r.e isLowerSet_empty

end Contrast

theorem Cost.mono (r : s.Cost k Ω n l p h) :
    l' ≤ l → p' ≤ p → h' ≤ h → s.Cost k Ω n l' p' h' :=
  Contrast.mono r (fun _ _ _ _ => Price.mono) (fun _ _ _ _ => PriceOn.mono)

theorem Delta.mono (r : s.Delta k k' Ω n l p h) :
    l' ≤ l → p' ≤ p → h' ≤ h → s.Delta k k' Ω n l' p' h' :=
  Contrast.mono r (fun _ _ _ _ => Price.mono) (fun _ _ _ _ => PriceOn.mono)

theorem rest_of_cost (r : ∀ p, s.Cost k Ω n p p p) :
    s.Rest k Ω n where
  wave a := zero_of_price fun p => (r p).wave a
  h u := zero_of_price fun p => (r p).h u
  e u := zero_of_price fun p => (r p).e u
  ham u x hx := zero_of_price fun p => (r p).ham u x hx
  generator a ℓ x hx := zero_of_price fun p => (r p).generator a ℓ x hx
  reaction u := zero_of_price fun p => (r p).reaction u
  trailing u x hx := zero_of_price fun p => (r p).trailing u x hx
  corr := zero_of_price fun p => (r p).corr
  flux a ℓ x hx := zero_of_price fun p => (r p).flux a ℓ x hx

end

/-! ## Estimates -/

structure Hall.PricePlan (H : Hall σ β ρ) (τ : Logic.Tariff σ) (w : ℝ) : Prop where
  balanced : τ.Balanced
  through : τ.D ⊆ H.D
  vac : H.w ≤ w
  opt : H.ow ≤ w
  reserve : 10^6*w ≤ τ.reserve

/-- Funding the positive terms of the bed and seeds. -/
structure Ink.Funds (k : Ink t σ) (τ : Logic.Tariff σ) (w : ℝ) : Prop where
  bed {n} : n ∈ τ.D → n ≠ 0 → Price (τ.p n) (k.bed n)
  seed {n} : n ∈ τ.D → n ≠ 0 → ∀ a, Price (τ.p n + w) (k.seed a n)

/-- Funding increments.
The extra on the leading terms is for estimating the effects of
perturbing the coefficients of linear operators. -/
structure Ink.Close (k k' : Ink t σ) (τ : Logic.Tariff σ) (w d : ℝ) : Prop where
  lead : Price (d + 10^4*w) (k.lead - k'.lead)
  bed {n} : n ∈ τ.D → n ≠ 0 → Price (τ.p n + d) (k.bed n - k'.bed n)
  seed {n} : n ∈ τ.D → n ≠ 0 → ∀ a, Price (τ.p n + d + w) (k.seed a n - k'.seed a n)

class PriceTheory : Prop where
  cost [Zoom] {t : Tune} {σ β ρ : Type} [Finite σ] [Finite ρ]
    {H : Hall σ β ρ} {L : Lines t σ β ρ} {G : Cuts t σ β ρ}
    {k : Inputs t σ β ρ} {b : Cases β ρ} {τ w}
    (h : H.Played L G k) (plan : H.PricePlan τ w)
    (f : (k b).Funds τ w)
    {n} (hn : n ∈ τ.D) (hn0 : n ≠ 0) :
    (H.score L b).Cost (k b) (H.Ω b) n
      (τ.p n - 10^4*w) (τ.p n) (τ.p n + τ.reserve - 10^4*w)
  delta [Zoom] {t : Tune} {σ β ρ : Type} [Finite σ] [Finite ρ]
    {H : Hall σ β ρ} {L : Lines t σ β ρ} {G : Cuts t σ β ρ}
    {k k' : Inputs t σ β ρ} {b : Cases β ρ} {τ w d}
    (h : H.Played L G k) (h' : H.Played L G k') (plan : H.PricePlan τ w)
    (f : (k b).Funds τ w) (f' : (k' b).Funds τ w)
    (close : (k b).Close (k' b) τ w d)
    {n} (hn : n ∈ τ.D) (hn0 : n ≠ 0) :
    (H.score L b).Delta (k b) (k' b) (H.Ω b) n
      (τ.p n + d - 10^4*w) (τ.p n + d) (τ.p n + d + τ.reserve - 10^4*w)

  /-- Tighter price, just for the inverse metric. -/
  upper_cost [Zoom] {t : Tune} {σ β ρ : Type} [Finite σ] [Finite ρ]
    {H : Hall σ β ρ} {L : Lines t σ β ρ} {G : Cuts t σ β ρ}
    {k : Inputs t σ β ρ} {b : Cases β ρ} {τ w}
    (h : H.Played L G k) (plan : H.PricePlan τ w) (f : (k b).Funds τ w) :
    Logic.Paid τ (-(30*w)) (Logic.upper ((H.score L b).fabric (k b)))

  -- Additional legality statements on auxiliary series.
  upper_ok [Zoom] {t : Tune} {σ β ρ : Type} [Finite σ] [Finite ρ]
    {H : Hall σ β ρ} {L : Lines t σ β ρ} {G : Cuts t σ β ρ}
    {k : Inputs t σ β ρ} (h : H.Played L G k) {n} (hn : n ∈ H.D) :
    Logic.OK (G ∅).sliced n (fun b => Logic.upper ((H.score L b).fabric (k b)) n)

  generator_ok [Zoom] {t : Tune} {σ β ρ : Type} [Finite σ] [Finite ρ]
    {H : Hall σ β ρ} {L : Lines t σ β ρ} {G : Cuts t σ β ρ}
    {k : Inputs t σ β ρ} (h : H.Played L G k)
    {v a n} (hv : IsLowerSet v) (ha : t.cut v ⊆ Iio a) (hn : n ∈ H.D) (ℓ) :
    (H.opt (G v)).G n (fun b => (H.score L b).generator (k b) a ℓ n)

  flux_ok [Zoom] {t : Tune} {σ β ρ : Type} [Finite σ] [Finite ρ]
    {H : Hall σ β ρ} {L : Lines t σ β ρ} {G : Cuts t σ β ρ}
    {k : Inputs t σ β ρ} (h : H.Played L G k)
    {v a n} (hv : IsLowerSet v) (ha : t.cut v ⊆ Iic a) (hn : n ∈ H.D) (ℓ) :
    (H.opt (G v)).G n (fun b => (H.score L b).flux (k b) a ℓ n)

namespace Hall.Played
export PriceTheory (cost delta upper_cost upper_ok generator_ok flux_ok)
end Hall.Played

/-! ## Degree support -/

omit [Zoom] in
private theorem cheap_linear [Finite σ] (D : Set (MI σ)) (v R : ℝ) {m} (hm : m ≠ 0) :
    (Logic.Tariff.linear D (min 0 (v-R)) R).p m ≤ v := by
  let c := min 0 (v-R)
  have hs : (1:ℝ) ≤ m.size := by exact_mod_cast MI.size_pos.mpr hm
  calc
    _ = c * m.size + R := rfl
    _ ≤ c * 1 + R := add_le_add_left (mul_le_mul_of_nonpos_left hs (min_le_left ..)) _
    _ ≤ v := by rw [mul_one, ← le_sub_iff_add_le]; exact min_le_right ..

namespace Hall.Played

variable {H : Hall σ β ρ} {L : Lines t σ β ρ} {G : Cuts t σ β ρ} {k : Inputs t σ β ρ}
variable {n : MI σ}

/-- Uniform price on a box of degrees, including over all cases. -/
theorem bound_box [Finite σ] (h : H.Played L G k) (hn : n ∈ H.D) :
    ∃ p, ∀ m ≤ n, ∀ b, Price p ((k b).bed m) ∧ ∀ a, Price p ((k b).seed a m) := by
  have hb (m : n.box) :
      ∃ p, ∀ b, Price p ((k b).bed m.val) ∧ ∀ a, Price p ((k b).seed a m.val) := by
    have hm := h.chain.ok.down.mem hn (MI.mem_box.mp m.property)
    obtain ⟨p, hp⟩ := h.allowed.bound hm
    obtain ⟨q, hq⟩ := h.allowed.seed_bound hm
    exact ⟨min p q, fun b => ⟨(hp b).mono (min_le_left ..),
      fun a => (hq b a).mono (min_le_right ..)⟩⟩
  choose f hf using hb
  obtain ⟨p, hp⟩ := (finite_range f).bddBelow
  refine ⟨p, fun m hm b => ?_⟩
  let i : n.box := ⟨m, MI.mem_box.mpr hm⟩
  have hi : p ≤ f i := hp (mem_range_self i)
  exact ⟨(hf i b).1.mono hi, fun a => ((hf i b).2 a).mono hi⟩

open scoped Classical in
/-- The degrees appearing in the output are generated by those in the ink. -/
theorem rest [PriceTheory] [Finite σ] [Finite ρ] (h : H.Played L G k)
    (hn : n ∈ H.D) (b : Cases β ρ) (P : MI σ → Prop) (h0 : P 0)
    (hadd : ∀ ⦃m r⦄, m + r ≤ n → P m → P r → P (m + r))
    (hbed : ∀ m ≤ n, ¬ P m → (k b).bed m = 0)
    (hseed : ∀ m ≤ n, ¬ P m → ∀ a, (k b).seed a m = 0)
    (hnP : ¬ P n) :
    (H.score L b).Rest (k b) (H.Ω b) n := by
  obtain ⟨p, hp⟩ := h.bound_box hn
  apply rest_of_cost
  intro q
  -- A cheap linear tariff for all degrees
  let w := max H.w H.ow
  let R := 10^6*w
  let c := min 0 (p - w - R)
  let t := Logic.Tariff.linear (Iic n) c R
  have hw : 0 < w := lt_of_lt_of_le h.chain.ok.w_pos (le_max_left ..)
  have hR : 0 ≤ R := by unfold R; positivity
  have ht : t.Balanced := Logic.Tariff.linear_balanced (MI.down_le n)
  have hcheap (m) (hm : m ≠ 0) : t.p m ≤ p - w := cheap_linear _ _ _ hm
  -- Impose a large fee on all degrees outside P
  let F := max 0 (q + 10^4*w - t.p n)
  let g m := if P m then 0 else F
  let τ := { t with p := fun m => t.p m + g m }
  have hb : τ.Balanced := by
    refine ⟨ht.down, ?_⟩
    intro m r he hm hr
    change t.p _ + g _ + t.reserve ≤ (t.p _ + g _) + (t.p _ + g _)
    rw [add_right_comm, add_add_add_comm (t.p m)]
    refine add_le_add (ht.add he hm hr) ?_
    have hF : 0 ≤ F := le_max_left ..
    have hg (m) : 0 ≤ g m := by unfold g; split <;> [exact le_rfl; exact hF]
    unfold g at *
    split
    · exact add_nonneg (hg m) (hg r)
    · rename_i hnot
      split
      · rename_i hm
        rw [ite_eq_right (mt (hadd he hm) hnot), zero_add]
      · exact le_add_of_nonneg_right (hg r)

  have plan : H.PricePlan τ w :=
    ⟨hb, fun _ hm => h.chain.ok.down.mem hn hm, le_max_left .., le_max_right .., le_rfl⟩
  have cheap (m) (hm : m ≠ 0) (k : P m) : τ.p m ≤ p - w := by
    change t.p m + g m ≤ _
    simpa only [g, k, ↓reduceIte, add_zero] using hcheap m hm
  have fund : (k b).Funds τ w := by
    constructor
    · intro m he hm
      by_cases hi : P m
      · exact (hp m he b).1.mono ((cheap m hm hi).trans (sub_le_self _ hw.le))
      · rw [hbed m he hi]
        exact Price.zero
    · intro m he hm a
      by_cases hi : P m
      · exact ((hp m he b).2 a).mono (le_sub_iff_add_le.mp (cheap m hm hi))
      · rw [hseed m he hi a]
        exact Price.zero

  have hn0 : n ≠ 0 := by rintro rfl; exact hnP h0
  have hq : q ≤ τ.p n - 10^4*w := by
    rw [le_sub_iff_add_le]
    change _ ≤ t.p n + g n
    rw [add_comm (t.p n), ← sub_le_iff_le_add]
    unfold g
    rw [ite_eq_right hnP]
    exact le_max_right ..
  exact (h.cost plan fund (show n ≤ n from le_rfl) hn0).mono hq
    (hq.trans (sub_le_self _ (by positivity)))
    (hq.trans (sub_le_sub_right (le_add_of_nonneg_right hR) _))

end Hall.Played

/-! ## Shift dependence of the optical algorithm -/

/-- A score whose pipes depend only on strictly slower shifts than their note. -/
def Stable (s : Score t) : Prop :=
  ∀ a c, c ≤ a → ∀ θ z, s.pipe a (Function.update θ c z) = s.pipe a θ

theorem Hall.Chain.pilot {H : Hall σ β ρ} {L : Lines t σ β ρ} {G}
    (h : H.Chain L G) (b a c) (hc : c ≤ a) (θ z) :
    (L a).pilot b (Function.update θ c z) = (L a).pilot b θ :=
  (h.fit a.packet a.idx).stable b _ _ fun _ hd => Function.update_of_ne (hc.trans_lt hd).ne' _ _

theorem Hall.Chain.stable {H : Hall σ β ρ} {L : Lines t σ β ρ} {G}
    (h : H.Chain L G) (b) : (H.score L b).Stable :=
  fun a c hc θ z => congrArg Pilot.toPipe (h.pilot b a c hc θ z)

theorem ham_Iic [Finite σ] (s : Score t) (k : Ink t σ) (a n θ x) :
    s.ham k (Iic a) n (θ, x) = (s.pipe a θ).device.turn (s.focusedHam k a θ) n x := by
  rw [ham, Avg.Rig.cut_Iic]
  rfl

namespace Stable

open Function (update)

variable [Finite σ] {s : Score t} {a c : t.Note}

private theorem step (k : Ink t σ)
    (h : ∀ n, Clocks.Free (Iio a) (s.ham k (Iio a) n))
    (hc : c ≤ a) (θ z) :
    s.focusedHam k a (update θ c z) = s.focusedHam k a θ := by
  apply Series.ext
  intro n
  change Clocks.focus a (s.ham k (Iio a) n) (update θ c z) = _
  obtain lt | rfl := hc.lt_or_eq
  · exact (h n c lt).focus a θ z
  · exact Clocks.focus_update ..

theorem ham_free (hs : s.Stable) (k : Ink t σ) {u} (hu : IsLowerSet u) :
    ∀ n, Clocks.Free u (s.ham k u n) := by
  induction u, hu using Clocks.cutInduction with
  | empty => exact fun _ => Clocks.free_empty
  | step a ih =>
    intro n c hc θ z x
    rw [ham_Iic, ham_Iic, step k ih hc, hs _ _ hc]

theorem focusedHam_update (hs : s.Stable) (k : Ink t σ) (hc : c ≤ a) (θ z) :
    s.focusedHam k a (update θ c z) = s.focusedHam k a θ :=
  step k (hs.ham_free k (isLowerSet_Iio _)) hc θ z

theorem focusedGen_update (hs : s.Stable) (k : Ink t σ) (hc : c ≤ a) (θ z) :
    s.focusedGen k a (update θ c z) = s.focusedGen k a θ := by
  rw [focusedGen, hs _ _ hc, hs.focusedHam_update k hc]
  rfl

theorem generator_free (hs : s.Stable) (k : Ink t σ) (a ℓ n) :
    Clocks.Free (Iio a) (s.generator k a ℓ n) := by
  intro c hc θ z x
  change s.focusedGen k a (update θ c z) ℓ n ((update θ c z) a, x) =
    s.focusedGen k a θ ℓ n (θ a, x)
  rw [hs.focusedGen_update k (le_of_lt hc), Function.update_of_ne (ne_of_gt hc)]

theorem focus_generator (hs : s.Stable) (k : Ink t σ) (a ℓ n θ) :
    Clocks.focus a (s.generator k a ℓ n) θ = s.focusedGen k a θ ℓ n := by
  funext ⟨z,x⟩
  change s.focusedGen k a (update θ a z) ℓ n ((update θ a z) a, x) = _
  rw [hs.focusedGen_update k le_rfl, Function.update_self]

theorem flux_free (hs : s.Stable) (k : Ink t σ) (a ℓ n) :
    Clocks.Free (Iic a) (s.flux k a ℓ n) := by
  intro c hc θ z x
  change Avg.flux (s.focusedHam _ _ _) (s.focusedGen _ _ _) ℓ n x = _
  rw [hs.focusedHam_update k hc, hs.focusedGen_update k hc]
  rfl

end Stable

/-! ## Strict triangularity -/

section

variable [Finite σ]

/-- Comparing the quadratic parts in a particular degree. -/
structure SameQuadratic (s : Score t) (k k' : Ink t σ) (Ω : Avg.Port) (n : MI σ) : Prop where
  reaction {u} : IsLowerSet u → s.reaction k u n = s.reaction k' u n
  corr : s.corr k n = s.corr k' n
  trailing {u} : IsLowerSet u → EqOn (s.trailing k u n) (s.trailing k' u n) (Avg.over Ω)
  flux (a ℓ) : EqOn (s.flux k a ℓ n) (s.flux k' a ℓ n) (Avg.over Ω)

private theorem sameQuadratic_of_price {s : Score t} {k k' : Ink t σ} {Ω : Avg.Port} {n : MI σ}
    (h : ∀ r, ∃ p q, s.Delta k k' Ω n p q r) :
    s.SameQuadratic k k' Ω n := by
  choose p q h using h
  exact {
    reaction u := sub_eq_zero.mp <| zero_of_price fun r => (h r).reaction u
    corr := sub_eq_zero.mp <| zero_of_price fun r => (h r).corr
    trailing u x hx := sub_eq_zero.mp <| zero_of_price fun r => (h r).trailing u x hx
    flux a ℓ x hx := sub_eq_zero.mp <| zero_of_price fun r => (h r).flux a ℓ x hx
  }

variable {H : Hall σ β ρ} {L : Lines t σ β ρ} {G : Cuts t σ β ρ}
variable {k k' : Inputs t σ β ρ} {b : Cases β ρ}

/-- The quadratic responses in a positive degree see only lower degrees of ink. -/
theorem Hall.Played.sameQuadratic [PriceTheory] [Finite ρ]
    (h : H.Played L G k) (h' : H.Played L G k')
    {n : MI σ} (hn : n ∈ H.D) (hn0 : n ≠ 0)
    (hb : ∀ m < n, (k b).bed m = (k' b).bed m)
    (hs : ∀ m < n, ∀ a, (k b).seed a m = (k' b).seed a m) :
    (H.score L b).SameQuadratic (k b) (k' b) (H.Ω b) n := by
  obtain ⟨p, hp⟩ := h.bound_box hn
  obtain ⟨q, hq⟩ := h'.bound_box hn
  apply sameQuadratic_of_price
  intro r

  -- Choose a huge reserve and artificially low prices on lower degrees.
  let w := max H.w H.ow
  have hw : 0 < w := lt_of_lt_of_le h.chain.ok.w_pos (le_max_left ..)
  let v := min p q - w
  let R := max (10^6*w) (r+10^4*w-v)
  let c := min 0 (v-R)
  let τ := Logic.Tariff.linear (Iic n) c R
  have cheap (m) (hm : m ≠ 0) : τ.p m + w ≤ min p q :=
    le_sub_iff_add_le.mp (cheap_linear _ _ _ hm)
  have plan : H.PricePlan τ w := ⟨Logic.Tariff.linear_balanced (MI.down_le n),
    fun _ => h.chain.ok.down.mem hn, le_max_left .., le_max_right .., le_max_left ..⟩
  have dec m (hm : m ≠ 0) := (le_add_of_nonneg_right hw.le).trans (cheap m hm)
  have f : (k b).Funds τ w := ⟨
    fun hm h0 => (hp _ hm b).1.mono ((dec _ h0).trans (min_le_left ..)),
    fun hm h0 a => ((hp _ hm b).2 a).mono ((cheap _ h0).trans (min_le_left ..))⟩
  have f' : (k' b).Funds τ w := ⟨
    fun hm h0 => (hq _ hm b).1.mono ((dec _ h0).trans (min_le_right ..)),
    fun hm h0 a => ((hq _ hm b).2 a).mono ((cheap _ h0).trans (min_le_right ..))⟩

  -- Take an increment restoring the original price at n.
  let d := v - τ.p n
  have dv : τ.p n + d = v := add_sub_cancel ..
  have close : (k b).Close (k' b) τ w d := by
    constructor
    · have e : (k b).lead = (k' b).lead := hb 0 (pos_of_ne_zero hn0)
      rw [e, sub_self]
      exact Price.zero
    · intro m hm _
      obtain lt | eq := (show m ≤ n from hm).lt_or_eq
      · rw [hb _ lt, sub_self]
        exact Price.zero
      · rw [eq, dv]
        exact (((hp n le_rfl b).1.mono (min_le_left ..)).sub
          ((hq n le_rfl b).1.mono (min_le_right ..))).mono (sub_le_self _ hw.le)
    · intro m hm _ a
      obtain lt | eq := (show m ≤ n from hm).lt_or_eq
      · rw [hs _ lt, sub_self]
        exact Price.zero
      · rw [eq, dv, show v + w = _ from sub_add_cancel ..]
        exact (((hp n le_rfl b).2 a).mono (min_le_left ..)).sub
          (((hq n le_rfl b).2 a).mono (min_le_right ..))
  have hn' : n ∈ τ.D := show n ≤ n from le_rfl
  refine ⟨_, _, (h.delta h' plan f f' close hn' hn0).mono le_rfl le_rfl ?_⟩
  rw [dv, le_sub_iff_add_le, add_comm v, ← sub_le_iff_le_add]
  exact le_max_right ..

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Score
