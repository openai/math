module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Tay.StatVert
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.StatPriceAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Roll.Bounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FirstHalfUnary -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FirstHalfPacketAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Tay.TaylorAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Tay.TaylorEst -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.TaylorField -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.CohBoxAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymComp -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBd -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzCone -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.RunAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Raw estimates for Taylor vertices

On DSS packets, V D. We work in slot expansion throughout; quasilinearity
limits the derivative bill to two. `Price.Qop` and `Price.Top` are the
noncommutative versions, with raw multiplication fees from `PriceAPI`.

The `_boost` variants single out multipliers usable on any slot at an
effective price. These include fixed fields at ordinary L∞ cost (`Boost.fixed`),
and adaptive slice-price fields after spatial Bernstein fee (`Boost.of_slice`):
in the latter case we amplify a 1-by-1 positive-mode price to a diagonal matrix,
then apply the raw vertex on the appropriate side. Thus we can handle
parameters without e.g. spending a separate orthogonal feature coordinate for each possible input.

Also relationships to true jets, symmetries, and continuity.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First

open scoped Accelerate FastAdditive

public section
noncomputable section
set_option autoImplicit false

open scoped Dominance

/-- Local instance shortcut: avoid many repeated typeclass searches here and downstream. -/
@[local instance] theorem finite_mat4 : FiniteDimensional ℝ (Mat 4) := inferInstance

open Stat

/-! ## Symmetries, background, relation to true jets -/

namespace Tay

/-- Symmetries for raw vertices. -/
structure SymVerts (g : Met) : Prop where
  Q_symm (u v x) : (Qop g u v x).Symm
  T_symm (u v w x) : (Top g u v w x).Symm
  Q_comm (u v) : Qop g u v = Qop g v u
  T_left (u v w) : Top g u v w = Top g v u w
  T_right (u v w) : Top g u v w = Top g u w v

@[expose] def offty {E : Type} [Zero E] (f : X 4 → E) (x : X 4) : E :=
  open Classical in if x = 0 then 0 else f x

end Tay

open Tay hiding base

variable [Run]
attribute [local instance] Run.curr

variable {a b a' b' a'' b'' lo e e' e'' : ℝ}
variable {m n n' o : Mode} {l l' : ℝ} {c : ℋ Cell}

/-- Sequence of fields varying slowly (all-order symbol bounds after
scaling with the radius): low frequency and price exponent zero. -/
theorem Cost.of_slow_symbol
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f : ℋ (X 4 → E)} (he : Ev (DSS.Per per f)) (hz : Ev (f 0 = 0))
    (h : ∀ x : ℋ (X 4), Ev (x ≠ 0) → N.g.Sym ⊤ f x (fun _ => 1 / len x) 1) :
    Cost 0 0 .sup 0 f := /-impl-/ by
  refine Cost.sup_iff.mpr ⟨Packet.of_sym he hz 0 le_rfl (by simpa using h), ?_⟩
  intro x
  by_cases hx : Ev (x ≠ 0)
  · dominance only [(h x hx).val]
  · have hx : Ev (x = 0) := by simpa [Ev.not_iff] using hx
    refine (show N.Bd 0 (0:ℋ E) from by dominance only).congr ?_
    evt [hx, hz]
    rw [hx, hz]

namespace Roll.Background

-- begin internal

private lemma det_nonzero (hc : Background c) :
    Ev (∀ x, x ≠ 0 → (met (atx c.g x)).det ≠ 0) :=
  hc.climate.temporal.mono fun h x hx => atx_nondeg (h x hx).1.isMetric

-- end internal

theorem sym_verts (hc : Roll.Background c) : Ev (SymVerts c.g) := /-impl-/ by
  evt [hc.det_nonzero] with h
  refine ⟨fun _ _ _ => by rw [Qop_apply]; exact (sym_eq_iff _).mp (sym_quad ..),
    fun _ _ _ _ => by rw [Top_apply]; exact (sym_eq_iff _).mp (sym_cub ..),
    fun _ _ => ?_, fun _ _ _ => ?_, fun _ _ _ => ?_⟩
  all_goals
    funext x
    by_cases hx : x = 0
    · subst x; simp only [Qop_zero, Top_zero]
    simp only [Qop_apply, Top_apply]
  · exact quad_comm (h x hx) _ _
  · exact cub_left_comm (h x hx) _ _ _
  · exact cub_right_comm (h x hx) _ _ _

theorem cost_g (hc : Roll.Background c) : Cost 0 0 .sup 0 c.g := /-impl-/
  Cost.of_slow_symbol hc.inputs.per_g hc.inputs.zero hc.inputs.metric

theorem det_g (hc : Roll.Background c) (x : ℋ (X 4)) (hx : Ev (x ≠ 0)) :
    N.Mag 0 (met (atx c.g x)).det := /-impl-/ by
  have he : Ev (c.g x = met (atx c.g x)) := by
    evt [hc.inputs.symm, hx] with h hx
    exact (atx_met (h x hx)).symm
  refine ⟨((hc.cost_g.bd x).congr he).det₀, Scale.Bd.det_lo ?_ (.mp hx ?_)⟩
  · have h : N.g.Dom (met (atx c.g x)).inv (bank^(0.01:ℝ)) := Gauge.Dom.of_le ?_
    · dominance only [h, N_bank_fun (· ^ (0.01 : ℝ))]
    evt [he, hc.climate.temporal, hx] with he ht hx
    rw [← he]
    refine le_trans ?_ ((ht x hx).2.trans (le_abs_self _))
    unfold temporalSize Mat.lapse
    exact le_add_of_le_of_nonneg (le_add_of_nonneg_left (norm_nonneg _)) (by positivity)
  · evt [hc.det_nonzero] with h
    exact h x
end Roll.Background

namespace Packet
variable {f g : ℋ Met}

theorem jetop_eq (hf : Packet a b f) : Ev (∀ x, jetop x f = atx f x) := /-impl-/ by
  evt [hf.zero, hf.reg.cAt 2] with hz hc
  intro x
  by_cases hx : x = 0
  · subst x
    funext ⟨d, i, j⟩
    cases d <;> simp [jetop_zero, atx, jet, scale, deg, Dr.word, len, pds, hz]
  exact Tay.jetop_eq hx (hc _ hx)

theorem Lop_eq (hf : Packet a b f) (bg g : ℋ Met) :
    Ev (Tay.Lop bg g f = L bg g f) := /-impl-/ by
  evt [hf.jetop_eq] with hf
  funext x
  rw [Lop_apply, hf]; rfl

theorem Qop_eq (hf : Packet a b f) (hg : Packet a' b' g) (bg : ℋ Met) :
    Ev (Tay.Qop bg f g = Q bg f g) := /-impl-/ by
  evt [hf.jetop_eq, hg.jetop_eq] with hf hg
  funext x
  rw [Qop_apply, hf, hg]; rfl

theorem Top_eq (hf : Packet a b f) (hg : Packet a' b' g) {h : ℋ Met}
    (hh : Packet a'' b'' h) (bg : ℋ Met) :
    Ev (Tay.Top bg f g h = T bg f g h) := /-impl-/ by
  evt [hf.jetop_eq, hg.jetop_eq, hh.jetop_eq] with hf hg hh
  funext x
  rw [Top_apply, hf, hg, hh]; rfl

-- `hc` for inference of c, as on the pricing API; this identity itself
-- works regardless of background properties.

set_option linter.unusedVariables false in
theorem Lop_sym (hf : Packet a b f) (hc : Roll.Background c) :
    Ev (Tay.Lop c.g c.g (Tay.sym ∘ f) = Tay.sym ∘ Tay.Lop c.g c.g f) := /-impl-/ by
  let L := ((sym_linear (R := ℝ)).mk' _).toContinuousLinearMap
  have hs : Packet a b (Tay.sym ∘ f) := hf.clm L
  evt [hf.jetop_eq, hs.jetop_eq, hf.reg.cAt 2] with h h' hf
  funext x
  rw [Function.comp_apply, Lop_apply, Lop_apply, h', h, Function.comp_def, atx_sym (hf x), lin_symj]

end Packet

/-! ## Slot and coefficient pricing -/

namespace Stat

/-- Valid output lower bound for triple products: zero, or one input high vs both others. -/
@[expose] def TriLower (lo a b a' b' a'' b'' : ℝ) : Prop :=
  lo ≤ 0 ∨ max b' b'' < a ∧ lo ≤ a ∨ max b b'' < a' ∧ lo ≤ a' ∨ max b b' < a'' ∧ lo ≤ a''

end Stat

variable {P : ℋ Type} [∀ [Cur], Nonempty P]

namespace Price

variable {A B : ℋ Type} [∀ [Cur], Fintype A] [∀ [Cur], Fintype B]
  [∀ [Cur], Nonempty A] [∀ [Cur], Nonempty B]

variable {f : ℋ (P → A → B → Met)}

theorem atx (hf : Price a b m e f) (hA : Few N A) (hB : Few N B) (s : Slot) :
    Price a b m (e + b * deg s) (fun p i j x => Tay.atx (f p i j) x s) := /-impl-/ by
  have h := hf.pds hA hB s.1.word
  exact (h.clm (ContinuousLinearMap.proj s.2.1)).clm (ContinuousLinearMap.proj s.2.2)

theorem jetop (hf : Price a b m e f) (hA : Few N A) (hB : Few N B) (s : Slot) :
    Price a b m (e + b * deg s) (fun p i j x => Tay.jetop x (f p i j) s) := /-impl-/ by
  exact (hf.atx hA hB s).congr (array_ext fun p i j =>
    (hf.packet p i j).jetop_eq.mono fun h => funext fun x => by rw [h])

end Price

namespace Roll.Background

-- begin internal

private lemma cheap_atx (hc : Background c) (s : Slot) :
    Cost 0 0 .sup 0 (fun x => atx c.g x s) := by
  simpa using! Price.atx hc.cost_g (.const _) (.const _) s

private lemma sym_atx (hc : Background c) (x : ℋ (X 4)) (hx : Ev (x ≠ 0)) :
    N.g.Sym ⊤ (atx c.g) x (fun _ => 1 / len x) 1 := by
  refine .pi fun s => ?_
  have h := hc.cheap_atx s
  simpa using h.packet.sym h.bd hx

private lemma coeff {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (hc : Background c) (F : Jt ℝ → E)
    (h : ∀ x : ℋ (X 4), Ev (x ≠ 0) → N.g.Dom (atx c.g x) 1 →
      N.g.Dom (fun [Cur] => (1:ℝ)) (met (atx c.g x)).det →
      N.g.Sym ⊤ (fun y => F (atx c.g y)) x (fun _ => 1 / len x) 1) :
    Cost 0 0 .sup 0 (offty fun x => F (atx c.g x)) := by
  refine Cost.of_slow_symbol ?_ (Ev.all (by simp [offty])) fun x hx =>
    (h x hx (hc.sym_atx x hx).val (by dominance only [hc.det_g x hx])).congr ?_
  · have he : Ev (∀ s : Slot, DSS.Per per (fun x => atx c.g x s)) := by
      exact Filter.eventually_all.mpr fun s => (hc.cheap_atx s).packet.echo
    evt [he]
    intro x
    have ee : atx c.g ((2:ℝ)^per • x) = atx c.g x := funext fun s => he s x
    simp [offty, ee]
  · evt [hx]
    filter_upwards [eventually_ne_nhds hx] with y hy
    simp [offty, hy]

-- end internal

theorem cost_l (hc : Roll.Background c) :
    Cost 0 0 .sup 0 (offty fun x => Tay.l (atx c.g x) (atx c.g x)) := /-impl-/
  hc.coeff (fun g => Tay.l g g) fun x hx b h => (l_est b h b h).comp
    (f := fun y => (atx c.g y, atx c.g y))
    ((hc.sym_atx x hx).prodMk (hc.sym_atx x hx)).drift.fits_one

theorem cost_q (hc : Roll.Background c) :
    Cost 0 0 .sup 0 (offty fun x => Tay.q (atx c.g x)) := /-impl-/
  hc.coeff Tay.q fun x hx b h => (q_est b h).comp (hc.sym_atx x hx).drift.fits_one

theorem cost_t (hc : Roll.Background c) :
    Cost 0 0 .sup 0 (offty fun x => Tay.t (atx c.g x)) := /-impl-/
  hc.coeff Tay.t fun x hx b h => (t_est b h).comp (hc.sym_atx x hx).drift.fits_one

end Roll.Background

/-! ## Effective multipliers -/

-- begin internal

namespace Price

section
variable {A B : ℋ Type} [∀ [Cur], Fintype A] [∀ [Cur], Fintype B]
  [∀ [Cur], Nonempty A] [∀ [Cur], Nonempty B]
  {u : ℋ (P → A → B → X 4 → ℝ)}

omit [Run] in
private lemma lower_sym (hl : Lower lo a b a' b') : Lower lo a' b' a b :=
  hl.imp_right Or.symm

private lemma mul_const (hu : Price a' b' m e' u) (hl : Lower lo a b a' b')
    {v : ℋ (X 4 → ℝ)} (hv : Cost a b .sup e v) :
    Price lo (max b b') m (e + e') (fun p i j x => v x * u p i j x) := by
  rw [max_comm]
  exact hu.clmField_general (hv.clm (ContinuousLinearMap.mul ℝ ℝ)) (lower_sym hl)

private lemma mul_var (hu : Price a' b' m e' u)
    (hA : Few N A) (hB : Few N B)
    (hb : 0 ≤ b) (hb' : 0 ≤ b') (hl : Lower lo a b a' b')
    {v : ℋ (P → X 4 → ℝ)} (hv : ∀ p : ℋ P, Cost a b .slice e (v p)) :
    Price lo (max b b') m (e + 1.5*b + e') (fun p i j x => v p x * u p i j x) := by
  classical
  by_cases hm : m.Det
  · exact of_param hm fun p => mul_const (hu.at_param p) hl ((hv p).bern hb)
  obtain ⟨d, hd, hm⟩ : ∃ d, d ≤ 1.5*b ∧ RawV b' b m .pos m d := by
    cases m with
    | pos => exact ⟨_, by linarith only [min_le_right b' b], .ppp⟩
    | neg => exact ⟨_, le_rfl, .npn⟩
    | _ => exact (hm trivial).elim
  have ht := (of_cost (by trivial) hv).toPos
  have hi : Ev (Function.Injective (fun i : A => ((), i))) :=
    Ev.all (fun h => congrArg Prod.snd h)
  have hdiag : Price a b .pos e (fun p (i j : A) => if i=j then v p else 0) :=
    (ht.amp (.inl rfl) A).reindex hi hi
  rw [max_comm]
  refine ((raw (ContinuousLinearMap.mul ℝ ℝ) hm hb' hb (lower_sym hl) hA hB hA hu hdiag).up
    (by linarith only [hd])).congr (Ev.all ?_)
  intro; funext p i j x
  simp [mul_comm, ite_apply]

end

private lemma slot_cost {f : ℋ Met} (hf : Cost a b m e f) (s : Slot) :
    Cost a b m (e + b * deg s) (fun x => Tay.jetop x f s) :=
  jetop hf (.const _) (.const _) s

end Price

-- end internal

namespace Stat

/-- A multiplier with effective price for packet multiplication.
This property for the adaptive low input is what makes the white prices propagate. -/
structure Boost (b e : ℝ) (w : ℋ (P → Met)) : Prop where
  nonneg : 0 ≤ b
  cost (p : ℋ P) : Cost 0 b .sup e (w p)
  mul_price {A B : ℋ Type} [∀ [Cur], Fintype A] [∀ [Cur], Fintype B]
    [∀ [Cur], Nonempty A] [∀ [Cur], Nonempty B]
    {a' b' e' lo : ℝ} {m : Mode} {u : ℋ (P → A → B → X 4 → ℝ)}
    (hA : Few N A) (hB : Few N B) (hb : 0 ≤ b') (hl : Lower lo 0 b a' b')
    (hu : Price a' b' m e' u) (s : Slot) :
    Price lo (max b b') m (e + e' + b * deg s) (fun p i j x => jetop x (w p) s * u p i j x)

namespace Boost

variable {w v : ℋ (P → Met)}

theorem fixed (hb : 0 ≤ b) (Q : ℋ Type) [∀ [Cur], Nonempty Q]
    {f : ℋ Met} (hf : Cost 0 b .sup e f) : Boost b e (fun (_ : Q) => f) := /-impl-/
  ⟨hb, fun _ => hf, fun _ _ _ hl hu s =>
    (Price.mul_const hu hl (Price.slot_cost hf s)).up (by linarith only)⟩

theorem of_slice (hb : 0 ≤ b) (hw : ∀ p : ℋ P, Cost 0 b .slice e (w p)) :
    Boost b (e + 1.5*b) w := /-impl-/
  ⟨hb, fun p => (hw p).bern hb, fun hA hB hb' hl hu s =>
    (Price.mul_var hu hA hB hb hb' hl
      (v := fun p x => jetop x (w p) s) (fun p => Price.slot_cost (hw p) s)).up (by linarith only)⟩

-- Uniform nonemptiness hypothesis in the Boost API.

set_option linter.unusedSectionVars false

theorem congr (h : Boost b e w) (he : Ev (w = v)) : Boost b e v := /-impl-/
  ⟨h.nonneg, fun p => (h.cost p).congr (he.mono fun h => by rw [h]), fun hA hB hb' hl hu s =>
    (h.mul_price hA hB hb' hl hu s).congr (he.mono fun h => by rw [h])⟩

theorem mono (h : Boost b e w) (hb : b ≤ b') (he : e ≤ e') : Boost b' e' w := /-impl-/
  ⟨h.nonneg.trans hb, fun p => (h.cost p).mono le_rfl hb he,
    fun hA hB hb' hl hu s =>
      (h.mul_price hA hB hb'
        (hl.imp_right (Or.imp_left fun h => ⟨hb.trans_lt h.1, h.2⟩)) hu s).mono
        le_rfl (max_le_max_right _ hb) (by gcongr)⟩

theorem add (h : Boost b e w) (h' : Boost b e v) : Boost b e (fun p => w p + v p) := /-impl-/ by
  refine ⟨h.nonneg, fun p => (h.cost p).add (h'.cost p), fun hA hB hb' hl hu s =>
    ((h.mul_price hA hB hb' hl hu s).add (h'.mul_price hA hB hb' hl hu s)).congr (Ev.all ?_)⟩
  intro; funext p i j x
  simp [add_mul]

theorem sum {ι : ℋ Type} [∀ [Cur], Nonempty ι] {u : ℋ (ι → P → Met)}
    (hb : 0 ≤ b) {s : ℋ (Finset ι)} (hs : N.Bd 0 (Nat.cast (R := ℝ) s.card))
    (h : ∀ i : ℋ ι, Ev (i ∈ s) → Boost b e (u i)) :
    Boost b e (fun p => ∑ i ∈ s, u i p) := /-impl-/ by
  refine ⟨hb, fun p => Cost.sum (u := fun i => u i p) hs (fun i hi => (h i hi).cost p), ?_⟩
  intro A B _ _ _ _ a' b' e' lo m v hA hB hb' hl hv r
  refine (Price.sum (u := fun k p i j x => jetop x (u k p) r * v p i j x)
    hs (fun k hk => (h k hk).mul_price hA hB hb' hl hv r)).congr (Ev.all ?_)
  intro; funext p i j x
  simp [Finset.sum_mul]

end Boost

end Stat

/-! ## Raw vertices -/

namespace Price

variable {A B I J : ℋ Type}
  [∀ [Cur], Fintype A] [∀ [Cur], Fintype B] [∀ [Cur], Fintype I] [∀ [Cur], Fintype J]
  [∀ [Cur], Nonempty A] [∀ [Cur], Nonempty B] [∀ [Cur], Nonempty I] [∀ [Cur], Nonempty J]

variable {f : ℋ (P → A → B → Met)}

-- begin internal

/-- Reconstitute a Taylor operator from its coefficient and slot prices.
`s` indexes slot tuples; `d` total derivative count; `u` products of extended jet
entries, possibly summed over a contracted label. `π` projects the coefficient
array to a single output matrix. -/
private lemma expand {S E : Type} [Fintype S] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (hc : Roll.Background c) (d : S → ℕ) (π : S → E →L[ℝ] Mat 4)
    {M : Jt ℝ → E} (hM : Cost 0 0 .sup 0 (offty fun x => M (Tay.atx c.g x)))
    (hq : ∀ s g, (met g).det ≠ 0 → 2 < d s → π s (M g) = 0)
    (u : ℋ (S → P → A → B → X 4 → ℝ))
    (hu : ∀ s, d s ≤ 2 → Price a b m e (u s))
    (hz : ∀ [Cur], ∀ p i j, f p i j 0 = 0)
    (h : ∀ [Cur], ∀ p i j x,
      f p i j x = ∑ s, u s p i j x • π s (M (Tay.atx c.g x))) :
    Price a b m e f := by
  let v : ℋ (X 4 → E) := offty fun x => M (Tay.atx c.g x)
  suffices hp : Price a b m e (fun p i j x => ∑ s, u s p i j x • π s (v x)) by
    refine hp.congr (Ev.all ?_)
    intro; funext p i j x
    by_cases hx : x = 0
    · subst x; simp [v, offty, hz]
    simp only [v, offty, ite_eq_right hx]
    exact (h p i j x).symm
  refine sum_fixed fun s _ => ?_
  rcases le_or_gt (d s) 2 with hd|hd
  · have hv : Cost 0 0 .sup 0 (fun x => π s (v x)) := hM.clm (π s)
    exact ((hu s hd).clmField (hv.clm (ContinuousLinearMap.lsmul ℝ ℝ).flip)).up (by simp)
  · refine zero.congr ?_
    evt [hc.det_nonzero] with hg
    funext p i j x
    by_cases hx : x = 0
    · subst x; simp [v, offty]
    simp only [v, offty, ite_eq_right hx, hq s _ (hg x hx) hd, smul_zero]

-- end internal

theorem Lop (hf : Price a b m e f) (hc : Roll.Background c) (hA : Few N A) (hB : Few N B) :
    Price a b m (e + 2*b) (fun p i j => Tay.Lop c.g c.g (f p i j)) := /-impl-/ by
  have hd (s : Slot) : deg s ≤ 2 := by
    unfold deg
    exact_mod_cast len_word s.1
  refine expand hc deg ContinuousLinearMap.proj (M := fun g => Tay.l g g) hc.cost_l
    (fun s _ _ h => False.elim ((hd s).not_gt h))
    (fun s p i j x => Tay.jetop x (f p i j) s)
    (fun s hs => ?_) (fun _ _ _ => Lop_zero ..) ?_
  · have h := hf.jetop hA hB s
    rcases lt_or_ge b 0 with hb | hb
    · exact h.negl_refreq hA hB fun p i j =>
        (h.packet p i j).max_zero.negl_of_lt (lt_max_of_lt_right hb)
    have hs : (deg s : ℝ) ≤ 2 := by exact_mod_cast hs
    exact h.up (by rw [mul_comm 2]; gcongr)
  · intro _ p i j x
    rw [Lop_apply]
    rfl

-- begin internal

omit [∀ [Cur], Nonempty I] in
private lemma q_expand (hc : Roll.Background c)
    (u v : ℋ (P → A → B → I → Met))
    (h : ∀ s t, deg s + deg t ≤ 2 →
      Price a b m e (fun p i j x => ∑ k,
        Tay.jetop x (u p i j k) s * Tay.jetop x (v p i j k) t)) :
    Price a b m e (fun p i j => ∑ k, Tay.Qop c.g (u p i j k) (v p i j k)) := by
  let π (s : Slot × Slot) : (Slot → Slot → Mat 4) →L[ℝ] Mat 4 :=
    ContinuousLinearMap.proj s.2 ∘L ContinuousLinearMap.proj s.1
  refine expand hc (fun s => deg s.1 + deg s.2) π (M := q) hc.cost_q
    (fun s _ hg hd => q_zero hg hd)
    (fun s p i j x => ∑ k, Tay.jetop x (u p i j k) s.1 * Tay.jetop x (v p i j k) s.2)
    (fun s => h s.1 s.2)
    (by intros; simp only [Finset.sum_apply, Qop_zero, Finset.sum_const_zero]) ?_
  intro _ p i j x
  simp only [Finset.sum_apply, Qop_apply, Finset.sum_smul]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [quad, ← Fintype.sum_prod_type']
  rfl

omit [Run] in
private lemma merge (i j : ℕ) :
    b*i + b'*j ≤ max b b' * ↑(i+j) := by
  rw [Nat.cast_add, mul_add]
  exact add_le_add
    (mul_le_mul_of_nonneg_right (le_max_left ..) (Nat.cast_nonneg _))
    (mul_le_mul_of_nonneg_right (le_max_right ..) (Nat.cast_nonneg _))

omit [Run] in
private lemma two {i j : ℕ} (hb : 0 ≤ b) (h : i+j ≤ 2) :
    b*i + b'*j ≤ 2 * max b b' := by
  rw [mul_comm 2]
  exact (merge ..).trans (mul_le_mul_of_nonneg_left (by exact_mod_cast h) (le_max_of_le_left hb))

-- end internal

/-- Raw quadratic price: pay the vertex fee plus two derivatives.
Input legs compose as matrices. -/
theorem Qop (hc : Roll.Background c) (hvx : RawV b b' m n o l)
    (hA : Few N A) (hB : Few N B) (hI : Few N I)
    (hb : 0 ≤ b) (hb' : 0 ≤ b') (hl : Lower lo a b a' b')
    {u : ℋ (P → I → B → Met)} {v : ℋ (P → A → I → Met)}
    (hu : Price a b m e u) (hv : Price a' b' n e' v) :
    Price lo (max b b') o (e + e' + l + 2 * max b b') (fun p i j =>
      ∑ k, Tay.Qop c.g (u p k j) (v p i k)) := /-impl-/ by
  refine q_expand hc (fun p _ j k => u p k j) (fun p i _ k => v p i k) fun s t h =>
    (raw (ContinuousLinearMap.mul ℝ ℝ) hvx hb hb' hl hA hB hI
      (hu.jetop hI hB s) (hv.jetop hA hI t)).up ?_
  linarith only [two (b' := b') hb h]

-- begin internal

omit [∀ [Cur], Nonempty I] in
private lemma t_expand (hc : Roll.Background c)
    (u v w : ℋ (P → A → B → I → Met))
    (h : ∀ s t r, deg s + deg t + deg r ≤ 2 →
      Price a b m e (fun p i j x => ∑ k, Tay.jetop x (u p i j k) s *
        (Tay.jetop x (v p i j k) t * Tay.jetop x (w p i j k) r))) :
    Price a b m e (fun p i j => ∑ k, Tay.Top c.g (u p i j k) (v p i j k) (w p i j k)) := by
  let π (s : Slot × Slot × Slot) : (Slot → Slot → Slot → Mat 4) →L[ℝ] Mat 4 :=
    ContinuousLinearMap.proj s.2.2 ∘L ContinuousLinearMap.proj s.2.1 ∘L ContinuousLinearMap.proj s.1
  refine expand hc (fun s => deg s.1 + deg s.2.1 + deg s.2.2) π (M := t) hc.cost_t
    (fun s _ hg hd => t_zero hg hd)
    (fun s p i j x => ∑ k, Tay.jetop x (u p i j k) s.1 *
      (Tay.jetop x (v p i j k) s.2.1 * Tay.jetop x (w p i j k) s.2.2))
    (fun s => h s.1 s.2.1 s.2.2)
    (by intros; simp only [Finset.sum_apply, Top_zero, Finset.sum_const_zero]) ?_
  intro _ p i j x
  simp only [Finset.sum_apply, Top_apply, Finset.sum_smul]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [cub, ← Fintype.sum_prod_type', mul_assoc]
  rfl

omit [Run] in
private lemma three {i j k : ℕ} (b' b'' : ℝ) (hb : 0 ≤ b) (h : i+j+k ≤ 2) :
    b*i + b'*j + b''*k ≤ 2 * max b (max b' b'') := by
  rw [add_assoc] at h ⊢
  exact (add_le_add le_rfl (merge ..)).trans (two hb h)

omit [Run] in
private lemma weave (hl : TriLower lo a b a' b' a'' b'') :
    ∃ mid, Lower mid a' b' a'' b'' ∧ Lower lo a b mid (max b' b'') := by
  rcases hl with hl|hl|⟨h, hl⟩|⟨h, hl⟩
  · exact ⟨0, .inl le_rfl, .inl hl⟩
  · exact ⟨0, .inl le_rfl, .inr (.inr hl)⟩
  · rw [max_lt_iff] at h
    exact ⟨_, .inr (.inr ⟨h.2, le_rfl⟩), .inr (.inl ⟨h.1, hl⟩)⟩
  · rw [max_lt_iff] at h
    exact ⟨_, .inr (.inl ⟨h.2, le_rfl⟩), .inr (.inl ⟨h.1, hl⟩)⟩

-- end internal

/-- Raw cubic price: two vertex fees, associating as (1 (2 3));
still two derivatives total. -/
theorem Top {s : Mode} (hc : Roll.Background c)
    (hx : RawV b' b'' n n' s l) (hx' : RawV b (max b' b'') m s o l')
    (hA : Few N A) (hB : Few N B) (hI : Few N I) (hJ : Few N J)
    (hb : 0 ≤ b) (hb' : 0 ≤ b') (hb'' : 0 ≤ b'') (hl : TriLower lo a b a' b' a'' b'')
    {u : ℋ (P → I → B → Met)} {v : ℋ (P → J → I → Met)} {w : ℋ (P → A → J → Met)}
    (hu : Price a b m e u) (hv : Price a' b' n e' v) (hw : Price a'' b'' n' e'' w) :
    Price lo (max b (max b' b'')) o (e + e' + e'' + l + l' + 2 * max b (max b' b'')) (fun p i j =>
      ∑ k, ∑ h, Tay.Top c.g (u p k j) (v p h k) (w p i h)) := /-impl-/ by
  simp only [← Fintype.sum_prod_type']
  refine t_expand hc (fun p _ j (k:I×J) => u p k.1 j) (fun p _ _ k => v p k.2 k.1)
    (fun p i _ k => w p i k.2) fun d t r h => ?_
  obtain ⟨_, hl₁, hl₂⟩ := weave hl
  have hi := raw (ContinuousLinearMap.mul ℝ ℝ) hx hb' hb'' hl₁ hA hI hJ
    (hv.jetop hJ hI t) (hw.jetop hA hJ r)
  simp only [Fintype.sum_prod_type, ← Finset.mul_sum]
  refine (raw (ContinuousLinearMap.mul ℝ ℝ) hx' hb (le_max_of_le_left hb') hl₂ hA hB hI
    (hu.jetop hI hB d) hi).up ?_
  linarith only [three b' b'' hb h]

theorem Qop_boost (hf : Price a' b' m e' f) (hc : Roll.Background c)
    (hA : Few N A) (hB : Few N B)
    (hb' : 0 ≤ b') (hl : Lower lo 0 b a' b')
    {w : ℋ (P → Met)} (hw : Boost b e w) :
    Price lo (max b b') m (e + e' + 2 * max b b') (fun p i j =>
      Tay.Qop c.g (w p) (f p i j)) := /-impl-/ by
  refine (q_expand hc (fun p _ _ (_:Unit) => w p) (fun p i j _ => f p i j) ?_).congr (Ev.all ?_)
  · intro s t h
    simp only [Fintype.sum_unique]
    exact (hw.mul_price hA hB hb' hl (hf.jetop hA hB t) s).up
      (by linarith only [two (b' := b') hw.nonneg h])
  · simp

theorem Top_boost (hc : Roll.Background c) (hvx : RawV b' b'' n n' o l)
    (hA : Few N A) (hB : Few N B) (hI : Few N I)
    (hb' : 0 ≤ b') (hb'' : 0 ≤ b'') (hl : TriLower lo 0 b a' b' a'' b'')
    {u : ℋ (P → Met)} {v : ℋ (P → I → B → Met)} {w : ℋ (P → A → I → Met)}
    (hu : Boost b e u) (hv : Price a' b' n e' v) (hw : Price a'' b'' n' e'' w) :
    Price lo (max b (max b' b'')) o (e + e' + e'' + l + 2 * max b (max b' b'')) (fun p i j =>
      ∑ k, Tay.Top c.g (u p) (v p k j) (w p i k)) := /-impl-/ by
  refine t_expand hc (fun p _ _ _ => u p) (fun p _ j k => v p k j) (fun p i _ k => w p i k)
    fun s t r h => ?_
  obtain ⟨_, hl₁, hl₂⟩ := weave hl
  have hi := raw (ContinuousLinearMap.mul ℝ ℝ) hvx hb' hb'' hl₁ hA hB hI
    (hv.jetop hI hB t) (hw.jetop hA hI r)
  simp only [← Finset.mul_sum]
  refine (hu.mul_price hA hB (le_max_of_le_left hb') hl₂ hi s).up ?_
  linarith only [three b' b'' hu.nonneg h]

theorem Top_boost₂ (hf : Price a'' b'' m e'' f) (hc : Roll.Background c)
    (hA : Few N A) (hB : Few N B)
    (hb'' : 0 ≤ b'') (hl : TriLower lo 0 b 0 b' a'' b'')
    {u v : ℋ (P → Met)} (hu : Boost b e u) (hv : Boost b' e' v) :
    Price lo (max b (max b' b'')) m (e + e' + e'' + 2 * max b (max b' b'')) (fun p i j =>
      Tay.Top c.g (u p) (v p) (f p i j)) := /-impl-/ by
  refine (t_expand hc (fun p _ _ (_:Unit) => u p) (fun p _ _ _ => v p) (fun p i j _ => f p i j)
    ?_).congr (Ev.all ?_)
  · intro s t r h
    simp only [Fintype.sum_unique]
    obtain ⟨_, hl₁, hl₂⟩ := weave hl
    have hi := hv.mul_price hA hB hb'' hl₁ (hf.jetop hA hB r) t
    refine (hu.mul_price hA hB (le_max_of_le_right hb'') hl₂ hi s).up ?_
    linarith only [three b' b'' hu.nonneg h]
  · simp

end Price

namespace Cost
variable {f g h : ℋ Met}

theorem Lop (hf : Cost a b m e f) (hc : Roll.Background c) :
    Cost a b m (e + 2*b) (Tay.Lop c.g c.g f) := /-impl-/
  Price.Lop hf hc (.const _) (.const _)

theorem Qop (hf : Cost a b .sup e f) (hg : Cost a' b' m e' g)
    (hc : Roll.Background c) (hm : m.Det)
    (hb : 0 ≤ b) (hb' : 0 ≤ b') (hl : Lower lo a b a' b') :
    Cost lo (max b b') m (e + e' + 2 * max b b') (Tay.Qop c.g f g) := /-impl-/ by
  simpa using! Price.Qop hc (RawV.det hm) (.const _) (.const _) (.const _) hb hb' hl hf hg

theorem Top (hf : Cost a b .sup e f) (hg : Cost a' b' .sup e' g) (hh : Cost a'' b'' m e'' h)
    (hc : Roll.Background c) (hm : m.Det)
    (hb : 0 ≤ b) (hb' : 0 ≤ b') (hb'' : 0 ≤ b'') (hl : TriLower lo a b a' b' a'' b'') :
    Cost lo (max b (max b' b'')) m (e + e' + e'' + 2 * max b (max b' b'')) (Tay.Top c.g f g h) := /-impl-/ by
  simpa using! Price.Top hc (RawV.det hm) (RawV.det hm) (.const _) (.const _) (.const _)
    (.const _) hb hb' hb'' hl hf hg hh

end Cost

namespace Packet
variable {f g h : ℋ Met}

-- begin internal

private lemma someCost (hf : Packet a b f) : ∃ e, Cost a b .sup e f :=
  hf.bd.imp fun _ h => Cost.sup_iff.mpr ⟨hf, h⟩

-- end internal

theorem Lop (hf : Packet a b f) (hc : Roll.Background c) : Packet a b (Tay.Lop c.g c.g f) := /-impl-/ by
  obtain ⟨_, hf⟩ := someCost hf
  exact (hf.Lop hc).packet

theorem Qop (hf : Packet a b f) (hg : Packet a' b' g) (hc : Roll.Background c)
    (hb : 0 ≤ b) (hb' : 0 ≤ b') (hl : Lower lo a b a' b') :
    Packet lo (max b b') (Tay.Qop c.g f g) := /-impl-/ by
  obtain ⟨_, hf⟩ := someCost hf
  obtain ⟨_, hg⟩ := someCost hg
  exact (hf.Qop hg hc trivial hb hb' hl).packet

theorem Top (hf : Packet a b f) (hg : Packet a' b' g) (hh : Packet a'' b'' h) (hc : Roll.Background c)
    (hb : 0 ≤ b) (hb' : 0 ≤ b') (hb'' : 0 ≤ b'') (hl : TriLower lo a b a' b' a'' b'') :
    Packet lo (max b (max b' b'')) (Tay.Top c.g f g h) := /-impl-/ by
  obtain ⟨_, hf⟩ := someCost hf
  obtain ⟨_, hg⟩ := someCost hg
  obtain ⟨_, hh⟩ := someCost hh
  exact (hf.Top hg hh hc trivial hb hb' hb'' hl).packet

end Packet

/-! ## Continuity (families of packets) -/

section

variable [∀ [Cur], TopologicalSpace P]
variable {c : ℋ (P → Cell)} (hc : ∀ p : ℋ P, Roll.Background (c p))
    (hc' : Ev (Continuous (fun p => (c p).g)))
include hc hc'

variable {f : ℋ (P → Met)} (hf : ∀ p : ℋ P, Packet a b (f p)) (hf' : Ev (Continuous f))
include hf hf'

-- begin internal

section
omit hc hc'

private lemma atx_ct :
    Ev (∀ x, x ≠ 0 → Continuous (fun p => atx (f p) x)) := by
  evt [Scale.Reg.joint (fun p => (hf p).reg) hf' 2] with h
  intro x hx
  refine continuous_pi ?_
  rintro ⟨d, i, j⟩
  have h0 (p : P) := (h p x hx d.word.length (len_word d)).self_of_nhds
  have ht : Continuous (fun p => iteratedFDeriv ℝ d.word.length (f p) x) :=
    continuous_iff_continuousAt.mpr fun p =>
      (h0 p).2.comp (f := fun p => (p, x)) (continuousAt_id.prodMk_nhds continuousAt_const)
  have hp : Continuous (fun p => pds d.word (f p) x) := by
    simp only [fun p => pds_eq_iter d.word (f := f p) (x := x) (h0 p).1]
    fun_prop
  exact (continuous_const (y := len x ^ d.word.length)).smul
    (continuous_pi_iff.mp (continuous_pi_iff.mp hp i) j)

private lemma jet_ct :
    Ev (∀ x, x ≠ 0 → Continuous (fun p => jetop x (f p))) := by
  have he : Ev (∀ p x, jetop x (f p) = atx (f p) x) :=
    Ev.forall_dep.mpr fun p => (hf p).jetop_eq
  evt [he, atx_ct hf hf'] with he ht
  simpa only [he]

end

omit hf hf' in
private lemma coeff_ct {E : Type} [TopologicalSpace E] (F : Jt ℝ → E)
    (h : ∀ g, (met g).det ≠ 0 → ContinuousAt F g) :
    Ev (∀ x, x ≠ 0 → Continuous (fun p => F (atx (c p).g x))) := by
  have hd : Ev (∀ p x, x ≠ 0 → (met (atx (c p).g x)).det ≠ 0) :=
    Ev.forall_dep.mpr fun p => (hc p).det_nonzero
  evt [hd, atx_ct (fun p => (hc p).cost_g.packet) hc'] with hd ht
  exact fun x hx => continuous_iff_continuousAt.mpr fun p =>
    (h _ (hd p x hx)).comp (f := fun p => atx (c p).g x) (ht x hx).continuousAt

-- end internal

theorem continuous_Lop : Ev (Continuous (fun p => Tay.Lop (c p).g (c p).g (f p))) := /-impl-/ by
  have hl := coeff_ct hc hc' (fun g => Tay.l g g) fun g h =>
    (l_smooth h h).continuousAt.comp (f := fun g => (g, g)) (by fun_prop)
  evt [jet_ct hf hf', hl] with h hl
  refine continuous_pi fun x => ?_
  by_cases hx : x = 0
  · subst x
    simp [Lop_zero, continuous_const]
  simp only [Lop_apply, lin]
  exact continuous_finsetSum _ fun s _ =>
    (continuous_pi_iff.mp (h x hx) s).smul (continuous_pi_iff.mp (hl x hx) s)

variable {g : ℋ (P → Met)} (hg : ∀ p : ℋ P, Packet a' b' (g p)) (hg' : Ev (Continuous g))
include hg hg'

theorem continuous_Qop : Ev (Continuous (fun p => Tay.Qop (c p).g (f p) (g p))) := /-impl-/ by
  have hq := coeff_ct hc hc' Tay.q fun _ h => (q_smooth h).continuousAt
  evt [jet_ct hf hf', jet_ct hg hg', hq] with h h' hq
  refine continuous_pi fun x => ?_
  by_cases hx : x = 0
  · subst x; simp [Qop_zero, continuous_const]
  simp only [Qop_apply, quad]
  exact continuous_finsetSum _ fun s _ => continuous_finsetSum _ fun t _ =>
    ((continuous_pi_iff.mp (h x hx) s).mul (continuous_pi_iff.mp (h' x hx) t)).smul
      (continuous_pi_iff.mp (continuous_pi_iff.mp (hq x hx) s) t)

variable {h : ℋ (P → Met)} (hh : ∀ p : ℋ P, Packet a'' b'' (h p)) (hh' : Ev (Continuous h))
include hh hh'

theorem continuous_Top : Ev (Continuous (fun p => Tay.Top (c p).g (f p) (g p) (h p))) := /-impl-/ by
  have ht := coeff_ct hc hc' Tay.t fun _ h => (t_smooth h).continuousAt
  evt [jet_ct hf hf', jet_ct hg hg', jet_ct hh hh', ht] with h h' h'' ht
  refine continuous_pi fun x => ?_
  by_cases hx : x = 0
  · subst x; simp [Top_zero, continuous_const]
  simp only [Top_apply, cub]
  exact continuous_finsetSum _ fun s _ => continuous_finsetSum _ fun t _ =>
    continuous_finsetSum _ fun r _ =>
      (((continuous_pi_iff.mp (h x hx) s).mul (continuous_pi_iff.mp (h' x hx) t)).mul
          (continuous_pi_iff.mp (h'' x hx) r)).smul
        (continuous_pi_iff.mp (continuous_pi_iff.mp (continuous_pi_iff.mp (ht x hx) s) t) r)

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First
