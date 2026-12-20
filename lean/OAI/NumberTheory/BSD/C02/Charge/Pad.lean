module

public import OAI.NumberTheory.BSD.C02.Charge.Invoice
public import OAI.NumberTheory.BSD.C02.Charge.RectStock
import OAI.NumberTheory.BSD.C02.Charge.BranchBridge
import OAI.NumberTheory.RankCircuits.W.Tag

/-!
# Branch cell semantics and pricing

Use the complementary factor to replace each branch test on a cell
by rows. This gives semantic correctness (so any such conversion
works for the actual Bell elements), the pricing law, and the
coordinate discount.
-/


public section

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C02.Cart.Engine

open RankCircuits Spectrum Momentum
open Sampler Bell
open Filter MeasureTheory
open scoped Topology Pointwise NumberField RealInnerProductSpace

variable {p : Nat.Primes} {α β σ : Type} {K : Type} [Field K] [NumberField K]
  {v : FinEmb K p} {P : RingPrism p} {B : BranchPacket P v}
  {i : WPrism.Node K P.J} {m k N : ℕ} {c : P.T K}
  {x y : Plane} {j : ℤ} {f : α → 𝓞 K} {U : Pane} {d d' : ℝ}

abbrev bc [Timbre] (x : Plane) (v : FinEmb K p) (j : ℤ) (f : α → 𝓞 K) (m : ℕ) (U d) :=
  (branches x v j f m).atCell U d

variable [IsGalois ℚ K]

private def rectPad (hc : B.RectComp i m k c N)
    {ι : Type} [Fintype ι] (b : Module.Basis ι ℤ (𝓞 K))
    {d : ℝ} (hd : d ≤ N * P.μ) :
    Pad (PrismRaw.changeColor v i.2) i.1.val m d where
  k := k
  ι := ι
  row l z := P.map (Over.coord b l (c * Over.ofR P.R z))
  ok _ _ _ _ he := hc.branchDeep_iff b _ _ _ _ (he.trans hd)

variable [LegacyPrism] [BoxFacts]

private lemma has_pad (v : FinEmb K p) (j : ℤ) (m : ℕ) (d : ℝ) :
    Nonempty (Pad v j m d) := by
  obtain ⟨P,B,hj,k,N,c,hc,hd⟩ := exists_branchRect v j m d
  exact ⟨rectPad hc (NumberField.RingOfIntegers.basis K) hd⟩

variable [Timbre]

private lemma bc_pad (v : FinEmb K p) (j : ℤ) (m : ℕ) (d : ℝ) :
    ∃ pad : Pad v j m d, ∀ {α : Type} (x : Plane) (f : α → 𝓞 K) U,
      bc x v j f m U d = pad.atCell x f U d :=
  ⟨_, fun _ _ _ => dite_eq_left (has_pad v j m d)⟩

lemma pull_bc (g : β → α) (x : Plane) (v : FinEmb K p) (j : ℤ)
    (f : α → 𝓞 K) (m U d) :
    Bell.pull p g (bc x v j f m U d) = bc x v j (f ∘ g) m U d := by
  obtain ⟨pad,h⟩ := bc_pad v j m d
  simp only [h,Pad.atCell,map_mul,pull_record,map_prod, pull_dc]
  rfl

lemma slide_bc (t x : Plane) (v : FinEmb K p) (j : ℤ)
    (f : α → 𝓞 K) (m U d) :
    slide t (bc x v j f m U d) = bc (x+t) v j f m U d := by
  obtain ⟨pad,h⟩ := bc_pad v j m d
  simp only [h,Pad.atCell,map_mul,slide_record,shift_loc,map_prod, slide_dc]

omit [Timbre] in
lemma eventually_branch {w : World scene p α}
    (h : BranchDeep v j m d (w.M.oe baseFrame U.U (w.signal f))) (e : d' < d) :
    ∀ᶠ N in 𝓝 w.N, ∀ z : World scene p α, z.N = N →
      BranchDeep v j m d' (z.M.oe baseFrame U.U (z.signal f)) := by
  obtain ⟨pad⟩ := has_pad v j m d
  rw [pad.ok _ _ _ le_rfl] at h
  filter_upwards [eventually_all.mpr (fun i => eventually_deep (h i) e)] with N n z eq
  exact (pad.ok _ _ _ e.le).mpr (fun i => n i z eq)

variable [Finite α]

/-- Correctness of branch-cell semantics. -/
theorem absorbs_bc {A : Type} [CommRing A] [Algebra (Cp p) A]
    {b : Bell p A} {φ : (α → Cp p) →ₐ[Cp p] A}
    (h : b.Retains x φ) :
    b.Absorbs (send φ (bc x v j f m U d)) ↔
      BranchDeep v j m d
        ((b.world x φ h).M.oe baseFrame U.U ((b.world x φ h).signal f)) := by
  obtain ⟨pad,hp⟩ := bc_pad v j m d
  rw [hp, Pad.atCell, map_mul, map_prod,
    absorbs_of_factor ((stock_record ..).send φ).pos (h.obs f),
    pad.ok _ _ _ le_rfl, absorbs_prod]
  · simp only [absorbs_digits h, Finset.mem_univ, true_implies]
  · exact fun _ _ => ((carries_dc ..).stock.send φ).pos

omit [LegacyPrism] [BoxFacts] [IsGalois ℚ K] in
private lemma carries_pad {r} (pad : Pad v j m r) (x : Plane) (f : α → 𝓞 K) (U d) :
    Carries x f (pad.atCell x f U d) :=
  (carries_record ..).mul_right (Stock.prod (fun _ _ => (carries_dc ..).stock))

lemma carries_bc (x : Plane) (v : FinEmb K p) (j : ℤ) (f : α → 𝓞 K) (m U d) :
    Carries x f (bc x v j f m U d) := by
  obtain ⟨pad,h⟩ := bc_pad v j m d
  rw [h]
  exact carries_pad ..

variable {b : Bell p (α → Cp p)}

lemma Carries.b_iff {s : α → σ} (h : Carries x s b) (g : σ → 𝓞 K) :
    bc x v j (g ∘ s) m U d ≤ b ↔
      BranchDeep v j m d
        (h.world.M.oe baseFrame U.U (h.world.signal (g ∘ Subtype.val))) := by
  have i := pull_bc (Set.rangeFactorization s) x v j (g ∘ Subtype.val) m U d
  rw [le_iff_absorbs h.stock]
  exact (iff_of_eq (congrArg b.Absorbs i.symm)).trans (absorbs_bc h.retains)

private lemma Carries.b_self (h : Carries x f b) :
    bc x v j f m U d ≤ b ↔
      BranchDeep v j m d (h.world.M.oe baseFrame U.U (h.world.signal Subtype.val)) :=
  h.b_iff id

/-- Any pad gives the same action (within its specified range). -/
theorem bc_eq_pad {r} (pad : Pad v j m r) (hd : d ≤ r) :
    bc x v j f m U d = pad.atCell x f U d := by
  apply (carries_bc ..).eq_of (carries_pad ..)
  intro z h
  have pos : ∀ i ∈ Finset.univ, 1 ≤ dc x (pad.row i ∘ f) pad.k U d :=
    fun _ _ => (carries_dc ..).pos
  rw [h.b_self, pad.ok _ _ _ hd, Pad.atCell,
    covers_mul h.stock (stock_record ..).pos (Finset.one_le_prod pos),
    and_iff_right h.covers, covers_prod h.stock pos]
  simp only [Finset.mem_univ,true_implies,h.d_iff]

/-- Conversion in the Bell itself, with any valid complementary factor. -/
theorem bc_eq_rect (hc : B.RectComp i m k c N)
    {ι : Type} [Fintype ι] (b : Module.Basis ι ℤ (𝓞 K))
    (x : Plane) (f : α → 𝓞 K) (U : Pane)
    (hd : d ≤ N * P.μ) :
    bc x (PrismRaw.changeColor v i.2) i.1.val f m U d =
      rect P b k c x f U d :=
  bc_eq_pad (rectPad hc b hd) le_rfl

/-! ## Branch cell laws -/

private lemma bc_free (h : ∀ w : World scene p (Set.range f),
    BranchDeep v j m d (w.M.oe baseFrame U.U (w.signal Subtype.val))) :
    bc x v j f m U d = record p f (loc x) :=
  le_antisymm ((carries_record p x f).b_self.mpr (h _)) (carries_bc ..).covers

lemma bc_zero_order : bc x v j f 0 U d = record p f (loc x) := by
  apply bc_free
  intro w
  apply BranchDeep.of_mem
  have aux {R : Type 1} [CommRing R] (I : Ideal R) (z : R) : z ∈ I ^ 0 := by
    rw [pow_zero, Ideal.one_eq_top]
    trivial
  exact aux _ _

lemma bc_nonpos (h : d ≤ 0) :
    bc x v j f m U d = record p f (loc x) :=
  bc_free (fun _ => .of_nonpos h)

lemma bc_mono (e : d ≤ d') : bc x v j f m U d ≤ bc x v j f m U d' := by
  have h := carries_bc x v j f m U d'
  exact h.b_self.mpr ((h.b_self.mp le_rfl).mono e)

lemma bc_weaken (e : k ≤ m) : bc x v j f k U d ≤ bc x v j f m U d := by
  have h := carries_bc x v j f m U d
  exact h.b_self.mpr ((h.b_self.mp le_rfl).shorten e)

private lemma bc_vacuous
    (h : ∀ (g : 𝓞 K → Ainf p) k,
      dc x (g ∘ f) k U d = record p (g ∘ f) (loc x)) :
    bc x v j f m U d = record p f (loc x) := by
  refine le_antisymm ?_ (carries_bc ..).covers
  obtain ⟨pad,hp⟩ := bc_pad v j m d
  rw [hp]
  have s := stock_record p f (loc x)
  refine s.combine le_rfl (stock_cap s (fun i _ => ?_))
  exact (h (pad.row i) _).le.trans (record_le _ _ (fun _ _ => congrArg (pad.row i)))

lemma bc_const (r : 𝓞 K) :
    bc x v j (fun _ : α => r) m U d = record p (fun _ => r) (loc x) :=
  bc_vacuous (fun g _ => dc_const (g r))

lemma bc_empty : bc x v j f m .empty d = record p f (loc x) :=
  bc_vacuous (fun _ _ => dc_empty)

lemma bc_cut {z : Plane} (hz : z ≠ 0) (r : ℝ) :
    bc x v j f m U d =
    bc x v j f m (U.left z r) d * bc x v j f m (U.left (-z) (-r)) d := by
  obtain ⟨pad,h⟩ := bc_pad v j m d
  simp only [h,Pad.atCell]
  rw [mul_mul_mul_comm, (stock_record ..).idem, ← Finset.prod_mul_distrib]
  exact congrArg (_ * ·) (Finset.prod_congr rfl (fun _ _ => dc_cut hz r))

lemma bc_add {g : α → 𝓞 K} :
    bc x v j (f + g) m U d ≤ bc x v j f m U d * bc x v j g m U d := by
  have a := carries_bc x v j f m U d
  have b := carries_bc x v j g m U d
  have h := a.pair b
  apply (h.b_iff fun t => t.1 + t.2).mpr
  change BranchDeep v j m d (h.world.M.oe _ _
    (h.world.signal ((Prod.fst ∘ Subtype.val) + (Prod.snd ∘ Subtype.val))))
  rw [map_add, map_add]
  exact ((h.b_iff Prod.fst).mp (le_mul_of_one_le_right' b.pos)).add
    ((h.b_iff Prod.snd).mp (le_mul_of_one_le_left' a.pos))

lemma bc_mul (r : 𝓞 K) :
    bc x v j (fun a => r * f a) m U d ≤ bc x v j f m U d := by
  have h := carries_bc x v j f m U d
  apply (h.b_iff (r * ·)).mpr
  change BranchDeep v j m d (h.world.M.oe _ _
    (h.world.signal ((fun _ => r) * Subtype.val)))
  rw [map_mul, World.signal_const, Model.oe_ofR_mul]
  exact (h.b_self.mp le_rfl).mul_left _

lemma bc_frob (l : ℤ) :
    bc x v j f m (U.scale (Model.scale_pos p l)) d =
    bc x v (j+l) f m U ((p.val : ℝ)^(-l) * d) := by
  apply (carries_bc ..).eq_of (carries_bc ..)
  intro z h
  rw [h.b_self, h.b_self]
  exact branchDeep_frob _ _ U.cell ..

lemma bc_transport (g : ∀ q ∈ U.U, d' ≤ d + ⟪x-y,q⟫) :
    bc y v j f m U d' ≤ bc x v j f m U d * record p f (loc y) := by
  obtain ⟨pad⟩ := has_pad v j m (max d d')
  have a := carries_bc x v j f m U d
  have b := carries_record p y f
  have hx := a.mul_right b.stock
  have hy := b.mul_left a.stock
  have n := hx.b_self.mp (le_mul_of_one_le_right' b.pos)
  apply hy.b_self.mpr
  rw [pad.ok _ _ _ (le_max_left ..)] at n
  rw [pad.ok _ _ _ (le_max_right ..)]
  exact fun l => deep_transport hx.retains hy.retains g (n l)

/-! ## Cost -/

private lemma bc_budget (e : d ≤ d') :
    Budget (bc x v j f m U d) (bc x v j f m U d') (m * (d'⁺-d⁺) * U.mass) := by
  obtain ⟨P,B,hj,k,N,c,hc,hd⟩ := exists_branchRect v j m d'
  let b := NumberField.RingOfIntegers.basis K
  have formula {a} (ha : a ≤ N * P.μ) :
      bc x v j f m U a = rect P b k c x f U a :=
    bc_eq_rect hc b x f U ha
  rw [formula hd, formula (e.trans hd)]
  exact budget_rect b hc x f U e hd

theorem valid_branches (x : Plane) (v : FinEmb K p) (j : ℤ) (f : α → 𝓞 K) (m : ℕ) :
    (branches x v j f m).Valid m where
  nonneg := Nat.cast_nonneg m
  stock _ _ := (carries_bc ..).stock
  zero _ := bc_nonpos le_rfl
  empty _ := bc_empty
  cut _ _ hv r _ := bc_cut hv r
  cost U a d := by
    rcases le_total a d with e|e
    · rw [posPart_eq_self.mpr (sub_nonneg.mpr (posPart_mono e))]
      exact bc_budget e
    · rw [posPart_eq_zero.mpr (sub_nonpos.mpr (posPart_mono e)), mul_zero, zero_mul]
      exact Budget.zero.mpr (bc_mono e)

variable {ι : Type} [Fintype ι] (b : Module.Basis ι ℤ (𝓞 K))

omit [NumberField K] [IsGalois ℚ K] [LegacyPrism] [BoxFacts] in
lemma stock_digitCoords (p : Nat.Primes) (x : Plane) (f : α → 𝓞 K) (m U d) :
    (digitCoords b p m x f U d).Stock :=
  (stock_record ..).mul (Stock.prod (fun _ _ => (carries_dc ..).stock))

omit [NumberField K] [IsGalois ℚ K] [LegacyPrism] [BoxFacts] in
private lemma digitCoords_mono (e : d ≤ d') :
    digitCoords b p m x f U d ≤ digitCoords b p m x f U d' :=
  mul_le_mul_right (Finset.prod_le_prod (fun _ _ => dc_mono e)) _

omit [NumberField K] [IsGalois ℚ K] [LegacyPrism] [BoxFacts] in
private lemma digitCoords_posPart :
    digitCoords b p m x f U d⁺ = digitCoords b p m x f U d := by
  simp only [digitCoords, dc_posPart]

/-- The discounted price of upgrading coordinates. -/
theorem bc_discount :
    Budget (bc x v j f m U d' * digitCoords b p m x f U d)
      (digitCoords b p m x f U d')
      (((Nat.card ι * (m : ℝ) - m) * (d'⁺-d⁺)⁺ +
        m * (d'⁺ - (p.val : ℝ)^(-j) * Real.log p.val)⁺) * U.mass) := by
  rw [← digitCoords_posPart (d:=d), ← digitCoords_posPart (d:=d')]
  rcases le_total d'⁺ d⁺ with h|h
  · rw [posPart_eq_zero.mpr (sub_nonpos.mpr h), mul_zero, zero_add]
    exact Budget.of_le
      ((digitCoords_mono _ h).trans (le_mul_of_one_le_left' (carries_bc ..).pos))
      (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (posPart_nonneg _)) U.mass_nonneg)
  rw [posPart_eq_self.mpr (sub_nonneg.mpr h)]
  obtain ⟨P,B,hj,N,c,hc,he⟩ := exists_branchRect_self v j m
  rw [← he]
  apply (budget_coords_rect b hc x f U (posPart_nonneg d) h).left
  have eq : bc x v j f m U (min d'⁺ (N * P.μ)) = _ :=
    bc_eq_rect hc b x f U (min_le_right ..)
  rw [← eq]
  exact mul_le_mul_left ((valid_branches ..).mono U (min_le_left ..)) _

end OAI.NumberTheory.BSD.C02.Cart.Engine
