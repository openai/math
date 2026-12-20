module
public import OAI.NumberTheory.EllipticRank.Rebase.Budget
public import OAI.NumberTheory.EllipticRank.Rebase.Contract

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX
set_option synthInstance.maxSize 4096
open ScaleSeq

namespace Quote

@[internal] def mk (s : Slot) (x y : ℝˢ) : Quote := ★(QuoteData.mk s x y)

@[simp] theorem s_mk (s : Slot) (x y : ℝˢ) : (mk s x y).s = s := by standardize; rfl
@[simp] theorem x_mk (s : Slot) (x y : ℝˢ) : (mk s x y).x = x := by standardize; rfl
@[simp] theorem y_mk (s : Slot) (x y : ℝˢ) : (mk s x y).y = y := by standardize; rfl

end Quote

namespace Params

attribute [local trop_unfold] quoteMesh Client

variable (z : Params)

theorem client_exists : ∃ c, z.Client c := by
  let s : Slot := std default
  have k : s.b = 2 ∧ s.a = 1 ∧ s.t = 1 ∧ s.ell = hlog 2 := by
    standardize
    refine ⟨rfl,rfl,rfl,?_⟩
    exact show Real.log (2/1) = Real.log 2 by rw [div_one]
  refine ⟨Quote.mk s z.floorWide z.floorWide, ?_⟩
  rw [Client, Quote.s_mk, Quote.x_mk, Quote.y_mk]
  trop [hlog_two]

abbrev Raster := HFin ((SlackN 590000000)^2+1)

@[internal] private def pixel (x : ℝˢ) : Raster :=
  ★[n := SlackN 590000000]((⟨_, Nat.mod_lt ⌊x * n⌋₊ (Nat.succ_pos (n^2))⟩ : Fin ((n^2)+1)))

private theorem prox_std {n : ℕ} (p : 0 < (n : ℝ)) {x y : ℝ}
    (hx : 0 ≤ x ∧ x ≤ n) (hy : 0 ≤ y ∧ y ≤ n)
    (h : ⌊x*n⌋₊ % (n^2+1) = ⌊y*n⌋₊ % (n^2+1)) :
    |x-y| ≤ (n : ℝ)⁻¹ := by
  have g (a : ℝ) (e : 0 ≤ a ∧ a ≤ n) :
      (⌊a*n⌋₊ : ℝ) ≤ a*n ∧ ⌊a*n⌋₊ < n^2+1 := by
    have h := Nat.floor_le (mul_nonneg e.1 p.le)
    refine ⟨h, Nat.lt_succ_iff.mpr ?_⟩
    have k := h.trans (mul_le_mul_of_nonneg_right e.2 p.le)
    rw [← sq] at k
    exact_mod_cast k
  obtain ⟨x₀,x₁⟩ := g _ hx
  obtain ⟨y₀,y₁⟩ := g _ hy
  rw [Nat.mod_eq_of_lt x₁, Nat.mod_eq_of_lt y₁] at h
  have x₂ := Nat.lt_floor_add_one (x*n)
  rw [h] at x₀ x₂
  rw [← one_div, le_div_iff₀ p, ← abs_of_pos p, ← abs_mul, abs_le]
  constructor <;> linarith [Nat.lt_floor_add_one (y*n)]

private theorem prox {x y : ℝˢ}
    (hx : 0 ≤ x ∧ x ≤ quoteMesh) (hy : 0 ≤ y ∧ y ≤ quoteMesh)
    (h : pixel x = pixel y) :
    |x-y| ≤ quoteMesh⁻¹ := by
  have p : 0 < quoteMesh := by trop
  unfold quoteMesh Slack at p hx hy ⊢
  standardize with p hx hy h
  exact prox_std p hx hy (congrArg Fin.val h)

private abbrev Roster :=
  fixed Bool ×ᵢ (Raster ×ᵢ (Raster ×ᵢ (Raster ×ᵢ (Raster ×ᵢ Raster))))

open Classical in
@[internal] private def seatOf (c : Quote) : Roster :=
  ipair (if z.Dyad c.s then std true else std false) <|
  ipair (pixel c.s.a) <| ipair (pixel c.s.b) <| ipair (pixel c.s.t) <|
  ipair (pixel c.x) (pixel c.y)

private theorem roster_size :
    (hcard Roster : ℝˢ) ≤ Slack 580000000 := by
  have s : (hcard Roster : ℝˢ) = 2 * (quoteMesh^2+1)^5 := by
    unfold quoteMesh Slack
    standardize
    simp only [Nat.card_eq_fintype_card,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin]
    push_cast
    ring
  trop

private theorem roster_choice {J Q : Type} (C : Q → Prop) (r : Q → J)
    (h : ∃ q, C q) :
    ∃ d : J → Q, (∀ j, C (d j)) ∧ ∀ c j, C c → r c = j → r (d j) = j := by
  classical
  have e (j : J) : ∃ x : Q, C x ∧ ((∃ y, C y ∧ r y = j) → r x = j) := by
    grind
  choose d s e using e
  exact ⟨d,s,fun x _ hx h => e _ ⟨x,hx,h⟩⟩

private theorem splitPair {I J : NSA.Obj} (a b a' b') :
    ipair (A := I) (B := J) a b = ipair a' b' ↔ a=a' ∧ b=b' := by
  standardize; simp

variable {z} (m : MeshParameters z)

include m

private theorem cube {c} (h : z.Client c) :
    (0 ≤ c.s.a ∧ c.s.a ≤ quoteMesh) ∧
    (0 ≤ c.s.b ∧ c.s.b ≤ quoteMesh) ∧
    (0 ≤ c.s.t ∧ c.s.t ≤ quoteMesh) ∧
    (0 ≤ c.x ∧ c.x ≤ quoteMesh) ∧
    (0 ≤ c.y ∧ c.y ≤ quoteMesh) := by trop [m.low_bar]

theorem net_exists : ∃ q, z.Net q := by
  have e : ∃ d : Roster ⟶ᵢ Quotes, (∀ j, z.Client (d j)) ∧
      ∀ c j, z.Client c → z.seatOf c = j → z.seatOf (d j) = j := by
    have n := z.client_exists
    standardize with n
    exact roster_choice _ _ n
  have : HFinite Roster := by standardize; infer_instance
  have : Nonempty Roster := ⟨z.seatOf z.client_exists.choose⟩
  obtain ⟨d,g,s⟩ := e
  refine ⟨{J := Roster, ask := d, small := roster_size}, g, fun c hc => ⟨z.seatOf c, ?_⟩⟩
  let t : Quote := d (z.seatOf c)
  have h : z.seatOf t = z.seatOf c := s c _ hc rfl
  simp only [seatOf, splitPair] at h
  obtain ⟨h,h₁,h₂,h₃,h₄,h₅⟩ := h
  obtain ⟨x₁,x₂,x₃,x₄,x₅⟩ := cube m (c := t) (g _)
  obtain ⟨y₁,y₂,y₃,y₄,y₅⟩ := cube m hc
  refine ⟨prox x₁ y₁ h₁, prox x₂ y₂ h₂, prox x₃ y₃ h₃, prox x₄ y₄ h₄,
    prox x₅ y₅ h₅, fun e => ?_⟩
  change z.Dyad t.s
  by_contra k
  rw [ite_eq_left e, ite_eq_right k] at h
  exact (show std false ≠ std true by standardize; decide) h

end Params

attribute [local trop_unfold] quoteMesh Params.Client Params.target Quote.floor

theorem slot_waste (s : Slot) : s.mu*s.nu ≤ 2*s.self := by
  have h : s.mu*s.nu ≤ s.t*s.nu :=
    mul_le_mul_of_nonneg_right (mul_le_of_le_one_right s.t_pos.le s.ell_lt.le) s.nu_pos.le
  linarith only [h,s.self_bounds.1]

theorem MeshParameters.law {z} (m : MeshParameters z) : MeshLaw z where
  exists_net := Params.net_exists m
  floor h := by trop [m.low_bar]
  slack {c} _ := by
    unfold Params.cashBound Quote.floor Params.target
    linarith only [c.s.self_pos,slot_waste c.s, mul_le_mul_of_nonneg_right m.large c.s.self_pos.le]
  target h := by trop [m.low_bar]
  width r h := h.wide r
  cheap r h a := a.cheap h (h.wide r).2

end OAI.NumberTheory.RankCircuits.Square
