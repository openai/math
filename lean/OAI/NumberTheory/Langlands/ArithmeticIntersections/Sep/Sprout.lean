module
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.API
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.SymPowerAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.RoutingAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.RawXPG.RawPG
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.WireAPI
public import OAI.NumberTheory.Langlands.RepeatBasic
public import OAI.NumberTheory.Langlands.BT.AptAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Sprout.Plain
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Sprout.Season
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Clip
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Coupon.Win

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Sprout

open Filter Real Tensor Tri Coupon Separation
open scoped Classical

variable {c C H δ ε s μ : ℝ}
variable {B : Ac.{0}} [Tensor B] [Rows B] [QLinear B] {T : LMS B} {Z : Row B}
variable {F : Type} [Field F] [CharZero F] {P : Price ℂ F}

def Wire (c : ℝ) (P : Price ℂ F) (D : Type) [Fintype D] : Prop :=
  ∃ᶠ k : ℕ in atTop, c * √(2^k * log (Fintype.card D)) ≤
    (swapWire F (Fin (2^k) → D)).vol P

section

variable {D : Type} [Fintype D] [Nonempty D]
variable {gs : Finset (MatIso (D × D) (D × D))} {w y : T (Z.reps (D × D))}

abbrev swap (D : Type) [Finite D] := MatIso.ofEquiv (Equiv.prodComm D D)

variable (h : Hits (land P) (leaf D) (bare F D) (flip D) gs (4*s) s H δ μ {0} same w y)

include h

theorem lower (season : Season c C H δ) (hs : 0 < s)
    (cs : log (Fintype.card D) = s^2)
    (d : Desk (land P) (leaf D) 1) (lo : Wire c P D) :
    s * (4*δ) + 4 * (2*δ*s) ≤ gap (T.gate (swap D) w) w := by
  have cap := h.cap ()
  change T.gate (swap D) y ≤ _ at cap

  have lower : s * (c/2) ≤ dist (T.gate (swap D) y) y := by
    obtain ⟨k,hk,hy⟩ :=
      (lo.and_eventually (h.dyadic (Equiv.prodComm ..) (fun _ ↦ rfl) 0 rfl)).exists
    dsimp only [same] at hy
    rw [mul_zero, neg_zero, Tri.shift_zero, wire d] at hy
    rw [cs, sqrt_mul (by positivity), sqrt_sq hs.le] at hk
    have e := hk.trans hy
    field_simp at e
    rw [dist_comm]
    nlinarith [season.small]
  have cap' : y ≤ shift (T.gate (swap D) y) (s*H) := by
    apply (T.gate_le_gate (swap D)).mp
    unfold swap
    rw [T.gate_shift, T.switch_twice]
    exact cap
  have hc := season.cpos
  have hp := season.hpos
  have e : 20*δ*s ≤ gap (T.gate (swap D) y) y := by
    apply le_of_mul_le_mul_left _ (show 0 < 4*(s*H) by positivity)
    calc
      _ = s^2 * (20*δ*(4*H)) := by ring
      _ ≤ s^2 * (c/2)^2 := by gcongr; exact season.deep
      _ ≤ dist (T.gate (swap D) y) y ^2 := by rw [← mul_pow]; gcongr
      _ ≤ _ := dist_sq_cut cap cap' (by positivity) (T.rk_act ..)
  have g := (gap_anti_right h.le (T.gate (swap D) y)).trans
    (gap_triangle _ (T.gate (swap D) w) _)
  rw [T.gap_gate] at g
  linarith [h.gap_le, mul_pos season.dpos hs]

theorem upper :
    gap (T.gate (swap D) w) (shift w (s*H)) ≤ 2*δ*s := by
  have e := ((T.gate_le_gate (swap D)).mpr h.le).trans (h.cap ())
  refine (gap_mono_left e _).trans ?_
  rw [gap_shift_shift]
  exact h.gap_le

end

abbrev cost (C : ℝ) := 4*(tailCost C)^2

theorem tail_pos (hc : 1 ≤ C) : 0 < tailCost C := by
  have : 0 < C := zero_lt_one.trans_le hc
  unfold tailCost
  positivity

abbrev Table (L m : ℕ) := Finset (MatIso (Words L m) (Words L m))

variable {L m t : ℕ} {l : ℝ}

def gates (g : Table L m) :=
  (g.image ((MatIso.refl _).kronecker)) ∪
    (Finset.univ.image (fun i : Fin m ↦ MatIso.ofEquiv (cross (slot L i))))

theorem gates_card (g : Table L m) : (gates g).card ≤ g.card + m := by
  simpa [gates] using
    (Finset.card_union_le _ _).trans (Nat.add_le_add
      (Finset.card_image_le (s := g))
      (Finset.card_image_le (s := Finset.univ (α := Fin m))))

theorem harvest [RepDescent.{0}] [BT.AptAPI.{0}]
    {g : Table L m}
    (season : Season c C H δ)
    (a : Stage L m t C H δ ε s l μ)
    (route : Routed (Words L m) P C) (wire : Wire c P (Words L m))
    (d : Desk (land P) (leaf (Words L m)) 1)
    {w y : T (Z.reps (Words L m × Words L m))}
    (h : Hits (land P) (leaf _) (bare F _) (flip _) (gates g) (4*s) s H δ μ {0} same w y) :
    Achievement T δ (4*H) (cost C) ε g := by
  have hs : 0 < s := by linarith [a.four]
  have hp := season.hpos
  have hl : 0 < l := zero_lt_one.trans_le a.one
  refine achievement_of_calls hs hp.le a.epos.le (mul_pos (tail_pos season.cone) hl)
    ?_ ?_ (fun k ↦ h.fixed _ (bare_free k)) (lower h season hs a.s_card d wire) (upper h)
    ?_ ?_
  · rw [a.scale, cost]
    exact le_of_eq (by ring)
  · exact ⟨_, h.lower, h.le.trans (h.upper.trans (le_shift _ (by positivity)))⟩
  · intro k hk
    apply le_trans _ a.gate
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have mem : (MatIso.refl _).kronecker k ∈ gates g :=
      Finset.mem_union_left _ (Finset.mem_image_of_mem _ hk)
    have e := h.call _ mem 0 le_rfl
    rw [BT.shift_zero] at e
    apply e.trans
    gcongr
    simpa using call_bound d (route.gate k) le_rfl 0
  · intro i t ht
    have mem : MatIso.ofEquiv (cross (slot L i)) ∈ gates g :=
      Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
    refine (h.call _ mem t ht.1.le).trans (le_trans ?_ (a.call t ht))
    gcongr
    have e := route.swap (slot L i)
    rw [a.l_card] at e
    exact call_bound d e a.one t

public theorem prove [RepDescent.{0}] [BT.AptAPI.{0}] [RawXPG] [VolXAPI]
    [WireAPI] [RoutingAPI] [SymPowerAPI] :
    SeedAPI := by
  obtain ⟨c,hc,wireFam⟩ := WireAPI.lower
  obtain ⟨C,hC,routeFam⟩ := RoutingAPI.bound
  obtain ⟨H,δ,h⟩ := season hc hC
  refine ⟨δ,h.dpos,4*H,mul_pos (by norm_num) h.hpos,cost C,?_,?_⟩
  · have := tail_pos hC
    unfold cost
    positivity
  intro m hm t ε he
  filter_upwards [h.stage hm t he] with L stage
  obtain ⟨s,l,μ,a⟩ := stage
  intro g card F B _ _ S P hp raw assay N _ p b z eqn
  have route := routeFam hp (Words L m)
  have wire : Wire c P (Words L m) := wireFam hp _ a.card
  have hs : 1 ≤ s := by linarith [a.four]
  have sp := zero_lt_one.trans_le hs
  have d : Desk (land P) (leaf (Words L m)) 1 := desk hp
  have many : ((gates g).card : ℝ)+1 ≤ 4*s := by
    apply le_trans _ a.many
    gcongr
    exact_mod_cast (gates_card g).trans (Nat.add_le_add_right card m)
  have width : 1 ≤ s/√(4*s) := by
    rw [le_div_iff₀ (by positivity), one_mul]
    exact (sqrt_le_left sp.le).mpr (by nlinarith [a.four])
  have w := wins a.ample (fits d hs a.s_card h.hpos.le a.large route h.decay) many d width
  exact supply sp d w (fun hit ↦ harvest h a route wire d hit) raw z eqn

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Sprout
