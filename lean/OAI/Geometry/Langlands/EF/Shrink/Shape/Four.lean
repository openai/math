module

public import OAI.Geometry.Langlands.EF.Shrink.Shape.Four.Allocate
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Four-point replacement
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.Geometry.Langlands.EF.Shrink

namespace Shape.Four

open Node Basket
variable {d k : ℕ} (r : Indexing d k) (b : Bool) (G : Base d k)

def slide : Equiv.Perm G.Arc :=
  if b then G.rot else Equiv.refl _

theorem reach_slide (d k : ℕ) :
    (arc d k).Reach (arc d k) (fun G p => slide b G p) := by
  cases b
  · exact (arc d k).reach_id
  · exact Basket.reach_rot d k

/-- Place vertex. Thick copies stay; thin i slides across slot i
in placement `true`. -/
def send (v : G.Old) : G.V :=
  if thick r v.2 then v.1 else (slide b G (v.1, spur r v.2)).1

theorem reach_send : (old d k).Reach (vertex d k) (send r b) := by
  have hs : (old d k).Reach (arc d k) (fun _ v => (v.1, spur r v.2)) :=
    .rooted _ _ (fun _ _ => rfl) ((old d k).here_key.map (spur r))
  exact Reach.ite ((old d k).here_key.map (fun c => thick r c = true))
    ((old d k).reach_root)
    ((arc d k).reach_root.comp ((reach_slide b d k).comp hs))

def far (t : Event G) (e : Dem) : G.V :=
  send r b G (G.oldRot (assign r G t e)).1

theorem reach_far (e : Dem) :
    (events d k).Reach (vertex d k) (fun G t => far r b G t e) :=
  (reach_send r b).comp (((old d k).reach_fst _).comp
    ((reach_oldRot d k).comp (reach_assign r e)))

def place (t : Event G) : Node → G.V
  | A => t.1
  | B => (G.rot (main G t)).1
  | C => (slide b G (main G t)).1
  | D => far r b G t none
  | E => far r b G t (some none)

theorem place_C (t : Event G) :
    place r b G t C = if b then place r b G t B else place r b G t A := by
  cases b <;> rfl

theorem place_src (t : Event G) (e : Dem) :
    place r b G t (src e) = send r b G (assign r G t e).1 := by
  rw [send, thick_assign]
  cases e with
  | none =>
    simp only [assign_none, Base.copy_fst_snd, spur_apply]
    rfl
  | some e => rfl

theorem place_dst (t : Event G) (e : Dem) :
    place r b G t (dst e) = send r b G (G.oldRot (assign r G t e)).1 := by
  rcases e with _ | (_|i)
  · rfl
  · rfl
  · rw [send, ite_eq_left (thick_lands ..)]
    rfl

abbrev pat (d k m : ℕ) [NeZero m] : Pattern d k where
  events := events d k
  tile _ := tile m

def layout (m : ℕ) [NeZero m] : (pat d k m).Layout (vertex d k) where
  send := send r
  place b G x := place r b G x.1 x.2
  key_bound := by
    change Fintype.card Unit ≤ _
    rw [Fintype.card_unit]
    exact Nat.one_le_pow _ _ (by decide)
  internal b G e := meets b _ (place_C r b G e.1) e.2
  reach_send := reach_send r
  reach_place b := by
    have hk := (pat d k m).nodes.here_key
    have test (z : Node) := hk.map (fun i => i.2 = z)
    have ht : (pat d k m).nodes.Reach (events d k) (fun _ x => x.1) :=
      (events d k).reach_sigma_fst _
    have hm := (reach_main d k).comp ht
    have ha := (pat d k m).nodes.reach_root
    have hb := (arc d k).reach_root.comp ((Basket.reach_rot d k).comp hm)
    have hc := (arc d k).reach_root.comp ((reach_slide b d k).comp hm)
    have hd := (reach_far r b none).comp ht
    have he := (reach_far r b (some none)).comp ht
    refine (Reach.ite (test A) ha (.ite (test B) hb
      (.ite (test C) hc (.ite (test D) hd he)))).congr ?_
    rintro G ⟨t, _|_|_|_|_⟩ <;> rfl

/-! ## Degree calculation -/

/-- Counting with weights f on new vertices. Outgoing stub (except thin)
and incoming stub. -/
def credit (f : G.V → ℕ) (p : G.OldArc) : ℕ :=
  (if thick r p.1.2 then f (send r b G p.1) else 0) +
  f (send r b G (G.oldRot p).1)

theorem credit_total (f : G.V → ℕ) :
    (∑ p, credit r b G f p) = 31 * d^2 * ∑ v, f v := by
  let g (v : G.V) (c : Copies k) :=
    (if thick r c then f (send r b G (v,c)) else 0) + f (send r b G (v,c))
  have h (v : G.V) : (∑ c, g v c) =
      (∑ i, f (slide b G (v,i)).1) + d * (30 * f v) := by
    rw [← Equiv.sum_comp r, Fintype.sum_prod_type]
    simp [Fintype.sum_option, g, send, Finset.sum_add_distrib]
    ring
  have slide_sum : (∑ v, ∑ i, f (slide b G (v,i)).1) = d * ∑ v, f v := by
    rw [← Fintype.sum_prod_type (fun p => f (slide b G p).1),
      Equiv.sum_comp (slide b G) (fun p => f p.1), Fintype.sum_prod_type]
    simp [← Finset.mul_sum]
  unfold credit
  rw [Finset.sum_add_distrib,
    Equiv.sum_comp G.oldRot (fun p => f (send r b G p.1)), ← Finset.sum_add_distrib]
  change (∑ p : G.OldArc, g p.1.1 p.1.2) = _
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    ← Finset.mul_sum, h, Finset.sum_add_distrib, slide_sum]
  ring

variable (m : ℕ) [NeZero m]

/-- Total supply stubs retained, at either side, charged to credits. -/
theorem tally (side : Bool) (f : G.V → ℕ) :
    (layout r m).tally b side G f = (2*m) * (31 * d^2) * ∑ v, f v := by
  rw [Pattern.Layout.tally_eq, mul_assoc (2*m), ← credit_total r b G,
    ← Equiv.sum_comp (chain r G), Fintype.sum_sigma, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  have hc : f (place r b G t C) =
      if b then f (place r b G t B) else f (place r b G t A) := by
    rw [place_C]
    split <;> rfl
  refine (charge (m := m) b side (fun i => f (place r b G t i)) hc).trans ?_
  refine congrArg ((2*m) * ·) (Finset.sum_congr rfl fun e _ => ?_)
  rw [place_src, place_dst]
  change _ = credit r b G f (assign r G t e)
  rw [credit, thick_assign]

theorem fits {n : ℕ} (le : (2*m) * (31 * d^2) ≤ n) : (layout r m).Fits n := by
  apply Pattern.Layout.fits_test
  intro b G f
  rw [tally, tally]
  exact ⟨rfl, Nat.mul_le_mul_right _ le⟩

include r in
theorem exists_shape {n : ℕ} (bound : (2*m) * (31 * d^2) ≤ n)
    (W : Distances) (ρ : ℝ) (le : 41/160 ≤ ρ * m)
    (hs : ∀ f, W Node f → ∀ x y, f x y = f y x)
    (h : ∀ f, W Node f → Quad (fun x y => f x y ^ 2)) :
    ∃ S : Shape d k n 1, S.Spectral W ρ ∧
      ∀ G, Fintype.card (S.New G) = Fintype.card G.V :=
  ⟨(layout r m).single (fits r m bound) (chain r) (reach_chain r)
    (fun b G e => place_src r b G e.1 e.2)
    (fun b G e => place_dst r b G e.1 e.2),
    (fun _ => spectral W ρ le hs h),
    (fun _ => rfl)⟩

/-- Take m = 270000. Per endpoint old stub allocation 2m=540000,
and 540000·31 ≤ 16·2²⁰. With the CAT inequality this achieves
a gain even at ρ = 0.998/2²⁰. -/
theorem four (W : Distances)
    (hs : ∀ f, W Node f → ∀ x y, f x y = f y x)
    (h : ∀ f, W Node f → Quad (fun x y => f x y ^ 2)) (n : ℕ) :
    ∃ S : Shape (2 ^ n) (n + 4) (2 ^ (20 + n + (n + 4))) 1,
      S.Spectral W (0.998 / 2 ^ 20) ∧
      ∀ G, Fintype.card (S.New G) = Fintype.card G.V := by
  let r : Indexing (2 ^ n) (n+4) :=
    Fintype.equivOfCardEq (by rw [card_copies]; simp [Dem, pow_add])
  refine exists_shape r 270000 ?_ _ _ ?_ hs h
  · rw [pow_add, pow_add, pow_add]
    calc
      _ = 16740000 * (2^n)^2 := by ring
      _ ≤ 16777216 * (2^n)^2 := Nat.mul_le_mul_right _ (by decide)
      _ = _ := by ring
  · norm_num

end Shape.Four

end OAI.Geometry.Langlands.EF.Shrink
