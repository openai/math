module
public import OAI.NumberTheory.Beal.Width.Gradient
public import OAI.NumberTheory.Beal.Segre.Read
public import OAI.NumberTheory.Beal.SectorTap.Interpolation
import OAI.NumberTheory.Beal.ProbeCalculus.Shift

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Width
open ProbeCalculus Cone Filter

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}

theorem up_mid {a b c : ℝ} (h : a + b = 2 * c) :
    up c = (1 - (1:ℝ)/2) • up a + ((1:ℝ)/2) • up b := by
  rw [← up_mul, ← up_mul, ← up_add]
  congr 1
  linarith

namespace Pure

variable (L) (g : Angle) (n : ℕ) (F : Type) [Field F] [Finite F]

abbrev Reading := Read L (fun _ => Segre.env g n F)

/-- Read the input digits. -/
def digits (h : Fin n → ℝ) : Reading L g n F :=
  Finset.univ.sup fun i : Bool × Fin n =>
    Read.tap (up (h i.2)) fun _ x => x i

/-- Read the inputs and the convolution outputs. -/
def pair (h : Fin n → ℝ) (k : Fin (2*n-1) → ℝ) : Reading L g n F :=
  digits L g n F h ⊔
  Finset.univ.sup fun r =>
    (Probe.mask (I := g.all) g.mid 0 (up (k r))).read fun _ x => Segre.coeff x r

variable {L g n F} {x : W.Val (fun _ => Bool × Fin n → F)}
  {h : Fin n → ℝ} {k : Fin (2*n-1) → ℝ}

theorem sees_digits (hx : W.Assigns (fun _ => Segre.env g n F) x) :
    W.Sees (digits L g n F h) x ↔ ∀ i : Bool × Fin n,
      W.At (up (h i.2)) (fun j w => x j w i) := by
  simp only [digits, World.sees_finset_sup, World.sees_tap, Finset.mem_univ, forall_true_left,
    hx, true_and]

theorem sees_pair (hx : W.Assigns (fun _ => Segre.env g n F) x) :
    W.Sees (pair L g n F h k) x ↔
      (∀ i : Bool × Fin n, W.At (up (h i.2)) (fun j w => x j w i)) ∧
      ∀ r, W.Has (Probe.mask (I := g.all) g.mid 0 (up (k r))) (fun j w => Segre.coeff (x j w) r) := by
  simp only [pair, World.sees_sup, sees_digits hx, World.sees_finset_sup, Finset.mem_univ,
    forall_true_left, World.sees_read (Segre.typed_output _), hx, true_and]

theorem interp_digits {p q : Fin n → ℝ} (e : ∀ i, p i + q i = 2 * h i) :
    Read.Interp (1/2) (digits L g n F p) (digits L g n F q) (digits L g n F h) :=
  Read.interp_finset_sup fun i _ => Read.interp_tap _ (up_mid (e i.2))

variable (L g n F)

theorem cost_digits (hh : ∀ i, 0 ≤ h i) :
    (digits L g n F h).cost =
      Asymptotic.const u (∑ i : Bool × Fin n, h i.2 * g.ω * Real.log (Nat.card F)) := by
  let A (i : Bool × Fin n) (_ : ι) := Env.atom (g.side i.1) F
  let d (i) : Read L (A i) := Read.tap (up (h i.2)) (fun _ => id)
  have he : digits L g n F h = Read.pi d := by
    refine Read.ext fun W x hx => ?_
    have hx' := World.assigns_pi.mp hx
    simp only [sees_digits hx, World.sees_pi, d, World.sees_tap, A, hx', true_and, id_eq]
  rw [he, Read.pi_cost, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold d A
  rw [Read.cost_tap_id_atom_up (hh i.2), Angle.mass_side, mul_comm g.ω]

/-- A pair of constant heights supplies raised taps. -/
private theorem raise_le (c H : ℝ) (hc : 0 ≤ c) :
    (Segre.taps L g n F H).raise c ≤ pair L g n F (fun _ => c) (fun _ => c + H) := by
  refine Read.le_iff.mpr fun W x hx => ?_
  obtain ⟨hi, ho⟩ := (sees_pair hx.assigns).mp hx
  have hs : (W.shift (-up c)).Assigns (fun _ => Segre.env g n F) x := by
    rw [World.assigns_shift_iff hx.assigns, neg_neg, World.at_pi]
    exact hi
  rw [World.sees_raise hc, Segre.taps, Segre.sees_outputs]
  refine ⟨hs, fun r => ?_⟩
  have hr := (World.has_shift (a := -up c)).mpr (ho r)
  rw [Probe.shift_mask _ _ _ g.mid_le, up_add, add_comm (up c), add_neg_cancel_right] at hr
  exact hr.change_focus g.mid_le (hs.zero.map fun _ y => Segre.coeff y r)

/-- Reversing both inputs. -/
private theorem cost_rev_le (h : Fin n → ℝ) (k : Fin (2*n-1) → ℝ) :
    (pair L g n F (fun i => h i.rev) (fun r => k r.rev)).cost ≤
      (pair L g n F h k).cost := by
  let f : (Bool × Fin n → F) → (Bool × Fin n → F) := fun x i => x (i.1, i.2.rev)
  have inv : Function.Involutive f := fun x => funext fun i => by simp [f]
  let A (_ : ι) := Segre.env g n F
  have he (j) : (A j).Local (A j) f := fun _ _ _ h i => h (i.1, i.2.rev)
  have hi (j) : (A j).IsIso (A j) inv.toPerm := fun _ x y =>
    ⟨fun h => he j h, fun h => by simpa only [inv x, inv y] using (he j (x := f x) (x' := f y) h)⟩
  refine le_trans (Read.cost_mono ?_)
    (Read.cost_comap (Eventually.of_forall hi) (pair L g n F h k)).le
  refine Read.le_iff.mpr fun W x hx => (sees_pair hx.assigns).mpr ?_
  have hx' := ((World.sees_comap (Eventually.of_forall he)).mp hx).2
  obtain ⟨hi, ho⟩ := (sees_pair hx'.assigns).mp hx'
  exact ⟨fun i => by simpa [f] using hi (i.1, i.2.rev),
    fun r => by simpa only [f, coeff_rev, Fin.rev_rev] using ho r.rev⟩

/-- Pure (digit, convolution) gradients on both sides. -/
def plus (H : ℝ) : Reading L g n F :=
  pair L g n F (fun i => ig n H i) (fun r => og n H H r)

theorem val_le (sat : Segre.Saturated L) {H : ℝ} (hH : 0 ≤ H) :
    Asymptotic.const u (val g n H (Real.log (Nat.card F))) ≤ (plus L g n F H).cost := by
  let p (i : Fin n) := ig n H i
  let t (r : Fin (2*n-1)) := og n H H r
  let hi := plus L g n F H
  let rev := pair L g n F (fun i => p i.rev) (fun r => t r.rev)
  let c := center n H
  let mid := pair L g n F (fun _ => c) (fun _ => c + H)
  have hc : 0 ≤ c := center_nonneg hH n
  have interp : Read.Interp (1/2) hi rev mid :=
    (interp_digits (ig_rev H)).sup <| Read.interp_finset_sup fun r _ =>
      Read.interp_read_mask (Segre.typed_output _) g.mid_le (up_mid (og_rev H H r))
  have hcost : mid.cost ≤ hi.cost := by
    calc
      _ ≤ _ := interp.cost ⟨by norm_num, by norm_num⟩
      _ ≤ (1 - (1:ℝ)/2) • hi.cost + ((1:ℝ)/2) • hi.cost := add_le_add le_rfl <|
        smul_le_smul_of_nonneg_left (cost_rev_le L g n F p t) (by norm_num)
      _ = hi.cost := by rw [← add_smul, sub_add_cancel, one_smul]
  refine le_trans ?_ ((Read.cost_mono (raise_le L g n F c H hc)).trans hcost)
  rw [Read.cost_raise _ hc, val, map_add]
  refine add_le_add (sat g n F H hH) (le_of_eq ?_)
  rw [Read.cost_tap_id_pi]
  simp only [Read.cost_tap_id_atom_up hc, Angle.mass_side, ← map_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_mul, Nat.cast_ofNat, c]
  congr 1
  ring

end Pure

end OAI.NumberTheory.Beal.Width
