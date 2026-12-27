module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Track.Broadcast
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Origin.Defs

/-!
# Vanishing down to all refined widths

To propagate a vanishing relation to a nonuniform duration f in U, we
check it on ordinary ambient twists of arbitrarily large width. For this
reduction it's important to also have the check for *larger* durations in U.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Origin
open _root_.CategoryTheory CategoryTheory Limits
open P2 SharedCat Refinement Track QSlot
open scoped Cut RootOrder

section General

variable {C : Type*} [Category* C] [Abelian C]
    {I : Type} [Finite I]
    {W : Type*} [AddCommGroup W] [Preorder W] [IsOrderedAddMonoid W]

abbrev G (X : Sh I W C) (d : W) := (Γ X).obj d

def sec (d : W) {X : Sh I W C} : End X →+* End (G X d) where
  toFun f := (Γmap f).app d
  map_zero' := by erw [Γmap_zero]; rfl
  map_one' := by change (Γmap (𝟙 X)).app d = _; rw [Γmap_id]; rfl
  map_add' f g := by erw [Γmap_add]; rfl
  map_mul' f g := by change (Γmap (g ≫ f)).app d = _; rw [Γmap_comp]; rfl

variable {X Y : Sh I W C} {d e : W}

abbrev sh (d : W) (f : End X) : G X d ⟶ G X d := sec d f

omit [AddCommGroup W] [IsOrderedAddMonoid W] in
private theorem via_mono {a : End X} {b : End Y} (g : X.obj d ⟶ Y.obj e) (m : Mono g)
    (h : a.app d ≫ g = g ≫ b.app e) (z : sh e b = 0) :
    sh d a = 0 := by
  change (sections I C).map (b.app e) = 0 at z
  change (sections I C).map (a.app d) = 0
  rw [← cancel_mono ((sections I C).map g), ← Functor.map_comp, h, Functor.map_comp,
    z, comp_zero, zero_comp]

theorem back_up {a : End X} {r : Cut W} (m : Reg X r) (eq : d + r.val = e)
    (z : sh e a = 0) : sh d a = 0 := by
  have : d = e - r.val := eq_sub_of_add_eq eq
  subst d
  refine via_mono (X.map (homOfLE ((le_add_of_nonneg_right r.property).trans eq.le))) (m e)
    (a.naturality _).symm z

variable {ps : List (Cut W)} {p q r : Cut W}

omit [Finite I] in
theorem shrinkOK (X : Sh I W C) {p q : Cut W} (h : p ≤ q) : Restr X [q] [p] := by
  intro _ hp
  obtain rfl := List.mem_singleton.mp hp
  exact (killed _ List.mem_cons_self).mono h

theorem back_tail {a : TowerEnd X ps}
    (m : Reg X r) (k : p + r = q) (eq : d + r.val = e)
    {l : Live X ps [p]} {l' : Live X ps [q]} (z : sh e (TowerEnd.slot [q] l' a) = 0) :
    sh d (TowerEnd.slot [p] l a) = 0 := by
  refine via_mono _ (m.mono_tailTo k.ge k.le eq.le eq.ge) ?_ z
  have hp : p ≤ q := k ▸ le_self_add
  have e₁ : (shrink X hp).app d ≫ (TowerEnd.slot [p] l a).app d =
      (TowerEnd.slot [q] l' a).app d ≫ (shrink X hp).app d :=
    NatTrans.congr_app (a.res_slot _ _ l' (shrinkOK X hp)) _
  rw [← cancel_epi ((shrink X hp).app d), ← Category.assoc, e₁, Category.assoc,
    ← Category.assoc ((shrink X hp).app d), shrink_tailTo]
  exact ((TowerEnd.slot [q] l' a).naturality _).symm

end General

variable {p : Nat.Primes}

theorem wet_window (p : Nat.Primes) {I : Type} (i : I) (b : ℝ) :
    window p i (dur p b) = (unaryCut i (wet p b) : Cut (Plain I)) := by
  apply Subtype.ext
  rw [coe_window, Pole.window_eq, dur_mul]
  rfl

abbrev W₀ (p : Nat.Primes) (b : ℝ) : Cut (Plain Unit) :=
  window p () (dur p b)

abbrev W₁ (p : Nat.Primes) (b : ℝ) : Cut (Fine p Unit) :=
  window p () (dur p b)

abbrev W₂ (p : Nat.Primes) (b : ℝ) : Cut (Root Unit) :=
  window p (some ()) (dur p b)

theorem zoom_W (p : Nat.Primes) (b : ℝ) :
    zoomCut p (W₀ p b) = W₁ p b := by
  apply Subtype.ext
  rw [W₀, W₁, zoomCut_val, coe_window, coe_window]
  exact ordTw_unary (RefinedPole p) () _

abbrev pin {p} (f : Cut (Duration p)) : Cut (Fine p Unit) :=
  durationPin () f

theorem cover (f : Cut (Duration p)) : pin f ≤ W₁ p ‖f.val‖ := by
  change (durationPin (S := Seam) () f).val ≤ (window p () _).val
  rw [coe_durationPin, coe_window, Pole.window_eq, dur_mul, max_eq_left (norm_nonneg _)]
  rw [RefinedPole.ordinary_uniform]
  exact (Twist.unaryHom _).monotone' (RefinedPole.ofDuration.monotone'
    ((le_abs_self _).trans (Duration.abs_le_const_norm _)))

theorem ceiling (D : Fine p Unit) :
    ∃ g : Cut (Duration p), ∃ U : Plain Unit, D + (pin g).val = zoom p U := by
  have h := Tight.of_cap 0 D
  refine ⟨h.time (), Tight.cap 0 D, ?_⟩
  rw [pin,coe_durationPin,h.time_val]
  refine Twist.ext (funext fun () => ?_) ?_
  · simp [-map_sub]
    refine RefinedPole.ext ?_ ?_
    · exact (add_zero _).trans (h.away ())
    · exact add_sub_cancel _ _
  · exact (add_zero _).trans h.seams

theorem partition_raise {V : Set (Phase p)} (hv : MeasurableSet V)
    {f : Cut (Duration p)} (hf : f.val.Supported V) (D : Fine p Unit) :
    ∃ q g : Cut (Duration p), ∃ U : Plain Unit,
      D + (pin q).val + (pin g).val = zoom p U ∧
        apart (pinF f).val (pinF q).val ∧ (f+g).val.Supported V := by
  obtain ⟨a,U,e⟩ := ceiling D
  let g : Cut (Duration p) := ⟨_, map_nonneg (Duration.cut V) a.property⟩
  let q : Cut (Duration p) := ⟨_, map_nonneg (Duration.cut Vᶜ) a.property⟩
  have eq : g + q = a := Subtype.ext (Duration.cut_add_cut_compl hv _)
  refine ⟨q,g,U,?_,?_,?_⟩
  · rw [← e, add_right_comm, add_assoc]
    unfold pin
    rw [← eq, map_add]
    rfl
  · rw [pinF,pinF, RefinedPole.apart_ofDuration_left]
    exact hf.apart (Duration.supported_cut ..) disjoint_compl_right
  · rw [Duration.supported_iff hv, Nonneg.coe_add, map_add,
      (Duration.supported_iff hv).mp hf, (Duration.supported_iff hv).mp
        (show g.val.Supported V from Duration.supported_cut ..)]

theorem wide_raise (p : Nat.Primes) (U : Plain Unit) (r : ℝ) :
    ∃ a : ℝ, ∃ U' : Plain Unit, r ≤ U'.width () ∧
      zoom p U + (unaryCut () (dryF p a)).val = zoom p U' := by
  let a := max (r - U.width ()) 0
  refine ⟨a, U + Twist.unary () (dry a).val, ?_,?_⟩
  · rw [Twist.width_add, Pi.add_apply, Twist.width_unary, _root_.ite_eq_left rfl,
      mass_dry (le_max_right ..)]
    exact sub_le_iff_le_add'.mp (le_max_left ..)
  · rw [map_add]
    exact congrArg _ (ordTw_unary (RefinedPole p) () _).symm

variable {R : Realization} [R.World] {z : ℝ} (M : Refinement R z p p)
  (n : ℕ) (B : AxBlock (Axis z) Unit)

abbrev refined := (M.fplus n).mat B
local notation "Y" => refined M n B

theorem pin_live (f : Cut (Duration p)) :
    Live Y [window p () 1] [pin f] :=
  (window_live Y _ _ _).res (shrinkOK Y (cover f))

theorem reg_off {f : Cut (Duration p)} {q : Cut (RefinedPole p)}
    (h : apart (pinF f).val q.val) :
    Reg (QSlot Y [pin f]) (unaryCut () q) := by
  have hf := (M.fplus n).frame B
  have hs := (M.fplus n).isSheaf B
  intro d
  have := (hf.regular_single hs (pin f)).iso_of_mem hs List.mem_cons_self
    (@hf.cr () (pinF f) q h) d
  infer_instance

/-- To check vanishing at all durations in a measurable set, it
suffices to check at large ordinary twists. -/
theorem micro {V : Set (Phase p)} (hv : MeasurableSet V) (a : TowerEnd Y [window p () 1])
    (h : ∀ f : Cut (Duration p), f.val.Supported V → ∃ r : ℝ,
      ∀ U : Plain Unit, r ≤ U.width () →
        sh (zoom p U) (TowerEnd.slot _ (pin_live M n B f) a) = 0)
    {f : Cut (Duration p)} (hf : f.val.Supported V) :
    TowerEnd.slot _ (pin_live M n B f) a = 0 := by
  have hs := (M.fplus n).isSheaf B
  have k := hs.qslot [pin f]
  apply k.ext k
  refine Eq.trans ?_ Γmap_zero.symm
  apply NatTrans.ext
  funext D
  change sh D (TowerEnd.slot _ (pin_live M n B f) a) = 0
  obtain ⟨q,g,U,e,hq,hg⟩ := partition_raise hv hf D
  obtain ⟨r,hr⟩ := h _ hg
  obtain ⟨b,U',hu,eq⟩ := wide_raise p U r
  have z := back_up (reg_off M n B (apart_pinF (f+g) b)) eq (hr U' hu)
  have m : Reg Y (pin g) := ((M.fplus n).frame B).reg hs _
  have z' := back_tail (l := pin_live M n B f) m (map_add (durationPin ()) f g).symm e z
  exact back_up (reg_off M n B hq) rfl z'

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Origin
