module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Drama
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Rotation
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Absolute.Eco.Breeze

/-!
# Section presentations

By Absolute, film values and maps admit finite section presentations
after a large enough breeze (away-padding on live axes). We will use
the presentations for functoriality with respect to comparisons,
notably in rank ultralimit.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Subobject P2 SharedCat Absolute Filter
open scoped Classical

variable {I : Type} {p : Nat.Primes}

theorem twistRot_unary (α) (i : I) (P : RefinedPole p) :
    twistRot α (Twist.unary i P) = Twist.unary i (poleRot α P) := by
  refine Twist.ext (funext fun j => ?_) (by simp)
  by_cases h : j = i <;> simp [h]

variable [Fintype I] {s t : State p I} {r r' : ℕ}

namespace State

def gust (s : State p I) (r : ℕ) : T I p :=
  s.tw + breeze s.box.active r

def High (s : State p I) (r : ℕ) : Prop :=
  Corners s.box.pins (s.gust r) Twist.Wide

theorem eventually_high (s : State p I) : ∀ᶠ r in atTop, s.High r :=
  tendsto_natCast_atTop_atTop.eventually
    (s.tw_good.corners (fun _ he => s.box.internal he))

theorem le_gust (s : State p I) (r) : s.tw ≤ s.gust r :=
  breeze_le (Nat.cast_nonneg _) _ _

theorem gust_step (h : s ≤ t) (k : r ≤ r') :
    s.box.page (s.gust r) ≤ t.box.page (t.gust r') := by
  have b : breeze s.box.active r ≤ (breeze t.box.active r' : T I p) := by
    apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg
      (show s.box.active.toFinset ⊆ t.box.active.toFinset by
        simpa using (show s.box.active ⊆ t.box.active from fun _ hi => Live.mono hi h))
      (fun _ _ _ => pad_nonneg (Nat.cast_nonneg _)))
    exact Finset.sum_le_sum fun _ _ => (pad _).monotone' (by exact_mod_cast k)
  refine ⟨add_le_add (tw_mono h) b, fun e he => ?_⟩
  obtain ⟨d, hd, g⟩ := (folio_mono h).reach e he
  refine ⟨d, hd, ?_⟩
  change s.tw + _ - _ ≤ t.tw + _ - _
  rw [add_sub_right_comm, add_sub_right_comm t.tw]
  exact add_le_add g b

theorem gust_mono (h : s ≤ t) (k : r ≤ r') : s.gust r ≤ t.gust r' :=
  (gust_step h k).le

theorem gust_rot (α) (hs : s.rot α = t) (r) :
    twistRot α (s.gust r) = t.gust r := by
  subst t
  have w : poleRot α (westPole r : RefinedPole p) = westPole r :=
    RefinedPole.ext rfl (map_zero (wetRot α))
  simp only [gust, breeze, map_add, tw_rot, map_sum, pad_apply, twistRot_unary, w]
  rfl

theorem pins_rot (α) (hs : s.rot α = t) (e) (he : e ∈ s.box.pins) :
    ∃ d ∈ t.box.pins, twistRot α e.val = d.val := by
  subst t
  obtain ⟨i, hi, rfl⟩ := s.box.mem_pins.mp he
  refine ⟨_, (s.rot α).box.pin_mem (i := i) hi, ?_⟩
  simp [twistRot_unary]

end State

namespace Drama

variable [LinearOrder I]
variable {R : Realization} [R.World] {z : ℝ} {c : Nat.Primes} {n : ℕ}
variable (A : Drama R z c p n) (B : Block z I)

def puff (s : State p I) (r) :
    (A.obj B s).obj ⟶ (Γ (QSlot (A.X B) s.box.pins)).obj (s.gust r) :=
  (book (A.X B)).up s.box (s.le_gust r)

instance (s : State p I) (r) : IsIso (A.puff B s r) :=
  (A.eco B).up_iso _ (Nat.cast_nonneg _) _ rfl

def air (s : State p I) (r) :
    (Γ (A.X B)).obj (s.gust r) ⟶ (A.obj B s).obj :=
  (Γmap (QSlot.π (A.X B) s.box.pins)).app _ ≫ inv (A.puff B s r)

@[reassoc]
theorem air_puff (s : State p I) (r) :
    A.air B s r ≫ A.puff B s r =
      (Γmap (QSlot.π (A.X B) s.box.pins)).app _ := by simp [air]

@[reassoc]
theorem air_drop (s : State p I) (r) :
    (Γ (A.X B)).map (homOfLE (s.le_gust r)) ≫ A.air B s r =
      A.drop B s := by
  rw [← cancel_mono (A.puff B s r), Category.assoc, air_puff]
  exact (Folio.sends (A.X B)
    (Row.page_mono (le_refl s.box) (s.le_gust r))).π_res.symm

theorem air_natural (h : s ≤ t) (k : r ≤ r') :
    A.air B s r ≫ (A.arr B h).hom =
      (Γ (A.X B)).map (homOfLE (State.gust_mono h k)) ≫ A.air B t r' := by
  have g := Folio.sends (A.X B) (State.gust_step h k)
  have sq : (A.arr B h).hom ≫ A.puff B t r' = A.puff B s r ≫ g.res := by
    exact ((Folio.sends _ (State.folio_mono h)).res_comp
      (Folio.sends _ (Row.page_mono (le_refl t.box) (t.le_gust r')))).trans
      ((Folio.sends _ (Row.page_mono (le_refl s.box) (s.le_gust r))).res_comp g).symm
  rw [← cancel_mono (A.puff B t r'), Category.assoc, Category.assoc, air_puff, sq,
    air_puff_assoc]
  exact g.π_res

theorem air_pin (s : State p I) (r) (e) (he : e ∈ s.box.pins) :
    (Γ (A.X B)).map (homOfLE (sub_le_self _ e.2)) ≫ A.air B s r = 0 := by
  rw [← cancel_mono (A.puff B s r), zero_comp, Category.assoc, air_puff]
  exact image_le_kernel_iff.mp (Eco.killed_seed (QSlot.killed (A.X B) he))

theorem epi_air (h : s.High r) : Epi (A.air B s r) := by
  have t := ((A.eco B).projection ((A.eco B).pins s.box) h).epi
  exact epi_comp _ _

theorem kernel_air (h : s.High r) :
    kernelSubobject (A.air B s r) ≤
      s.box.pins.toFinset.sup fun e => imageSubobject
        ((Γ (A.X B)).map (homOfLE (sub_le_self (s.gust r) e.2))) := by
  set K : Subobject ((Γ (A.X B)).obj (s.gust r)) := Finset.sup s.box.pins.toFinset _
  obtain ⟨g, hg⟩ := ((A.eco B).projection ((A.eco B).pins s.box) h).factors K.proj
    (fun e he => image_le_kernel_iff.mp (by
      rw [← pull_bot, pull_proj_bot]
      exact Finset.le_sup (f := fun e : Cut (T I p) => imageSubobject
          ((Γ (A.X B)).map (homOfLE (sub_le_self (s.gust r) e.2))))
        (List.mem_toFinset.mpr he)))
  have t : A.air B s r ≫ A.puff B s r ≫ g = K.proj := by
    rw [← Category.assoc, air_puff]
    exact hg
  rw [← pull_proj_bot K, pull_bot, ← t, kernel_comp]
  exact kernel_le_pull ..

end Drama

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement
