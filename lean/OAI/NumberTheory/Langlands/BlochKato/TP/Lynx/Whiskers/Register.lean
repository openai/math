module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Lynx.Whiskers.Scalar
public import OAI.NumberTheory.Langlands.BlochKato.Price.Counter.Cash
import OAI.NumberTheory.Langlands.BlochKato.Price.Mark
import OAI.NumberTheory.Langlands.Tensor.SoftBasic

/-!
# The canopy's cash register

Tagged binary sum prices match: this is the direct-sum law.
Hence the priced sheet construction is indeed a room.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Lynx.Whiskers

open Price Price.Counter
open Tensor
open scoped Classical

variable {X : Type}

private lemma duo {d : ℝ} (hd : 0 ≤ d) (f : Bool → WithBot ℝ) :
    wexp (Tensor.soft d f) = Price.soft d (wexp (f false)) (wexp (f true)) := by
  unfold Price.soft
  rcases eq_or_ne d 0 with rfl | h
  · rw [ite_eq_left rfl, ← strictMono_wexp.monotone.map_max, wexp_inj]
    refine le_antisymm ((soft_le_nonpos le_rfl).mpr ?_)
      (max_le (le_soft ..) (le_soft ..))
    rintro (_ | _)
    · exact le_max_left ..
    · exact le_max_right ..
  · unfold Tensor.soft
    rw [ite_eq_left (lt_of_le_of_ne hd (Ne.symm h)), ite_eq_right h, wexp_coe_mul, wexp_wlog]
    · simp [finsum_eq_sum_of_fintype, wexp_coe_mul, add_comm]
    · exact finsum_nonneg (fun _ => wexp_nonneg _)

abbrev cashPre (X : Type) := Cash.model k (world X)

lemma cash_label (m : Mark X) (v : Page X) :
    (cashPre X).label m v = Sheet.cross (cell (narrow m)) v := by
  rw [Pre.label, Cash.model_mark]; rfl

lemma label_fold {I : Type} [Fintype I] (m : Mark X) (n : I → Mark (world X)) (t : I → k) :
    (cashPre X).label m (fold n t) = fold (fun i => Sheet.zip (narrow m) (n i)) t := by
  rw [cash_label]
  simp [fold, Sheet.cross_cell]

section
variable (v : Bool → Page X) (s : Finset X)
  (hv : ∀ b, (cashPre X).Lives s (v b))

private def tagged (i : Σ b, (v b).support) :=
  Sheet.zip (narrow (.tag s i.1.toNat)) i.2.val

private lemma tagged_fold :
    fold (tagged v s) (fun i => ink (v i.1) i.2) =
    (cashPre X).pair s (v false) (v true) := by
  have e (b : Bool) :
      fold (fun i => tagged v s ⟨b, i⟩) (ink (v b)) = (cashPre X).tag s b.toNat (v b) := by
    simp only [tagged]
    rw [← label_fold, fold_ink]
    rfl
  rw [fold, Fintype.sum_sigma, Fintype.sum_bool, add_comm]
  exact congrArg₂ (· + ·) (e false) (e true)

include hv

private lemma blank (b) (i : (v b).support) {x} (hx : x ∉ s) :
    i.val (here x) = 0 :=
  (Cash.on_iff ..).mp (hv b) _ i.property _ hx

private lemma covered (b) : (pattern (v b).support).On s :=
  fun _ hx i j => (blank v s hv b i hx).trans (blank v s hv b j hx).symm

private lemma tagged_displays (hs : s.Nonempty) :
    Displays (Format.direct s hs _ (covered v s hv)) (tagged v s) := by
  rintro x ⟨a, i⟩ ⟨b, j⟩
  simp only [tagged, Sheet.zip_apply, narrow_here, Mark.tag_apply, Nat.pair_eq_pair]
  by_cases hx : x ∈ s
  · rw [ite_eq_left hx, ite_eq_left hx]
    constructor
    · intro h
      have e : a = b := Format.direct_eqAt_tag _ _ _ _ _ _ _ hx h
      subst b
      rw [Format.direct_eqAt_same] at h
      exact ⟨rfl, h⟩
    · rintro ⟨e, h⟩
      have : a = b := by cases a <;> cases b <;> first | rfl | cases e
      subst b
      rw [Format.direct_eqAt_same]
      exact h
  rw [ite_eq_right hx, ite_eq_right hx, blank v s hv a i hx, blank v s hv b j hx]
  exact iff_of_true (Format.on_direct _ _ _ _ hx _ _) ⟨rfl, rfl⟩

variable {p : Tensor.Price X k}

private lemma tagged_total (hp : p.Law .trivial) (hs : s.Nonempty) :
    total p ((cashPre X).pair s (v false) (v true)) =
    Price.soft (p.width .trivial s) (total p (v false)) (total p (v true)) := by
  rw [← tagged_fold, total_fold p (tagged_displays v s hv hs),
    hp.direct s hs _ _ (fun b => ink (v b)),
    show (Tariff.trivial (K := k)).side = 0 by rfl, add_zero]
  exact duo (hp.width_nonneg _) _

end

abbrev register {p : Tensor.Price X k} (hp : p.Law .trivial) : Room k (world X) where
  toPre := cashPre X
  charge := {
    h := total p
    nn _ := by exact wexp_nonneg _
    zero := total_zero hp
    unit := total_cell hp 0
    prod := total_cross hp
    act := total_turn hp
    tag {s} hs := by
      refine ⟨_, hp.width_nonneg s, fun x y hx hy => ?_⟩
      exact tagged_total (fun b => cond b y x) s (by rintro (_ | _); exact hx; exact hy)
        hp hs.1
  }
  ground := total_smul hp

end OAI.NumberTheory.Langlands.BlochKato.TP.Lynx.Whiskers
