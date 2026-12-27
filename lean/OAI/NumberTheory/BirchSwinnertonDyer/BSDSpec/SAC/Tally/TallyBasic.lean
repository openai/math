module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC.StatementsSACTally
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC.Ordinary.Laws
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC.Pencil.Transition
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Count.BalanceProof.Principal

/-! Finiteness and elementary properties for tallying exact sections. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC.Tally

open Ordinary Filter Topology
open scoped ENNReal

variable {I D : Type} {s : I → Slot} {F : FieldOfWork} {G : Bases s}
variable {p : Pole} {c : D → Condition s}

/-! ## Finiteness of the count -/

section
open BSD NumberField

private lemma finite_scalar (F : FieldOfWork) (p : P2.Pole) :
    {x : Qbar | x ∈ F.K ∧ p.Fits x}.Finite := by
  obtain ⟨E,hF,hE⟩ := ((eventually_extension F).and p.pin.eventually_atLevel).exists
  obtain ⟨d,w,hd,h⟩ := P2.Count.BalanceProof.clearPole ⟨fun _ => rfl, hE⟩
  let g (x : E) : Qbar := x / (d : Qbar)
  refine ((Embeddings.finite_of_norm_le E ℂ (Real.exp w)).image g).subset ?_
  rintro x ⟨hx,hb⟩
  let y : E := ⟨(d : Qbar) * x, mul_mem (natCast_mem _ _) (hF hx)⟩
  have hy : (w • P2.Pole.H).Fits (y : Qbar) :=
    ((P2.Pole.Fits.self _).mul (show p.pin.Fits x from hb)).mono h
  refine ⟨y,⟨?_,fun i => ?_⟩, mul_div_cancel_left₀ x (by exact_mod_cast hd.ne')⟩
  · exact (isIntegral_algebraMap_iff (A := E) (B := Qbar)).mp
      (P2.Count.BalanceProof.integral_fits hy)
  let v := IPlace.equivInfinite.symm (InfinitePlace.mk i)
  let a : P2.AbsPlace := E.above (.infinite v)
  have ha : a.res E = .infinite v := E.res_above _
  have hi := hy a
  rw [res_abs,ha,P2.Pole.smul_apply,P2.Pole.H_inl,
    _root_.ite_eq_left (P2.AbsPlace.isArch_of_res ha), mul_one] at hi
  change v.abs y ≤ _ at hi
  rw [IPlace.abs_eq, IPlace.toInfinite] at hi
  dsimp [v] at hi
  rw [Equiv.apply_symm_apply] at hi
  exact hi

lemma sections_finite [Finite I] (δ n) : (sections F G p c δ n).Finite := by
  classical
  let := Fintype.ofFinite I
  refine (Set.Finite.pi fun _ => finite_scalar F ((n.factorial : ℝ) • poles p)).subset ?_
  intro a ha m _
  exact ⟨(ha.1 m).1, fun v => (ha.1 m).2 (absolute v)⟩
end

/-! ## Zero always counted; monotonicity; low thresholds -/

variable {δ δ' t t' : ℝ} {n : ℕ} {e : Expr (Marker s)} {a : Frame s G n → Qbar}

lemma box_zero : (0 : Frame s G n → Qbar) ∈ box F G p n :=
  fun m => ⟨zero_mem _, fun v => by rw [Pi.zero_apply,map_zero]; positivity⟩

lemma passes_zero : passes F G p δ n e t 0 := by
  induction e generalizing t with
  | atom m =>
    rcases m with d|⟨i,x⟩
    · exact box_zero
    · intro _
      exact (Pencil.vanishing (G i) x _ _).zero_mem
  | const => exact Or.inr rfl
  | shift _ _ ih | scale _ _ _ ih => exact ih
  | inf _ _ ih kh => exact ⟨ih,kh⟩
  | add _ _ ih kh => exact fun _ _ _ => ⟨0,box_zero,0,box_zero,zero_add _,ih,kh⟩

lemma sections_zero : 0 ∈ sections F G p c δ n :=
  ⟨box_zero,fun _ => ⟨box_zero,passes_zero⟩⟩

lemma passes_mono (hd : δ ≤ δ') (ht : t' ≤ t) (h : passes F G p δ n e t a) :
    passes F G p δ' n e t' a := by
  induction e generalizing a t t' with
  | atom m =>
    rcases m with d|⟨i,x⟩
    · intro m
      refine ⟨(h m).1,fun v => ((h m).2 v).trans
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ (by positivity)))⟩
      exact sub_le_sub_left (mul_le_mul_of_nonneg_right (sup_le_sup ht le_rfl) (d.prop.2.le _)) _
    · intro m u hu
      refine le_trans ?_ (h m u hu)
      exact_mod_cast Nat.floor_mono (mul_le_mul_of_nonneg_left ht (by positivity))
  | const => exact Or.imp_left (ht.trans ·) h
  | shift _ _ ih => exact ih (by linarith) h
  | scale _ _ hp ih => exact ih (by gcongr) h
  | inf _ _ ih kh => exact ⟨ih ht h.1,kh ht h.2⟩
  | add _ _ ih kh =>
    intro r s hrs
    obtain ⟨b,hb,c,hc,eq,h₁,h₂⟩ := h r s (by linarith)
    exact ⟨_,hb,_,hc,eq,ih le_rfl h₁,kh le_rfl h₂⟩

lemma sections_mono (hd : δ ≤ δ') :
    sections F G p c δ n ⊆ sections F G p c δ' n :=
  fun _ h => ⟨h.1,fun i => ⟨(h.2 i).1,passes_mono hd le_rfl (h.2 i).2⟩⟩

lemma low (F : FieldOfWork) (G : Bases s) (p : Pole) (δ : ℝ) (e : Expr (Marker s)) :
    ∃ t, ∀ n, ∀ a ∈ box F G p n, passes F G p δ n e t a := by
  induction e with
  | atom m =>
    refine ⟨0,fun n a h => ?_⟩
    rcases m with d|⟨i,x⟩
    · simpa [passes]
    · intro m u _
      simp
  | const c => exact ⟨c,fun _ _ _ => Or.inl le_rfl⟩
  | shift _ c ih =>
    obtain ⟨t,ht⟩ := ih
    refine ⟨t+c,?_⟩
    simpa [passes]
  | scale _ c hc ih =>
    obtain ⟨t,ht⟩ := ih
    refine ⟨t*c,?_⟩
    simpa [passes,hc.ne']
  | inf _ _ ih kh =>
    obtain ⟨v,hv⟩ := ih
    obtain ⟨w,hw⟩ := kh
    exact ⟨min v w,fun _ _ ha => ⟨passes_mono le_rfl (min_le_left ..) (hv _ _ ha),
      passes_mono le_rfl (min_le_right ..) (hw _ _ ha)⟩⟩
  | add _ _ ih kh =>
    obtain ⟨v,hv⟩ := ih
    obtain ⟨w,hw⟩ := kh
    refine ⟨v+w+δ,fun _ _ ha r s hrs => ?_⟩
    rcases le_total r v with h|h
    · exact ⟨_,ha,_,box_zero,add_zero _,passes_mono le_rfl h (hv _ _ ha),passes_zero⟩
    · exact ⟨_,box_zero,_,ha,zero_add _,passes_zero,
        passes_mono le_rfl (by linarith : s ≤ w) (hw _ _ ha)⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC.Tally
