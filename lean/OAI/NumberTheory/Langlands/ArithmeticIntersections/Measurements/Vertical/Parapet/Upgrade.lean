module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Parapet.Read
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Parapet.Excess
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Engine
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.World.Bid
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.LambdaCells
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.World.WorldReflect
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.World.WorldScalar

/-!
# Reducing exact upgrade bounds to constant baseline
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

namespace Parapet

open Assembly Model Filter _root_.MeasureTheory

variable {p : ℕ} [Fact p.Prime] {N L : Type}
variable {Ω : Type} {Ls : Ω → Type} {κ : Casting Ls L} [∀ n, Finite (Ls n)]

variable [Finite L] {D : Stage p N κ} {M : Model D.rawData}
variable {w v : World D} {a : Apt N} {C : Cell Plane} {t s b : ℝ}
variable {x y : M.A w t} {X Y Z : Raw p Ls}
variable {F B : Plane → ℝ}

section

/-- Bid fee over a specific already-known baseline. -/
def Raise (M : Model D.rawData) (C : Cell Plane) (F B : Plane → ℝ) : Prop :=
  IntegrableOn (fun q => (F q - B q)⁺) C (Λ Plane) →
    ∀ ⦃w : World D⦄ {a t} (x : M.A w t), Stock a x C B →
      w.Bid (∫ q in C, (F q - B q)⁺ ∂(Λ Plane)) (fun _ hv => Stock a (M.map hv x) C F)

/-- Can bid exact (profile) fee to acquire a target. -/
def Buy (a : Apt N) (x : M.A w t) (C : Cell Plane) (F : Plane → ℝ) : Prop :=
  w.Bid (fee a x F C) (fun _ hv => Stock a (M.map hv x) C F)

variable [Engine] [Nontrivial N] [Good M]

lemma Raise.glue : Gluable (fun C => Raise M C F B) := by
  intro C _ _ h k l hi w a t x hx
  have sub := Cell.subdivision_cut h
  rw [sub.integral_eq_sum Λ_ac hi,Fintype.sum_bool]
  have e := Cell.cut_le h
  have e' := Cell.cut_le h.neg
  refine (k (hi.mono_set e) x (hx.subset e)).bind fun v hv hv' =>
    (l (hi.mono_set e') _ ((hx.subset e').map hv)).map fun u hu hu' => ?_
  have h₁ := hv'.map hu
  rw [Good.map_trans] at h₁ hu'
  exact Stock.subdiv sub (fun | true, _ => h₁ | false, _ => hu')

omit [Engine] [Nontrivial N] [Good M] in
lemma Raise.congr {F' B' : Plane → ℝ} (h : Raise M C F B)
    (hf : Set.EqOn F F' C) (hb : Set.EqOn B B' C) : Raise M C F' B' := by
  have k : (fun q => (F' q - B' q)⁺) =ᵐ[(Λ Plane).restrict C] (fun q => (F q - B q)⁺) := by
    filter_upwards [ae_restrict_mem C.measurableSet] with q hq
    rw [hf hq,hb hq]
  intro hi w a t x hx
  rw [integral_congr_ae k]
  exact (h (hi.congr k) x ((Stock.eq_iff hb).mpr hx)).map fun _ _ => (Stock.eq_iff hf).mp

lemma buy (hc : ¬C.IsCentral) (hi : IntegrableOn F C (Λ Plane))
    (h : ∀ E ≤ C, ∀ b, Raise M E F (fun _ => b)) (a) (x : M.A w t) : Buy a x C F := by
  intro r hr
  obtain ⟨B,k,hx,hi',hr'⟩ := (approximate hc hi a x).2 r hr
  have ok : Raise M C F B :=
    k Raise.glue fun E he b hb => (h E he b).congr (fun _ _ => rfl) hb.symm
  exact ok hi' x (.of_forall fun q _ => hx q) r hr'

omit [Engine] in
lemma const_int (hc : ¬C.IsCentral) (b : ℝ) : IntegrableOn (fun _ => b) C (Λ Plane) :=
  integrableOn_const (Cell.Λ_lt_top hc).ne

lemma buy_const (hc : ¬C.IsCentral) (b : ℝ) (a) (x : M.A w t) :
    Buy a x C (fun _ => b) := by
  refine buy hc (const_int hc b) (fun E he r => ?_) _ _
  have hne : ¬E.IsCentral := fun k => hc (k.mono he)
  intro _ v a t x hx k hk
  rw [setIntegral_const,smul_eq_mul,mul_comm] at hk
  obtain ⟨u,h,g⟩ := Good.upgrade _ hne (CellCuts.on_proj ..)
    ((Stock.const hne).mp hx) b hk
  rw [Good.map_cuts] at g
  exact ⟨_,h,(Stock.const hne).mpr g⟩

end

/-!
# Vertical upgrade at exact grade

For a live representative X of a projected element.
-/

section

variable [Engine] [Nontrivial N] [Good M]

theorem has_iff_grade (hc : ¬C.IsCentral) (hx : w.Live t X)
    (hk : (M.cuts w t a).On C (M.val w t X)) :
    w.Has (D.full (0,t) X b) ↔ Grade (M.val w t X) b := by
  refine ⟨fun h => (Good.grade_val hx _).mpr h.full.read, fun g => ?_⟩
  refine World.Has.of_small hx.isOpen.legal_full fun ε hε => ?_
  let f (r : ℝ) := max (r-b) 0 * (Λ Plane).real C
  have o : IsOpen {r | f r < ε} := isOpen_lt (by unfold f; fun_prop) continuous_const

  obtain ⟨r,hr,hbr⟩ := mem_closure_iff.mp
    (show b ∈ closure (Set.Ioi b) from by rw [closure_Ioi]; exact le_refl b) _ o (by simpa [f])
  obtain ⟨v,h,hg⟩ := Good.upgrade _ hc hk g r hr
  rw [Good.map_val _ hx] at hg
  have l := hx.extend (BaseLaw.cost_le h)
  exact ⟨_,h,World.Val.full ⟨l,(Good.grade_val l _).mp hg⟩ b hbr⟩

/-- Upgrade cost bound in the statement of measurements:X:spectrum.
This applies whenever we have represented the projected element
(after free extension, which preserves the profile by `level_free`). -/
theorem upgrade (hc : ¬C.IsCentral) (x : M.A w t) (hx : w.Live t X)
    (he : M.val w t X = (M.cuts w t a).proj C x) (b : ℝ) :
    w.Afford (D.full (0,t) X b) (fee a x (fun _ => b) C) := by
  refine World.Afford.of_gt fun r hr => ?_
  obtain ⟨v,h,hg⟩ := buy_const hc b a x r hr
  refine h.afford hx.isOpen.legal_full ?_
  have e : M.val v t X = (M.cuts v t a).proj C (M.map h.le x) := by
    rw [← Good.map_val h.le hx,he,Good.map_cuts]
  refine (has_iff_grade (a := a) (M := M) hc (hx.extend h.le) ?_).mpr ?_
  · rw [e]; exact CellCuts.on_proj ..
  · rw [e]; exact (Stock.const hc).mp hg

end

end Parapet

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
