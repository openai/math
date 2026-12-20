module
public import OAI.NumberTheory.EllipticRank.Gate.Tag.Line
public import OAI.NumberTheory.EllipticRank.Gate.Tag.Room
public import OAI.NumberTheory.EllipticRank.ANG.Paint.Mint

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate

open Gems Apex

open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Flow (Test)
open LEX LEX.Env LEX.Env.Trace
open ANG hiding tap
open Wind hiding Chart
open scoped Classical

open Theater Frame
variable {t : Theater} {r : Shard}

open OAI.NumberTheory.RankCircuits.Spectrum

namespace Theater

/-- Shade fee budget for one dye term. -/
def mist (t : Theater) (r) := t.eps^100000*((t.space r).D/(t.space r).Z)
/-- Shade fee budget per block. -/
def fog (t : Theater) (r) := t.eps^10000*((t.space r).D/(t.space r).Z)

lemma mist_nn (t : Theater) (r) : 0 ≤ t.mist r := by
  unfold mist; rw [t.DZ]; have := t.E_pos r; positivity

lemma mist_le (t : Theater) (r) : t.mist r ≤ t.fog r := by
  unfold mist fog
  rw [t.DZ]
  exact mul_le_mul_of_nonneg_right (by gpay geometry t) (inv_nonneg.mpr (t.E_pos _).le)

lemma page_fee {s} {k : ℝ} (small : k ≤ 2) (eq : t.E s = k*t.E r) :
    Nat.card (t.Page s) * t.fog r ≤ t.eps^16 := by
  rw [fog,t.DZ,Nat.card_prod]
  gpay both t [t.fits.count_slot, small, (eq.trans_le (mul_le_mul_of_nonneg_right small (t.E_pos _).le)), t.W_lower] unfold [Stage.E]

namespace Item

/-- Tags with given schedule. -/
def Marked (A : t.Item) (w m : t.Row → ℝ) (p : Pile t r (t.Pair r)) :=
  ∀ (i : t.RowLabel r) l, Costume t.frame (t.area i l) A.sku (w i.2) (m i.2) p.packet.desk.2
    (t.lineLift r i l ∘ p.packet.signal)

variable {s : Shard} (A : t.Item) (F : t.Frame r)

/-- Shaded register pair. -/
def Manuscript (w m : t.Row → ℝ) (x : t.Ω r → (t.Pair s).Label) :=
  ∀ (i : t.RowLabel s) l, Shaded F.τ F.deck (t.area i l) A.sku
    (m i.2) (Real.exp (w i.2)) (t.fog r) (t.block i l ∘ x)

variable [WAPI]

/-- Mint using shaded relation; keep tags and entropy (less small
fees). Includes change of units by shard factor k. -/
lemma publish (est : Estate t.kit) {k : ℝ} (small : k ≤ 2) (eq : t.E s = k*t.E r)
    {w m : t.Row → ℝ} (fit : ∀ i, w i ≤ (t.N:ℝ)^10)
    {x : t.Ω r → (t.Pair s).Label} (l : F.τ.Live F.deck x)
    (h : A.Manuscript F w m x) :
    ∃ p : Pile t s (t.Pair s),
      A.Marked w m p ∧ k * p.ht ≤ (∑ z ∈ F.τ.roots, z.ht) ∧
      F.τ.H F.deck x ≤ k * p.e + t.eps^16 := by
  obtain ⟨α,d,z,ht,e,inj,h⟩ := mint_shaded' est F.good (l.map (t.pages s)) (fun i => h i.1 i.2)
  let f := fun u => (t.pages s).symm (fun i a => (z u i a : t.R))
  have coat (p) : Costume t.frame _ A.sku _ _ _ _ := ⟨(h p).2.1,(h p).2.2⟩
  have clear (p : t.Page s) (u) : t.lineLift s p.1 p.2 (f u) = z u p := by
    funext a
    change (t.pages s ((t.pages s).symm _) p a).valMinAbs = _
    rw [Equiv.apply_symm_apply]
    exact A.unpack a (((coat p).mono (fit _) le_rfl).fit.1 u a)
  let q : t.Reg s (t.Pair s) := ⟨(t.lab r).bundle d,f,fun u v e =>
    inj (funext fun p => (clear p u).symm.trans (by rw [e,clear]))⟩
  have tone : t.Tone s _ q := by
    intro i l
    obtain ⟨l,a,rfl⟩ := t.line_cover l
    rw [t.line_cell]
    change Hue t.frame d _ (fun u => t.pages s ((t.pages s).symm _) (i,l) a)
    simp only [Equiv.apply_symm_apply]
    exact (h (i,l)).1.by_eq fun _ _ => congrArg (fun z : t.Lane → ℤ => (z a : t.R))
  have kne : k ≠ 0 := by intro n; rw [n,zero_mul] at eq; exact (t.E_pos s).ne' eq
  refine ⟨⟨q,tone⟩,?_,?_,?_⟩
  · intro i l
    have w : t.lineLift s i l ∘ q.signal = _ := funext (clear (i,l))
    rw [w]
    exact coat (i,l)
  · have i : k * t.Ph s q = t.Ph r q := by
      rw [Ph,Ph,Stage.Z,eq,mul_assoc,div_mul_eq_div_div_swap,mul_div_cancel₀ _ kne]
      rfl
    exact i.le.trans ((packet_ht r q).ge.trans ht)
  · have i : t.Pe r q = k * t.Pe s q := by
      rw [Pe,Pe,eq,div_mul_eq_div_div_swap,mul_div_cancel₀ _ kne]
    refine (F.good.H_mono (l.map (t.pages s)) (fun _ _ h => (t.pages s).injective h)).trans
      ((sub_le_iff_le_add.mp e).trans (add_le_add ?_ (page_fee small eq)))
    exact ((packet_rate r q).trans i).le
