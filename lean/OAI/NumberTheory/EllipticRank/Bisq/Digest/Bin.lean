module
public import OAI.NumberTheory.EllipticRank.Oscillator.Clay.Budget
public import OAI.NumberTheory.RankCircuits.Marker.Route

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Bisque
open Igneous NSA Growth ScaleSeq
set_option synthInstance.maxSize 4096

open Igneous.Radio Ramp
open scoped Rack

variable {E : EC.Env}

/-- Exact subgroup of packet recodings. -/
@[internal] def Bin (E : EC.Env) : NSA.Obj := ★[r := rack, j := job E]({p // Rack.Binned (j := j) (r := r) p})

namespace Bin

instance : Nonempty (Bin E) := by standardize; exact ⟨1,Rack.binned_one⟩
instance : HFinite (Bin E) := by standardize; infer_instance

private theorem routes_inj (r : Rack) :
    Function.Injective (fun u : r.Route => (u.g : r.Row → r.Row)) := by
  rintro ⟨u,a⟩ ⟨v,b⟩ h
  have : u = v := Equiv.ext (congrFun h)
  cases this; rfl

private theorem card_std (r : Rack) (j : EC.Job E) :
    Nat.card {p // Rack.Binned (r:=r) (j:=j) p} ≤
    Nat.card ((r.Row → r.Row) × r.Registry j) := by
  let := Finite.of_injective _ (routes_inj r)
  apply le_trans (b:=Nat.card (r.Route × r.Registry j))
  · apply Nat.card_le_card_of_surjective (fun ux =>
      ⟨Rack.advance ux.2 * ux.1.pile j,ux.1,ux.2,rfl⟩)
    rintro ⟨p,u,x,rfl⟩; exact ⟨⟨u,x⟩,rfl⟩
  · rw [Nat.card_prod,Nat.card_prod]
    gcongr
    exact Nat.card_le_card_of_injective _ (routes_inj r)

private theorem size : info (Bin E) ≺ Q 30000 := by
  have h : info (Bin E) ≤ info ((Row ⟶ᵢ Row) ×ᵢ Registry E) := by
    have f : HFinite (Bin E) := inferInstance
    have n : Nonempty (Bin E) := inferInstance
    standardize with f n
    apply Real.log_le_log (by exact_mod_cast Nat.card_pos)
    exact_mod_cast card_std _ _
  have : Nonempty (Row ⟶ᵢ Row) := by standardize; exact ⟨id⟩
  rw [info_prod,info_array] at h
  have : info Row ≤ hcard Row := by
    suffices ∀ n : ℕˢ, hlog n ≤ n from this _
    standardize; intro n
    cases n with
    | zero => simp
    | succ => exact Real.log_le_self (by positivity)
  trop [info_nonneg (Bin E),info_nonneg Row,row_card_bound,info_registry E]

@[internal] def recode (g : Bin E) : HPerm (Packet E) := ★(g.val)

theorem terse (g : Bin E) : Terse (recode g) := by
  have h := terse_info (by brief) (by trop [size (E:=E)]) g
  brief

instance : Testable (Bin E) := info_testable (by trop [size (E:=E)])

theorem reindex {p : HPerm (Packet E)} (b : Binned p) :
    ∃ r : HPerm (Bin E), ∀ g, recode (r g) = recode g * p := by
  standardize with b
  exact ⟨⟨fun g => ⟨_,g.property.mul b⟩, fun g => ⟨_,g.property.mul b.inv⟩,
    fun g => Subtype.ext (mul_inv_cancel_right ..),
    fun g => Subtype.ext (inv_mul_cancel_right ..)⟩,fun _ => rfl⟩

theorem codon_rule (g : Bin E) (w) : codon E (recode g w) = codon E w := by
  standardize
  rcases g with ⟨p,u,x,rfl⟩
  rfl
