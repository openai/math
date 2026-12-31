module

public import OAI.NumberTheory.Langlands.BlochKato.GCC.Sameness.Price
public import OAI.NumberTheory.Langlands.BlochKato.GCC.Sameness.Rates
import OAI.NumberTheory.Langlands.BlochKato.GCC.Sameness.Cycle
import OAI.NumberTheory.Langlands.URep.URepBasic

/-!
# Comparing discrepancy rates

The discrepancy laws via multiplicity one. Endgame uses conjugacy
detection by characters on all tabs.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.GCC.Sameness

variable {Γ : Type} [Group Γ] [TopologicalSpace Γ] {G P : Roof Γ}

def Relative (P : Roof Γ) : Prop :=
  ∀ x y : P, P.π x = P.π y →
    (∀ U : Subgroup Γ, IsOpen (U : Set Γ) → ∀ hx hy (X : URep (P.tab U)),
      X.char ⟨x, hx⟩ = X.char ⟨y, hy⟩) →
    ∃ c : P, P.π c = 1 ∧ y = c*x*c⁻¹

private lemma pin_transfer (D : Frame G P) (rel : Relative P) (f : D.F)
    (h : Transfer (ad (D.L f)) (D.rel f) (fun _ => 1))
    (p : P) (hp : D.r (D.L f) p) :
    ∃ c : P, P.π c = 1 ∧ p = c * D.R f * c⁻¹ := by
  have eq := (D.π_same f).symm.trans (D.pair.π_eq hp)
  let y : P.ker := ⟨p * (D.R f)⁻¹, by simp [eq]⟩
  obtain ⟨k, hk⟩ := D.e.surjective y
  have prod : (D.e k : P) * D.R f = p := by rw [hk]; exact inv_mul_cancel_right ..
  have r : D.rel f 1 k := by simpa [Frame.rel, prod] using hp
  apply rel _ _ eq
  intro U _ a b X
  let v : P.tab U := ⟨_, a⟩
  let j := (kernelIn P U).comp ⟨D.e.toMonoidHom, D.e.continuous⟩
  let Y := pull X j
  let T := X.rep.ρ v
  have twist : Item (ad (D.L f)) Y.rep T := by
    intro g m
    change X.rep.ρ v (X.rep.ρ (j g) m) = X.rep.ρ (j _) (X.rep.ρ v m)
    have eqv : j (ad (D.L f) g) = v*j g*v⁻¹ :=
      Subtype.ext (congrArg (fun x : P.ker => x.val) (D.compatibility f g))
    erw [← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, ← map_mul, eqv,
      inv_mul_cancel_right]
  have read g : tt Y.rep T g = X.char (j g * v) := by
    rw [← X.char_rep, FRep.char, map_mul]
    rfl
  have cmp := h.all Y.rep_UNITARY twist 1 k r
  rwa [read, read, map_one, one_mul, one_mul, show j k * v = ⟨p, b⟩ from Subtype.ext prod] at cmp

private lemma char_act (g : G) (x : UDual G.ker) (k : G.ker) :
    (act g x).char k = x.char (ad g⁻¹ k) := by
  rw [← act_char g x (ad g⁻¹ k), ← ad_mul, mul_inv_cancel, ad_one]

variable {D : Frame G P} {d : D.F → UDual G.ker → Circle}
  (price : ∀ x, Price D x (fun f => d f x))
include price

private lemma compare_once (f : D.F) {χ t : G.ker → ℂ} {c : Circle}
    (q : Packet (ad (D.L f)) χ t) (hs : Scales (D.rel f) t c)
    (y : UDual G.ker) (hy : act (D.L f) y = y) (m : Once y χ) :
    d f y = c := by
  have h : Transfer (ad (D.L f)) (D.rel f) (fun x => (d f x : ℂ)) :=
    fun x => (price x).scales f _ (fun _ => rfl)
  obtain ⟨u, hu, -⟩ := (price y).witness f hy
  exact Subtype.ext (q.once h (D.rel_total _) (ad _).surjective hs y ⟨u, hu⟩ m)

private lemma packet_at (f : D.F) (x : UDual G.ker) (hx : act (D.L f) x = x) :
    ∃ t, Packet (ad (D.L f)) x.char t ∧ Scales (D.rel f) t (d f x) := by
  obtain ⟨u, hu, hs⟩ := (price x).witness f hx
  exact ⟨_, active_packet hu, hs⟩

theorem rates_of_prices [T2Space Γ] (rel : Relative P) : Rates D d where
  cont x := (price x).cont
  mul f b x := (price x).mul f b
  diag y x := (price x).diag y
  right z hz x := (price x).right z hz
  conj f b x hx := by
    have swap : D.L (b*f*b⁻¹) * D.L b = D.L b * D.L f := by simp
    obtain ⟨t, q, s⟩ := packet_at price (b*f*b⁻¹) (act (D.L b) x)
      (by rw [← act_mul, swap, act_mul, hx])
    symm
    refine compare_once price f (q.pull (ad (D.L b)) _
      (fun h => by rw [← ad_mul, ← ad_mul, swap])) ?_ x hx ?_
    · exact fun _ _ e => s _ _ (D.rel_conj f b _ _ e)
    · simpa only [Function.comp_def, act_char] using once_char x
  pair f x y z hx hy hz m := by
    obtain ⟨t, q, s⟩ := packet_at price f x hx
    obtain ⟨t', q', s'⟩ := packet_at price f y hy
    refine compare_once price f (q.tensor q') ?_ z hz m
    intro h k e
    rw [Pi.mul_apply, Pi.mul_apply, Circle.coe_mul, s h k e, s' h k e, mul_mul_mul_comm]
  cycle f x z n hn hx hz m := by
    obtain ⟨t, q, s⟩ := packet_at price (f^n) x (by rwa [map_pow])
    rw [map_pow] at q
    refine compare_once price f (q.cycle (D.L f) n hn) ?_ z hz ?_
    · exact fun _ _ e => s _ _ (D.rel_pow _ _ _ e _)
    · simpa only [char_act] using m
  pin f hf := pin_transfer D rel f (fun x =>
    (price x).scales f 1 (fun hx => by simp [hf x hx]))

end OAI.NumberTheory.Langlands.BlochKato.GCC.Sameness
