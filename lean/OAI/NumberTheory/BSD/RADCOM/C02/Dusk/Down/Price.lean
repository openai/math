module
public import OAI.NumberTheory.BSD.RADCOM.C02.Dusk.Pay
import OAI.NumberTheory.BSD.RADCOM.C02.Dusk.Down.Saturate
import OAI.NumberTheory.BSD.RADCOM.C02.Witt.Length

/-!
# Cost of finite row-list demands

Upper bound by payment oracle. Lower bound by saturation (see `Saturate`);
copy to the far stamps by the same payment oracle.
-/

set_option autoImplicit false
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Dusk.Down

open Filter MeasureTheory OAI.NumberTheory.RankCircuits Spectrum Momentum Topology
open scoped RealInnerProductSpace

open Witt

variable {p : Nat.Primes} {D : Type} [AddCommGroup D]
variable [RowAPI]

lemma sat_dom (l k : Rows p D) :
    |k.len - (Rows.len (l ++ k) - l.len)| ≤ l.len := by
  have h := RowAPI.len_append l k
  have le : l.ker ≤ l.ker ⊔ k.ker := le_sup_left
  rw [show k.len - (Rows.len (l ++ k) - l.len) = colength (l.ker ⊔ k.ker) by linarith]
  have s := RowAPI.mk_sized l
  rw [abs_of_nonneg (s.up le).colength_nonneg]
  exact s.colength_le le

variable [Finite D] (hd : Primary p D)
include hd in
lemma sat_tail (l : Rows p D) :
    ∃ R, ∀ a : ℝ, R ≤ a →
      Rows.len (l ++ Rows.full p D a) = (Rows.full p D a).len := by
  obtain ⟨R,hR⟩ := ((List.finite_toSet l).image Prod.snd).bddAbove
  refine ⟨R, fun a ha => ?_⟩
  rw [Rows.len, Rows.ker_append, inf_eq_right.mpr (RowAPI.ker_full_le hd _ _
    (fun _ hr => (hR ⟨_,hr,rfl⟩).trans ha))]
  rfl

variable {S : Scene} (F : Frame S) (d : Day S p) {Ω : Set F.M}
  (sh : Shell p Ω) (x : F.M) {l : Folio p D F.M}
  (ok : l.OK) (w : l.On Ω)

section
variable [PayAPI]
include ok w

lemma purchase {k : Folio p D F.M} (ik : k.OK) (wk : k.On Ω) :
    ask F x id k ≤ ask F x id l +
      cash (∫ u in Ω, ((l ++ k).eval u).len - (l.eval u).len ∂Λ _) := by
  rw [setIntegral_eq_integral_of_ae_compl_eq_zero]
  · simp only [Folio.eval_append]
    exact (le_add_of_nonneg_left (token_nn _)).trans (PayAPI.pay F x id ok ik)
  · have a := (Folio.On_append ..).mpr ⟨w,wk⟩
    filter_upwards [a.len_ae, w.len_ae] with u hu hu' h
    rw [hu h, hu' h, sub_self]

lemma upperAsk :
    cost d (ask F x id l) ≤ ↑(∫ u in Ω, (l.eval u).len ∂Λ _) := by
  simpa only [ask_nil, List.nil_append, Folio.eval_nil, RowAPI.len_nil,
    sub_zero, cost_cash, cost_stamp_id, zero_add] using cost_mono d
    (purchase F x Folio.OK_nil Folio.On_nil ok w)
end

variable [PayAPI] [AskCopyAPI]
include hd sh

lemma buyHalf (y : F.M) {h} (i : Licit h) (b : ∀ u, arrow Ω (y-x) u ≤ h u) :
    stamp S p (F.site y) (@id D) ≤ ask F x id (Folio.full p D h) := by
  refine le_trans (le_add_of_nonneg_left (token_nn (stamp S p (F.site x) id))) ?_
  rw [askCopy F hd sh]
  refine ask_weaken F x id (.full i) (.full (sh.arrow_ok _)) ?_
  filter_upwards with u
  rw [Folio.eval_full, Folio.eval_full]
  refine RowAPI.ker_full_le hd _ _ ?_
  intro r hr
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hr
  exact b _

include ok w

lemma lowerAsk :
    ↑(∫ u in Ω, (l.eval u).len ∂Λ _) ≤ cost d (ask F x id l) := by
  let h (v u) := max (arrow Ω v u) (arrow Ω (-v) u)
  let k v := Folio.full p D (h v)
  have i (v) : Licit (h v) := (sh.arrow_ok _).max (sh.arrow_ok _)
  have same (v u) (hu : u ∈ Ω) : (k v).eval u = Rows.full p D |⟪v,u⟫| := by
    simp only [k, Folio.eval_full, h, arrow, Set.indicator_of_mem hu, inner_neg_left, abs_eq_max_neg]
  refine saturate F d sh x _ _ (weight p D) rfl
    (fun v u => ((l ++ k v).eval u).len - (l.eval u).len) ?_ ?_
    (fun u => (l.eval u).len) ok.len_integrable.integrableOn ?_ ?_
  · intro v
    have j := (Folio.OK_append l (k v)).mpr ⟨ok,.full (i v)⟩
    exact (j.len_integrable.sub ok.len_integrable).integrableOn
  · intro v
    have hOn : Within Ω (h v) := by
      filter_upwards [Within.arrow Ω v,Within.arrow Ω (-v)] with u a b e
      exact max_le (a e) (b e)
    refine le_trans (add_le_token (buyHalf hd F sh x _ (i v) ?_)
      (buyHalf hd F sh x _ (i v) ?_)) (purchase F x ok w (.full (i v)) (.full hOn))
    · intro u
      rw [add_sub_cancel_left]
      exact le_max_left ..
    · intro u
      rw [sub_eq_add_neg x, add_sub_cancel_left]
      exact le_max_right ..
  · intro v u hu
    simpa only [Folio.eval_append, same v u hu, RowAPI.len_full hd,
      max_eq_left (abs_nonneg ⟪v,u⟫)] using sat_dom (l.eval u) ((k v).eval u)
  · intro u hu
    obtain ⟨R,hR⟩ := sat_tail hd (l.eval u)
    refine ⟨R, fun v hv => ?_⟩
    rw [Folio.eval_append, same v u hu, hR _ hv, RowAPI.len_full hd, max_eq_left (abs_nonneg ⟪v,u⟫)]
    abel

omit hd sh ok w in
public theorem askCostService : AskCostAPI where
  cost_ask F _ d _ _ _ hd _ sh x _ ok w :=
    le_antisymm (upperAsk F d x ok w) (lowerAsk hd F d sh x ok w)

end OAI.NumberTheory.BSD.RADCOM.Dusk.Down
