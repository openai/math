module
public import OAI.NumberTheory.BSD.RADCOM.C02.Rays.Piece
public import OAI.NumberTheory.BSD.RADCOM.C02.Rays.Cross
public import OAI.NumberTheory.BSD.RADCOM.C02.Compare.Foil

/-!
# Price at one index: an interaction of two pieces
-/

set_option autoImplicit false
@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Rays
open Fan Dusk Witt Filter Set MeasureTheory OAI.NumberTheory.RankCircuits.Momentum
open scoped RealInnerProductSpace

variable {p : Nat.Primes} {G : Type} [AddCommGroup G]

section Flip
open Witt.Rows
variable (l m : Witt.Rows p G)

lemma reverse_shift (t : ℝ) :
    Witt.Rows.shift (l ++ m.shift (-t)) t =
      l.plus t ++ m ++ full p G 0 ++ full p G t := by
  simp [Witt.Rows.shift, full, uniform, plus, Function.comp_def, List.append_assoc]

variable [RowAPI] [Finite G] (hG : Primary p G)
include hG

lemma joint_pos {t} (ht : 0 ≤ t) :
    Witt.Rows.len (l ++ m.shift t) =
      m.len + l.dir m t + weight p G * t := by
  rw [dir, RowAPI.len_shift hG _ ht]
  ring

lemma joint_neg {t} (ht : 0 ≤ t) :
    Witt.Rows.len (l ++ m.shift (-t)) = l.len + m.dir l t := by
  have z : (full p G 0).ker = ⊤ := by
    apply ker_of_nonpos
    intro _ ha; obtain ⟨_,_,rfl⟩ := List.mem_map.mp ha; exact le_rfl
  refine add_right_cancel (b := weight p G * t) ?_
  rw [← RowAPI.len_shift hG _ ht, reverse_shift, ← joint_pos m l hG ht,
    Witt.Rows.len, Witt.Rows.len, Witt.Rows.shift]
  simp only [ker_append, z, inf_top_eq]
  rw [inf_comm (l.plus t).ker, inf_assoc]

end Flip

namespace Piece

variable (l m : Piece p G) (D : TPM.Deck E) (ι : Tilt)

def ticket (a : Base) : Ledger D.S p G :=
  ask D.frm a id (l.raise ι) + cash l.offset

/-- Joint list at the left, displacement v. -/
def bind (v : Base) : Folio p G Base :=
  (l.raise ι) ++ (m.raise ι).shift (arrow (cone p 1 ι) v)

def paired (H : ℝ) (q : Base) :=
  (l.side m).pair (m.side l) H (ang ι q)

namespace Good
variable {l m} {C C' : ℝ}

section
variable [Finite G] [RowAPI] (hG : Primary p G)
include hG

lemma paired_on (l m : Piece p G) {H} (hp : 0 ≤ H) {q} (hq : q ∈ cone p 1 ι)
    (ne : radius ι q ≠ 0) :
    ((l.bind m ι (H • z ι)).eval q).len =
      l.paired m ι H q + weight p G * ⟪H • z ι, q⟫⁺ := by
  simp only [bind, raise, Folio.eval_append, Folio.eval_shift, Folio.eval_pull, arrow,
    indicator_of_mem hq, real_inner_smul_left, ← ang_aux ι ne, ← mul_assoc, paired, Side.pair]
  split
  next hy =>
    have t := mul_nonneg (mul_nonneg hp hy) (abs_nonneg (ang ι q).1)
    rw [posPart_eq_self.mpr t]
    exact joint_pos _ _ hG t
  next hy =>
    have t := mul_nonneg (mul_nonneg hp (neg_nonneg.mpr (le_of_not_ge hy))) (abs_nonneg (ang ι q).1)
    rw [show H * (ang ι q).2 * |(ang ι q).1| = -(H * -(ang ι q).2 * |(ang ι q).1|) by ring,
      posPart_eq_zero.mpr (neg_nonpos.mpr t), mul_zero, add_zero]
    exact joint_neg _ _ hG t

lemma paired_off (k : Good C l) (k' : Good C' m) {H} (hp : 0 ≤ H)
    {q} (hr : radius ι q ∉ dial p) : l.paired m ι H q = 0 := by
  change (ang ι q).1 ∉ dial p at hr
  unfold paired Side.pair
  split
  next hy =>
    rw [k.g_zero hG (mul_nonneg hp hy) hr, add_zero]
    exact k'.ht_zero hr
  next hy =>
    rw [k'.g_zero hG (mul_nonneg hp (neg_nonneg.mpr (le_of_not_ge hy))) hr, add_zero]
    exact k.ht_zero hr

lemma integral_bind [Density] (k : Good C l) (k' : Good C' m) {H} (hp : 0 ≤ H) :
    (∫ q in cone p 1 ι, ((l.bind m ι (H • z ι)).eval q).len ∂Λ Base) + l.offset + m.offset =
      H * logCard G + ((l.side m).excess H + (m.side l).excess H) := by
  have K := k.side hG k'
  have L := k'.side hG k
  have sh := shell p one_pos ι
  have pi : Integrable (l.paired m ι H) (Λ Base) :=
    ((Density.mp ι).integrable_comp (K.pair_meas L H).aestronglyMeasurable).mpr
      (K.pair_int L hp)
  have eq : (fun q => ((l.bind m ι (H • z ι)).eval q).len)
      =ᵐ[(Λ Base).restrict (cone p 1 ι)]
        fun q => l.paired m ι H q + weight p G * ⟪H • z ι, q⟫⁺ := by
    filter_upwards [ae_restrict_mem sh.meas, ae_restrict_of_ae (ae_radius ι 0)] with q hq ne
    exact paired_on ι hG l m hp hq ne
  have all : (∫ q in cone p 1 ι, l.paired m ι H q ∂Λ Base) =
      ∫ q, l.paired m ι H q ∂Λ Base := by
    rw [← integral_indicator sh.meas]
    refine integral_congr_ae ?_
    filter_upwards [ae_radius ι 1] with q ne
    by_cases hq : q ∈ cone p 1 ι
    · exact indicator_of_mem hq _
    · rw [indicator_of_notMem hq]
      exact (k.paired_off ι hG k' hp (fun h => hq (dial_mem_cone h ne))).symm
  have scalar : weight p G * (Real.log p.val * ‖H • z ι‖) = H * logCard G := by
    rw [weight, norm_smul, norm_z, mul_one, Real.norm_of_nonneg hp, ← mul_assoc,
      div_mul_cancel₀ _ (OAI.NumberTheory.RankCircuits.W.log_pos p).ne', mul_comm]
    rfl
  have ti : IntegrableOn (fun q => ⟪H • z ι, q⟫⁺) (cone p 1 ι) (Λ Base) := (sh.inner_int _).pos_part
  rw [integral_congr_ae eq,
    integral_add pi.integrableOn (ti.const_mul _),
    integral_const_mul, sh.inner_pos, scalar, all, ← K.integral_ang L hp ι]
  change (_ + _ + _ + _) = H * logCard G + ((∫ q, l.paired m ι H q ∂Λ Base) + l.offset + m.offset)
  abel

end

variable [Density]

lemma ok_plus (k : Good C l) (v : Base) :
    ((l.raise ι).plus (arrow (cone p 1 ι) v)).OK := by
  intro _ hx
  obtain ⟨_,hz,rfl⟩ := List.mem_map.mp hx
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hz
  exact Licit.of_int (((k r hr).radial.int_up ι).add ((shell p one_pos ι).arrow_int v))

lemma ok_bind (k : Good C l) (k' : Good C' m) (v : Base) : (l.bind m ι v).OK := by
  rw [bind, Folio.shift, Folio.OK_append, Folio.OK_append]
  exact ⟨k.ok _, k'.ok_plus _ _, .full ((shell p one_pos ι).arrow_ok _)⟩

lemma on_bind (k : Good C l) (k' : Good C' m) (v : Base) :
    (l.bind m ι v).On (cone p 1 ι) := by
  rw [bind, Folio.shift, Folio.On_append, Folio.On_append]
  refine ⟨k.onCone _, ?_, .full (.arrow ..)⟩
  intro _ hx
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hx
  filter_upwards [k'.onCone ι z hz, Within.arrow (cone p 1 ι) v] with q h g e
  exact add_nonpos (h e) (g e)

variable [Finite G] (hG : Primary p G)
include hG

variable [Dusk.DigitAPI] [AskCopyAPI]

lemma ask_bind (l : Piece p G) (k' : Good C' m) (x y : Base) :
    ask D.frm x id (l.raise ι) + ask D.frm y id (m.raise ι) =
      ask D.frm x id (l.bind m ι (y-x)) := by
  rw [bind, ask_append, ← ask_shift _ hG (shell p one_pos ι) _ _ _
    (k'.ok _) (k'.onCone _) (k'.ok_plus _ _), ← add_assoc,
    (free_iff.mpr (stamp_le_ask ..)).eq]

lemma cost_ticket [RowAPI] [AskCostAPI] (d : Day D.S p)
    (k : Good C l) (k' : Good C' m) {H} (hp : 0 ≤ H) :
    cost d (l.ticket D ι (-H • z ι) + m.ticket D ι 0) =
      ↑(H * logCard G + ((l.side m).excess H + (m.side l).excess H)) := by
  rw [ticket, ticket, add_add_add_comm, ← add_assoc,
    k'.ask_bind D ι hG l, cost_cash, cost_cash,
    cost_ask _ _ hG (shell p one_pos ι) _
      (k.ok_bind ι k' _) (k.on_bind ι k' _),
    ← EReal.coe_add, ← EReal.coe_add]
  rw [show (0:Base) - -H • z ι = H • z ι by simp, k.integral_bind ι hG k' hp]

end Good
end Piece
end OAI.NumberTheory.BSD.RADCOM.Rays
