module

public import OAI.NumberTheory.BSD.RADCOM.C04.Recovery.LocalFree
public import OAI.NumberTheory.BSD.RADCOM.C04.Fan.Defs
import OAI.NumberTheory.BSD.RADCOM.C04.Fan.Rank
import OAI.NumberTheory.BSD.RADCOM.EC.Local.Height
import OAI.NumberTheory.BSD.RADCOM.EC.Local.Frob
import OAI.NumberTheory.BSD.RADCOM.C03.Quotient.Spec

/-!
# Fans

Generic independence follows local independence, choosing a place
where distinct labels have contact zero. This gives fans on any
injective list of labels, and locally for any separated list.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C04.Recovery.Deck
open Sheet Sheet.Arr OAI.NumberTheory.HeckeWeil.AR Filter FA

variable {W : Coh} {E : Curve} {D : Deck W E} {Ps : GoodSet}
  {v : QRow ℕ} {P : E.Point KB} {B : Box}
  {C a β γ t u : ℝ}
  {p : Nat.Primes} {z d : ℝ}
variable [W.Zonal]

omit [W.Zonal] in
private lemma rankOn {S : Sheet} {q : S.Charge} {X}
    (h : q.Strict X) : IsStrictOn ⊥ X q where
  le := bot_le
  strict := (show StrictMonoOn q (Set.Iic X) from h).mono Set.Icc_subset_Iic_self
  mono := ((show StrictMonoOn q (Set.Iic X) from h).mono Set.Icc_subset_Iic_self).monotoneOn
  val _ _ := q.val _ _

attribute [local wt_fwd] Table.Thread.toStable Ordinary.rf

namespace Ordinary
variable (h : D.Ordinary Ps C v a) (hp : p ∈ Ps) (hz : 0 ≤ z)
include h hz

variable {ι : Type} {L : ι → E.Point KB}

include hp in
lemma tint_fan (lab : ∀ i, L i ∈ E.labels)
    (sep : Pairwise (fun i j => Separate E p (L i) (L j))) (B : Box) (w : ℝ) :
    IsFan ⊥ (D.window p z B w).full a (fun i r => D.tint Ps v p z (L i) r B w) := by
  apply (rankOn (D.strict_window p hz B w)).fan h.pos
    (fun i d => ⟨bot_le, h.tint_le hz (lab i) d B w⟩)
    (fun i _ _ le => h.tint_anti hz (lab i) le B w)
  · intro i t ht
    rw [W.charge.zero, sub_zero, h.charge_window hz]
    simpa only [Sheet.Charge.codim, Sheet.Charge.obj, h.charge_window hz,
      clip01_eq (div_nonneg ht.1 h.pos.le) ((div_le_one h.pos).mpr ht.2)]
      using (h.tint_codim hz p (lab i) t B w).le
  · intro s r nonneg total
    apply le_of_eq
    exact h.tint_vanish hp hz (r := fun i : s => r i)
      (fun i : s => lab i)
      (fun _ _ ne => sep (ne ∘ Subtype.ext))
      (fun i => nonneg _ i.property) ((Finset.sum_attach s r).trans total)
      B w (fmeet_le_self ..) (fun i => fmeet_le _ _ i.property)

include hp in
lemma tint_translates (good : E.Good p) (hP : P ∈ E.labels) (B : Box) (w : ℝ) :
    IsFan ⊥ (D.window p z B w).full a
      (fun (g : E.dyadic) r => D.tint Ps v p z (P + g.val) r B w) := by
  apply h.tint_fan hp hz (fun g => E.labels.add_mem hP (E.dyadic_labels g.property))
  intro g g' ne
  refine ⟨fun e => ne (Subtype.ext (add_left_cancel e)), fun v => E.contact_dyadic good v ?_⟩
  rw [add_sub_add_left_eq_sub]
  exact E.dyadic.sub_mem g.property g'.property

omit hz

lemma petal_vanish [Fintype ι] (lab : ∀ i, L i ∈ E.labels) (inj : Function.Injective L)
    {r : ι → ℝ} (nonneg : ∀ i, 0 ≤ r i) (total : ∑ i, r i = a)
    (B : Box) (w : ℝ) {U} (reg : W.Reg (D.fam.S B w) U)
    (le : ∀ i, U ≤ D.petal Ps v (L i) (r i) B w) : U = ⊥ := by
  have ev : ∀ᶠ p in cofinite, ∀ i j, ∀ v : Abs (some p),
      E.contact v (L i - L j) = 0 :=
    eventually_all.mpr fun i => eventually_all.mpr fun j =>
      (Function.Injective.tendsto_cofinite (fun _ _ => Option.some.inj)).eventually
        (E.contact_cofinite (L i - L j))
  obtain ⟨p,hp,hc⟩ := (Ps.eventually_mem.and ev).exists
  have d := reg.dom (W.place p)
  have e := h.tint_vanish hp zero_le_one lab
    (fun _ _ ne => ⟨inj.ne ne, hc _ _⟩) nonneg total B w
    (d.spec_le zero_le_one) (fun i =>
      d.mono zero_le_one ((h.petal_reg (lab i) _ B w).dom _) (le i))
  have l := d.charge_spec zero_le_one
  rw [e, W.charge.zero, W.place_weight, one_mul, one_mul] at l
  exact (eq_of_len bot_le (Cut.len_bot.trans l).ge).symm

lemma petal_fan (lab : ∀ i, L i ∈ E.labels) (inj : Function.Injective L) (B : Box) (w : ℝ) :
    IsFan ⊥ (D.slot B w).full a (fun i r => D.petal Ps v (L i) r B w) := by
  apply (IsStrictOn.ofLen bot_le).fan h.pos (fun _ _ => ⟨bot_le, petal_le⟩)
    (fun i _ _ le => h.petal_anti (lab i) le B w)
  · intro i t ht
    rw [Cut.len_bot, sub_zero]
    apply le_of_eq
    change (D.slot B w).codim _ = _
    rw [h.petal_codim (lab i), h.len_slot,
      clip01_eq (div_nonneg ht.1 h.pos.le) ((div_le_one h.pos).mpr ht.2)]
  · intro s r nonneg total
    apply le_of_eq
    refine h.petal_vanish (r := fun i : s => r i) (fun i : s => lab i)
      (inj.comp Subtype.val_injective)
      (fun i => nonneg _ i.property) ((Finset.sum_attach s r).trans total)
      B w ?_ (fun i => fmeet_le _ _ i.property)
    exact fmeet_mem (fun _ _ => Coh.Reg.inf) (h.rf.bundle_S ..).reg_full
      (fun i _ => h.petal_reg (lab i) _ B w)

lemma triple {Q R} (hP : P ∈ E.labels) (hQ : Q ∈ E.labels) (hR : R ∈ E.labels)
    (pq : P ≠ Q) (pr : P ≠ R) (qr : Q ≠ R)
    {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (total : x+y+z = a)
    (B : Box) (w : ℝ) :
    D.petal Ps v P x B w ⊓ D.petal Ps v Q y B w ⊓ D.petal Ps v R z B w = ⊥ := by
  refine h.petal_vanish (L := ![P,Q,R]) ?_ ?_ (r := ![x,y,z]) ?_ ?_ B w
    (((h.petal_reg hP ..).inf (h.petal_reg hQ ..)).inf (h.petal_reg hR ..)) ?_
  · intro i
    fin_cases i <;> simpa
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [pq, pr, qr, pq.symm, pr.symm, qr.symm]
  · intro i
    fin_cases i <;> simpa
  · simpa [Fin.sum_univ_succ, ← add_assoc]
  · rintro i
    fin_cases i
    · exact inf_le_left.trans inf_le_left
    · exact inf_le_left.trans inf_le_right
    · exact inf_le_right

lemma petal_stable_other [Infinite ι]
    {v' : QRow ℕ} {b : ℝ} (h' : D.Ordinary Ps C v' b) (pair : D.Paired v v' a b)
    (lab : ∀ i, L i ∈ E.labels) (inj : Function.Injective L)
    (hP : P ∈ E.labels) (d : ℝ) (B : Box) (w : ℝ) :
    FanStable ⊥ (D.slot B w).full a (fun i r => D.petal Ps v (L i) r B w)
      (D.petal Ps v' P d B w) := by
  rw [← petal_max D Ps v' P d]
  refine (h.petal_fan lab inj B w).stable_of_sup (IsStrictOn.ofLen bot_le)
    ⟨bot_le,petal_le⟩ ?_
  intro i t ht
  rw [sup_comm (D.petal ..)]
  change (D.slot B w).codim _ * _ ≤ (D.slot B w).codim _
  refine le_trans ?_ (pair.petal_lower h h' (lab i) hP ht.1 (le_max_right d 0) B w)
  rw [h'.petal_codim hP, clip01_eq (div_nonneg ht.1 h.pos.le)
    ((div_le_one h.pos).mpr ht.2), mul_right_comm]

end Ordinary
end OAI.NumberTheory.BSD.RADCOM.C04.Recovery.Deck
