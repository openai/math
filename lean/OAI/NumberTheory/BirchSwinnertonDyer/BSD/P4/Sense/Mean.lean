module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Chroma



public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense

open P2 P3 Patch SharedCat _root_.CategoryTheory CategoryTheory
open scoped SharedCat.Cut
variable {R : Realization} [R.World] {p : Nat.Primes}
variable {I : Type} [Fintype I] [LinearOrder I] (S : Sense R p I)

open LegTwist

variable (K : Palette p)

namespace Palette

variable (x : Wrd I) (D : STw p I) (g : SBase p I → ℝ)

omit [Fintype I] in
lemma bill_apply : K.bill x g D = Fintype.card x.ι * g (K.twist x D) := rfl

omit [Fintype I] in
lemma graph : (K.twist x D).graph = D.twist.graph := by
  simp [twist, fold_apply, legRect_apply, Twist.graph]

lemma matrix (h : Fintype.card x.ι ≠ 0) :
    (K.twist x D).rrMatrix = meanMatrix x D := by
  ext i j
  by_cases e : i = j
  · subst j
    simp [meanMatrix, twist, fold_apply, legRect_apply, WW.bias, K.mass_ink x h]
    abel
  · simp [meanMatrix, e, Twist.rrMatrix_off _ e, twist, fold_apply, legRect_apply]

omit [Fintype I] in
lemma one :
    K.bill (1 : Wrd I) g = fun D => g (fold p D) := by
  funext D
  simp [bill_apply, show Fintype.card (1 : Wrd I).ι = 1 from Fintype.card_unit, twist]

lemma alike (y) (e : S.Alike x y) : K.bill x = K.bill y := by
  ext g' D'
  rw [bill_apply, bill_apply, e.card, twist, e.ink]
  rfl

omit [Fintype I]
lemma shape (s : Shape) :
    K.bill (WW.base s*x) g = ∑ _ : s, K.bill x g := by
  funext D'
  simp [Finset.sum_apply, bill_apply, show Fintype.card (WW.base s*x).ι = _
    from Fintype.card_prod s x.ι, twist, mul_assoc]

lemma ins (a : Letter) (i : I) (c : ℝ) :
    K.bill (Wrd.ins a i c*x) g D =
      Fintype.card a.ι * K.bill x g (D + unary i (Tint.pole (K.mean a c))) := by
  rw [bill_apply, bill_apply, show Fintype.card (Wrd.ins a i c*x).ι = _
    from Fintype.card_prod a.ι x.ι, Nat.cast_mul, mul_assoc]
  congr 3
  rw [twist, twist, map_add, ink_mul, ink_ins]
  have e (q) : fold p (unary i q) = Twist.unary i q := fold_plain _
  rw [e]
  have e' (q : RefinedPole p) :
      Twist.rectangle (Pi.single i q) = (Twist.unary i q : SBase p I) := by
    apply Twist.ext
    · funext j; by_cases h : j = i <;> simp [h]
    · simp
  rw [Twist.rectangle_add, e', add_assoc]

lemma slot (ps) :
    diff ps (K.bill x g) D =
      Fintype.card x.ι * diff (ps.map (TMap.ofHom (fold p)).cut) g (K.twist x D) := by
  have h : K.bill x g = Fintype.card x.ι • fun D =>
      g (fold p D + Twist.rectangle (K.ink x)) := by
    funext D
    rw [bill_apply, Pi.smul_apply, nsmul_eq_mul]
    rfl
  rw [h, map_nsmul, Pi.smul_apply, nsmul_eq_mul]
  congr 1
  exact (diff_pull (TMap.ofHom (fold p)) (fun d => g (d+Twist.rectangle (K.ink x))) ps D).trans
    (diff_translate ..)

end Palette

variable (L : LocalLen (Obj S.P))

lemma credit_slice (E : Lens S.P) (x) (f) :
    Credit L (E.view (S.X x)) f ↔ ∀ l,
      Credit L (E.view (S.slice x l)) (fun d => f ⟨d,l⟩) :=
  ⟨fun h l => ⟨fun d => h.ok ⟨d,l⟩, fun d => h.eqn ⟨d,l⟩⟩, fun h =>
    ⟨fun d => (h d.leg).ok d.twist, fun d => (h d.leg).eqn d.twist⟩⟩


variable [L.ok.IsClosedUnderExtensions]

theorem account_step (x) (E : Lens S.P) (he : p.val • 𝟙 E = 0) (hu : L.ok (E.pre.obj S.till)) :
    S.Account L K E x := by
  induction x using S.induction with
  | one =>
    have hg := Credit.initial (S.priced_mat L E hu).works
    refine ⟨_, hg, ?_⟩
    rw [K.one]
    exact (S.credit_slice ..).mpr fun l =>
      (hg.translate (legRect p l)).iso (S.leg_iso he l).some.symm
  | iso e ih =>
    obtain ⟨g,hg,h⟩ := ih
    refine ⟨g, hg, ?_⟩
    rw [← K.alike _ _ _ e]
    exact (S.credit_slice ..).mpr fun l =>
      ((S.credit_slice ..).mp h l).iso ((Sh.push E.pre).mapIso (e.slice l).some)
  | shape q x ih =>
    obtain ⟨g,hg,h⟩ := ih
    refine ⟨g,hg,?_⟩
    rw [K.shape]
    refine (S.credit_slice ..).mpr (fun l => ?_)
    have hx := (S.credit_slice ..).mp h l
    have hy := Credit.layers (fun _ => hx.translate 0) (S.shape_layers x q l E)
    convert hy using 1
    funext d
    simp only [Finset.sum_apply,add_zero]
  | ins a i c x ih =>
    obtain ⟨g,hg,h⟩ := ih
    refine ⟨g,hg,(S.credit_slice ..).mpr fun l => ?_⟩
    have hx := (S.credit_slice ..).mp h l
    have hy := Credit.layers
      (fun t => hx.translate (Twist.unary i (Tint.pole (K.tint a c t))))
      (S.tint_layers x K he a i c l)
    convert hy using 1
    funext d
    rw [Finset.sum_apply, K.ins, ← h.average]
    refine Finset.sum_congr rfl (fun t _ => congrArg (K.bill x g) ?_)
    apply LegTwist.ext
    · rfl
    · simp

theorem account (E : Lens S.P) (hu : L.ok (E.pre.obj S.till)) (x) :
    S.Account L K E x :=
  S.account_induction L K x (S.account_step K L x) E hu

theorem mean_formula (E : Lens S.P) (hu : L.ok (E.pre.obj S.till)) (x : Wrd I)
    (ps : List (Cut (STw p I))) (D) :
    (L.slotStat (RΓ (E.view (S.X x)))).euler ps D =
      Fintype.card x.ι * (L.slotStat (RΓ (E.view S.mat))).euler
        (ps.map (TMap.ofHom (fold p)).cut) (K.twist x D) := by
  obtain ⟨_, hg,h⟩ := S.account K L E hu x
  rw [h.slot, hg.slot, K.slot]

theorem quote_all (hu : L.ok S.till) {d : ℝ} (he : L.len S.till = d) (x) :
    S.Quoted L d x := by
  obtain ⟨K⟩ : Nonempty (Palette p) := inferInstance
  let E := Lens.clear S.P
  obtain ⟨_, -,h⟩ := S.account K L E hu x
  refine ⟨h.works,h.les, ?_⟩
  intro ps s c hp D hd
  refine (S.mean_formula K L E hu x ps D).trans ?_
  by_cases hz : Fintype.card x.ι = 0
  · simp [hz]
  have e : ((K.twist x D).graph.induce s).IsAcyclic := by rwa [K.graph]
  rw [(agrees_fold (S.priced_mat L E hu).agrees hp).rr_acyclic e, Twist.rrDet_principal,
    K.matrix x D hz]
  subst d
  rw [← mul_assoc, ← mul_assoc, mul_comm (_ : ℝ) (S.rate L E)]
  rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense
