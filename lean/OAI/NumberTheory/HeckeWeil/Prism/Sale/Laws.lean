module

public import OAI.NumberTheory.HeckeWeil.Prism.Sale.Mount
public import OAI.NumberTheory.HeckeWeil.T.WidthAPI
import OAI.NumberTheory.HeckeWeil.T.Basic.Norm

public section

namespace OAI.NumberTheory.HeckeWeil.Prism.SaleProof

open T

variable {K : Type} [Field K] {T : Tariff K} [Quiet T] [Price.ScoreRules] (P : Price Site T)

attribute [local instance] Quiet.full

lemma score_mul (F G : Feat K) [Finite F.X] [Finite G.X] :
    (F * G).score P = F.score P + G.score P :=
  P.score_tmul F.sep F.hs G.sep G.hs F.val G.val

lemma sale_mul (F G : Feat K) : sale P (F * G) = sale P F + sale P G := by
  apply le_antisymm
  · apply iSup_le; intro u
    obtain ⟨s, hs⟩ := F.exists_box (Set.finite_range (fun x : u.val => x.1.1))
    obtain ⟨t, ht⟩ := G.exists_box (Set.finite_range (fun x : u.val => x.1.2))
    refine le_trans ?_ (add_le_add (score_fin_le P F s) (score_fin_le P G t))
    rw [← costEmb_add, ← score_mul]
    refine costEmb_mono (score_mounted P (f := fun x =>
      (⟨_, hs ⟨x, rfl⟩⟩, ⟨_, ht ⟨x, rfl⟩⟩)) ?_)
    exact ⟨fun _ _ _ => Iff.rfl, fun y _ h =>
      ⟨⟨(y.1.1, y.2.1), u.2 _ fun a => let ⟨x, e⟩ := h a; ⟨_, x.2, e⟩⟩, rfl⟩,
      fun _ => rfl, fun _ _ => rfl⟩
  · rw [sale_eq P F, iSup_add_ereal]
    refine iSup_le fun s => ?_
    rw [add_comm, sale_eq P G, iSup_add_ereal]
    refine iSup_le fun t => ?_
    rw [add_comm, ← costEmb_add, ← score_mul]
    refine lift_mounted P (f := fun x => (x.1.1, x.2.1)) ?_
    exact ⟨fun _ _ _ => Iff.rfl, fun y _ h => ⟨(
      ⟨y.1, s.2 _ fun a => let ⟨x, e⟩ := h a; ⟨_, x.1.2, e.1⟩⟩,
      ⟨y.2, t.2 _ fun a => let ⟨x, e⟩ := h a; ⟨_, x.2.2, e.2⟩⟩), rfl⟩,
      fun _ => rfl, fun _ _ => rfl⟩

-- Internal version; API version in Sale.Soft.
private lemma sale_congr {F G : Feat K} (f : F.X → G.X) (surj : Function.Surjective f)
    (rel : ∀ a i j, F.v.rel a i j ↔ G.v.rel a (f i) (f j))
    (s : ∀ i, F.s i = G.s (f i)) (val : ∀ i, F.val i = G.val (f i)) :
    sale P F = sale P G :=
  sale_match P id f ⟨rel, fun x _ => ⟨x, rfl⟩, fun x _ => surj x, val, fun i _ => s i⟩

lemma sale_prod {I : Type} [i : Fintype I] (F : I → Feat K) :
    sale P (Feature.prod F) = ∑ i, sale P (F i) := by
  revert F
  refine @Fintype.induction_empty_option
    (fun J [Fintype J] => ∀ F : J → Feat K, sale P (Feature.prod F) = ∑ j, sale P (F j))
    ?_ ?_ ?_ I i
  · intro α β _ e h F
    let := Fintype.ofEquiv β e.symm
    rw [← e.sum_comp, ← h (fun i => F (e i))]
    refine sale_congr P (fun x i => x (e i))
      ((e.symm.piCongrLeft' fun j => (F j).X).surjective) ?_ ?_ ?_
    · intro a x y
      exact e.symm.forall_congr_left
    · exact fun x => (e.sum_comp (fun i => (F i).s (x i))).symm
    · exact fun x => (e.prod_comp (fun i => (F i).val (x i))).symm
  · intro F
    rw [Fintype.sum_empty]
    rw [← sale_one P]
    refine sale_congr P (fun _ => ()) (fun _ => ⟨fun i => PEmpty.elim i, rfl⟩)
      (fun _ _ _ => ⟨fun _ => trivial, fun _ i => PEmpty.elim i⟩) ?_ ?_
    · intro i; exact Fintype.sum_empty (fun a => (F a).s (i a))
    · intro i; exact Fintype.prod_empty (fun a => (F a).val (i a))
  · intro α _ h F
    rw [Fintype.sum_option, ← h (fun i => F (some i)), ← sale_mul]
    refine sale_congr P (fun x => (x none, fun i => x (some i)))
      Equiv.piOptionEquivProd.surjective (fun _ _ _ => Option.forall) ?_ ?_
    · exact fun i => Fintype.sum_option (fun a => (F a).s (i a))
    · exact fun i => Fintype.prod_option (fun a => (F a).val (i a))

lemma sale_sum_le [WidthRules] {F : Feat K} {I : Type} [Fintype I] {u : Finset Site}
    (hu : u.Nonempty) (supp : F.v.supp ⊆ (u : Set Site)) (a : I → F.X → K) :
    sale P (F.set (∑ i, a i)) ≤
      (⨆ i, sale P (F.set (a i))) + (width u * Real.log (Nat.card I) : ℝ) := by
  cases isEmpty_or_nonempty I
  · have h := (sale_bot P (F.set (∑ i, a i))).mpr (Fintype.sum_empty _)
    rw [h]
    exact bot_le
  rw [Nat.card_eq_fintype_card]
  refine iSup_le fun t => ?_
  let A := F.fin t
  let c := fun i => ((F.set (a i)).fin t).score P
  obtain ⟨i, hi⟩ := Finite.exists_max c
  have h : ((F.set (∑ i, a i)).fin t).score P ≤ OAI.NumberTheory.ExtendedRiemannHypothesis.soft (width u) c := by
    have g := P.score_sum_le A.sep A.hs hu (by rintro _ ⟨x, y, e⟩; exact supp ⟨x.1, y.1, e⟩)
      (fun i x => a i x.1)
    rw [T.c_nonarch Quiet.ultra, mul_zero, zero_mul, WithBot.coe_zero, add_zero, add_zero] at g
    have e : (∑ i, fun x : A.X => a i x.1) = fun x => (∑ i, a i) x.1 := by ext; simp
    rwa [e] at g
  refine (costEmb_mono (h.trans (OAI.NumberTheory.ExtendedRiemannHypothesis.soft_le_add_log_card (width_nonneg _) hi))).trans ?_
  rw [costEmb_add, costEmb_coe]
  exact add_le_add_left ((score_fin_le P (F.set (a i)) t).trans
    (le_iSup (fun j => sale P (F.set (a j))) i)) _

lemma delta_lower (F : Feat K) (x : F.X) (hne : F.val x ≠ 0) :
    ((F.s x - shade T (F.val x) : ℝ) : EReal) ≤ sale P F := by
  let G := F.comap (fun _ : Unit => x) (by exact fun _ _ _ => rfl)
  have h : Mounted G F (fun _ => x) := by
    refine ⟨fun _ _ _ => Iff.rfl, fun y _ h => ⟨(), ?_⟩, fun _ => rfl, fun _ _ => rfl⟩
    exact (F.sep fun a => (h a).choose_spec).symm
  refine le_trans ?_ (lift_mounted P h)
  rw [Feature.score, P.score_delta G.sep G.hs G.val () (fun _ e => (e rfl).elim)]
  change _ ≤ costEmb (T.scalar (F.val x) + ↑(F.s x))
  rw [T.scalar_of_ne hne, ← WithBot.coe_add, costEmb_coe, shade, neg_mul, sub_neg_eq_add, add_comm]

lemma sale_atom [WidthRules] {I : Type} (a : Site) (s : I → ℝ) (f : I → K) :
    sale P (.atom a s f) = ⨆ i : {i // f i ≠ 0}, ((s i.val - shade T (f i.val) : ℝ) : EReal) := by
  classical
  let F := Feature.atom a s f
  refine le_antisymm (iSup_le fun t => ?_) (iSup_le fun i => delta_lower P F i i.2)
  let A := F.fin t
  have u : A.v.supp ⊆ (↑({a} : Finset Site) : Set Site) := by
    intro b hb
    obtain ⟨x, y, h⟩ := hb
    simpa using (Classical.byContradiction fun e => h fun g => (e g).elim : b = a)
  let := Fintype.ofFinite A.X
  let δ := fun x y => if y = x then A.val x else 0
  have e : A.set (∑ x, δ x) = A := by
    have : (∑ x, δ x) = A.val := by ext; rw [Finset.sum_apply]; exact Fintype.sum_ite_eq _ _
    rw [this]
  change costEmb (A.score P) ≤ _
  rw [← sale_finite, ← e]
  refine (sale_sum_le P (Finset.singleton_nonempty a) u δ).trans ?_
  rw [width_singleton, zero_mul, EReal.coe_zero, add_zero]
  refine iSup_le fun x => ?_
  rw [sale_finite, Feature.score]
  change costEmb (P.score A.v A.s (δ x)) ≤ _
  rw [P.score_delta A.sep A.hs _ x (fun y h => ite_eq_right h)]
  change costEmb (T.scalar (if x = x then f x.1 else 0) + ↑(s x.1)) ≤ _
  rw [ite_eq_left rfl]
  by_cases hx : f x.1 = 0
  · simp [hx]
  rw [T.scalar_of_ne hx, ← WithBot.coe_add, costEmb_coe]
  apply le_iSup_of_le ⟨x.1, hx⟩
  rw [shade, neg_mul, sub_neg_eq_add, add_comm]

omit [Price.ScoreRules] in
lemma mount_move_fin {S A : Type} [Zero A] (F : Feature S A) (f : S → Site) (t : F.boxes) :
    Mounted ((F.fin t).move f) (F.move f) Subtype.val :=
  ⟨fun _ _ _ => Iff.rfl, fun x _ h =>
    ⟨⟨x, t.2 x fun a => let ⟨y, e⟩ := h (f a); ⟨_, y.2, e _ rfl⟩⟩, rfl⟩,
    fun _ => rfl, fun _ _ => rfl⟩

lemma sale_move {S : Type} (F : Feature S K) (f : S → Site) :
    sale P (F.move f) = ⨆ t : F.boxes, costEmb (((F.fin t).move f).score P) := by
  refine le_antisymm (iSup_le fun u => ?_) (iSup_le fun t => lift_mounted P (mount_move_fin F f t))
  obtain ⟨t, ht⟩ := F.exists_box u.1.finite_toSet
  refine le_iSup_of_le t (costEmb_mono (score_mounted P
    (f := fun x => ⟨x.1, ht x.2⟩) ?_))
  exact ⟨fun _ _ _ => Iff.rfl, fun x _ h =>
    ⟨⟨x.1, u.2 _ fun a => let ⟨y, e⟩ := h a; ⟨_, y.2, e⟩⟩, rfl⟩, fun _ => rfl, fun _ _ => rfl⟩

private lemma score_chord {S : Type} (F : Feature S K) [Finite F.X]
    {s t : F.X → ℝ} (hs : F.v.Score s) (ht : F.v.Score t)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (e : ∀ x, F.s x = a * s x + b * t x) (f g : S → Site) :
    costEmb ((F.move (a • f + b • g)).score P) ≤
      a * costEmb (((F.rescore s hs).move f).score P) +
      b * costEmb (((F.rescore t ht).move g).score P) := by
  have sep (k) : (F.v.map k).Separates := (F.move (S' := Site) k).sep
  change costEmb (P.score (F.v.map _) F.s F.val) ≤
    a * costEmb (P.score (F.v.map _) s F.val) + b * costEmb (P.score (F.v.map _) t F.val)
  by_cases h : F.val = 0
  · rw [(P.score_eq_bot (sep _)).mpr h, costEmb_bot]
    exact bot_le
  rw [show F.s = a • s + b • t from funext e]
  simp only [← P.scoreReal_mk (sep _) _ h, costEmb_coe,
    ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff]
  exact P.score_joint Quiet.ultra F.sep hs ht f g F.val ha hb hab

lemma sale_chord {S : Type} (F : Feature S K)
    {s t : F.X → ℝ} (hs : F.v.Score s) (ht : F.v.Score t)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (e : ∀ x, F.s x = a * s x + b * t x) (f g : S → Site) :
    sale P (F.move (fun x => a • f x + b • g x)) ≤
      a * sale P ((F.rescore s hs).move f) + b * sale P ((F.rescore t ht).move g) := by
  rw [sale_move]
  refine iSup_le fun u => (score_chord P (F.fin u)
    (hs.comap Subtype.val le_rfl) (ht.comap Subtype.val le_rfl)
    ha hb hab (fun _ => e _) f g).trans ?_
  exact add_le_add
    (mul_le_mul_of_nonneg_left (lift_mounted P (mount_move_fin (F.rescore s hs) f u))
      (by exact_mod_cast ha))
    (mul_le_mul_of_nonneg_left (lift_mounted P (mount_move_fin (F.rescore t ht) g u))
      (by exact_mod_cast hb))

end OAI.NumberTheory.HeckeWeil.Prism.SaleProof
