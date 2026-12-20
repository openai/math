module

public import OAI.NumberTheory.HeckeWeil.Prism.Sale.Basic
public import OAI.NumberTheory.HeckeWeil.T.ScoreAPI
import OAI.NumberTheory.HeckeWeil.T.Basic.Norm

public section

namespace OAI.NumberTheory.HeckeWeil.Prism

open T

/-- Use PP API locally. -/
lemma Quiet.full {K : Type} [Field K] (T : Tariff K) [Quiet T] : T.Full :=
  T.full_of_nonarch Quiet.ultra

instance {S A : Type} [One A] : Finite (1 : Feature S A).X := inferInstanceAs (Finite Unit)

instance {S A : Type} [Mul A] (F G : Feature S A) [Finite F.X] [Finite G.X] :
    Finite (F * G).X := inferInstanceAs (Finite (F.X × G.X))

lemma iSup_add_ereal {ι : Sort*} (f : ι → EReal) (a : EReal) :
    (⨆ i, f i) + a = ⨆ i, (f i + a) := by
  refine le_antisymm ?_ (iSup_le fun i => add_le_add_left (le_iSup f i) _)
  by_cases h : a = ⊥; · simp [h]
  by_cases k : (⨆ i, (f i + a)) = ⊤; · rw [k]; exact le_top
  exact EReal.add_le_of_le_sub (iSup_le fun i =>
    (EReal.le_sub_iff_add_le (.inl h) (.inr k)).mpr (le_iSup (fun j => f j + a) i))

end OAI.NumberTheory.HeckeWeil.Prism

namespace OAI.NumberTheory.HeckeWeil.Prism.SaleProof

open T

variable {K : Type} [Field K] {T : Tariff K} [Quiet T] [Price.ScoreRules] (P : Price Site T)

attribute [local instance] Quiet.full

lemma score_match {F G : Feat K} [Finite F.X] [Finite G.X]
    {I : Type} (f : I → F.X) (g : I → G.X) (h : MatchFeatures F G f g) :
    F.score P = G.score P := by
  refine P.score_congr F.sep G.sep F.hs G.hs
    (fun i : {i // F.val (f i) ≠ 0} => f i) (fun i => g i)
    (fun a i j => h.rel a i j) ?_ ?_ (fun i => h.s _ i.2) (fun i => h.val i)
  · intro x hx; obtain ⟨i, rfl⟩ := h.fst x hx; exact ⟨⟨i, hx⟩, rfl⟩
  · intro y hy; obtain ⟨i, rfl⟩ := h.snd y hy; exact ⟨⟨i, (h.val i).trans_ne hy⟩, rfl⟩

lemma score_mounted {G F : Feat K} [Finite G.X] [Finite F.X]
    {f : G.X → F.X} (h : Mounted G F f) :
    G.score P ≤ F.score P := by
  let u := hullBox F.v (Set.range f)
  suffices G.score P = (F.set (u.indicator F.val)).score P from
    this.trans_le (P.score_box F.sep F.hs _ (box_hullBox _ _))
  refine score_match P id f ⟨h.rel, fun x _ => ⟨x, rfl⟩, ?_, ?_, h.score⟩
  · intro x hx
    change u.indicator F.val x ≠ 0 at hx
    by_cases e : x ∈ u
    · rw [Set.indicator_of_mem e] at hx
      refine h.box x hx fun a => ?_
      obtain ⟨_, ⟨y, rfl⟩, eq⟩ := e a
      exact ⟨y, eq⟩
    · simp [e] at hx
  · intro i
    rw [← h.val]
    exact (Set.indicator_of_mem (subset_hullBox _ _ (Set.mem_range_self i)) F.val).symm

lemma sale_finite (F : Feat K) [Finite F.X] :
    sale P F = costEmb (F.score P) := by
  refine le_antisymm (iSup_le fun t => costEmb_mono (score_mounted P (mount_fin F t))) ?_
  obtain ⟨t, h⟩ := F.exists_box (Set.toFinite Set.univ)
  refine le_trans ?_ (score_fin_le P F t)
  rw [score_match P (G := F.fin t) id (fun x => ⟨x, h trivial⟩ : F.X → (F.fin t).X)]
  exact ⟨fun _ _ _ => Iff.rfl, fun i _ => ⟨i, rfl⟩, fun i _ => ⟨_, rfl⟩,
    fun _ => rfl, fun _ _ => rfl⟩

lemma lift_mounted {G F : Feat K} [Finite G.X] {f : G.X → F.X} (h : Mounted G F f) :
    costEmb (G.score P) ≤ sale P F := by
  obtain ⟨t, ht⟩ := F.exists_box (Set.finite_range f)
  exact (costEmb_mono (score_mounted P (h.factor t fun x => ht ⟨x, rfl⟩))).trans
    (score_fin_le P F t)

lemma sale_mounted {G F : Feat K} {f : G.X → F.X} (h : Mounted G F f) :
    sale P G ≤ sale P F :=
  iSup_le fun t => lift_mounted P ((mount_fin G t).trans h)

lemma sale_cut {F : Feat K} {t} (h : Box F.v t) : sale P (F.cut t) ≤ sale P F :=
  sale_mounted P (mount_cut F h)

private lemma sale_match_le {F G : Feat K} {I : Type} (f : I → F.X) (g : I → G.X)
    (h : MatchFeatures F G f g) : sale P F ≤ sale P G := by
  apply iSup_le; intro t
  let A := F.fin t
  let D := {x : A.X // A.val x ≠ 0}
  let H := A.comap (fun x : D => x.1) Subtype.val_injective
  have : Finite A.X := inferInstanceAs (Finite (F.fin t).X)
  have e (x : D) : ∃ i, f i = x.1.1 := h.fst _ x.2
  choose i hi using e
  have mnt : Mounted H G (g ∘ i) := by
    constructor
    · intro a x y
      rw [Function.comp_apply, Function.comp_apply, ← h.rel, hi, hi]
      rfl
    · intro y hn e
      obtain ⟨j, rfl⟩ := h.snd _ hn
      have mem := t.2 (f j) fun a => by
        obtain ⟨x, p⟩ := e a
        exact ⟨_, x.1.2, hi x ▸ (h.rel ..).mpr p⟩
      let x : D := ⟨⟨_, mem⟩, (h.val _).trans_ne hn⟩
      exact ⟨x, G.sep fun a => (h.rel ..).mp (by rw [hi])⟩
    · intro x; rw [Function.comp_apply, ← h.val, hi]; rfl
    · intro x _
      exact (congrArg F.s (hi x).symm).trans (h.s _ ((congrArg F.val (hi x)).trans_ne x.2))
  have eq : A.score P = H.score P := score_match P (fun x : D => x.1) id
    ⟨fun _ _ _ => Iff.rfl, fun x hx => ⟨⟨x, hx⟩, rfl⟩, fun x _ => ⟨x, rfl⟩,
      fun _ => rfl, fun _ _ => rfl⟩
  exact (costEmb_mono eq.le).trans (lift_mounted P mnt)

lemma sale_match {F G : Feat K} {I : Type} (f : I → F.X) (g : I → G.X)
    (h : MatchFeatures F G f g) : sale P F = sale P G :=
  (sale_match_le P f g h).antisymm (sale_match_le P g f h.symm)

lemma sale_bot (F : Feat K) : sale P F = ⊥ ↔ F.val = 0 := by
  rw [sale_eq, iSup_eq_bot, ← costEmb_bot]
  simp only [costEmb_eq]
  have e (t) : (F.fin t).score P = ⊥ ↔ (F.fin t).val = 0 := P.score_eq_bot (F.fin t).sep
  simp only [e]
  constructor
  · intro h; funext x
    obtain ⟨t, ht⟩ := F.exists_box (Set.finite_singleton x)
    exact congrFun (h t) ⟨x, ht rfl⟩
  · intro h t; funext x; exact congrFun h _

lemma sale_one : sale P 1 = 0 := by
  have e := P.score_delta (1 : Feat K).sep (1 : Feat K).hs (1 : Feat K).val ()
    fun _ h => (h rfl).elim
  rw [sale_finite, Feature.score, e]
  change costEmb (T.scalar 1 + (↑(0 : ℝ))) = 0
  simp

lemma sale_shift (F : Feat K) (c : ℝ) :
    sale P (F.shift c) = sale P F + c := by
  rw [sale_eq, sale_eq, iSup_add_ereal]
  refine iSup_congr fun t => ?_
  rw [← costEmb_coe, ← costEmb_add]
  exact congrArg _ (P.score_shift (F.fin t).sep (F.fin t).hs c (F.fin t).val)

lemma sale_face {F : Feat K} {w : F.X → ℝ} (hw : F.v.Score w)
    (hn : ∀ x, F.val x ≠ 0 → 0 ≤ w x) :
    sale P (F.face w) ≤ sale P F :=
  iSup_mono fun t => costEmb_mono
    (P.score_face (F.fin t).sep (F.fin t).hs (hw.comap Subtype.val le_rfl)
      (fun _ => hn _) (fun _ => rfl))

end OAI.NumberTheory.HeckeWeil.Prism.SaleProof
