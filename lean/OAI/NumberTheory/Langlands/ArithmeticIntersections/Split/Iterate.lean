module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Split.Law.API
public import OAI.NumberTheory.Langlands.RankQuot
import OAI.NumberTheory.Langlands.RankUL.ULComplete
import OAI.NumberTheory.Langlands.WireSys.ULExist
import OAI.NumberTheory.Langlands.WireSys.UL.ULHom
import OAI.NumberTheory.Langlands.WireSys.Sub

/-!
# Iterating one-step extensions

Given a way of complementing any one subobject in an extension, iterate to a
split extension. Instead of well-ordering, use a fine ultrafilter on finite
sets to complement all old cuts, then the direct limit of an ω-chain (system
of eventually stable sequences inside an ultraproduct). Take one more
ultrapower for metric completeness as well.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Split

open Filter

variable {C : Ac.{0}} [Tensor C] {S T : WireSys C} {X : C}

@[expose] public def OneStep (C : Ac.{0}) [Tensor C] : Prop :=
  ∀ (S : WireSys C) [S.Independent] {X} (p : S.pred X),
    ∃ (T : WireSys C) (e : S.Emb T), T.Independent ∧ IsComplemented (e p)

lemma map_iff (e : S.Emb T) {p q : S.pred X} :
    IsCompl (e p) (e q) ↔ IsCompl p q := by
  simp only [isCompl_iff, disjoint_iff, codisjoint_iff]
  rw [← e.app_inf, ← e.app_sup, ← e.app_bot, ← e.app_top, e.app_inj, e.app_inj]

lemma map (e : S.Emb T) {p : S.pred X} (h : IsComplemented p) :
    IsComplemented (e p) := by
  obtain ⟨q,h⟩ := h
  exact ⟨e q,(map_iff e).mpr h⟩

section
variable {I : Type} {U : UFrame I} {S : I → WireSys C} (Q : WireSys.UL U S T)

lemma compl_cls {p q : ∀ i, (S i).pred X} (h : ∀ᶠ i in U.f, IsCompl (p i) (q i)) :
    IsCompl (Q.cls p) (Q.cls q) := by
  rw [isCompl_iff, disjoint_iff, codisjoint_iff,
    ← Q.cls_inf, ← Q.cls_sup, ← Q.cls_top, ← Q.cls_bot]
  exact ⟨Q.cls_congr (h.mono fun _ hc => hc.inf_eq_bot),
    Q.cls_congr (h.mono fun _ hc => hc.sup_eq_top)⟩

lemma complemented_cls {p : ∀ i, (S i).pred X} (h : ∀ᶠ i in U.f, IsComplemented (p i)) :
    IsComplemented (Q.cls p) := by
  obtain ⟨q,hq⟩ := (U.eventually_exists (P := fun i => IsCompl (p i))).mp h
  exact ⟨Q.cls q,compl_cls Q hq⟩

lemma bdd (e : ∀ i, T.Emb (S i)) : WireSys.Bdd U S :=
  fun X => ⟨_, Eventually.of_forall fun i => ((e i).mass_eq X).ge⟩

end

lemma finite (h : OneStep C) (S : WireSys C) [S.Independent] (s : Finset (Sigma S.pred)) :
    ∃ (T : WireSys C) (e : S.Emb T), T.Independent ∧ ∀ p ∈ s, IsComplemented (e p.2) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨S, .id _, inferInstance, by simp⟩
  | @insert p s _ ih =>
    obtain ⟨T,e,_,he⟩ := ih
    obtain ⟨V,f,_,hf⟩ := h T (e p.2)
    refine ⟨V, f.comp e, inferInstance, fun q hq => ?_⟩
    rcases Finset.mem_insert.mp hq with rfl|h
    · exact hf
    · exact map f (he q h)

def Stage (e : S.Emb T) : Prop := ∀ {X} (p : S.pred X), IsComplemented (e p)

lemma stage [RankQuotients.{0}] (h : OneStep C) (S : WireSys C) [S.Independent] :
    ∃ (T : WireSys C) (e : S.Emb T), T.Independent ∧ Stage e := by
  classical
  choose T e i he using finite h S
  let U : UFrame (Finset (Sigma S.pred)) := ⟨Ultrafilter.of atTop⟩
  obtain ⟨V,⟨Q⟩⟩ := WireSys.exists_ul U T (bdd e)
  refine ⟨V,Q.lift e,Q.independent, fun {X} p => ?_⟩
  rw [Q.lift_app]
  apply complemented_cls
  have : U.f ≤ atTop := Ultrafilter.of_le _
  apply this
  exact eventually_atTop.2 ⟨{⟨X,p⟩}, fun s hs => he s ⟨X,p⟩ (hs (Finset.mem_singleton_self _))⟩


section
variable {S : ℕ → WireSys C} (e : ∀ i, (S i).Emb (S (i+1)))
variable (Q : WireSys.UL UFrame.omega S T)

def stable : T.Sub where
  mem {X} x := ∃ p : ∀ i, (S i).pred X, Q.cls p = x ∧ ∀ᶠ i in atTop, e i (p i) = p (i+1)
  bot := ⟨_, Q.cls_bot, Eventually.of_forall fun i => (e i).app_bot⟩
  top := ⟨_, Q.cls_top, Eventually.of_forall fun i => (e i).app_top⟩
  inf := by
    rintro X _ _ ⟨p,rfl,hp⟩ ⟨q,rfl,hq⟩
    exact ⟨_, Q.cls_inf p q, (hp.and hq).mono fun i h => by rw [(e i).app_inf,h.1,h.2]⟩
  sup := by
    rintro X _ _ ⟨p,rfl,hp⟩ ⟨q,rfl,hq⟩
    exact ⟨_, Q.cls_sup p q, (hp.and hq).mono fun i h => by rw [(e i).app_sup,h.1,h.2]⟩
  map := by
    rintro X Y f _ ⟨p,rfl,hp⟩
    exact ⟨_, Q.cls_map f p, hp.mono fun i h => by rw [(e i).app_map,h]⟩
  pre := by
    rintro X Y f _ ⟨p,rfl,hp⟩
    exact ⟨_, Q.cls_pre f p, hp.mono fun i h => by rw [(e i).app_pre,h]⟩
  cyl := by
    rintro Y X _ ⟨p,rfl,hp⟩
    exact ⟨_, Q.cls_cyl Y p, hp.mono fun i h => by rw [(e i).app_cyl,h]⟩

lemma compl_sequence (h : ∀ i, Stage (e i)) (p : ∀ i, (S i).pred X)
    (hp : ∀ᶠ i in atTop, e i (p i) = p (i+1)) :
    ∃ q : ∀ i, (S i).pred X,
      (∀ᶠ i in atTop, e i (q i) = q (i+1)) ∧ ∀ᶠ i in atTop, IsCompl (p i) (q i) := by
  classical
  have step (i : ℕ) (x : (S i).pred X) :
      ∃ y, IsCompl (e i (p i)) y ∧ (IsCompl (p i) x → e i x = y) := by
    by_cases hx : IsCompl (p i) x
    · exact ⟨_, (map_iff (e i)).mpr hx, fun _ => rfl⟩
    · obtain ⟨y,hy⟩ := h i (p i)
      exact ⟨y,hy,fun hc => (hx hc).elim⟩
  choose y hc he using step
  let q : ∀ i, (S i).pred X := Nat.rec ⊥ y
  have hq : ∀ᶠ i in atTop, IsCompl (p i) (q i) := by
    rw [← map_add_atTop_eq_nat 1, eventually_map]
    exact hp.mono fun i hi => hi ▸ hc i (q i)
  exact ⟨q,hq.mono fun i hi => he i _ hi,hq⟩

lemma stable_complemented (h : ∀ i, Stage (e i)) (X : C) :
    ComplementedLattice ((stable e Q).sys.pred X) := by
  constructor
  intro x
  obtain ⟨p,hx,hp⟩ := (stable e Q).incl_mem x
  obtain ⟨q,hq,hc⟩ := compl_sequence e h p hp
  refine ⟨⟨Q.cls q,q,rfl,hq⟩, (map_iff (stable e Q).incl).mp ?_⟩
  rw [← hx]
  exact compl_cls Q (hc.filter_mono UFrame.omega_le_atTop)

lemma limit [RankQuotients.{0}] [∀ i, (S i).Independent] (h : ∀ i, Stage (e i)) :
    ∃ T, Nonempty ((S 0).Emb T) ∧ T.Independent ∧ ∀ X, ComplementedLattice (T.pred X) := by
  let f : ∀ i, (S 0).Emb (S i) := Nat.rec (.id _) (fun i => (e i).comp)
  obtain ⟨T,⟨Q⟩⟩ := WireSys.exists_ul UFrame.omega S (bdd f)
  have := Q.independent
  exact ⟨(stable e Q).sys, ⟨(stable e Q).lift (Q.lift f)
    (fun p => ⟨_,(Q.lift_app _ _).symm, Eventually.of_forall fun _ => rfl⟩)⟩,
    inferInstance, stable_complemented e Q h⟩

end

lemma iteration [RankQuotients.{0}] (h : OneStep C) (S : WireSys C) [S.Independent] :
    ∃ T, Nonempty (S.Emb T) ∧ T.Independent ∧ ∀ X, ComplementedLattice (T.pred X) := by
  choose T e i he using fun S hi => @stage C _ _ h S hi
  let go : ℕ → { S : WireSys C // S.Independent } :=
    Nat.rec ⟨S,inferInstance⟩ fun _ s => ⟨T s.1 s.2, i s.1 s.2⟩
  have (n : ℕ) : (go n).1.Independent := (go n).2
  exact limit (S := fun n => (go n).1)
    (fun n => e _ (go n).2) (fun n => he _ (go n).2)

/-- Iterate one-step extensions. -/
public lemma law_of_oneStep [RankQuotients.{0}]
    (h : ∀ (C : Ac.{0}) [Tensor C] [QLinear C], OneStep C) : Law := by
  constructor
  intro C _ _ S _
  obtain ⟨T,⟨e⟩,_,hc⟩ := iteration (h C) S
  obtain ⟨V,⟨Q⟩⟩ := (WireSys.bdd_const UFrame.omega T).exists_ul
  refine ⟨V,⟨Q.diag.comp e⟩,Q.independent,Q.complete, fun X => ⟨fun x => ?_⟩⟩
  obtain ⟨p,rfl⟩ := Q.surj x
  exact complemented_cls Q (Eventually.of_forall fun i => (hc X).exists_isCompl (p i))

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Split
