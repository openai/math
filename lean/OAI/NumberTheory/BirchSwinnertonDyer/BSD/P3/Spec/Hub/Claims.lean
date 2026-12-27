module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Spec.Hub.Expansion
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.EndgameDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Selmer.PlanF.Selmer

/-!
# Laurent bridge: comparison claims
-/


noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Spec.Hub
open _root_.CategoryTheory CategoryTheory Limits BSDSpec.Laurent BSDSpec.Laurent.Impact

open Raw Common _root_.HomologicalComplex HomologicalComplex Selmer

section
variable {Z : Type 1} [LargeCategory Z]

private lemma carry {X Y T : ℤ → Z} (e : ∀ i, X i ≅ Y i)
    {f : ∀ i, Y i ⟶ T i} {g : ∀ i, X i ⟶ T i}
    (h : ∀ i, g i = (e i).hom ≫ f i) {n : ℤ} (k : Attains n f) :
    Attains n g :=
  (funext h).symm ▸ Attains.comp (.of_isIso (fun _ _ => inferInstance)) k

private lemma dep {X Y T : Z} (e : X ≅ Y) {f : Y ⟶ T} {g : X ⟶ T}
    (h : g = e.hom ≫ f) (u : ¬ Epi f) :
    ¬ Epi g := by
  rw [h]
  intro k
  exact u (epi_of_epi e.hom f)

variable [Abelian Z]

private lemma realizes {X Y : Z} {ι : Type} [Finite ι] {L : ι → Z}
    {e : X ⟶ Y} {p : Y ⟶ ∏ᶜ L} (h : Identifies e p)
    {e' : X ⟶ Y} (he : e' = e)
    (q : ∀ w, Y ⟶ L w) (hq : ∀ w, q w = p ≫ Pi.π L w)
    (T : Z) (x : T ⟶ Y) :
    (∃ y, y ≫ e' = x) ↔ (∀ w, x ≫ q w = 0) := by
  subst e'
  have := h.mono
  constructor
  · rintro ⟨y,rfl⟩ w
    rw [Category.assoc, hq, h.exact.zero_assoc, zero_comp, comp_zero]
  · intro k
    have u : x ≫ p = 0 := Pi.hom_ext _ _ fun w => by rw [Category.assoc, ← hq, k, zero_comp]
    exact ⟨_, h.exact.lift_f x u⟩

end

variable {C : P4.Context} (D : Sheet C)
  {K : Type} [Field K] [NumberField K] [Places K] {S : Finset Nat.Primes}
  (A : Atlas K S) (J : Finset ℝ)
  {M : Coeff (GalS K S)}

private lemma mer_low (h : A.FComparison D J)
    (hM : (lobby A).Allowed M) :
    (diagram D A J).mer.Low J.card M :=
  have u := carry (fun i => (D.PWC .f).mapIso (globalStandard M i))
    (global_alpha D A J M) (h.mero (rep M) hM)
  ⟨u.iso, u.mono⟩

private lemma compact_range (h : A.FComparison D J)
    (hM : (lobby A).Allowed M) :
    Attains J.card ((diagram D A J).comparison M) :=
  carry (fun i => (D.PWC .f).mapIso (compactStandard A M i))
    (comparison D A J M) (h.compact (rep M) hM)

variable (U : (source A).Conditions M)

private lemma selMap :
    (diagram D A J).selMap (sel A U) = PlanF.eval A D J (condition A U) := by
  change (D.PWC .f).map (includeSel A U) ≫
      alpha (wire D).W ((mer D A J).eval M) 1 = _
  rw [global_alpha, ← Category.assoc, ← Functor.map_comp, includeSel, Category.assoc,
      Iso.inv_hom_id, Category.comp_id]
  rfl

private lemma selMono {P : Plaza} {B : Wire P} {L : Lobby} {Z : Source L}
    (X : Expansion B Z) {m : Coeff L.Q} {u : Z.Conditions m} (s : Sel u)
    {r : ℕ} (j : 2 ≤ r) (h : X.mer.Low r m) :
    Mono (X.selMap s) := by
  have := s.mono
  have := h.2 1 (by omega)
  unfold Expansion.selMap
  infer_instance

variable {N : ∀ w : (lobby A).V, Coeff ((lobby A).D w)}
  {a : ∀ w, (M.res ((lobby A).loc w)).Map (N w)}
  (ha : ∀ w, Encodes ((source A).D w) (U w) (a w))

private abbrev codes (ha : ∀ w, Encodes ((source A).D w) (U w) (a w)) :
    (condition A U).Codes :=
  fun w => decodeCode (A.ref.loc w.val) (A.ref.loc_injective w.val) (U w) (ha w)

private lemma test (w : (lobby A).V) :
    (diagram D A J).test (a w) =
      PlanF.test A D J (codes A U ha) ≫ Pi.π _ w := by
  rw [PlanF.test_π]
  change homologyMap (expand D A J (rep M) w.val) 1 ≫
      homologyMap ((A.anyFunctorC .f D J w.val).map (arrow (a w))) 1 = _
  rw [expand, homologyMap_comp, Category.assoc]
  rfl

private theorem selmer_claim (h : A.FComparison D J) (j : 2 ≤ J.card)
    (hM : (lobby A).Allowed M) :
    (diagram D A J).Selmer U :=
  ⟨sel A U, selMono _ _ j (mer_low D A J h hM),
    fun _ a ha => realizes
      (PlanF.comparison (codes A U ha) h j hM)
      (selMap D A J U)
      (fun w => (diagram D A J).test (a w))
      (test D A J U ha)⟩

public theorem claims (h : A.FComparison D J) (sharp : A.FSharp D J) :
    Comparison (diagram D A J) J.card where
  iso _ i hM := (compact_range D A J h hM).iso i
  mono _ hM := (compact_range D A J h hM).mono _ le_rfl
  not_epi M hM m := dep ((D.PWC .f).mapIso (compactStandard A M _))
    (comparison D A J M _) (sharp (rep M) hM m)
  global_low _ hM := mer_low D A J h hM
  local_low w N :=
    have u := carry (fun i => (D.PWC .f).mapIso (localStandard A w.val N i))
      (local_alpha D A J w.val N) (h.any w.val (rep N))
    ⟨u.iso, u.mono⟩
  selmer j _ hM U := selmer_claim D A J U h j hM

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Spec.Hub
