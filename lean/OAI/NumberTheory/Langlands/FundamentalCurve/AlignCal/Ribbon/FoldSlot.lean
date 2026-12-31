module

public import OAI.NumberTheory.Langlands.FundamentalCurve.AlignCal.Mount
public import OAI.NumberTheory.Langlands.TensorFold
public import OAI.NumberTheory.Langlands.Recording.Record
import OAI.NumberTheory.Langlands.CohNat

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.AlignCal

open scoped Ac

/-! Tensor coherence through a tensor functor, especially pair-up. -/

variable {N C : Ac.{0}} [Tensor N] [Tensor C] (F : TFun N C)

namespace Ribbon

open CategoryTheory.Langlands

open Mount
variable {X Y Z W : C} {A B D E : N}

def join (e : Mor X (F A)) (e' : Mor Y (F B)) : Mor (X ⊗ₒ Y) (F (A ⊗ₒ B)) :=
  e ⊗ₐ e' ≫ₐ (F.mul ..).hom

lemma inv {e : Mor X (F A)} {e' : Mor Y (F B)}
    {f : IsoA X Y} {g : IsoA A B} (h : Fits F.toAF e e' f.hom g.hom) :
    Fits F.toAF e' e f.inv g.inv := by
  unfold Fits at *
  have eq : e' = f.inv ≫ₐ e ≫ₐ F.map g.hom := by rw [← h]; simp
  rw [eq, Mor.seq_assoc, Mor.seq_assoc, ← F.map_seq]; simp

lemma tensor {e : Mor X (F A)} {e' : Mor Y (F B)} {p : Mor Z (F D)} {p' : Mor W (F E)}
    {f : Mor X Y} {u : Mor A B} {g : Mor Z W} {v : Mor D E}
    (hf : Fits F.toAF e e' f u) (hg : Fits F.toAF p p' g v) :
    Fits F.toAF (join F e p) (join F e' p') (f ⊗ₐ g) (u ⊗ₐ v) := by
  unfold Fits join at *
  rw [← Mor.seq_assoc, tMap_seq_tMap, hf, hg, ← tMap_seq_tMap, Mor.seq_assoc,
    Mor.seq_assoc, F.mul_nat]

lemma assoc (e : Mor X (F A)) (p : Mor Y (F B)) (q : Mor Z (F D)) :
    Fits F.toAF (join F (join F e p) q) (join F e (join F p q))
      (tAssoc ..).hom (tAssoc ..).hom := by
  have hl : join F e p ⊗ₐ q =
      (e ⊗ₐ p) ⊗ₐ q ≫ₐ (F.mul ..).hom ⊗ₐ aid _ := by rw [tMap_seq_tMap, Mor.seq_aid]; rfl
  have hr : e ⊗ₐ join F p q =
      e ⊗ₐ p ⊗ₐ q ≫ₐ aid _ ⊗ₐ (F.mul ..).hom := by rw [tMap_seq_tMap, Mor.seq_aid]; rfl
  unfold Fits
  conv_lhs => rw [join, hr]
  conv_rhs => rw [join, hl]
  simp only [Mor.seq_assoc, F.assoc]
  rw [← Mor.seq_assoc, ← tAssoc_nat, Mor.seq_assoc]

lemma braid (e : Mor X (F A)) (p : Mor Y (F B)) :
    Fits F.toAF (join F e p) (join F p e) (tBraid ..).hom (tBraid ..).hom := by
  rw [Fits, join, join, Mor.seq_assoc, F.braid, ← Mor.seq_assoc,
    ← tBraid_nat, Mor.seq_assoc]

lemma unit (e : Mor X (F A)) :
    Fits F.toAF (join F F.unit.hom e) e (tLUnit ..).hom (tLUnit ..).hom := by
  have h : F.unit.hom ⊗ₐ e = aid _ ⊗ₐ e ≫ₐ F.unit.hom ⊗ₐ aid _ := by
    rw [tMap_seq_tMap, Mor.aid_seq, Mor.seq_aid]
  rw [Fits, join, h]
  simp only [Mor.seq_assoc, F.lunit]
  exact (tLUnit_nat e).symm

lemma interchange (e : Mor X (F A)) (p : Mor Y (F B)) (q : Mor Z (F D)) (r : Mor W (F E)) :
    Fits F.toAF (join F (join F e p) (join F q r)) (join F (join F e q) (join F p r))
      (tInterchange ..).hom (tInterchange ..).hom :=
  (assoc F e p _).seq ((tensor F (.refl _)
    ((inv F (assoc F p q r)).seq
      ((tensor F (braid F p q) (.refl _)).seq (assoc F q p r)))).seq
    (inv F (assoc F e q _)))

def slotA (s : Shape) (a : s.pos → N) := (F.fold s a).hom

def slotB (s : Shape) (a b : s.pos → N) :
    Mor (s.eval fun i => F (a i) ⊗ₒ F (b i)) (F (s.eval fun i => a i ⊗ₒ b i)) :=
  s.map (fun i => (F.mul (a i) (b i)).hom) ≫ₐ slotA F s (fun i => a i ⊗ₒ b i)

lemma slotB_pair (s t : Shape) (a b : (s.pair t).pos → N) :
    slotB F (s.pair t) a b =
    join F (slotB F s (a ∘ .inl) (b ∘ .inl)) (slotB F t (a ∘ .inr) (b ∘ .inr)) := by
  unfold slotB join
  rw [← tMap_seq_tMap, Mor.seq_assoc]
  rfl

lemma fits_mul (s : Shape) (a b : s.pos → N) :
    Fits F.toAF (join F (slotA F s a) (slotA F s b)) (slotB F s a b)
      (s.mul (F ∘ a) (F ∘ b)).hom (s.mul a b).hom := by
  induction s with
  | one =>
    rw [slotB]
    change Fits _ _ (aid _ ≫ₐ _) _ _
    rw [Mor.aid_seq]
    exact unit F _
  | leaf =>
    change Fits _ (aid _ ⊗ₐ aid _ ≫ₐ _) (_ ≫ₐ aid _) _ _
    rw [Mor.seq_aid, tMap_aid, Mor.aid_seq]
    exact .refl _
  | pair s t hs ht =>
    rw [slotB_pair]
    exact (interchange F (slotA F s (a ∘ .inl)) (slotA F t (a ∘ .inr))
      (slotA F s (b ∘ .inl)) (slotA F t (b ∘ .inr))).seq
      (tensor F (hs ..) (ht ..))

open Recording

variable {I J : Type} [Finite I] [Finite J]

/-- Fold all passive factors. -/
def all (a : I → N) : IsoA (tAll fun i => F (a i)) (F (tAll a)) :=
  F.fold _ (a ∘ tAll.index I)

lemma fits_perm (a : I → N) (π : J ≃ I) :
    Fits F.toAF (all F a).hom (all F (a ∘ π)).hom
      (tAllPerm (fun i => F (a i)) π).hom (tAllPerm a π).hom :=
  (F.fit_coh a (tAll.perm π)).symm

lemma fits_map {a b : I → N} (u : ∀ i, Mor (a i) (b i)) :
    Fits F.toAF (all F a).hom (all F b).hom
      (tAllMap (fun i => F.map (u i))) (tAllMap u) :=
  F.fold_nat _ (fun i => u (tAll.index I i))

def halves (a b : I → N) :
    IsoA (tAll fun i => F (a i) ⊗ₒ F (b i)) (F (tAll fun i => a i ⊗ₒ b i)) :=
  (tAllIso fun i => F.mul (a i) (b i)).trans (all F _)

lemma fits_allMul (a b : I → N) :
    Fits F.toAF (join F (all F a).hom (all F b).hom) (halves F a b).hom
      (tAllMul (fun i => F (a i)) (fun i => F (b i))).hom (tAllMul a b).hom :=
  fits_mul F _ (a ∘ tAll.index I) (b ∘ tAll.index I)

def slot (A : Room I N) : IsoA (A.via F).slot (F A.slot) :=
  ((all F A.left).tensor (all F A.right)).trans (F.mul ..)

/-- Pair-up is respected after folding factors back. -/
theorem pairUp (A : Room I N) (π : Equiv.Perm I) :
    Fits F.toAF (slot F A).hom (halves F A.left (A.right ∘ π)).hom
      ((A.via F).pairUp π).hom (A.pairUp π).hom :=
  (tensor F (.refl (all F A.left).hom) (fits_perm F A.right π)).seq
    (fits_allMul F A.left (A.right ∘ π))

lemma enters {a b c : I → N} (u : ∀ i, Mor (c i) (a i ⊗ₒ b i)) :
    Fits F.toAF (all F c).hom (halves F a b).hom
      (tAllMap fun i => F.map (u i) ≫ₐ (F.mul (a i) (b i)).inv)
      (tAllMap u) := by
  change _ ≫ₐ (tAllIso fun i => F.mul (a i) (b i)).hom ≫ₐ _ = _
  rw [← Mor.seq_assoc, tAllIso_hom, ← tAllMap_seq]
  simp_rw [Mor.seq_assoc, IsoA.inv_hom, Mor.seq_aid]
  exact fits_map F u

end Ribbon

end OAI.NumberTheory.Langlands.FundamentalCurve.AlignCal
