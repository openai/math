module

public import OAI.NumberTheory.Langlands.AG.SerreProof.Coherent
public import OAI.NumberTheory.Langlands.AG.AmpleAPI
public import OAI.NumberTheory.Langlands.AG.QC.Generated
import OAI.NumberTheory.Langlands.AG.QC.Spans
import OAI.NumberTheory.Langlands.AG.QC.FreeRank
import OAI.NumberTheory.Langlands.AG.ExactAPI
import OAI.NumberTheory.Langlands.AG.QC.Abelian

/-!
# Propagating coherence and vanishing along twists
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section
namespace OAI.NumberTheory.Langlands.AG

namespace SerreProof

open Space QC Filter

variable {k : Type} [CommRing k] {X Y Z : Space k}
    {M N T : QC X} {f : X ⟶ Y}

private lemma descend {P : ℕ → Prop} (h : ∃ d, ∀ i, d ≤ i → P i)
    (step : ∀ i, P (i+1) → P i) (i : ℕ) : P i := by
  obtain ⟨d,h⟩ := h
  rcases le_total d i with hi|hi
  · exact h i hi
  · induction hi using Nat.decreasingInduction with
    | self => exact h _ le_rfl
    | of_succ _ _ ih => exact step _ ih

variable [FTSep X]

lemma epi_free (hm : M.IsFinite) (hg : M.Generated) :
    ∃ d : ℕ, ∃ a : free X (Fin d) ⟶ M, Epi a := by
  obtain ⟨d,s,hs⟩ := hg.exists_finite hm
  exact ⟨d, freeLift s, (epi_iff _).mpr ((surjective_freeLift _).mpr hs)⟩

variable {L L' : Line X}

lemma epi_twist [AmpleAPI] (hl : Ample L) (hm : M.IsFinite) :
    ∃ (n : ℤ) (d : ℕ), ∃ a : (free X (Fin d)).twist L n ⟶ M, Epi a := by
  obtain ⟨n,h⟩ := (hl.eventually_generated hm).exists
  obtain ⟨d,a,ha⟩ := epi_free (finite_twist hm L n) h
  let e := M.twistAddIso' L n (-n) 0 (add_neg_cancel _) ≪≫ M.twistZeroIso L
  exact ⟨-n,d, (tensorRight (L.pow (-n)).sheaf).map a ≫ e.hom, by infer_instance⟩

variable [IsNoetherianRing k] [HigherAPI] [FTSep Y]

lemma coherence_of_twists [AmpleAPI] (hl : Ample L)
    (hc : ∀ n, Coherent f (L.pow n).sheaf) (hm : M.IsFinite) : Coherent f M := by
  suffices h : ∀ i (M : QC X), M.IsFinite → ((rpush f i).obj M).IsFinite
    from fun i => h i M hm
  apply descend
  · obtain ⟨d,h⟩ := HigherAPI.cd f
    exact ⟨d,fun i hi M _ => IsFinite.zero (h i hi M)⟩
  · intro i ih M hm
    obtain ⟨n,d,a,ha⟩ := epi_twist hl hm
    have hk := (finite_twist (finite_free X (Fin d)) L n).subobject (noeth X) (kernel.ι a)
    exact finite_exact ((HigherAPI.les f).data.exact₃ (.kernel a) i)
      ((hc n).free_left (Fin d) i) (ih _ hk)

lemma high_of_twists [AmpleAPI] (hl : Ample L)
    (hv : ∀ᶠ n in atTop, (L.pow n).sheaf.AcyclicOver f) : High f L := by
  suffices h : ∀ i (M : QC X), M.IsFinite →
      ∀ᶠ n in atTop, IsZero ((rpush f (i+1)).obj (M.twist L n)) from
    fun M hm => eventually_acyclic (fun i => h i M hm)
  apply descend
  · obtain ⟨d,h⟩ := HigherAPI.cd f
    exact ⟨d,fun i hi M _ => Eventually.of_forall fun _ => h _ (by omega) _⟩
  · intro i ih M hm
    obtain ⟨m,d,a,ha⟩ := epi_twist hl hm
    have hk := (finite_twist (finite_free X (Fin d)) L m).subobject (noeth X) (kernel.ι a)
    have hs : Tendsto (fun n => m + n) atTop atTop := by
      refine tendsto_atTop.mpr fun y => ?_
      filter_upwards [eventually_ge_atTop (y-m)] with n hn
      omega
    filter_upwards [ih _ hk, hs.eventually hv] with n ik iv
    exact ((HigherAPI.les f).data.exact₃ ((SEPair.kernel a).twist L n) (i+1)).isZero
      ((vanishes_free (iv i) (Fin d)).of_iso
        ((rpush f (i+1)).mapIso ((free X (Fin d)).twistAddIso L m n))) ik

omit [HigherAPI] in
private lemma progress {P : ℤ → Prop} {e : ℤ} (he : 0 < e)
    (base : ∀ m ∈ Finset.Ico 0 e, P m)
    (step : ∀ m, 0 ≤ m → P m → P (e + m)) (m : ℤ) (hm : 0 ≤ m) : P m := by
  induction h : m.toNat using Nat.strong_induction_on generalizing m with
  | h n ih =>
    rcases lt_or_ge m e with h' | h'
    · exact base _ (Finset.mem_Ico.mpr ⟨hm,h'⟩)
    · have : P (m-e) := ih (m-e).toNat (by omega) _ (by omega) rfl
      simpa using step (m-e) (by omega) this

private lemma combined_core (hl : High f L)
    {e : ℤ} (he : 0 < e) (hg : (L'.pow e).sheaf.Generated) :
    ∀ i (M : QC X), M.IsFinite → ∀ᶠ n in atTop, ∀ m, 0 ≤ m →
      IsZero ((rpush f (i+1)).obj ((M.twist L' m).twist L n)) := by
  apply descend
  · obtain ⟨d,h⟩ := HigherAPI.cd f
    exact ⟨d,fun i hi M _ => Eventually.of_forall fun _ _ _ => h _ (by omega) _⟩
  intro i ih M hm
  obtain ⟨d,b,hb⟩ := epi_free (finite_line _) hg
  let a : (free X (Fin d)).tensor M ⟶ M.twist L' e :=
    (tensorRight M).map b ≫ (tensorComm _ _).hom
  have : Epi a := by unfold a; infer_instance
  have hk := ((finite_free X (Fin d)).tensor hm).subobject (noeth X) (kernel.ι a)
  have base : ∀ᶠ n in atTop, ∀ m ∈ Finset.Ico 0 e,
      ((M.twist L' m).twist L n).AcyclicOver f :=
    (eventually_all_finset _).mpr fun m _ => hl _ (finite_twist hm L' m)
  filter_upwards [base, ih _ hk] with n h0 h1
  refine progress he (fun m h => h0 m h i) (fun m hm h => ?_)
  have ses := ((SEPair.kernel a).twist L' m).twist L n
  have ex := (HigherAPI.les f).data.exact₃ ses (i+1)
  let iso := twIso (M.twistAddIso L' e m) L n
  refine (ex.isZero ?_ (h1 m hm)).of_iso ((rpush f (i+1)).mapIso iso.symm)
  exact (vanishes_free h (Fin d)).of_iso ((rpush f (i+1)).mapIso
    (twIso (tensorAssoc _ _ _) L n ≪≫ tensorAssoc _ _ _))

lemma High.combined (hl : High f L)
    {e : ℤ} (he : 0 < e) (hg : (L'.pow e).sheaf.Generated)
    (hm : M.IsFinite) :
    ∀ᶠ n in atTop, ∀ m, 0 ≤ m → ((M.twist L n).twist L' m).AcyclicOver f := by
  refine eventually_acyclic_all fun i => ?_
  filter_upwards [combined_core hl he hg i M hm] with n h m hm
  exact (h m hm).of_iso ((rpush f (i+1)).mapIso (swapTwist M L L' n m))

end SerreProof
end OAI.NumberTheory.Langlands.AG
