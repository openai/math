module

public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Film.FilmMove

/-!
# A spare chip in the film
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox

open Filter hiding map_inf map_sup map_bot map_top
open _root_.Topology _root_.MeasureTheory


namespace Film

variable {K : Type} [Group K] [TopologicalSpace K] [MeasurableSpace K] [BorelSpace K]
    [IsTopologicalGroup K] [CompactSpace K]
  {ι I : Type} [Fintype I] {U : UFrame ι} {T : ι → Tray K I}
  {w : Shape I} {R : ∀ n, Rack (T n) w}
  (X : Film U R) {c : ∀ n, (T n).C}
  (hc : ∀ n, c n ∉ Set.range (T n).c)
  {A F : Light K}

lemma spare_compl (i) (h : ∀ n, A.mass ≤ (T n).v (c n)) :
    ∃ x, IsCompl (X.spare c hc i A) x := by
  choose y hy using fun n => (R n).spare_compl (hc n) i (h n)
  exact ⟨_, X.compl (.of_forall hy)⟩

lemma spare_mono (i) (le : A ≤ F) (h : ∀ n, F.mass ≤ (T n).v (c n)) :
    X.spare c hc i A ≤ X.spare c hc i F :=
  X.mono (.of_forall fun n => (R n).spare_mono _ _ le (h n))

section

variable {V : ι → Tray K I} {R₀ : ∀ n, Rack (V n) w}
  {f : I ↪ I} {a : I → TimeGroup K} {r : ∀ n, (V n).Route (T n) f a}
  (Z : Film U R₀) (p : ∀ n, (R₀ n).Placement (R n) (r n))
  (out : ∀ n, c n ∉ Set.range (r n).g)

include out

lemma spare_distrib (i) (h : ∀ n, A.mass ≤ (T n).v (c n)) (x y) :
    X.spare c hc i A ⊓ Z.pad X p (x ⊔ y) =
      (X.spare c hc i A ⊓ Z.pad X p x) ⊔ (X.spare c hc i A ⊓ Z.pad X p y) := by
  obtain ⟨x,rfl⟩ := Z.onto x
  obtain ⟨y,rfl⟩ := Z.onto y
  rw [map_sup,pad_cls,pad_cls,X.sup_cls,spare,X.inf_cls,X.inf_cls,X.inf_cls,X.sup_cls]
  refine X.cong (.of_forall fun n => ?_)
  exact (R n).spare_distrib _ _ (h n) (by simp)
    ((p n).spare_built (hc n) (out n) _) ((p n).spare_built (hc n) (out n) _)

lemma spare_product (i) {b : ℝ} (hb : ∀ n, (T n).v (c n) = b) (h : A.mass ≤ b)
    (x) :
    rk (X.spare c hc i A ⊓ Z.pad X p x) = A.mass / b * rk x := by
  have e : rk (Z.pad X p x) = rk x := by
    rw [Z.rank_pad,div_self w.vol_pos.ne',one_mul]
  obtain ⟨x,rfl⟩ := Z.onto x
  rw [← e,spare,pad_cls,X.inf_cls]
  refine tendsto_nhds_unique_of_eventuallyEq (X.limit _) ((X.limit _).const_mul _)
    (.of_forall fun n => ?_)
  dsimp only
  rw [(R n).spare_product _ _ (by rwa [hb]) (by simp)
    ((p n).spare_built (hc n) (out n) _), hb, mul_left_comm]

end

variable [SecondCountableTopology K] {S : Site K} (h : ∀ n, (R n).Counts w (T n).v S)

include h

lemma spare_power (i j) {b : ℝ} (hb : ∀ n, (T n).v (c n) = b) (hf : A.mass + F.mass ≤ b)
    (hd : i = j → Disjoint (tsupport A) (tsupport F)) :
    rk (X.spare c hc i A ⊓ X.spare c hc j F) ≤ w.vol / w i * (S.query i j A F / b) := by
  rw [spare,spare,X.inf_cls, div_mul_eq_mul_div,mul_div_assoc, ← div_le_iff₀' w.vol_pos]
  refine le_of_tendsto (X.frac _) (.of_forall fun n => ?_)
  rw [← hb n]
  exact (R n).spare_upper (h n) (hc n) i j A F (by rwa [hb]) hd

lemma spare_self (i) (ha : ∀ n, A.mass ≤ (T n).v (c n)) (hf : ∀ n, F.mass ≤ (T n).v (c n))
    {Y : Light K} (hy : Y.Away) (hs : A.Clears F Y) :
    X.spare c hc i A ⊓ X.axis i (S.depth Y) ≤ X.spare c hc i F := by
  rw [spare,axis,X.inf_cls]
  exact X.mono (.of_forall fun n => (R n).spare_self (h n) (hc n) i A F Y (ha n) (hf n) hy hs)

end Film

end OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox
