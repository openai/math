module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Cell
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Speed
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rays.Pressure
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.PrismCore
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Ctrl.Tame
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.PathTame


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory

namespace BSD.P4.Ribbon

open Wide _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

variable {C : Context} {I : Type} {u : I → ℝ}

open Depth RCat Atlantic Rays Log

variable {v : I → ℝ} {X : I → Ribbon} (hx : Speed C u v X)

namespace Speed

lemma local_tame {p : I → Place ℚ} (hp : Moderate u (fun i => (p i).sizeR)) :
    RTame C.tame u (fun i => ((hx.valid i).atl.LA (p i)).seq) :=
  let ⟨_,e,h⟩ := hx.exists_ctrl
  ((h.frame_tame.mono e).band hp).obj.LA

lemma sum_pressure {A : I → Type} [∀ i, Fintype (A i)]
    {f : ∀ i, A i → ((hx.valid i).atl ⟶ (hx.valid i).atl)}
    (hc : Moderate u (fun i => Fintype.card (A i)))
    (h : Pressure (fun j : Σ i, A i => u j.1) (fun j => v j.1) 0 (fun j => f j.1 j.2)) :
    Pressure u v 0 (fun i => ∑ a, f i a) := by
  obtain ⟨_,h⟩ := h
  refine ⟨_,h.nonneg,?_,?_⟩
  · intro J s w e p hp
    have t := ((hx.comp s).mono e).local_tame hp
    apply Shift.zero_iff.mpr
    simp only [Atlantic.Hom.localMap_sum,MatSystem.mat_sum]
    exact RWt.sum t t ((hc.comp s).mono e)
      ((h.shiftTest (fun j : Σ i, A (s i) => ⟨_,j.2⟩) (e.comp Sigma.fst)
        (hp.comp Sigma.fst)).rwt)
  intro i p hp k
  rw [Hom.finiteMap_sum]
  exact .sum _ _ (fun a => h.allows ⟨i,a⟩ ..)

private lemma chain_cost {A : Ocean C} {n : ℕ} {f : Fin n → (A ⟶ A)}
    {p : Place ℚ} {hp : p ≠ .infinite ()} {r : ℝ}
    (h : ∀ i k, ((f i).finiteMap p hp).Allows k (k-r)) (k : ℝ) :
    ((chain (X:=fun _ => A) f).finiteMap p hp).Allows k (k - n*r) := by
  induction n generalizing k with
  | zero => rw [chain_nil]; exact .id _ (by simp)
  | succ n ih =>
    rw [chain_cons, show k - ((n+1 : ℕ) : ℝ) * r = k - r - n*r by push_cast; ring]
    exact (h _ k).comp (ih (f:=fun i => f (tgt i)) (fun _ => h _) (k-r))

lemma chain_pressure {n : I → ℕ}
    {f : ∀ i, Fin (n i) → ((hx.valid i).atl ⟶ (hx.valid i).atl)}
    (hc : Poly u (fun i => n i)) (hv : ExpLin v (fun i => n i))
    (h : Pressure (fun j : Σ i, Fin (n i) => u j.1) (fun j => v j.1) 0 (fun j => f j.1 j.2)) :
    Pressure u v 0 (fun i => chain (X:=fun _ => (hx.valid i).atl) (f i)) := by
  obtain ⟨c,h⟩ := h
  obtain ⟨a,ha,b⟩ := le_rate (hv.mul (rate_expLin v c))
  let d := max c a
  refine ⟨d,ha.trans (le_max_right ..),?_,?_⟩
  case refine_2 =>
    intro i p hp k
    exact (chain_cost (fun j => h.allows ⟨i,j⟩ p hp) k).mono le_rfl
      (sub_le_sub_left ((b i).trans (rate_mono _ (le_max_right ..))) k)
  intro J s w e p hp
  have x := (hx.comp s).mono e
  have g := ((h.mono (le_max_left c a)).shiftTest
    (fun j : Σ i, Fin (n (s i)) => ⟨_,j.2⟩) (e.comp Sigma.fst) (hp.comp Sigma.fst)).rwt
  refine Shift.zero_iff.mpr ((RWt.chain_bound
    (X:=fun i _ => ((hx.valid (s i)).atl.LA (p i)).seq)
    (l:=fun i _ => beam (v (s i)) d)
    (F:=fun i j => ((f (s i) j).localMap (p i)).mat)
    ((hc.comp s).mono e) (x.local_tame hp) g
    (beam_regular (x.poly.comp Sigma.fst) _) (fun n => (n rfl).elim)
    (beam_regular x.poly d) (fun _ => by constructor <;> simp)).congr fun i => ?_)
  change _ = MatSystem.Hom.mat ((localFunctor (p i)).map _)
  rw [map_chain,MatSystem.mat_chain]

private lemma cut_chain {A : Ocean C} {D : Finset ℝ} (P : SectorProj D A)
    {n} {s : Fin n → Times} (h : ∀ i, IsSector D (s i)) :
    P.cut (⋂ i, s i) = chain (X:=fun _ => A) (fun i => P.cut (s i)) := by
  induction n with
  | zero => simp [P.univ]
  | succ n ih =>
    have e : (⋂ i, s i) = s fstV ∩ ⋂ i, s (tgt i) := by
      ext z
      simp [tgt_eq,Fin.forall_fin_succ]
    rw [e,P.inter (h _) (.iInter fun i => h (tgt i)),chain_cons,
      ih (s:=fun i => s (tgt i)) (fun i => h _)]

private lemma split {D : Finset ℝ} {s} (r : RectSector D s) :
    ∃ t : Fin (D.card * D.card) → Times, (∀ i, IntervalSector D (t i)) ∧ s = ⋂ i, t i := by
  let e : Fin (D.card * D.card) ≃ D × D := (Fintype.equivFinOfCardEq (by simp)).symm
  obtain ⟨f,h,rfl⟩ := r
  refine ⟨_,fun i => .wall (e i).1.property (e i).2.property (h (e i).1 (e i).2),?_⟩
  ext z
  simp [e.forall_congr_right (q:=fun p => z p.1 - z p.2 ∈ f p.1 p.2)]

variable (P : ∀ i, SectorProj (X i).star.face (hx.valid i).atl)
  (hp : ∀ {J : Type} (w : J → I) (s : J → Times),
    (∀ i, IntervalSector (X (w i)).star.face (s i)) →
    Pressure (fun i => u (w i)) (fun i => v (w i)) 0 (fun i => (P (w i)).cut (s i)))
  {s : I → Times}

include hp in
private lemma rect_mosaic (hs : ∀ i, RectSector (X i).star.face (s i)) :
    Pressure u v 0 (fun i => (P i).cut (s i)) := by
  choose t ht e using fun i => split (hs i)
  rw [funext e, funext fun i => cut_chain (P i) (fun j => (ht i j).isSector)]
  exact hx.chain_pressure
    ((hx.face_card.mul hx.face_card).congr (fun _ => by simp))
    ((hx.face_card_v.mul hx.face_card_v).congr (fun _ => by simp))
    (hp Sigma.fst _ fun j => ht j.1 j.2)

/-- Moderate Boolean cost. -/
def Mosaic (X : I → Ribbon) (u : I → ℝ) (s : I → Times) : Prop :=
  ∃ n : I → ℕ, Moderate u (fun i => (n i : ℝ)) ∧ ∀ i, WallBudget (X i).star.face (s i) (n i)

lemma Mosaic.sector (h : Mosaic X u s) (i) : IsSector (X i).star.face (s i) :=
  (h.choose_spec.2 i).isSector

include hx in
lemma mosaic_rect (hs : ∀ i, RectSector (X i).star.face (s i)) : Mosaic X u s :=
  ⟨_,((hx.face_card.mul hx.face_card).moderate.congr (fun _ => by simp)),fun i => (hs i).budget⟩

include hp in
lemma mosaic (b : Mosaic X u s) :
    Pressure u v 0 (fun i => (P i).cut (s i)) := by
  obtain ⟨n,a,r⟩ := b
  choose d k t g e using fun i => (r i).cells
  have few : Moderate u (fun i => Fintype.card (d i)) := by
    refine ((hx.face_card.mul hx.face_card).mul a.ell).exp.of_le' (fun i => ?_)
    rw [← Nat.cast_mul, Real.exp_nat_mul, exp_ell]
    simpa [add_comm] using (Nat.cast_le (α:=ℝ)).mpr (k i)
  have sum (i) : (P i).cut (s i) = ∑ t : d i, (P i).cut t := by
    rw [← e,(P i).biUnion (fun _ ht => (t i _ ht).isSector) (g i)]
    exact (Finset.sum_attach _ _).symm
  rw [funext sum]
  exact hx.sum_pressure few ((hx.comp Sigma.fst).rect_mosaic (fun i => P i.1)
    (fun w => hp (Sigma.fst ∘ w)) (fun i => t i.1 _ i.2.property))

/-- Every Boolean combination fits, after boosting just the
ordinary parameter. So e.g. a single basic fee works on *all*
sectors (index over those; boost only u). -/
lemma mosaic_larger (hs : ∀ i, IsSector (X i).star.face (s i)) :
    ∃ w, Poly w u ∧ Mosaic X w s := by
  choose n h using fun i => (hs i).exists_budget
  let w i := |u i| + (n i : ℝ)
  exact ⟨w,(Poly.refl w).of_le' (fun _ => by simp [w]),n,
    (Poly.refl w).moderate.of_le' (fun _ => by simp [w]),h⟩

end Speed
end BSD.P4.Ribbon

end OAI.NumberTheory.BirchSwinnertonDyer
