module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Masks.Unary
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Masks.Diagonal
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.PushPull
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Exact
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pole.Pins

/-!
# Recovery matrices in canvas coordinates

Global recovery at a fixed price ('rough' to allow possible
later improvements). We need the splitting compatible across
global and local readings; build Laurent operators on the local side.
The rank loss disappears here.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Masks
open P2 P3.Jets Count Filter SharedCat _root_.CategoryTheory CategoryTheory Limits

variable {F : Level}

variable {I : Type} [Fintype I]

open Classical in
structure Gear (u : Factorial) (F : Level) (A : Program Unit)
    (T : Table (A.P ()) (A.a ()) I) where
  rough : Pole
  nonneg : 0 ≤ rough
  valid : rough.Valid F
  rows : I → ℕ → ℕ
  rows_asymp (i : I) : (A.canvas u F).Rows (rows i) (T.dep i)
  part : I → Mat (A.coords u F) (A.coords u F)
  fee (i) : MatBound ((A.canvas u F).scale Unit) F rough (part i)
  total : dimVol ((A.canvas u F).scale Unit)
    (fun n => ((∑ i, part i n) - 1).rank) = 0
  kills (i) : ∀ᶠ n in u.f, ∀ x,
    (Canvas.matrix A.P A.a () (T.pt i) n 0 (rows i n)).mulVec x = 0 →
    (part i n).mulVec x = 0

namespace Gear
variable {A : Program Unit} {T : Table (A.P ()) (A.a ()) I} {u : Factorial}

private lemma choose_at {X : ℕ → Type} [∀ n, Nonempty (X n)] {p : ∀ n, X n → Prop}
    (h : ∀ᶠ n in u.f, ∃ x, p n x) :
    ∃ x : ∀ n, X n, ∀ᶠ n in u.f, p n (x n) := by
  choose! x hx using fun n (h : ∃ x, p n x) => h
  exact ⟨x,h.mono hx⟩

private lemma loss0 (A : Program Unit) (F) {m : ℕ → ℕ} {ε : ℕ → ℝ}
    (lim : Tendsto ε u.f (nhds 0)) (h : ∀ᶠ n in u.f, m n ≤ ε n * n.factorial) :
    dimVol ((A.canvas u F).scale Unit) m = 0 := by
  have hz : Tendsto (fun n => (m n : ℝ) / (n.factorial : ℝ) ^ Nat.card Unit) u.f (nhds 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim
    · exact .of_forall fun n => by positivity
    · filter_upwards [h] with n hn
      simpa using (div_le_iff₀ (by exact_mod_cast n.factorial_pos)).mpr hn
  simpa [dimVol] using ((A.canvas u F).normalized_tendsto Unit hz).limUnder_eq

lemma available (u : Factorial)
    (h : T.Full) {F₀ E c} (recov : T.Rec F₀ E c) (hc : 0 ≤ c)
    (hF : F₀ ≤ F) (hv : c.Valid F) :
    ∃ g : Gear u F A T, g.rough = c := by
  classical
  obtain ⟨ε,pos,lim,hev⟩ := diagonal_seq le_rfl _ recov
  have limit := lim.mono_left u.toFilter_le
  obtain ⟨R,hg⟩ := choose_at (hev.filter_mono u.toFilter_le)
  refine ⟨⟨c,hc,hv, fun i n => ⌊n.factorial * (T.dep i + ε n)⌋₊,
    ?_, fun i n => (R n i).submatrix (un_addr A n) (un_addr A n), ?_, ?_, ?_⟩, rfl⟩
  · intro i
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      ((Canvas.Rows.rows (A.canvas u F) (T.dep i)).mono_right ?_)
      (show Tendsto (fun n => T.dep i + ε n) u.f (nhds (T.dep i)) by
        simpa using limit.const_add (T.dep i)) ?_ ?_
    · rw [posPart_of_nonneg (h.dep_pos i).le]
    · intro n; dsimp [Canvas.rows]; gcongr; exact le_add_of_nonneg_right (pos n).le
    · intro n; dsimp
      rw [div_le_iff₀' (by exact_mod_cast n.factorial_pos)]
      exact Nat.floor_le (mul_nonneg (by positivity) (add_nonneg (h.dep_pos i).le (pos n).le))
  · intro i
    refine ⟨hg.mono (fun n hn _ => hF (hn.2 i _ _).1), fun x δ hδ => ?_, ?_⟩
    · exact (hg.and (limit.eventually (gt_mem_nhds hδ))).mono fun n hn _ =>
        ((hn.1.2 i _ _).2 x).trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
          (by gcongr; split; exact hn.2.le; exact hδ.le) (by positivity)))
    · refine ⟨E ∪ c.finite_baseSupport.toFinset, hg.mono fun n hn _ x hx =>
        ((hn.2 i _ _).2 x).trans ?_⟩
      simp only [Finset.mem_union, Set.Finite.mem_toFinset, not_or] at hx
      have h0 : c (.inl x) = 0 := by
        by_contra hr
        exact hx.2 (Pole.mem_baseSupport hr)
      simp [hx.1,h0]
  · refine loss0 A F limit (hg.mono fun n hn => le_trans ?_ hn.1.loss)
    rw [Nat.cast_le]
    refine le_trans ?_ (Matrix.rank_submatrix_le _ (un_addr A n) (un_addr A n))
    apply le_of_eq
    congr 1
    ext
    simp [Matrix.sum_apply, Matrix.one_apply]
  · refine fun i => hg.mono fun n hn x hx => ?_
    refine (Matrix.submatrix_mulVec_equiv (R n i) x (un_addr A n) (un_addr A n)).trans ?_
    erw [hn.1.kills, Function.comp_def]
    · rfl
    · rw [Canvas.matrix_mulVec_zero, Canvas.strip_zero] at hx
      exact hx Classical.ofNonempty

variable (G : Gear u F A T)

open Classical in
def pick (S : Set I) : Mat (A.coords u F) (A.coords u F) :=
  ∑ i ∈ S.toFinset, G.part i

lemma pick_fee (S) : MatBound ((A.canvas u F).scale Unit) F G.rough (G.pick S) := by
  classical
  unfold pick
  induction S.toFinset using Finset.induction with
  | empty => rw [Finset.sum_empty]; exact .zero
  | @insert i _ hi ih => rw [Finset.sum_insert hi]; exact (G.fee i).add ih


open Classical in
lemma pick_loss (S) :
    dimVol ((A.canvas u F).scale Unit)
      (fun n => (G.pick S + G.pick Sᶜ - 1) n |>.rank) = 0 := by
  simpa [pick, Set.toFinset_compl, Finset.sum_add_sum_compl] using G.total

variable (z : Place F)

abbrev Loc (M : Mat (A.coords u F) (A.coords u F)) := localMat F z M

lemma loc_add (M N : Mat (A.coords u F) (A.coords u F)) :
    Loc z (M+N) = Loc z M + Loc z N := by
  ext; exact map_add (localize F z) _ _

def turn (h : ℝ) (S : Set I) :
    (A.run u F z).L h ⟶ (A.run u F z).L (h+G.rough.down F z) :=
  laur (A.coords u F) (A.coords u F) F z _ _ (Loc z (G.pick S))

lemma pick_loc (h : ℝ) (S) :
    LocalMatBound ((A.canvas u F).scale Unit) (h+G.rough.down F z - h) (Loc z (G.pick S)) := by
  rw [add_sub_cancel_left]
  exact (G.pick_fee S).loc z

lemma up (h : ℝ) : h ≤ h+G.rough.down F z :=
  le_add_of_nonneg_right (Pole.down_nonneg G.nonneg z)


private lemma rank_loc {D : Type} [Fintype D] (X : Matrix D D Qbar)
    (mem : ∀ i j, X i j ∈ F.toIntermediateField) :
    (X.map (localize F z)).rank = X.rank := by
  let Y : Matrix D D F := Matrix.of fun i j => ⟨X i j,mem i j⟩
  have : X.map (localize F z) = Y.map (algebraMap F z.Completion) := by
    ext i j
    exact localize_coe F z (Y i j)
  rw [this, Linear.rank_map]
  exact (Linear.rank_map Y (algebraMap F Qbar)).symm

private lemma laur_loss {σ : Scale} {c : Coords σ} {X : Mat c c} {p : Pole}
    (fee : MatBound σ F p X) (loss : dimVol σ (fun n => (X n).rank) = 0) (h : ℝ) :
    laur c c F z h (h+p.down F z) (localMat F z X) = 0 := by
  let U : Spaces c z.Completion := fun n => (localMat F z X n).mulVecLin.range
  have hz : dimVol σ (fun n => Module.finrank z.Completion (U n)) = 0 := by
    refine Eq.trans ?_ loss
    unfold dimVol limUnder
    congr 1
    apply Filter.map_congr
    filter_upwards [fee.mem] with n hn
    rw [show Module.finrank z.Completion (U n) = (X n).rank from
      rank_loc z _ (fun i j => hn (i,j))]
  apply Subobject.image_eq_bot_iff.mp
  refine bot_unique (le_trans (laur_le_span (V := U) (by simpa using fee.loc z)
    (.of_forall fun n x => ⟨x,rfl⟩)) ?_)
  refine (Run.le_iff_image _).mpr fun d => ?_
  rw [Run.image_bot, Coords.image_span, le_bot_iff, ← size_eq_zero, size_slotSpan,
    hz, zero_mul, zero_mul]

lemma turn_compl (h S) :
    G.turn z h S + G.turn z h Sᶜ = (A.run u F z).incl (G.up z h) := by
  classical
  have eq : Loc (A := A) (u := u) z 1 = 1 := by
    ext
    simp [Loc, localMat, Matrix.one_apply, apply_ite (localize F z)]
  let X := G.pick S + G.pick Sᶜ - 1
  have fee : MatBound _ F G.rough X :=
    ((G.pick_fee S).add (G.pick_fee Sᶜ)).sub (.mono .one G.nonneg)
  rw [turn, turn, ← laur_add (G.pick_loc z h S) (G.pick_loc z h Sᶜ), ← loc_add,
    show G.pick S + G.pick Sᶜ = X + 1 by simp [X], loc_add, eq,
    laur_add (by simpa using fee.loc z) (.mono .one (sub_nonneg.mpr (G.up z h))),
    laur_loss z fee (G.pick_loss S), zero_add, laur_one (G.up z h)]

end Gear
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Masks
