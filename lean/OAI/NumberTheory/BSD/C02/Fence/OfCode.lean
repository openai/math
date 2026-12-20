module

public import OAI.NumberTheory.BSD.C02.Fence.Defs

/-!
# Coding separation requests

`MSeparates.of_codes` permits handling only standard-sized requests.
The conjugacy of mix operations under copy reindexing is read in a
window representation. The assembly/fusion of blocks under copy
reindexing then follows from stack laws and coherence.
-/

namespace OAI.NumberTheory.BSD.C02

noncomputable section

open HeckeWeil G AR BSD.Sep
open Win

private lemma act_perm (V : Type 1) [AddCommGroup V] [Module ℚ V]
    (I J : Slots) (e : I ≃ J)
    (M : Matrix I I ℚ) (N : Matrix J J ℚ) (h : ∀ i j, M i j = N (e i) (e j)) :
    let f := LinearEquiv.piCongrLeft' ℚ (fun _ => V) e
    (Win.act V N).comp f.toLinearMap = f.toLinearMap.comp (Win.act V M) := by
  intro f
  apply LinearMap.ext
  intro x
  funext i
  obtain ⟨i, rfl⟩ := e.surjective i
  change (∑ j, N (e i) j • x (e.symm j)) =
    (∑ j, M (e.symm (e i)) j • x j)
  rw [← e.sum_comp]
  simp_rw [e.symm_apply_apply, h]

private lemma rep_mix_perm {B : Box.{1}} (r : Box.Rep B)
    (I J : Slots) (e : I ≃ J) (g : I.GLQ) (k : J.GLQ)
    (h : ∀ i j, mat I g i j = mat J k (e i) (e j)) (z : B I) :
    B.mix J k (B.perm I J e z) = B.perm I J e (B.mix I g z) := by
  apply r.inj J
  rw [r.enc.map_mix, r.enc.map_perm, r.enc.map_perm, r.enc.map_mix]

  let f := LinearEquiv.piCongrLeft' ℚ (fun _ => r.V) e
  let M := mat I g
  let N := mat J k
  let V := r.V
  let Z : Submodule ℚ (I → V) := r.enc I z
  change (Z.map f.toLinearMap).map (Win.act V N) =
    (Z.map (Win.act V M)).map f.toLinearMap
  rw [← Submodule.map_comp, ← Submodule.map_comp, act_perm V I J e M N h]

variable {F : Frame} [Copies F] {A : F} {W : Web F} [Lat W] [Blocks W]

private abbrev actSlots (I J : Slots) (e : I ≃ J) (A : F) :
    F.copy I ▣ A ⟶ᵍ F.copy J ▣ A := F.perm I J e ⊠ᵍ F.id A

private lemma mix_perm [Windows W] (I J : Slots) (e : I ≃ J) (g : I.GLQ) (k : J.GLQ)
    (h : ∀ i j, mat I g i j = mat J k (e i) (e j))
    {x y : W A} (hxy : x ≤ y)
    {z : W (F.copy I ▣ A)} (hz : z ∈ Set.Icc (diag I x) (diag I y)) :
    mix J k (actSlots I J e A ▷ᵍ z) = actSlots I J e A ▷ᵍ mix I g z := by
  obtain ⟨r⟩ := Windows.rep hxy
  let Z : box hxy I := ⟨z, hz⟩
  exact congrArg Subtype.val (rep_mix_perm r I J e g k h Z)

private lemma actSlots_fuse (I J K L : Slots) (e : I ≃ J) (d : K ≃ L) (A : F) :
    (F.perm I J e ⊠ᵍ actSlots K L d A ≫ᵍ fuse J L A)
      = (fuse I K A ≫ᵍ actSlots (I.prod K) (J.prod L) (e.prodCongr d) A) := by
  apply F.faithful
  intro ω z
  obtain ⟨⟨i, z'⟩, rfl⟩ := F.pack.surjective z
  obtain ⟨⟨k, a⟩, rfl⟩ := F.pack.surjective z'
  obtain ⟨i, rfl⟩ := (F.write I ω).surjective i
  obtain ⟨k, rfl⟩ := (F.write K ω).surjective k
  simp only [actSlots, fuse, Frame.eval_seq, Frame.eval_par, Copies.eval_perm,
    Frame.eval_id, Frame.eval_inv_assoc, Copies.eval_fuse]
  rw [F.eval_perm]
  rfl

private lemma reps_natural {D E : Slot} (g : Gate D) (k : Gate E)
    (p : D ≃ E) (e : g.k ≃ k.k) (x : W (F.copy D.slots ▣ A)) :
    k.mReps (actSlots D.slots E.slots p A ▷ᵍ x) =
      actSlots (g.k.slots.prod D.slots) (k.k.slots.prod E.slots) (e.prodCongr p) A ▷ᵍ
        g.mReps x := by
  unfold Gate.mReps
  rw [Blocks.stack_const, Blocks.stack_const, ← Web.act_seq,
    ← actSlots_fuse, Web.act_seq, Web.act_par, Web.act_zero]

private lemma disp_natural [Windows W] {D E : Slot} (g : Gate D) (k : Gate E)
    (p : D ≃ E) (e : g.k ≃ k.k)
    (h : ∀ i j, g.mat i j = k.mat (e.prodCongr p i) (e.prodCongr p j))
    {u v : W A} (huv : u ≤ v)
    {x : W (F.copy D.slots ▣ A)} (hx : x ∈ Set.Icc (diag D.slots u) (diag D.slots v)) :
    k.mDisp (actSlots D.slots E.slots p A ▷ᵍ x) = g.mDisp x := by
  have hb := bounds_block g.k.slots D.slots u v (fun _ => ⟨x, hx⟩)
  unfold Gate.mDisp
  rw [reps_natural g k p e, mix_perm _ _ _ g.glq _ _ huv (z := g.mReps x) hb, Web.dist_act]
  rw [g.mat_glq, k.mat_glq]
  exact h

private lemma swap_mat_congr {D E : Slot} (p : D ≃ E) (i j : D × D) :
    (Gate.swap D).mat i j = (Gate.swap E).mat (p.prodCongr p i) (p.prodCongr p j) := by
  classical
  rw [Gate.swap_mat, Gate.swap_mat]
  have e : (p.prodCongr p i).swap = p.prodCongr p i.swap := rfl
  simp only [e, Equiv.apply_eq_iff_eq]

private lemma err_congr {D E : Slot} (g : Gate D) (k : Gate E)
    (p : D ≃ E) (e : g.k ≃ k.k) : g.err = k.err := by
  unfold Gate.err
  rw [Fintype.card_congr p, Fintype.card_congr e]

private lemma diag_zero_shift (I : Slots) (u : ℝ) :
    diag I (shift (0 : W A) u) = shift 0 u := by
  unfold diag
  rw [Blocks.stack_shift (x := fun _ => 0), Blocks.stack_const, Web.ten_zero]

private structure Copy (r t : Sep.Request) where
  p : r.D ≃ t.D
  e (i : Fin 3) : (r.gate i).k ≃ (t.gate i).k
  ε : r.ε = t.ε
  mat (i : Fin 3) (j l) :
    (r.gate i).mat j l = (t.gate i).mat ((e i).prodCongr p j) ((e i).prodCongr p l)

private lemma mp_copy [Windows W] {s : Schedule} {r t : Sep.Request} (c : Copy r t)
    {x : W (F.copy r.D.slots ▣ A)} (h : MPieces s r x) :
    MPieces s t (actSlots r.D.slots t.D.slots c.p A ▷ᵍ x) := by
  have huv := monotone_shift (0 : W A) (neg_le_self s.pos.le)
  have hx : x ∈ Set.Icc (diag r.D.slots (shift (0 : W A) (-s.K)))
      (diag r.D.slots (shift (0 : W A) s.K)) := by
    rw [diag_zero_shift, diag_zero_shift]
    exact ⟨h.lower, h.upper⟩
  let hp := bounds_perm r.D.slots t.D.slots c.p _ _ ⟨_, hx⟩
  rw [diag_zero_shift, diag_zero_shift] at hp
  refine ⟨hp.1, hp.2, ?_, ?_⟩
  · rw [disp_natural (Gate.swap r.D) (Gate.swap t.D) c.p c.p (swap_mat_congr c.p) huv hx]
    exact h.swap
  · intro i
    rw [disp_natural (r.gate i) (t.gate i) c.p (c.e i) (c.mat i) huv hx, ← c.ε,
      ← err_congr (r.gate i) (t.gate i) c.p (c.e i)]
    exact h.gate i

private lemma bij_submatrix {X Y : Type} [Fintype X] [Fintype Y] (e : X ≃ Y)
    (M : Matrix Y Y ℚ) (hb : Function.Bijective M.mulVec) :
    Function.Bijective (M.submatrix e e).mulVec := by
  let f := Equiv.arrowCongr e (Equiv.refl ℚ)
  have h : (M.submatrix e e).mulVec = f.symm ∘ M.mulVec ∘ f := by
    funext x i
    change (∑ j, M (e i) (e j) * x j) = ∑ j, M (e i) j * x (e.symm j)
    rw [← e.sum_comp]
    simp_rw [e.symm_apply_apply]
  rw [h]
  exact f.symm.bijective.comp (hb.comp f.bijective)

private lemma exists_copy (r : Sep.Request) : ∃ c : Sep.Code, Nonempty (Copy c.request r) := by
  let n (D : Slot) : ℕ+ := ⟨_, Fintype.card_pos (α := D)⟩
  let eq (D : Slot) : Fin (n D) ≃ D := (Fintype.equivFin D).symm
  let e (i : Fin 3) := (eq (r.gate i).k).prodCongr (eq r.D)
  let c : Sep.Code := {
    ε := r.ε, ε_pos := r.ε_pos
    d := n r.D, large := r.large, power := r.power
    k i := n (r.gate i).k, small i := (r.gate i).small
    mat i := (r.gate i).mat.submatrix (e i) (e i)
    bij i := bij_submatrix _ _ (r.gate i).bij }
  exact ⟨c, ⟨⟨eq _, fun i => eq _, rfl, fun _ _ _ => rfl⟩⟩⟩

/-- Suffices to supply separating flags on finite ordinal requests. -/
public theorem MSeparates.of_codes {P : Type} {ν : P → ℝ} {s : Schedule} {S : Stage ν}
    [Windows S.X]
    (h : ∀ c : Sep.Code, s.Allows c.request →
      ∃ (A : S.F) (x : S.X (S.F.copy c.request.D.slots ▣ A)),
        S.h x ≤ 0 ∧ MPieces s c.request x) :
    MSeparates s S := by
  intro r hr
  obtain ⟨c, ⟨e⟩⟩ := exists_copy r
  have hc : s.Allows c.request := by
    unfold Schedule.Allows
    rw [e.ε, Fintype.card_congr e.p]
    exact hr
  obtain ⟨A, x, hx, hmp⟩ := h c hc
  exact ⟨A, _, (S.isHeight.h_act _ _).trans_le hx, mp_copy e hmp⟩

end
end OAI.NumberTheory.BSD.C02
