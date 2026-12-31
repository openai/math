module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.SleeveAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Wire.NeedleWire
import OAI.NumberTheory.Langlands.CohNat

/-!
# Coherent yaw from coil coordinates
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Down

open ED ED.Torsion ED.Code Mirror Spindle Var Hull.Cross
open scoped Ac Space

variable [Division] [TorsionData] [Phases]


namespace Sleeve

variable {D : Ac.{0}}

open scoped Classical in
def axisZ {n : Type} (i : n) : n → ℤ := Pi.single i 1

omit [Division] [TorsionData] [Phases] in
lemma axne {n : Type} (i : n) : axisZ i ≠ 0 := by
  classical
  intro h
  simpa [axisZ] using congrFun h i

omit [Division] [TorsionData] [Phases] in
lemma vpax {n : Type} [DecidableEq n] (i : n) : vp (axisZ i) = Pi.single i 1 := by
  funext j
  by_cases h : j = i
  · subst j; simp [axisZ,vp]
  · simp [axisZ,vp,h]

section

variable [Abel D] [Space D]
  {n : Type} [Fintype n]
  [RatioLaws] [MatchingLaw]

/-- Axis data of a coordinate system determine all mixed channels. -/
lemma compare (ht : (gallery (ink D)).Effective)
    {X Y : D} {F : (n → ℤ) → P → Mor X X} {G : (n → ℤ) → P → Mor Y Y}
    (hF : Coordinates F) (hG : Coordinates G)
    (g : Mor X Y)
    (hc : ∀ i t, F (axisZ i) t ≫ₐ g = g ≫ₐ G (axisZ i) t)
    {p} (hp : p ≠ 0) (t) :
    F p t ≫ₐ g = g ≫ₐ G p t := by
  classical
  obtain ⟨A,rfl,pa,ma⟩ := Wire.matching ht (fun _ => rfl) hF
  obtain ⟨B,rfl,pb,mb⟩ := Wire.matching ht (fun _ => rfl) hG
  have ea q (hq : q ≠ 0) t : ratio A (vp q) t 0 = F q t := by
    simpa [IsoA.ofEq] using (ma q hq).commute t
  have eb q (hq : q ≠ 0) t : ratio B (vp q) t 0 = G q t := by
    simpa [IsoA.ofEq] using (mb q hq).commute t
  obtain ⟨f,⟨hf,h0⟩,_⟩ := RatioLaws.axis_reconstruction ht pa pb
    (fun i => by rw [← vpax]; exact (ma _ (axne i)).denominators)
    (fun i => by rw [← vpax]; exact (mb _ (axne i)).denominators)
    g (fun i t => by rw [← vpax,ea _ (axne i),eb _ (axne i),hc])
  rw [← ea p hp, ← eb p hp, ← h0]
  exact Wire.natural hf (ma _ hp).denominators (mb _ hp).denominators t 0

end

variable [Tensor D] {Z : D} (w v : Spindle.Tree)

def compass (F : Coil Z) : Compass Z := ⟨fun w i => F w (axisZ i)⟩

open scoped Classical in
def insertOp (x : Mor Z Z) (i : w.pos) :=
  w.shape.map (fun k => if k = i then x else aid Z)

omit [Division] [TorsionData] [Phases] in
lemma natural_insert (x : Mor Z Z) (e : w.pos ≃ v.pos) (i) :
    insertOp w x i ≫ₐ (Tree.reindex e Z).hom =
      (Tree.reindex e Z).hom ≫ₐ insertOp v x (e i) := by
  classical
  exact (Tree.ctxIso e).coh_nat_pos (L := fun _ => Z) (M := fun _ => Z)
    (fun k => if k = i then x else aid Z)
    (fun k => if k = e i then x else aid Z)
    (fun k => heq_of_eq (by change (if e k = e i then x else aid Z) = _; simp))

variable [Space D] {F : Coil Z}

lemma steady (h : F.Valid) : (compass F).Steady where
  left w v i s := by
    classical
    have row : axisZ (Tree.fst (v := v) i) = Lane.join (axisZ i) 0 := by
      funext ⟨j,k⟩
      cases j <;> cases i <;> simp [Lane.join, Tree.fst, axisZ, Pi.single_apply]
      exact if_congr (and_congr_left' (Sum.inl.injEq _ _).to_iff) rfl rfl
    dsimp only [compass]
    rw [row,h.left w v (axne i)]
  right w v i s := by
    classical
    have row : axisZ (Tree.snd (w := w) i) = Lane.join 0 (axisZ i) := by
      funext ⟨j,k⟩
      cases j <;> cases i <;> simp [Lane.join, Tree.snd, axisZ, Pi.single_apply]
      exact if_congr (and_congr_left' (Sum.inr.injEq _ _).to_iff) rfl rfl
    dsimp only [compass]
    rw [row,h.right w v (axne i)]

lemma amp (h : F.Valid) (k t i) :
    (compass F).amp w (i,k) t =
      insertOp w ((compass F).amp .leaf ((),k) t) i := by
  classical
  set x := (compass F).amp .leaf ((),k) t
  change Mor Z Z at x
  induction w with
  | leaf =>
    cases i
    change x = if _ then x else aid Z
    rw [ite_eq_left rfl]
  | pair w v ih jh =>
    cases i with
    | inl i =>
      refine ((steady h).left w v (i,k) t).trans ?_
      rw [ih]
      change _ =
        w.shape.map (fun j => @ite _ ((Sum.inl j : w.pos ⊕ v.pos) = Sum.inl i)
          (Classical.propDecidable _) x (aid Z)) ⊗ₐ
        v.shape.map (fun j => @ite _ ((Sum.inr j : w.pos ⊕ v.pos) = Sum.inl i)
          (Classical.propDecidable _) x (aid Z))
      simp [insertOp]
      rfl
    | inr i =>
      refine ((steady h).right w v (i,k) t).trans ?_
      rw [jh]
      change _ =
        w.shape.map (fun j => @ite _ ((Sum.inl j : w.pos ⊕ v.pos) = Sum.inr i)
          (Classical.propDecidable _) x (aid Z)) ⊗ₐ
        v.shape.map (fun j => @ite _ ((Sum.inr j : w.pos ⊕ v.pos) = Sum.inr i)
          (Classical.propDecidable _) x (aid Z))
      simp [insertOp]
      rfl

def yaw (z : P) (a b : K0) (F : Coil Z) : Yaw Z :=
  ⟨fun w n => Space.scalar _ a + (Space.scalar _ b ≫ₐ F w n z ≫ₐ F w n (-z))⟩

variable [Abel D] [RatioLaws] [MatchingLaw]

lemma perm (ht : (gallery (ink D)).Effective)
    (h : F.Valid) (e : w.pos ≃ v.pos) (n : Channel w) (m : Channel v)
    (hn : n ≠ 0) (hm : ∀ i k, m (e i,k) = n (i,k)) (t) :
    F w n t ≫ₐ (Tree.reindex e Z).hom = (Tree.reindex e Z).hom ≫ₐ F v m t := by
  classical
  let u (p : Channel w) : Channel v := fun j => p (e.symm j.1, j.2)
  have ne {p} (hp : p ≠ 0) : u p ≠ 0 := by
    intro k
    apply hp
    funext ⟨i,j⟩
    simpa [u] using congrFun k (e i,j)
  have g : Coordinates (fun p => F v (u p)) := {
    commute := fun hp hq => (h.coordinates v).commute (ne hp) (ne hq)
    pair := fun hp => (h.coordinates v).pair (ne hp)
    norm := fun hp => (h.coordinates v).norm (ne hp)
    neg := fun hp => (h.coordinates v).neg (ne hp)
    add := fun hp hq hs => (h.coordinates v).add (ne hp) (ne hq) (ne hs)
  }
  rw [show m = u n from funext fun ⟨i,k⟩ => by simpa using hm (e.symm i) k]
  refine compare ht (h.coordinates w) g _ ?_ hn t
  rintro ⟨i,k⟩ z
  have ax : u (axisZ (i,k)) = axisZ (e i,k) := by
    funext ⟨j,l⟩
    simp [u,axisZ,Pi.single_apply,Equiv.symm_apply_eq]
  rw [ax]
  change (compass F).amp w (i,k) z ≫ₐ _ = _ ≫ₐ (compass F).amp v (e i,k) z
  rw [amp w h,amp v h]
  exact natural_insert w v (Z := Z) _ e i

lemma coherent (ht : (gallery (ink D)).Effective)
    (h : F.Valid) (col : ∀ Y : D, Linear (tRight Y)) (z a b) :
    (yaw z a b F).Coherent where
  perm := by
    intro w v e n m hn hm
    have k := perm w v ht h e n m hn hm
    unfold yaw
    dsimp only
    rw [Mor.add_seq,Mor.seq_add,Space.nat a,Mor.seq_assoc,Mor.seq_assoc,k,
      ← Mor.seq_assoc (F w n z),k,Mor.seq_assoc, ← Mor.seq_assoc (Space.scalar _ b),
      Space.nat b,Mor.seq_assoc]
  cyl := by
    intro w v n m hn hl hr
    have eq : m = Lane.join n 0 := by
      funext ⟨i,k⟩
      cases i with
      | inl i => exact hl (i,k)
      | inr i => exact hr (i,k)
    subst m
    dsimp only [yaw]
    change _ = (tRight _).map _
    rw [AF.map_add,AF.map_seq,AF.map_seq,col,col,h.left w v hn,h.left w v hn]
    rfl

end Sleeve

end OAI.NumberTheory.Langlands.FundamentalCurve.Down
