module

public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Engine.Theater
public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Factory

/-!
# Turning the ray pool
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox

open TimeGroup Function

namespace Engine

variable {K : Type} [Group K] [TopologicalSpace K] [MeasurableSpace K] [BorelSpace K]
    [IsTopologicalGroup K] [CompactSpace K] [SecondCountableTopology K]
    [HasRoll] {S : Site K} (E : Engine S)
    {P : Pool K} (M : P.Layout) {I : Type} [Fintype I] (w : Shape I)

variable [T2Space K] (u : Shape I) (a : I → TimeGroup K)
    (ha : ∀ i, a i ∈ S.D) (ht : M.Takes a)
    (hw : ∀ i, u i = scale (a i) * w i)
    {α : Type} (src tgt : α → I)

include ha ht hw

lemma move_readout (r : α → Ray K) (l : List α) {s t}
    (hs : UpperEvent s) (ht' : UpperEvent t) :
    let g := fun x i => scale (a i) * x i
    let r' := fun x => (r x).turn (a (src x)) (a (tgt x))
    (E.lab M I).readout u ((E.lab M I).play src tgt r' l) s t =
      (∏ i, scale (a i)) *
      (E.main P I).readout w ((E.main P I).play src tgt r l) (g ⁻¹' s) (g ⁻¹' t) := by
  intro g r'
  let f := Embedding.refl I
  let p n := E.place (w := w) (u := u) (M.route f ht n) ha hw
  let X := E.reel (P.base 0) w
  let Y := E.reel M u
  let A := E.main P I
  let B := E.lab M I
  let φ : (A.B.b w).L → (B.B.b u).L := X.pad Y p
  have stretch : u.vol / w.vol = ∏ i, scale (a i) := by
    rw [div_eq_iff w.vol_pos.ne']; simp [Shape.vol,hw,Finset.prod_mul_distrib]
  have gaps (x y) : gap (φ x) (φ y) = (∏ i, scale (a i)) * gap x y := by
    rw [← stretch]; exact X.gap_pad ..
  have cube {s} (hs : UpperEvent s) :
      φ ((A.B.b w).cube.cut (g ⁻¹' s)) = (B.B.b u).cube.cut s := by
    have e := E.pad_cube P.U p (hs.preimage (f := g) (by unfold g; fun_prop)
      (fun _ _ h i => mul_le_mul_of_nonneg_left (h _) (scale_pos _).le))
    have id : (fun x i => x (f i) / scale (a i)) ⁻¹' g ⁻¹' s = s :=
      Set.ext fun x => by
        change (fun i => _ * (x i / _)) ∈ s ↔ _
        simp only [mul_div_cancel₀ _ (scale_pos _).ne']
    rw [id] at e; exact e
  have step (b z) : φ (((A.act (src b) (tgt b) (r b)).act w).img z) =
      ((B.act (src b) (tgt b) (r' b)).act u).img (φ z) :=
    X.pad_img Y p (M.route_idx f ht _ _ _) _
  have list (z) : φ (((A.play src tgt r l).act w).img z) =
      ((B.play src tgt r' l).act u).img (φ z) := by
    induction l with
    | nil => rfl
    | cons b l ih =>
      exact (step b _).trans (congrArg _ ih)
  change B.readout .. = _ * A.readout ..
  rw [Lab.readout,Lab.readout,← gaps,list,cube hs,cube ht']

omit ha ht hw

lemma stable_readout (r : α → Ray K) (l : List α) {s t}
    (hs : UpperEvent s) (ht' : UpperEvent t) :
    (E.lab M I).readout w ((E.lab M I).play src tgt r l) s t =
      (E.main P I).readout w ((E.main P I).play src tgt r l) s t := by
  simpa using E.move_readout M w w 1 (fun _ => S.D.one_mem) M.takes_one
    (by simp) src tgt r l hs ht'

lemma tracks : (E.main P I).Tracks := by
  intro w u a hw α src tgt f l stretch s t hs ht
  obtain ⟨M,h⟩ := P.broaden (fun i => (a i).val)
  rw [← E.stable_readout M u src tgt _ l hs ht]
  exact E.move_readout M w u _ (fun i => (a i).property) h hw src tgt (fun x => (f x).ray) l hs ht

end Engine

end OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox
