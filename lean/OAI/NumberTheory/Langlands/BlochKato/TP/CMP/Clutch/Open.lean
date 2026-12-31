module
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Clutch.Canopy.Stitch
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Clutch.Depth
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Stacks
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Song

/-!
# Passing shrinking and insertion cubes through rafts

At any degree guarded by `Stitched`, finite approximations via
`Song` give cube exactness, which passes to the limit by `Shadow`.
Works on principal parts (via H¹) and Laurent tails (via marked H⁰),
hence also on Laurent sections by exhaustion (`Canopy`).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Clutch

open DC Function Studio

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K]


open scoped Cell

variable {E : Point} {F : Coef → Fabric E.R (Paint K)} {W : Nominal E.R}
  {B : Album W} {A : Affix F B} {L : B.Library}
  {M : Coef} {a : Dye M} {b : ℕ → ℝ} {ν : ℝ}
  {S : Finset VPlace} {h : ℝ}

namespace Canopy

variable {I : Finset ℕ} {n : ℤ}

lemma here (C : Canopy h I) (A : Affix F B) (s) (p : s ⊆ I) :
    A.At (C.fan s p).1 ((C.fan s p).1.cut K) C.root :=
  ⟨A.uncolored _, C.rooted s p⟩

namespace Stitched

variable {C : Canopy h I} (u : C.Stitched (F M) b n)
  (star : StarPower (F M) b ν) (good : A.Credible) (book : L.Book)

include u star good book

lemma compact (c : Scene S h) (g : a.Good S) :
    ((L.compact c g).cell C.strip).total.Van n := by
  have hs (D : Fan) := shadow_p c.hasPlace (L.good M D.test)
    (book.p_stone S M D) (book.tailStone M D)
  refine Shadow.detect _ _ _ (fun s p => hs (C.fan s p)) ?_
  intro t
  obtain ⟨T,hT⟩ := u.cold star
  obtain ⟨d,hd,le,h⟩ := deep c.hasPlace t T
  obtain ⟨r,hr⟩ := hT d le

  let f : (L.compact c g).cell C.strip ⟶c layer r.cell 1 :=
    .mkCompat _ _ (fun _ p q => ⟨p,q⟩)
      (fun s p _ => singleMap 0 _ _ ((C.here A s p).top S M d))
      (fun i p _ q _ => good.top_send (C.here A _ q) (C.here A _ p)
        L.toBasic g.toAction (C.anti p q i) hd)
  refine ⟨_, f, fun _ => .rfl, ?_, ?_, hr⟩
  · intro s p q
    unfold f; erw [Cell.Hom.mkCompat_app]
    exact good.top_surj (C.here A s p) M c.hasPlace hd
  · intro s p q
    unfold f; erw [Cell.Hom.mkCompat_app]
    exact fun x hx => stack_le _ h
      ((good.top_exact (C.here A s p) M hd x).mp hx)

variable (pos : (F M).Pos)

include pos

lemma tail (ha : a.Action) (v : VPlace) (z : ℝ) :
    let V := L.vault h ha v
    (V.slot.cell (C.tail V z)).total.Van n := by
  obtain ⟨d,rfl⟩ : ∃ d : Holes, z = d v := ⟨Finsupp.single v z,by simp⟩
  intro V
  have hs (D : Fan) := shadow_l (L.good M D.test) v (d v) (book.tailStone M D v)
  refine Shadow.detect _ _ _ (fun s p => hs (C.fan s p)) ?_
  intro w
  let t := max 0 (w - d v)
  have ht : 0 ≤ t := le_max_left ..
  have hx : 0 ≤ t • Pin.base v := smul_nonneg ht (Pin.base_nonneg _)
  obtain ⟨r,hr⟩ := u.pin star d _ hx
  let f : V.slot.cell (C.tail V (d v)) ⟶c layer r.cell 0 :=
    .mkCompat _ _ (fun _ p q => ⟨p,q⟩)
      (fun s p _ => singleMap 0 _ _
        ((r.cell.X s p).mkH 0 ∘ₗ (C.here A s p).side M d v t))
      (fun i p _ q _ x => congrArg ((r.cell.X _ q).mkH 0)
        (good.side_send (C.here A _ q) (C.here A _ p) L.toBasic ha (C.anti p q i)
          d v ht (r.arrow i p q) x _ rfl))
  refine ⟨_, f, fun _ => .rfl, ?_, ?_, hr⟩
  · intro s p q
    unfold f
    erw [Cell.Hom.mkCompat_app]
    exact ((r.cell.X s p).mkH_surjective 0).comp
      (good.side_surj (C.here A s p) M d v ht)
  · intro s p q
    unfold f
    erw [Cell.Hom.mkCompat_app]
    intro x h
    have hz : (C.here A s p).side M d v t x = 0 :=
      (pos.slot _ _).inj (by rw [map_zero]; exact h)
    exact (B.fil M _).anti v (show w ≤ d v + t from sub_le_iff_le_add'.mp (le_max_right ..))
      ((good.side_zero (C.here A s p) M d v ht x).mp hz)

lemma laurent (ha : a.Action) (v : VPlace) :
    ((L.laurent h ha v).cell C.strip).total.Van n := by
  exact C.van_of_tail (L.vault h ha v) (fun D => (L.good M D.val.test).exhaust v)
    n (u.tail star good book pos ha v)

end Stitched
end Canopy

open Canopy

theorem opens (good : A.Credible) (book : L.Book) (c : Scene S h) (g : a.Good S)
    (star : StarPower (F M) b ν) (reg : Regular (F M)) (pos : (F M).Pos) :
    L.Opens c g b where
  compactTrims D hd w hw :=
    (trim_stitched reg D hd w hw).compact star good book c g
  compactInserts D hd _ hi hm _ hn :=
    (ins_stitched reg D hd hi hm hn).compact star good book c g
  laurentTrims v D hd w hw :=
    (trim_stitched reg D hd w hw).laurent star good book pos g.toAction v
  laurentInserts v D hd _ hi hm _ hn :=
    (ins_stitched reg D hd hi hm hn).laurent star good book pos g.toAction v
  diskTrims {v} _ D hd w hw :=
    (trim_stitched reg D hd w hw).tail star good book pos g.toAction v 0
  diskInserts {v} _ D hd _ hi hm _ hn :=
    (ins_stitched reg D hd hi hm hn).tail star good book pos g.toAction v 0
  vaultInserts v D hd _ hi hm z _ hn :=
    (ins_stitched reg D hd hi hm hn).tail star good book pos g.toAction v z

end OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Clutch
