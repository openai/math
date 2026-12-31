module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR.Paper

/-!
# Paper represents a Signed object
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

variable {P : Packets K} {E : Point} {R : Rates K} {S : Signed P E}

def Printed (S : Signed P E)
    (w : Thread K → Box (Pole K) → Pebble E S.A) :=
  ∀ s, Plain P s → ∀ B, (w s B).sub = S.W (B,s)

theorem print_exists (h : S.OK (coin R)) : ∃ w, Printed S w := by
  classical
  let make (s) (m : Plain P s) (B) :=
    swatch h (0,s) m B
  refine ⟨fun s B => if m : Plain P s then make s m B else ⊥, fun s m B => ?_⟩
  dsimp only
  rw [dite_eq_left m]
  change S.W ((0,s) + rect B) = _
  exact congrArg _ (Prod.ext (zero_add _) (add_zero _))

namespace Printed
variable {w} (p : Printed S w) [Clear E S.A]
include p

theorem shifted {s} (m : Plain P s) (B) :
    (S.slice (B,s)).OK (coin R) ↔
      Price (coin R) ((S.t.atThread P s).atBox B) (fun C => w s (B+C)) := by
  let X : Tray K E := ⟨S.A, (S.t.atThread P s).atBox B, fun C => w s (B+C)⟩
  have eq : X.showPlate = S.slice (B,s) := by
    unfold X Tray.showPlate Signed.slice
    dsimp only
    congr 1
    · funext C
      rw [p s m]
      exact congrArg _ (Prod.ext rfl (add_zero _).symm)
    · rw [weight_tint,tint_pair, Weight.atBox,Weight.atThread,Weight.lift_lift]
  rw [← eq]
  exact ⟨X.price, fun g => X.ok g rfl⟩

omit [Stabilizers K] [SecondCountableTopology K] [HasContact K] in
theorem projection {s} (m : Plain P s) (B i j q) :
    (soak (w s) i j q B).sub = S.J i j q.Grip (B,s) := by
  let X : Tray K E := ⟨S.A,S.t,w s⟩
  apply (X.jPlate i j q.Grip B).trans
  unfold Rectangular.J Signed.J
  have a (C) : X.showPlate.W C = S.W (C,s) := p s m C
  have cut (k x) : (B,s) - mark k x = (B - Finsupp.single k x,s) :=
    Prod.ext rfl (sub_zero _)
  simp only [a,cut]
  rfl

theorem paper (h : S.OK (coin R)) : Paper P R S.t w where
  price {s} m := by
    simpa [Weight.atBox_zero] using (p.shifted m 0).mp (h.slice m)
  single {s} m r {q} qm qn := by
    funext B
    apply Pebble.ext_sub
    rw [p _ (m.sub (.single r qm)),p.projection m,
      ← h.subtract (d := (B,s)) m r.ne qn qm,seam_pair]
    exact congrArg _ (Prod.ext (sub_zero _).symm rfl)

omit p [Stabilizers K] [SecondCountableTopology K] [HasContact K] in
private theorem orient {i j : ℕ} (ne : i ≠ j) (q : Seam K) (qn : 0 ≤ q) (s : Thread K) :
    ∃ (r : Pair) (u : Seam K), 0 ≤ u ∧ (q ∈ P.null → u ∈ P.null) ∧
      (seam i j q : Paint K) = stitch r u ∧
      soak (w s) i j q = soak (w s) r.i r.j u := by
  rcases ne.lt_or_gt with lt|lt
  · exact ⟨_,q,qn,id,seam_of_lt lt _,rfl⟩
  exact ⟨_,q.flip,Seam.flip_nonneg.mpr qn,P.flip,seam_of_gt lt _,soak_flip ..⟩

theorem ok [Fine K] [HaveEdgeGeometry] [Mirror R] (f : P.Feasible R)
    (h : Paper P R S.t w) : S.OK (coin R) where
  slice {d} m := (p.shifted (s := d.2) m d.1).mpr ((h.price m).shift _)
  subtract := by
    rintro ⟨B,s⟩ (m : Plain P s) i j ne q qn qm
    obtain ⟨r,u,n,a,e,k⟩ := orient (w := w) ne q qn s
    rw [e,← p.projection m,k,← h.single m r (a qm) n,p _ (m.sub (.single r (a qm)))]
    exact congrArg _ (Prod.ext (sub_zero _) rfl)
  mono := by
    rintro ⟨B,s⟩ ⟨C,u⟩ (m : Plain P s) (n : Plain P u) le
    rw [← p _ m,← p _ n]
    exact Pebble.sub_le.mpr (h.mono f m n le.2 le.1)
  meet := by
    rintro ⟨B,s⟩ ⟨C,u⟩ ⟨D,v⟩ (m : Plain P s) (n : Plain P u) (k : Plain P v) le bd
    rw [← p _ m,← p _ n,← p _ k,← Pebble.sub_inf]
    exact Pebble.sub_le.mpr
      ((h.meet f m n k bd).trans ((h.price k).toRect.mono le))
  through := by
    rintro ⟨B,s⟩ ⟨C,u⟩ (m : Plain P s) (n : Plain P u) i j ne q qn le
    obtain ⟨r,u',_,_,e,k⟩ := orient (w := w) ne q qn s
    rw [← p _ n,← p.projection m,k]
    rw [e] at le
    have bc : B ≤ C := (sub_zero B).symm.trans_le le.1
    exact Pebble.sub_le.mpr (h.through f m n r le.2 bc)

end Printed
end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR
