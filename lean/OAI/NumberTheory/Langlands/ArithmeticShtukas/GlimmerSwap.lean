module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Swatch.Static
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bidden
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Matches
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Vista.Downspark
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Vocal

/-!
# A second unary palette for any payable mention
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas


open LatticeModifications Supply
variable {F : Type} [Field F] [NumberField F]
    {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
    {v : Vista g K} {d : Donor K} {k : g.d.High → ℤ} {n : ℕ}

lemma Vista.Bidden.guest (h : v.Bidden d k) (ok : v.OK) (x : Swatch g) (n : ℕ) :
    ∃ (b : Spark g) (p : AbsPlan g K),
      p.vista = v ∧ p.OK ∧ p.Shows d k ∧ b.Short ∧
      (b.rotated d k).swatch.Glow p mainU n ∧ Disjoint x.shape (b.rotated d k).face := by
  obtain h|⟨rfl,rfl⟩ := h
  · obtain ⟨b,rfl,disj,sh,hb⟩ := h.downspark n x.shape
    let y := b.rotated d k
    exact ⟨b,v.soloPlan d k,rfl,h.fresh.cut h.safe.alcove,h.showsSolo,sh,
      ⟨y.slots,y.stars mainU,(Swatch.flat_all _).mpr (fun a _ => hb a)⟩,disj.symm⟩
  · have safe := Vista.Safe.zero (a := v) (d := v.clear)
    obtain ⟨b,rfl,disj,sh,hb⟩ := safe.downspark le_rfl monotone_const n x.shape
    let y := b.rotated v.clear 0
    exact ⟨b,v.plain,rfl,ok.plain,⟨.inl ⟨rfl,rfl⟩,safe,le_rfl,monotone_const,by simp⟩,sh,
      ⟨y.slots,y.stars mainU,(Swatch.flat_all _).mpr (fun a _ => (hb a).vista.plain)⟩,disj.symm⟩

namespace Swatch

lemma Glow.join {x y : Swatch g} {p : AbsPlan g K}
    (hx : x.Glow p mainU n) (hy : y.Glow p mainU n) :
    (x.patch y).Glow p mainU n := by
  obtain ⟨b,rfl,e⟩ := static_spark hx.stars
  refine ⟨?_,Swatch.stars (e.trans (x.left y)) _,(flat_all _).mpr ?_⟩
  · change (x.shape ∪ y.shape).slots = _
    rw [Face.slots, Finset.image_union]
    exact (congrArg₂ (· ∪ ·) hx.slots hy.slots).trans (Finset.union_idempotent _)
  · exact ((flat_all _).mp hx.all).patch ((flat_all _).mp hy.all)

end Swatch
end OAI.NumberTheory.Langlands.ArithmeticShtukas
