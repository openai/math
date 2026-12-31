module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Shine
public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.HallMotif
public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Zoom

/-! Charge for the active cone cut. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp
open ArithmeticIntersections Arith ArithmeticIntersections.Toric FundamentalCurve.Toric Cable
open scoped Ac
variable {B : Base} [Venue B] {L : ℝ} {G : Type} [Fintype G] {Y : Yard B L} {σ : Shirt Y G}
  {s : Spin} {P : Program s B G} {p q : Nat.Primes}
  {b : Bobbin σ (Fin s.d)} (z : b.Pod p q)
  {I : Box L}

section
variable [ETape.StructureAPI] [B.Regular]

lemma Bobbin.Pod.woven (f : P.Proper p) (j : Tax I) :
    f.active.Woven (z.loom j) := by
  have k := f.on (Y.armed b.grid.index 1 (b.base+0) j)
  have a : f.motif.Woven (z.loom j) := (z.d.closed ..).peel.woven _ k
  exact f.woven a

variable [ETape.DepthAPI] [GroupingKit B.R] [PNT.DiscBound] [SectorTwist] [Nonempty G]

lemma Bobbin.Pod.outlay (f : P.Proper p) (ray : σ.ray = P.S)
    (fit : b.center = fun i => (P.cen i : ℝ)) {x : ℝ}
    (l : s.d*(s.A:ℝ) ≤ I.band.lower) (xp : 0 < x) (sx : x ≤ s.A)
    (tiny : x+x ≤ 3/s.u^10)
    (span : I.band.upper ≤ 3*I.band.lower) :

    ∃ e ∈ Set.Ioc x (x+x),
      Comp.Bill ((z.tape.S I 0).tensor P.U)
        (f.active.cut (z.loom (Tax.tight I)) e)
        (z.tape.mass I * P.U.rank * σ.quote I s.d s.A x 3 b.mesh) := by
  have : Nonempty (Fin s.d) := ⟨⟨0,P.ok.d⟩⟩
  have seam : Seam σ.ray P.page P.U (.refl _) f.motif.toRack b.center := by
    rw [ray,fit]
    exact P.D.motif_seam P.apos f.law f.at_places f.twist P.good _
  have up : Alive P.U := alive f.splits.alive (alive P.word P.watch)
  obtain ⟨e,he,-,k⟩ := z.good.quote z.d (Tax.tight I) f.motif seam up.pos
    (P.D.rolls P.apos f.law) rfl span (fun a => f.on (Y.armed _ _ _ _))
    (A:=(s.A:ℝ)) (by simpa using l) (fun i => (P.D.width P.apos f.law i).le)
    xp sx (u:=x) (F:=3) (by norm_num) (fun t h => f.cheap t (h.trans tiny))
  refine ⟨e,he,?_⟩
  specialize k 0 I.pos.le
  rw [Fintype.card_fin,Bobbin.iridescent] at k
  erw [tMap_aid,Mor.aid_push] at k
  exact k

end

variable [ETape.StructureAPI] [ETape.DepthAPI]

namespace Cable.Show
variable {z} {ι : Type} [Fintype ι] {k : Keys z.tape ι} (r : Show P k) (v : Scene P)

lemma warrant (a : Rows I) {m : Motif P.U (Fin s.d)} {j : Tax I} {e cost}
    (bill : Comp.Bill ((z.tape.S I 0).tensor P.U)
      (m.cut (z.loom j) e) (z.tape.mass I * P.U.rank * cost)) :
    Comp.Bill ((r.trio v).t'.S I 0)
      (mix (fun i => (r.trio v).t'.resG I (a.box i) 0)
        (fun i => sheet v (a.box i) (z.loom (j.zoom (a.sub i))) m e))
      (z.tape.mass I*(r.trio v).t'.c*cost) := by
  have free : Comp.Bill v.E ⊤ 0 := by rw [Comp.Bill,Bundle.d_top,v.e.neutral.deg,neg_zero]
  have full : Comp.Bill ((r.trio v).t'.S I 0) (sheet v I (z.loom j) m e)
      (z.tape.mass I*(r.trio v).t'.c*cost) := by
    let i := pocket (z.tape.S I 0) v.E P.U
    rw [Comp.Bill,sheet,Pocket.tuck,Socket.L_eq,Socket.rect]
    erw [i.d]
    apply (bill.tensor free).weaken
    rw [zero_mul,add_zero,Sb.rk_top]
    change _ * v.E.rank ≤ z.tape.mass I*(1*(v.E.tensor P.U).rank)*cost
    rw [ext_rank v.E P.U]; exact le_of_eq (by ring)

  convert full using 1
  rw [sheet, ←z.cut j a, mix,mix,map_finset_sup]
  refine Finset.sup_congr rfl fun i _ => ?_
  dsimp only [Function.comp_apply,Trio.t']
  rw [amp_resG]
  exact (Pocket.move (z.tape.S (a.box i) 0) v.E P.U (z.tape.S I 0) _ _).symm

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Cable.Show
