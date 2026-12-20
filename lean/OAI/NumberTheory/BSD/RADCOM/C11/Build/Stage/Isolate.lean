module
public import OAI.NumberTheory.BSD.RADCOM.C11.World.RawGroup
public import OAI.NumberTheory.BSD.RADCOM.C11.World.Plane
public import OAI.NumberTheory.BSD.RADCOM.C09.Chart.SumEnergy
import OAI.NumberTheory.BSD.RADCOM.C11.World.Coherent
import OAI.NumberTheory.BSD.RADCOM.C09.Chart.FreeCyl
import OAI.NumberTheory.BSD.RADCOM.C05.Energy.Calls
import OAI.NumberTheory.BSD.RADCOM.Pressure.Basic
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Exact

/-!
# Energy for a plane probe on a single word coordinate

By exact spectator, its energy is the letter energy times column
count. No prior finiteness hypothesis; works for Weak charts.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.C11.Plane.Law
open Energy Sheet

variable {β : Beta} {C : Sheet} [C.Tensor] [C.Length] [C.Rectangle]
    [C.Linear KB] {W : C.Ob} {w : Plane β W} (h : w.Law)
    {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    (x : I × Fin 2 → ℝ) (i : I)
    (hx : ∀ a, x a ≠ 0 → a.1 = i)

include h hx

private theorem H_phase (q : I → UQuat) :
    (w.probe q x).row.H = (w.probe 1 x).row.H := by
  refine Deg.Same.H ⟨fun _ => Iff.rfl, ?_⟩
  exact fun hy => (h.compatible hy).single_phase q 1 i x hx

variable [C.Ab] [C.Biexact] [C.ProductLength]
variable (hw : ∀ {J : Type} [Fintype J] [DecidableEq J] [Nonempty J]
    (p : J → PProbe), (w.words.chart p).Weak)
include hw

omit hx in
private theorem H_iso (p : I → PProbe) (hz : ∀ j, j ≠ i → p j = 0) :
    (w.words.chart p).row.H = (w.words.letter (p i)).row.H := by
  rcases subsingleton_or_nontrivial I with _ | _
  · rw [← Chart.row_rebase (w.words.letter (p i)) (W.word_unique I).symm]
    exact (h.law.unique p i _).H
  -- split as in Fam.WordEnd.singleton_split
  let J := {j // j ≠ i}
  have : Nonempty J := let ⟨j,hj⟩ := exists_ne i; ⟨⟨j,hj⟩⟩
  let f := Equiv.ofUnique Unit {j // j = i}
  let e : Unit ⊕ J ≃ I := (Equiv.sumCongr f (.refl _)).trans (Equiv.sumCompl (· = i))
  have he : e (.inl ()) = i := (f ()).property
  have a : Chart.Cyl (w.words.letter (p (e (.inl ())))) (w.words.chart 0)
      (w.words.chart p) (W.wordPrependBox e) :=
    h.spectator.cyl_prepend e p (funext fun j => hz j j.property)
  rw [he] at a
  let A : (W.word I).Col := (W.wordPrependBox e).box W.oneCol (W.word J).oneCol
  have card : (Nat.card A.I : ℝ) = 1 := by
    change (Nat.card (Unit × Unit) : ℝ) = 1
    simp
  funext t
  have H := (h.law.columns p).H (h.law.law p)
    (hw p trivial).feasible A t
  rw [card, one_mul] at H
  calc
    _ = (w.words.letter (p i)).row.H t * (W.word J).rk :=
      H.symm.trans (a.whole (h.law.law_letter _) (h.law.law _) (h.law.law p)
        (A := W.oneCol) (B := (W.word J).oneCol) trivial trivial t)
    _ = _ := by rw [Ob.word_rk_one h.rk, mul_one]

theorem isolated [C.Complete] (q : I → UQuat) (A : (W.word I).Col) :
    ((w.probe q x).lat A).energy = Nat.card A.I *
      (w.words.letter ⟨1, fun j => x (i,j)⟩).single.energy := by
  let p := PProbe.arr 1 x
  have zp : ∀ j, j ≠ i → p j = 0 := fun j hj => PProbe.ext rfl
    (funext fun k => not_ne_iff.mp fun a => hj (hx (j,k) a))
  let p' := PProbe.arr q x
  let d := w.words.chart p'
  let c := w.words.letter (p i)
  have hd : d.Law := h.law.law p'
  have hc : c.Law := h.law.law_letter _
  have fd : d.row.Feasible := (hw p' trivial).feasible
  have fc : c.row.Feasible := by
    unfold c
    rw [Words.letter_row]
    exact (hw _ trivial).feasible
  have hr := (H_phase h x i hx q).trans (H_iso h i hw p zp)
  have hs : d.single.H = c.single.H :=
    (hd.H_lat _).trans (hr.trans (hc.H_lat _).symm)
  have hp : d.single.put = c.single.put := by
    have h₁ : d.single.deg ⊤ = 0 := h.total p' _
    have h₂ : c.single.deg ⊤ = 0 := Words.ZeroTotal.letter h.total _ _
    funext t
    rw [Deg.put, Deg.put, hs, Deg.score, Deg.score, h₁, h₂]
    exact congrArg (fun r => c.single.H t - (0 - t * r)) ((Ob.word_rk_one h.rk I).trans h.rk.symm)
  have ed : d.single.EBase := hd.eBase_lat trivial
  have ec : c.single.EBase := hc.eBase_lat trivial
  have eq : d.single.energy = c.single.energy := by
    rw [ed.energy_eq_lintegral (hd.feasible_lat.mpr fd),
      ec.energy_eq_lintegral (hc.feasible_lat.mpr fc), hs, hp]
  exact ((h.law.columns p').energy hd fd A).trans (congrArg (_ * ·) eq)

end OAI.NumberTheory.BSD.RADCOM.C11.Plane.Law
