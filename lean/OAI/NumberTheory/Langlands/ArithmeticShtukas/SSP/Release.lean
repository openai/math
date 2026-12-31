module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.SSP.Session
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.AcReassociation

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.SSP

/-!
## Releasing active coefficients

If any finite family of active parallel arrows can be made passive after an
active change of wires, then natural rank tests reduce to passive coefficients.
-/

open scoped Ac
variable {A B : Ac.{0}} [Tensor A] [Tensor B]
  {Ω T : Store.{0}} {W : Stock A Ω} {V : Stock B T} {Λ : Type}


theorem rk_square {C : Ac} [Abel C] [Measured C] {X X' Y Y' : C}
    (f : Mor X Y) (g : Mor X' Y') (e : IsoA X X') (d : IsoA Y Y')
    (h : f ≫ₐ d.hom = e.hom ≫ₐ g) :
    (len C).rk f = (len C).rk g := by
  rw [← (len C).rk_seq_monic _ d.hom_isIso.monic,h,
    (len C).rk_epic_seq e.hom_isIso.epic]

def Releases (W : Stock A Ω) : Prop :=
  ∀ {I : Type} [Fintype I] {X Y : A} (f : I → W.arr X Y),
    ∃ (L : A → A) (e : ∀ Z, IsoA (W.F Z) (W.F (L Z))) (k : I → Mor (L X) (L Y)),
      ∀ i, f i ≫ₐ (e Y).hom = (e X).hom ≫ₐ W.F.map (k i)

namespace Gate
variable {X X' Y Y' : A} (g : Gate W V)

def iso (e : IsoA (W.F X) (W.F Y)) : IsoA (V.F (g.j X)) (V.F (g.j Y)) where
  hom := g.map e.hom
  inv := g.map e.inv
  hom_inv := by rw [← map_seq,IsoA.hom_inv,map_aid]
  inv_hom := by rw [← map_seq,IsoA.inv_hom,map_aid]

variable {g} {x y : Λ → Shelf V}

theorem Natural.run_rank (hx : g.Natural x)
    {I : Type} [Fintype I] (w : I → List Λ) (f : I → W.arr X Y)
    (f' : I → W.arr X' Y') (e : IsoA (W.F X) (W.F X')) (d : IsoA (W.F Y) (W.F Y'))
    (h : ∀ i, f i ≫ₐ d.hom = e.hom ≫ₐ f' i) :
    (len V.C).rk (g.run x w f) = (len V.C).rk (g.run x w f') := by
  apply rk_square _ _ (g.iso e) (g.iso d)
  change _ ≫ₐ g.map d.hom = g.map e.hom ≫ₐ _
  unfold run
  rw [Mor.sum_seq,Mor.seq_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [Mor.seq_assoc, ← map_seq,h,map_seq,raₐ% hx.line_slide]

theorem paired_of_passive (h : Releases W)
    (hx : g.Natural x) (hy : g.Natural y)
    (ht : ∀ {I : Type} [Fintype I] (w : I → List Λ) {X Y : A} (f : I → Mor X Y),
      (len V.C).rk (g.run x w (fun i => W.F.map (f i))) =
        (len V.C).rk (g.run y w (fun i => W.F.map (f i)))) :
    g.Paired x y := by
  refine ⟨hx,hy,?_⟩
  intro I _ w X Y f
  obtain ⟨L,e,k,p⟩ := h f
  rw [hx.run_rank w f (fun i => W.F.map (k i)) (e X) (e Y) p,
    hy.run_rank w f (fun i => W.F.map (k i)) (e X) (e Y) p,ht]

end Gate

namespace Session
variable [Serre.Available.{0}] [Abel A] [Measured A] [TensorMeasured A]
    {I : Type} {D : UFrame I} {w : W.F.Scales 1} (s : Session D W w)

def rollIso (X Y : (Stack D A).cat)
    (e : ∀ i, IsoA (W.F (X.rep i)) (W.F (Y.rep i))) :
    IsoA (s.stock.F X) (s.stock.F Y) :=
  (Stack D W.C).iso _ _ e

theorem releases (h : Releases W) : Releases s.stock := by
  intro J _ X Y g
  choose f hf using fun j => s.roll_surj X Y (g j)
  choose L e k p using fun i => h (fun j => f j i)
  let L' (Z : (Stack D A).cat) : (Stack D A).cat :=
    (Stack D A).obj (fun i => L i (Z.rep i)) (by
      obtain ⟨b,hb⟩ := (D.ranked_ok _ _).mp ((Stack D A).ok_rep Z)
      refine (D.ranked_ok _ _).mpr ⟨b,hb.mono fun i hi => ?_⟩
      rw [← w.len_eq, ← (len _).iso (e i (Z.rep i)),w.len_eq]
      exact hi)
  refine ⟨L', fun Z => s.rollIso Z (L' Z) (fun i => e i _),
    fun j => (Stack D A).map (L' X) (L' Y) (fun i => k i j), fun j => ?_⟩
  change g j ≫ₐ s.roll Y (L' Y) (fun i => (e i _).hom) =
    s.roll X (L' X) (fun i => (e i _).hom) ≫ₐ _
  rw [← hf,s.raw, ← s.roll_seq, ← s.roll_seq]
  exact s.congr _ _ (fun i => p i j)

end Session
end OAI.NumberTheory.Langlands.ArithmeticShtukas.SSP
