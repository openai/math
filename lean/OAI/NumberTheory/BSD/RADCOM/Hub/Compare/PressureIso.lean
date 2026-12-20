module
public import OAI.NumberTheory.BSD.RADCOM.C03.Strong.Defs
public import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Integral
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.IntervalIntegral
import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Basic
import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.Total

/-!
# Pressure invariance under bundle isomorphisms

No condition on penalty targets (intersections with host implicit
via intersection with competitor). Also a predicate to check
strongness one bundle at a time.
-/

@[expose] public section
namespace OAI.NumberTheory.BSD.RADCOM.Coh
open Sheet OAI.NumberTheory.HeckeWeil.AR
variable {W V : Coh}
variable {A B : W.C.Ob}

namespace Isom
variable {f : W.G.Arr} {ι : Type*} [Fintype ι] {X : W.G.Cut}

lemma loss_map (h : W.Isom A B f) (p : Pens ι W.G.Cut)
    (hx : X ≤ (W.η.ob A).full) :
    (p.map f.map).loss (f.map X) = p.loss X := by
  have le : X ≤ f.src.full := by rwa [h.on.src]
  unfold Pens.loss
  apply Finset.sum_congr rfl
  intro i _
  change p.w i * (len (f.map X) - len (f.map X ⊓ f.map (p.tgt i))) = _
  rw [← h.iso.mono.map_inf, h.iso.mono.len_map le,
    h.iso.mono.len_map (inf_le_left.trans le)]

lemma score_map (h : W.Isom A B f) (p : Pens ι W.G.Cut) (t : ℝ)
    (hx : W.Reg A X) :
    ((W.D B).penalize (p.map f.map)).score t (f.map X) =
      ((W.D A).penalize p).score t X := by
  change W.deg B (f.map X) - (p.map f.map).loss (f.map X) - t * len (f.map X) = _
  rw [h.deg_map hx, h.loss_map p hx.le, h.iso.mono.len_map (by rw [h.on.src]; exact hx.le)]
  rfl

lemma pObj_map (h : W.Isom A B f) (p : Pens ι W.G.Cut) (t : ℝ)
    (hx : W.Reg A X) :
    (W.D B).pObj (p.map f.map) t (f.map X) = (W.D A).pObj p t X := by
  change W.deg B (f.map X) + t * len (f.map X) - (p.map f.map).loss (f.map X) = _
  rw [h.deg_map hx, h.loss_map p hx.le, h.iso.mono.len_map (by rw [h.on.src]; exact hx.le)]
  rfl

lemma P_map (h : W.Isom A B f) (p : Pens ι W.G.Cut) (t : ℝ) :
    (W.D B).P (p.map f.map) t = (W.D A).P p t := by
  unfold Deg.P Deg.H
  apply congrArg sSup
  apply Set.Subset.antisymm
  · rintro _ ⟨Y, (hy : W.Reg B Y), rfl⟩
    refine ⟨_, h.inv.reg_map hy, ?_⟩
    rw [← h.score_map p _ (h.inv.reg_map hy),
      ← Arr.map_comp, h.iso.comp_inv, Ob.map_id, h.on.tgt, inf_eq_left.mpr hy.le]
  · rintro _ ⟨X,hx,rfl⟩
    exact ⟨_, h.reg_map hx, h.score_map p _ hx⟩

end Isom

lemma Bundle.P_iso {f : W.C.Arr} (a : W.Bundle A)
    (hf : f :ₒ A ⟶ B) (i : f.Iso)
    {ι : Type*} [Fintype ι] (p : Pens ι W.G.Cut) (t : ℝ) :
    (W.D B).P (p.map (W.η.arr f).map) t = (W.D A).P p t :=
  (W.isom_eta a hf i).P_map p t

variable [W.Strict] [V.Strict]

def Map.Uniform (F : W.Map V) (A : W.C.Ob) : Prop :=
  ∀ {n : ℕ} (p : Pens (Fin n) W.G.Cut) (t : ℝ),
    p.Nonneg → (∀ i, p.tgt i ≤ (W.η.ob A).full) →
      (V.D (F.c.ob A)).P (p.map F.g.cut) t = (W.D A).P p t

lemma Map.uniform_of_iso (F : W.Map V) {f : W.C.Arr}
    (a : W.Bundle A) (hf : f :ₒ A ⟶ B) (i : f.Iso)
    (h : F.Uniform B) : F.Uniform A := by
  intro n p t hp le
  let q := p.map (W.η.arr f).map
  have iso := W.isom_eta a hf i
  have eq :
      (p.map F.g.cut).map (V.η.arr (F.c.arr f)).map = q.map F.g.cut := by
    rw [F.eta_arr]
    refine Pens.ext rfl (funext fun j => ?_)
    exact (F.g.cut_mapT (f := W.η.arr f) (U := p.tgt j)
      (by rw [iso.on.src]; exact le j)).symm
  have qb (j) : q.tgt j ≤ (W.η.ob B).full := by
    rw [← iso.on.tgt]
    exact Arr.map_le_full _ _
  have hf' : F.c.arr f :ₒ F.c.ob A ⟶ F.c.ob B := by
    simp [hf.src,hf.tgt]
  rw [← (F.bundle a).P_iso hf' (F.c.iso_arrT i),
      eq, h q _ hp qb, iso.P_map]

end OAI.NumberTheory.BSD.RADCOM.Coh
