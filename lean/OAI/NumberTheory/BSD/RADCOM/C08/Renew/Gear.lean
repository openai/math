module
public import OAI.NumberTheory.BSD.RADCOM.C08.Renew.Event
public import OAI.NumberTheory.BSD.RADCOM.C07.E.Rotation
public import OAI.NumberTheory.BSD.RADCOM.C07.E.Ready
import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.Tensor

/-!
# Reconstituting phase on an RF (statement)

We have a renewed restriction family `Y` in a strong extension; if
we match as in `Gear` (upper bound on quotient degree, transfer of
stable cuts), we can equip `Y` with phases. This uses also ST
upgrade criterion and phase price universality.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Renew
open Sheet Coh

variable {W D : Coh} [W.Here] [D.Here] {S : GoodSet} {G : QGroup}
  (i : W.Map D) (J : D.C.Ob) (t : ℝ) (F : PhaseRF W S G) (Y : D.C.RF)

structure Gear : Prop extends Match S t ((i.c.table F.fam).right J) Y where
  rf : Y.IsRF S
  rho : Y.ρ = F.fam.ρ
  transfer (ht : t = 0) {B x} (h : F.Stable B x) (w) :
    D.Reg (Y.S B w) (i.g.cut (x w) * (D.η.ob J).full) ∧
    W.deg (F.fam.S B w) (x w) ≤ D.deg (Y.S B w) (i.g.cut (x w) * (D.η.ob J).full)
  upper {B : Box} {P} (h : F.Test P) (l : P ≤ B.profile) (w : ℝ) :
    let X := i.g.cut (F.slotKer B w P) * (D.η.ob J).full
    D.Reg (Y.S B (w+t)) X ∧
      D.qdeg (Y.S B (w+t)) X ≤ W.d (F.PS B P (w+t))

class GearTheory [EvalTheory] : Prop where
  ready {W D : Coh} [W.Here] [D.Here] [D.Scaled] [D.TorComplete]
      {S : GoodSet} {G : QGroup} {R : Rotation (W.evalBase S) G}
      (i : W.Strong D) [i.Here] {J} (hn : D.Neutral J) (r : D.r J = 1)
      {t} {F : PhaseRF W S G} (h : F.Ready R) {Y}
      (g : Gear i.toMap J t F Y) :
    ∃ F', F'.fam = Y ∧ Protect i.toMap J t F F' ∧ F'.Ready (R.push i)

variable {i J t F} {F₂ : PhaseRF W S G} {F' F₂' : PhaseRF D S G}

theorem unshift (t v : ℝ) : ∃ w, w+t = v := ⟨_, sub_add_cancel ..⟩

theorem Protect.isHom (h : Protect i J t F F') (h₂ : Protect i J t F₂ F₂')
    {f g} (hf : F.IsHom F₂ f) (hg : F'.fam.IsHom F₂'.fam g)
    (e : ∀ B w, D.η.arr (g (.slot B (w+t))) =
      i.g.arr (W.η.arr (f (.slot B w))) * (D.η.ob J).id) :
    F'.IsHom F₂' g where
  fam := hg
  proj B v m hm := by
    obtain ⟨w,rfl⟩ := unshift t v
    have hm₁ := F.proj_on B w m
    have hm₂ := F₂.proj_on B w m
    have hon := hf.fam.on (.slot B w)
    rwₒ [h₂.proj, e, h.proj, ← Arr.comp_mul_id, ← Arr.comp_mul_id,
      ← i.g.arr_comp, ← i.g.arr_comp, hf.proj B w hm]

end OAI.NumberTheory.BSD.RADCOM.Renew
