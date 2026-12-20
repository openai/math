module

public import OAI.NumberTheory.BSD.C10.Stage.RankTr
public import OAI.NumberTheory.BSD.C09.Vol.Master
import OAI.NumberTheory.BSD.C10.Project.Projection

set_option autoImplicit false

@[expose] public section

namespace OAI.NumberTheory.BSD.C10.XSystem
variable {Ω : Sample} {e : Engine} (S : XSystem e Ω)

/-- Template maps realizing a shift. -/
structure Return (i : S.Sel) (I : Idx) (T : QHerm I) where
  j : S.Sel
  le : i ≤ j
  map {E} : S.Tpl i I E → S.Tpl j I E
  map_sup {E} (u v : S.Tpl i I E) : map (u ⊔ v) = map u ⊔ map v
  map_le {E} (u : S.Tpl i I E) : map u ≤ S.lift le u
  rank {Z} (hZ : (S.space j I).Legal Z) (x) {E} (u : S.Tpl i I E) :
    (S.space j I).p.rank ((S.space j I).varX Z x) (map u) =
    (S.space i I).p.rank ((S.space i I).varX (T + Z) x) u

namespace Return

variable {S} {i : S.Sel} {I : Idx} {T : QHerm I} (r : S.Return i I T)
variable {E : e.External} {Z : QHerm I}

theorem mono : Monotone (r.map (E := E)) := fun _ _ h =>
  sup_eq_right.mp (by rw [← r.map_sup, sup_eq_right.mpr h])

theorem rho (hZ : (S.space r.j I).Legal Z) (u : S.Tpl i I E) :
    (S.space r.j I).rho Z (r.map u) = (S.space i I).rho (T + Z) u :=
  (Ω.pow I).mean_congr fun x => r.rank hZ x u

theorem rho_zero (u : S.Tpl i I E) :
    (S.space r.j I).rho 0 (r.map u) = (S.space i I).rho T u := by
  rw [r.rho (S.space r.j I).legal_zero, add_zero]

theorem rank_inf (hZ : (S.space r.j I).Legal Z) (x) (u v : S.Tpl i I E) :
    (S.space r.j I).p.rank ((S.space r.j I).varX Z x) (r.map u ⊓ r.map v) =
    (S.space i I).p.rank ((S.space i I).varX (T + Z) x) (u ⊓ v) := by
  have h := (S.space r.j I).p.rank_val ((S.space r.j I).varX Z x) (r.map u) (r.map v)
  rw [← r.map_sup, r.rank hZ, r.rank hZ, r.rank hZ, ← (S.space i I).p.rank_val] at h
  exact add_right_cancel h

end Return

/-- Realize any PSD shift on any nonempty word. -/
theorem exists_return [DSL] [e.Good] [e.N.Master]
    (i : S.Sel) (I : Idx) [Nonempty I]
    (T : QHerm I) (hT : 0 ≤ T) :
    Nonempty (S.Return i I T) := by
  obtain ⟨r⟩ := (S.space i I).recall e T hT
  obtain ⟨loc,hf,ht⟩ := r.keeps (S.split_space i I)
  obtain ⟨w⟩ := S.widen r.emb loc ht hf r.F (r.mem S.supply)
    (by rw [r.vol]; exact one_pos)
  exact ⟨{
    j := w.j
    le := w.le
    map u := w.capture (r.map u)
    map_sup u v := by rw [r.sup, map_sup]
    map_le u := by
      rw [← w.capture_under u]
      exact OrderHomClass.monotone _ (r.le u)
    rank hZ x _ u := by
      rw [w.rank_capture hZ, r.vol, div_one, r.rank (w.emb.legal hZ)]
  }⟩

end OAI.NumberTheory.BSD.C10.XSystem
