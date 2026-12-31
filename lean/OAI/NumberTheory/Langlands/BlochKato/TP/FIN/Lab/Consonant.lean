module

public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab.Sounding
public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab.Counter

/-!
# Supply a dual certificate
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab


open BKF Local

variable {R : Type} [Ring R] {V : Type} [AddCommGroup V] [Module R V]
  {A : Type} [CommRing A]

def Act.ofMap (c : A →+* Module.End R V) : Act A V where
  action :=
    { toFun := fun t => (c t).toAddMonoidHom
      map_one' := by rw [map_one]; rfl
      map_zero' := by rw [map_zero]; rfl
      map_mul' := fun _ _ => by rw [map_mul]; rfl
      map_add' := fun _ _ => by rw [map_add]; rfl }

namespace Panel

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]
variable (d : Panel p)

lemma via_high {w : ℕ} {M N : Matrix ι ι (Light p)}
    (e : M * N = d.trebleOp w • 1)
    (c : Light p →+* Module.End R V) (v) :
    via c M (via c N v) = Gauge.high p (across (c d.beatZ)) (d.treble w) v := by
  change mv (.ofMap c) M (mv (.ofMap c) N v) = _
  rw [← mv_mul,e,mv_smul,mv_one]
  funext i
  change c (highPoly p _ _) (v i) = _
  rw [map_highPoly,high_high]
  exact (Gauge.high_comm p (LinearMap.proj i)
    (z := across (c d.beatZ)) (fun _ => rfl) _ v).symm

theorem counter {K : Kit p ι} (h : K.Basic) : ∃ M, d.Counter K M :=
  ⟨d.reverse K,d.bass_ok _,d.treble_ok _,
    fun c v => d.via_high (d.duet h).1 c v,fun c v => d.via_high (d.duet h).2 c v⟩

end Panel

end OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab
