module

public import OAI.NumberTheory.BSD.C07.Spin.Drift
public import OAI.NumberTheory.BSD.C07.Spin.Stencil
public import OAI.NumberTheory.BSD.C07.Spin.Slice
public import OAI.NumberTheory.BSD.C07.Spin.Fly

/-!
# Spin setup

Fix the system, probes and quaternion. Set the scale and the family of
loads. A drift for an ultra system provides the environment for the
spin. The comparison is iso in the generic limit, given the volume input
`Sound`.
-/

@[expose] public section
noncomputable section

open Filter Topology
open OAI.NumberTheory.ShaFiniteness Stage Obj
open OAI.NumberTheory.RankCircuits.EC (Geo)

namespace OAI.NumberTheory.BSD.Spin
open C07

structure Spindle (E : Geo) (S : ArithSys) where
  P : Probes E S.A.N
  good : P.Good S.k.N
  q : UQuat

variable {E : Geo} {S : ArithSys} (s : Spindle E S)

namespace Spindle

abbrev foot : LexMod (widthChart E ab) S.A.G := fly s.P.gen s.q

def weight (w : Window) : S.A.N.Obj :=
  (fly s.P s.q).eval (probe 0 (1 / (w.N * (w.J.card : ℚ))))

abbrev scale (w : Window) : S.A.G.Obj := S.A.nG.obj (s.weight w)

@[implicit_reducible]
def load (w : Window) : Load S S where
  ext := .id _
  J := s.weight w ⊗ₒ w.bank (fly s.P s.q)

theorem linear [Probes.API] : s.foot.IsLinear S.k.G.toScalars := s.good.gen.linear _

variable [EP.EulerAPI]

theorem weight_vol (w) : (s.weight w).vol = w.r := by
  have t : w.r = ((1 / (w.N * (w.J.card : ℚ)) : ℚ) : ℝ) := by push_cast; rfl
  have p := w.r_pos
  rw [t] at p ⊢
  exact vol_fly s.good s.q 0 (Rat.cast_pos.mp p)

theorem scale_vol (w) : (s.scale w).vol = w.r := s.weight_vol w

theorem tendsto_load :
    Tendsto (fun w => (s.load w).J.vol) Window.U (𝓝 1) := by
  refine Window.tendsto_source.congr' ((Window.eventually_ready 0).mono ?_)
  intro w hw
  dsimp only [load]
  rw [TensorVol.vol_tens, weight_vol, Window.bank, vol_pi, Fintype.sum_prod_type,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  dsimp only [Window.bits, Window.feed]
  rw [vol_fly s.good _ _ (hw.source t.property).cost_pos]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [mul_left_comm]

end Spindle

/-- Soundness condition on fitted anchors. -/
def Spindle.Tuned : Prop :=
  ∀ {p} {X : ℚ → S.A.G.Obj} {v : Voice X} {A : Anchor s.foot X},
    v.Valid E S.k.G.toScalars x p → A.Fits p v →
      A.L.IsLinear S.k.G.toScalars ∧ ∀ d ∈ p, Sound A.L d (X d).vol

section

variable {ι : Type} {C : ι → Stage} {D : Stage} {u : Ultrafilter ι}
  {P : Transport C D} [P.Exact] [D.Strict] (lim : P.Limit u)
  {X Y X' Y' : ∀ i, (C i).Obj} {B B' : D.Obj} {l : P.Link X B}

include lim

/-- Transport a relation across comparisons. -/
theorem rel_across {m : P.Link Y B} {l' : P.Link X' B'} {m' : P.Link Y' B'}
    {α β f g h}
    (a : l.relHom m α B.id) (b : l'.relHom m' β B'.id) (r : l.relHom l' f h)
    (sq : ∀ᶠ i in (u : Filter ι), Sq (α i) (β i) (f i) (g i)) :
    m.relHom m' g h :=
  a.of_comp_surjective Function.surjective_id
    (lim.hom_congr (b.comp r) (sq.mono fun _ e => e.w))

private theorem rel_exists (l : P.Link X B) (adm : P.adm Y)
    (vol : Tendsto (fun i => (Y i).vol) u (𝓝 B.vol))
    {α : ∀ i, X i ⟶ₒ Y i}
    (inj : ∀ᶠ i in (u : Filter ι), Function.Injective (α i)) :
    ∃ m, l.relHom m α B.id := by
  let m := P.root adm
  have i := lim.injective (l.rel_map m α) inj
  have v : (P.obj adm).vol = B.vol := tendsto_nhds_unique
    (by simpa using lim.tendsto_vol m) vol
  have surj : Function.Surjective (l.map m α) :=
    Hom.range_eq_top.mp (HeckeWeil.AR.eq_of_len_eq le_top ((Hom.len_map_of_injective i ⊤).trans v.symm))
  let e : B ≅ₒ P.obj adm := ⟨_,i,surj⟩
  refine ⟨m.relink e.symm, ?_⟩
  rw [← e.symm_hom_comp]
  exact (m.rel_relink e.symm).hom.comp (l.rel_map m α)

end

structure Orbit where
  T : ArithSys
  tr : ArithSys.Transport Window.U (fun _ => S) T
  V : Load S T
  drift : Drift tr s.load V

namespace Orbit
open Window

variable {s} (o : Orbit s) {X : ℚ → S.A.G.Obj} (A : Anchor s.foot X)

abbrev g := o.tr.F.G

/-- Identification of target with moved source, via comparison. -/
structure Ticket (d : ℚ) where
  l : o.g.Link (fun w => A.target (s.scale w) w d) (o.V.g.obj (X d))
  rel : (o.drift.ax.app (X d)).relHom l (fun w => A.cmp (s.scale w) w d) (Obj.id _)

variable [EP.EulerAPI]

theorem rank : o.V.J.vol = 1 := o.drift.rank s.tendsto_load

theorem ticket [MarkAPI] [AG.EncodeAPI] [AG.stage.GradeAPI]
    {p v} (a : A.Fits p v) {d} (hd : d ∈ p) (hs : Sound A.L d (X d).vol) :
    Nonempty (o.Ticket A d) := by
  have ht : Tendsto (fun w => (A.target (s.scale w) w d).vol) U
      (𝓝 (o.V.g.obj (X d)).vol) := by
    rw [o.V.vol, o.rank, one_mul]
    simpa only [Anchor.target, TensorVol.vol_tens, hall, vol_pi, s.scale_vol] using hs.tendsto
  have adm := o.tr.F.admG (ht.isBoundedUnder_le)
  have inj : ∀ᶠ w in (U : Filter Window), Function.Injective (A.cmp (s.scale w) w d) := by
    refine (eventually_ready d).mono (fun w hw => ?_)
    exact ((s.scale w).tensLeft.map_injective
      (A.inj hw (fun h => (a.bij h hd).1) hs)).comp (assoc (s.scale w) _ _).injective
  obtain ⟨l,h⟩ := rel_exists o.tr.F.limit (o.drift.ax.app (X d)) adm ht inj
  exact ⟨l,h⟩

end Orbit
end OAI.NumberTheory.BSD.Spin
