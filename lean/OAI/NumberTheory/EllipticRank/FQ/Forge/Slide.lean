module
public import OAI.NumberTheory.EllipticRank.FQ.Forge.Charge

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Forge
open FQ Gems OAI.NumberTheory.RankCircuits NSA Growth Flow Press Engine
set_option synthInstance.maxSize 4096

theorem dawn_rename {F : Frame} (v : V F) (j : (letters F).Key) (i d)
    (P : Ports) :
    (temper v (j.rename i d)).dawn (P := P) = (temper v j).dawn.shift (δ v d) := by
  simp [Slab.dawn, temper, seed, Alphabet.Key.rename, ← Slab.reveals_shift]

namespace Firing

variable {z : Input} {ω : Oracle.Eye} {v : Mode z} {x y : Bed z}

theorem like {a b : Bed z} {f : Link x y} {g : Link a b}
    (s : f.Sink ω) (ha : a.Ready) (hb : b.Ready)
    (e : b.stage = y.stage)
    (m : g.mix.Marginal f.mix)
    (t : f.Timely → g.Timely) :
    g.Sink ω := by
  refine ⟨ha,hb,t s.timely,?_⟩
  rw [Scan.marginal ω _ _ (ha.prod hb).sound m,Bed.rate,e]
  exact s.bound

@[internal] def stepIn (p : Firing x) (v : Mode z) (i : Socket (abc z)) (d : ℝˢ) :
    Firing (x.late (-gap v d)) :=
  ★(p.inner i d)
@[internal] def stepOut (p : Firing x) (v : Mode z) (i : Socket (abc z)) (d : ℝˢ) :
    Firing (x.late (gap v d)) :=
  ★(p.outer i d)

variable {p : Firing x} (i : Socket (abc z)) {d : ℝˢ}

theorem Ok.stepIn (hp : p.Ok ω v) (md : z.G.Mod d) :
    (p.stepIn v i d).Ok ω v := by
  have a : (x.late (-gap v d)).Ready := hp.1.late (by trop)
  refine ⟨a,fun j k => ?_⟩
  have s := hp.2 _ (((stock z).openKey_rename i md j).mpr k)
  refine like s a (mirror_fuel ω v k).ready (by standardize; rfl) ?_ ?_
  · standardize; exact ⟨_,.refl _,fun _ _ => .rfl⟩
  · standardize; intro t P
    have l := Test.shift_mono (t P) (-δ v d)
    rw [Test.pull_shift,dawn_rename,Test.shift_shift,add_neg_cancel,Test.shift_zero] at l
    rw [Slab.dawn_late]; exact l

theorem Ok.stepOut (hp : p.Ok ω v) (md : z.G.Mod d) :
    (p.stepOut v i d).Ok ω v := by
  have a : (x.late (gap v d)).Ready := hp.1.late (by trop)
  refine ⟨a,fun j k => ?_⟩
  by_cases h : j.store ∈ i.range
  · obtain ⟨j,rfl⟩ : ∃ u : Key (abc z), u.rename i d = j := by
      standardize with h; exact Alphabet.Key.mem_range _ _ _ h
    have s := hp.2 _ (((stock z).openKey_rename i md j).mp k)
    refine like s a (mirror_fuel ω v k).ready (by standardize; rfl) ?_ ?_
    · standardize; rw [Assign.outer_rename]; exact ⟨_,.refl _,fun _ _ => .rfl⟩
    · standardize; intro t P
      rw [Slab.dawn_late,dawn_rename,← Test.pull_shift,Assign.outer_rename]
      exact Test.shift_mono (t P) _
  · rw [show (p.stepOut v i d).send v j = 0 from by standardize with h; simp [Assign.outer,h]]
    exact Link.sink_zero a (mirror_fuel ω v k).ready

variable (ω v)

/-- Socket move preserves price: assignments translate in either direction;
apply `price_late`. -/
theorem move {g} (hg : (stock z).Ok g) (md : z.G.Mod d) :
    charge ω v (g.move i d) = charge ω v g := by
  have hm := hg.move i md
  have m : z.G.Mod (gap v d) := by trop
  apply le_antisymm
  · have a := (free_back ω v hm).ok
    refine le_trans ?_ ((a.stepIn i md).le hg)
    rw [charge,← Song.price_late ω (good_panel _ v a.1 hm) m.neg]
    refine le_of_eq (price_eq ω ((good_panel _ v a.1 hm).late m.neg)
      (good_panel _ v (a.stepIn i md).1 hg) ?_)
    generalize back v (g.move i d) = p
    standardize
    have e := (p.panel_move v g i d).shift (-δ v d)
    rw [Test.shift_shift,add_neg_cancel,Test.shift_zero] at e
    exact e
  · have a := (free_back ω v hg).ok
    refine le_trans ?_ ((a.stepOut i md).le hm)
    rw [charge,← Song.price_late ω (good_panel _ v a.1 hg) m]
    refine le_of_eq (price_eq ω ((good_panel _ v a.1 hg).late m)
      (good_panel _ v (a.stepOut i md).1 hm) ?_)
    generalize back v g = p
    standardize
    have e := (p.outer i d).panel_move v g i d
    rw [Assign.inner_outer] at e
    exact e.symm
