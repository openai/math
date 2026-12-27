module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Dawn.Calibration
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Dawn.Shade
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Dawn.Reset
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Dawn.Theorem
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Dawn.Pad.Pad


namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory
open BSD.P4.Snake BSD.SharedCat
open scoped Cut

namespace BSD.P4.Dawn.Shade
variable {C : Type*} [Category* C] [Abelian C]
  {T : Theme} {bonus : ℝ → ℝ} {r : ℝ → Cut ℝ} {s : Finset ℝ}
  {x y : ℝ} {a b : Form} {V : Bundle T.scene (CochainComplex C ℤ)}

lemma step_le (eq : b = a + T.scene.cut (x,y) + mark y (r y)) :
    a + (mark y (r y) : Form) ≤ b := by
  rw [eq]
  exact add_le_add_left (le_add_of_nonneg_right (T.scene.cut _).property) _

lemma Table.positive (h : Table s V) (p : Enough T bonus r)
    (sub : s ⊆ T.all) (l : Live s (x,y)) (m : x ∉ T.A)
    (sc : T.b < (T.clock (x,y)).mass)
    (e : Off x b)
    (eq : b = a + T.scene.cut (x,y) + mark y (r y))
    (f : a ⟶ b) : locD.map (V.obj.map f) = 0 := by
  obtain ⟨g,w⟩ := p.fill (l.mono sub) sc
  obtain ⟨reg,k⟩ := h.guard l g w.cost
  exact Pad.positive f.le (step_le eq) reg k
    (h.vanish l .nil (e.pos_pin m y))
    (h.vanish l .nil (e.pos_fill (l.mono sub) m w eq))

lemma Table.negative (h : Table s V) (p : Enough T bonus r)
    (sub : s ⊆ T.all) (l : Live s (x,y)) (m : x ∈ T.A)
    (sc : T.b < (T.clock (x,y)).mass)
    (e : Off x a)
    (eq : b = a + T.scene.cut (x,y) + mark y (r y))
    {F} (z : Far s x F)
    (f : a ⟶ b) : locD.map ((V.slot F).map f) = 0 := by
  obtain ⟨g,w⟩ := p.fill (l.mono sub) sc
  obtain ⟨reg,k⟩ := h.guard l g w.cost
  apply Pad.negative (T.scene.cuts F) f.le (step_le eq) reg k (h.regular l.tail _ z)

  · exact h.vanish l z (e.neg_pin m y)
  · exact h.vanish l z (e.neg_fill (l.mono sub) m w eq)

noncomputable def pin (r : ℝ → Cut ℝ) (n : ℕ) (x) := mark x ((n+1) • r x)

lemma mono : Monotone (pin r) :=
  fun _ _ h i => mark_mono i (nsmul_le_nsmul_left (r i).property (Nat.succ_le_succ h))

variable {n : ℕ} {I : Finset ℝ}

lemma not_prefn (rk : idx I x = n) : x ∉ prefn I n := by simp [rk]

lemma pin_succ :
    (pin r (n+1) y : Form) = (pin r n y : Form) + mark y (r y) := by
  unfold pin
  rw [add_smul, one_smul, mark_add]
  rfl

lemma div_succ (T : Theme) (hx : x ∈ I) (rk : idx I x = n) (y) :
    (T.scene.div (prefn I (n+1)) y : Form) =
      (T.scene.cut (x,y) : Form) + T.scene.div (prefn I n) y := by
  rw [← rk, prefn_idx_succ hx, ← prefn_idx, T.scene.div_insert (not_prefn rfl)]
  rfl

lemma RiderDown.stairs {D : Deck T T.AL (CochainComplex C ℤ)}
    (d : RiderDown D bonus) (p : Enough T bonus r) :
    D.eval.Stairs (pin r) where
  mono := mono
  bill n hn := d.bill ((p.safe hn).mono T.A_all)
  pad := by
    refine ⟨fun i hi => d.final hi _, ?_⟩
    intro n hn y hy _ f
    obtain ⟨x,hx,rk⟩ := idx_surj T.L (hn.trans_le T.trio.cardAL)
    have nA : x ∉ T.A := Finset.disjoint_left.mp T.trio.la.disjoint hx
    have lt := T.trio.la hx hy
    refine d.toTable.positive p T.AL_all
      ⟨T.L_AL hx, T.A_AL hy, lt⟩ nA ?_ ?_ ?_ f
    · rw [Theme.clock_mass]
      exact T.good.left.supercritical hx (rk.trans_lt hn) hy
    · exact ((Off.prev T nA lt.ne).sub
        (Off.div T (not_prefn rk) lt.ne)).sub (Off.extra lt.ne _)
    · rw [div_succ T hx rk, pin_succ]
      abel

lemma RiderUp.stairs {D : Deck T T.BA (CochainComplex C ℤ)}
    (d : RiderUp D bonus) (p : Enough T bonus r) :
    D.coeval.Stairs (pin r) where
  mono := mono
  bill n hn := d.bill ((p.safe (hn.trans T.trio.cardBA)).mono T.B_all)
  pad := by
    refine ⟨fun i hi => d.final hi _, ?_⟩
    intro n hn j f
    obtain ⟨x,hx,rk⟩ := idx_surj T.A (hn.trans_le T.trio.cardBA)
    have hy := apex_in j
    have lt := T.trio.ab hx hy
    refine d.toTable.negative (y := apex j) p T.BA_all
      ⟨T.A_BA hx, T.B_BA hy, lt⟩ hx ?_ ?_ ?_ ?_ f
    · rw [Theme.clock_mass]
      exact T.good.right.supercritical hx (rk.trans_lt hn) hy
    · exact (Off.div T (not_prefn rk) lt.ne).add (Off.extra lt.ne _)
    · rw [div_succ T hx rk, pin_succ]
      abel
    · refine ⟨forest_rays _, ?_, ?_⟩
      · intro e he
        obtain ⟨i,h⟩ := mem_rays.mp he
        exact ⟨T.B_BA (fringe_in j i), T.B_BA (by rw [h]; exact hy),
          by rw [h]; exact (mem_fringe.mp i).2⟩
      · intro e he
        obtain ⟨i,h⟩ := mem_rays.mp he
        exact ⟨(T.trio.ab hx (fringe_in j i)).ne', by rw [h]; exact lt.ne'⟩

end BSD.P4.Dawn.Shade
namespace BSD.P4.Dawn

variable {T : Theme} {o : Pit} {p : ℤ}
    {x : Lyrics T o.key p} {D : Show T o} {e : D.Exposure}

/-- Nominal criteria for stage allowances and padding. -/
@[expose] public def Show.Strict (D : Show T o) : Prop :=
  ∃ bonus, Shade.Reserve T bonus ∧
    Shade.RiderUp (D.deck .ba) bonus ∧
    Shade.RiderDown (D.deck .al) bonus

lemma Show.Strict.stairs (h : D.Strict) : D.Stairs := by
  obtain ⟨_,⟨_,p⟩,l,r⟩ := h
  exact ⟨⟨_, l.stairs p⟩, _, r.stairs p⟩

/-- Factorization. Further, if strictness criteria hold, one gets
strict coefficients on the nose in the action categories. -/
public theorem Calibration.perform (c : Calibration e x (Tuning.reset T p))
    (clear : e.Clear) (sound : D.Sound) (restores : D.Restores) :
    ∃ f, x.Turns f ∧ (D.Strict → c.credits.Strict f) := by
  obtain ⟨l,h⟩ := c.lower restores
  obtain ⟨f,t,s⟩ := l.first clear sound
  exact ⟨f,t,fun p => h.travel (s p.stairs)⟩

end BSD.P4.Dawn

end OAI.NumberTheory.BirchSwinnertonDyer
