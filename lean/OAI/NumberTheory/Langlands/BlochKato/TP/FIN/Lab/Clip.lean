module

public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab.TuneWalk
public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab.Pan
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.IxSubdiv

/-!
# Gap pairs meeting a delay interval
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab


open Local Near ENV Real

variable {p : ℕ} [Fact p.Prime]

structure Snip (p : ℕ) [Fact p.Prime] where
  gap : Gap p
  point : Ray p
  mem : point ∈ gap.zone

abbrev Snip.sample (c : Snip p) : Sample p := ⟨c.point, c.gap.zone⟩

structure Clip (p : ℕ) [Fact p.Prime] where
  x : Snip p
  y : Snip p
  i : ℤ

namespace Clip

def lag (c : Clip p) : ℝ := -(c.x.point.t - c.y.point.t + c.i * Real.log p)

lemma pitched (c : Clip p) : Pitched c.x.point c.y.point (-c.i) c.lag := by
  have pp : 0 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  rw [Pitched,← Real.exp_log (zpow_pos pp (-c.i)),Real.log_zpow,Int.cast_neg,
      Ray.h,Ray.h,← Real.exp_add,← Real.exp_add,lag]
  congr 1
  ring

structure Good (l h center : ℝ) (cuts : Finset ℝ) (c : Clip p) : Prop where
  could : Could l h c.x.gap c.y.gap c.i
  aligned : Aligned l h c.x.gap c.y.gap c.i
  near : |c.lag - center| ≤ 1
  x (a) : a ∈ cuts → c.x.sample.Fixes (ix p a)
  y (a) : a ∈ cuts → c.y.sample.Fixes (ix p a)

open Pan

lemma near {c : Clip p} {l h center : ℝ}
    (lo : -center - 1/2 ≤ l) (hi : h ≤ -center + 1/2)
    (wx : c.x.gap.width ≤ 1/4) (wy : c.y.gap.width ≤ 1/4)
    (hc : Could l h c.x.gap c.y.gap c.i) : |c.lag - center| ≤ 1 := by
  obtain ⟨x0,x1⟩ := Cell.mem_zone.mp c.x.mem
  obtain ⟨y0,y1⟩ := Cell.mem_zone.mp c.y.mem
  unfold Cell.width at wx wy
  rw [abs_le,lag]
  constructor <;> linarith [hc.lo,hc.hi]

private lemma grab {I : Gap p} (ne : I.zone ≠ ⊥) : ∃ x, x ∈ I.zone := by
  by_contra! h
  exact ne (bot_unique (fun x hx => (h x hx).elim))

variable {V : Type} [AddCommGroup V]
variable (m : Mesh (Torch p) V) {l h center : ℝ}

lemma assemble (P : Spot p V → Prop) (cuts : Finset ℝ)
    (lo : -center - 1/2 ≤ l) (hi : h ≤ -center + 1/2)
    (len : h-l < Real.log p)
    (vanish : ∀ I J, (∀ i, ¬Could l h I J i) → beam m I J = 0)
    (build : ∀ c, Good l h center cuts c →
      ∃ s : Spot p V, s.Ok m ∧ P s ∧ s.proj = beam m c.x.gap c.y.gap) :
    ∃ A : Atlas m, ∀ i, P (A.atSpot i) := by
  let δ := min ((Real.log p - (h-l))/2) (1/4)
  have pos : 0 < δ := lt_min (by linarith) (by norm_num)
  refine stitch m P (fun I => I.width < δ ∧
    ∀ a ∈ cuts, ∃ k, ∀ x ∈ I.zone, ix p a x = k)
    (fun Q step small => Gap.ix_subdiv cuts pos Q step (fun I w fix => small I ⟨w,fix⟩)) ?_
  rintro I J ⟨wx,fx⟩ ⟨wy,fy⟩
  by_cases nx : I.zone = ⊥
  · rw [beam,nx,Sector.ind_bot,map_zero,zero_mul]
    exact Pan.zero ..
  by_cases ny : J.zone = ⊥
  · rw [beam,ny,Sector.ind_bot,map_zero,mul_zero]
    exact Pan.zero ..
  by_cases possible : ∃ i, Could l h I J i
  · obtain ⟨x,hx⟩ := grab nx
    obtain ⟨y,hy⟩ := grab ny
    obtain ⟨i,hh⟩ := possible
    let c : Clip p := ⟨⟨I,x,hx⟩,⟨J,y,hy⟩,i⟩
    obtain ⟨xw,xs⟩ := lt_min_iff.mp wx
    obtain ⟨yw,ys⟩ := lt_min_iff.mp wy
    have good : Good l h center cuts c := by
      refine ⟨hh,hh.aligned (by linarith),near lo hi xs.le ys.le hh,?_,?_⟩
      · intro a ha u hu
        obtain ⟨_,f⟩ := fx a ha
        exact (f u hu).trans (f x hx).symm
      · intro a ha u hu
        obtain ⟨_,f⟩ := fy a ha
        exact (f u hu).trans (f y hy).symm
    obtain ⟨s,ok,ps,e⟩ := build c good
    exact single s ok ps e
  · rw [vanish _ _ (not_exists.mp possible)]
    exact Pan.zero ..

end Clip

lemma Snip.height_lt (s : Snip p) {a v : ℝ}
    (vv : 0 ≤ v) (va : p * v ≤ a) {k : ℤ}
    (e : ix p a s.point = k) :
    v / s.gap.slow < (p : ℝ)^k := by
  have pp : 0 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  calc
    _ ≤ v / (p : ℝ)⁻¹ := div_le_div_of_nonneg_left vv (inv_pos.mpr pp) s.gap.inv_le_slow
    _ ≤ a := by rwa [div_eq_mul_inv, inv_inv,mul_comm]
    _ < _ := (ix_le.mp e.le).trans_le
      (mul_le_of_le_one_right (zpow_pos pp _).le s.point.h_le_one)

lemma Snip.fixes (s : Snip p) {a : ℝ} {f : IndexFn p} (e : ∀ x, ix p a x = f x)
    (fx : s.sample.Fixes (ix p a)) :
    s.sample.Fixes f := by
  intro x hx
  exact WithBot.coe_eq_coe.mp ((e x).symm.trans ((fx x hx).trans (e _)))

end OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab
