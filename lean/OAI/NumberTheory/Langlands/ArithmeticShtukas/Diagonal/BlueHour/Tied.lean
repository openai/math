module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.BlueHour.Open
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.BlueHour.Stable
import OAI.NumberTheory.Langlands.DepthCuts
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.Reach

/-!
# Opening test for Tied
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.BlueHour

open Filter
open scoped Ac Topology

variable {K : Ac.{0}} [Tensor K] {S : Store.{0}} {σ : SpoolData K} {s : Stage σ S}
  {G H : Stock K S} {O : Orchestra σ G H} {t d : ℝ} {X Y Z : K}
variable {b : s.Floor H.F} {p : s.Score O.motif} {j : s.Day t} {u : Filter (Key H)}

local notation "A" => s.D
local notation "W" => s.D.W
local notation "act" => s.D.R.active
local notation "r" => s.root
local notation "cf" f:max => s.D.W.coeff f t

namespace Clock

variable {f : s.Ray X Y} {g : s.SunRay j.big X Y} {h : s.SunRay j.small X Y}
variable (c : Clock b p j d u)
include c

def day : s.Day t :=
  { j with
    Sun := fun _ _ => Sun b j
    Tied := fun X x y => ∀ᶠ l in u, j.Tied _ (blown (c.up l X) x) (blown (aft (c.up l X) _) y)
  }

theorem horizontal : c.day.Horizontal b where
  fixed f := Sun.fixed f
  inc := c.dawn.inc
  big hs := (hori c hs).1
  small hs := (hori c hs).2

theorem tied_len {x y} (e : c.day.Tied X x y) :
    (len (A).C).sb x = (len (A).C).sb y := by
  have := c.ne
  obtain ⟨l,hl⟩ := Filter.Eventually.exists e
  rw [← blown_len (c.up l X) x, ← blown_len (aft (c.up l X) _) y]
  exact c.dawn.tied_len hl

theorem tied_mark (X : K) :
    c.day.Tied X (Depths.D (t-d) _) (cf (j.incX X)).range := by
  refine Filter.Eventually.of_forall fun l => ?_
  have k := aft_band c.dawn.supports_inc (c.up l X)
  have m : blown (c.up l X) (t := t) (Depths.D (t-d) _) = Depths.D (t-d) _ :=
    Depths.push_D _ (((W).win t).iso _).hom_epic
  rw [m, Stage.Day.incX, k.range_coeff]
  exact c.dawn.tied_mark _

theorem tied_push (hs : Sun b j f g h) {x y} (e : c.day.Tied X x y) :
    c.day.Tied Y ((cf f).push x) ((cf g).push y) := by
  unfold day at e ⊢
  dsimp only at e ⊢
  filter_upwards [c.open_sun hs, e] with l hl he
  obtain ⟨_,_,_,m,a,b,_⟩ := hl
  erw [a.push_coeff, b.push_coeff]
  exact c.dawn.tied_push m he

theorem silence (hs : Sun b j f g h) (delay : (W).Delay f d) : cf h = 0 := by
  have ht := c.tied_len (c.tied_push hs (c.tied_mark X))
  have zero : (cf f).push (Depths.D (t-d) _) = ⊥ := by
    rw [← (W).K_eval, ← le_bot_iff, Mor.push_le_iff, Mor.pull_bot]
    exact delay.le_ker t
  rw [zero, Length.sb_bot, ← Mor.range_seq, ← (W).coeff_seq, square c hs,
    (W).coeff_seq] at ht
  obtain ⟨z,_,hz⟩ := c.dawn.split_inc
  have mn : (cf (j.incX Y)).Monic := by
    have e : cf (j.incX Y) ≫ₐ cf ((act).wl (r Y) z) = aid _ := by
      rw [Stage.Day.incX, ← (W).coeff_seq, ← Active.wl_seq, hz, Active.wl_aid, Wires.coeff_aid]
    exact Mor.Monic.of_seq (e.symm ▸ (Mor.IsIso.aid _).monic)
  exact (len_faithful _).rk_eq_zero.mp (((len (A).C).rk_seq_monic (cf h) mn).symm.trans ht.symm)

theorem laws_of_filtration
    (fil : ∀ {X Y} {f : s.Ray X Y} {g h}, Sun b j f g h → ∀ ε : ℝ, 0 < ε →
      ∃ w : Span A j.small, w.Good t d f h ε) :
    c.day.Laws d where
  rank_big := c.dawn.rank_big
  rank_small := c.dawn.rank_small
  supports_inc := c.dawn.supports_inc
  split_inc := c.dawn.split_inc
  mono_inc := c.dawn.mono_inc
  square := square c
  wire f := Sun.pale (c.dawn.wire f)
  seq := Sun.seq
  add := Sun.add
  left X := left c X
  move X := move c X
  tied_len e := c.tied_len e
  tied_bot X := Filter.Eventually.of_forall fun _ => by
    erw [blown_bot, blown_bot]
    exact c.dawn.tied_bot _
  tied_top X := Filter.Eventually.of_forall fun _ => by
    erw [blown_top, blown_top]
    exact c.dawn.tied_top _
  tied_inf e f := by
    unfold day at e f ⊢
    dsimp only at e f ⊢
    filter_upwards [e,f] with l h k
    erw [blown_inf, blown_inf]
    exact c.dawn.tied_inf h k
  tied_sup e f := by
    unfold day at e f ⊢
    dsimp only at e f ⊢
    filter_upwards [e,f] with l h k
    erw [blown_sup, blown_sup]
    exact c.dawn.tied_sup h k
  tied_mark := c.tied_mark
  tied_push := c.tied_push
  tied_pull hs _ _ e := by
    unfold day at e ⊢
    dsimp only at e ⊢
    filter_upwards [c.open_sun hs, e] with l hl he
    obtain ⟨_,_,_,m,a,b,_⟩ := hl
    erw [a.pull_coeff, b.pull_coeff]
    exact c.dawn.tied_pull m he
  filtration hs _ := fil hs _

end Clock

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.BlueHour
