module

public import OAI.NumberTheory.BSD.C07.Horiz.Point.API
public import OAI.NumberTheory.BSD.C07.Horiz.Point.Shortening
import OAI.NumberTheory.BSD.C07.Horiz.WallAPI
import OAI.NumberTheory.BSD.C07.Horiz.Point.Column
import OAI.NumberTheory.BSD.C14.Tape.DMap

/-!
# Pencil reflection for unary packets
-/

open OAI.NumberTheory.RankCircuits.EC OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.BSD.Horiz

variable [UnaryAPI] [PlainAPI] [OKAPI] [TorsAPI] [ZshortAPI] [PktAPI]
section
variable (S : ArithSys) {E : Geo} (P : S.A.Point)
    {z : Axis} (hz : z.div = true)
    (hp : P.Good (fun p : goodPrimes (z.color.geo E) => S.place p))
    {a b : ℚ} {s t} (hs : s ∈ marks E ((b-a) • z.sq))
    (ht : t ∈ marks E ((b-a) • z.sq)) (h : NoBase s t)
include hz hp hs

private theorem le (g : Dyad) (r : ℝ) :
    (P.map (Zop S.coord E z a b s)).dmap (Zjet S (z.color.geo E) P b g r) ≤
      Zjet S (z.color.geo E) P a g r := by
  induction r using (Rat.denseRange_cast (𝕜 := ℝ)).induction_on with
  | hp =>
    exact isClosed_le ((Hom.continuous_dmap _).comp (continuous_Zjet ..)) (continuous_Zjet ..)
  | ih r =>
    rcases le_or_gt r 0 with hr | hr
    · rw [Zjet_bot _ _ _ b g (Rat.cast_nonpos.mpr hr), Hom.dmap_bot]
      exact bot_le
    rw [← dker_Zsh' S E P hz hp (sub_le_self b hr.le) g (sub_sub_cancel ..),
      ← dker_Zsh' S E P hz hp (sub_le_self a hr.le) g (sub_sub_cancel ..)]
    exact dmap_dker_le (Zsh_op S E P hz hp hr.le hs g)

variable [PointVoice]
include ht h

private theorem ge_rat (g : Dyad) {r : ℚ} (hra : r < a) :
    Zjet S (z.color.geo E) P a g r ≤
      (P.map (Zop S.coord E z a b s)).dmap (Zjet S (z.color.geo E) P b g r) ⊔
      (P.map (Zop S.coord E z a b t)).dmap (Zjet S (z.color.geo E) P b g r) := by
  rcases lt_or_ge r 0 with hr | hr
  · rw [Zjet_bot _ _ _ a g (Rat.cast_nonpos.mpr hr.le)]
    exact bot_le
  rw [← dker_Zsh' S E P hz hp (sub_le_self b hr) g (sub_sub_cancel ..),
    ← dker_Zsh' S E P hz hp (sub_le_self a hr) g (sub_sub_cancel ..)]
  let c := b-a+b
  have e : c-b = b-a := add_sub_cancel_right ..
  have p := Zop_pencil S P hz hs ht h e (hr.trans_lt hra)
  have q := Zop_pencil S P (E := E) hz (a:=a-r) (b:=b-r) (c:=c-r)
    (by simpa using hs) (by simpa using ht) h (by simpa using e) (sub_pos.mpr hra)
  unfold C07.Voice.Pencil at p q
  exact (dker_col q.lexact p.lexact
    (Zsh_op S E P hz hp hr hs g) (Zsh_op S E P hz hp hr ht g)
    (Zsh_op S E P hz hp hr (by rwa [e]) g)
    (Zsh_op S E P hz hp hr (by rwa [e]) g)
    (Zsh_injective S E P hz hp (sub_le_self _ hr) _)).ge

private theorem eq_sup (g : Dyad) (d : ℝ) :
    (P.map (Zop S.coord E z a b s)).dmap (Zjet S (z.color.geo E) P b g d) ⊔
      (P.map (Zop S.coord E z a b t)).dmap (Zjet S (z.color.geo E) P b g d) =
      Zjet S (z.color.geo E) P a g d := by
  refine le_antisymm (sup_le (le S P hz hp hs g d) (le S P hz hp ht g d)) ?_
  have mono q := Zjet_mono S (z.color.geo E) P q g
  have eq : Zjet S (z.color.geo E) P a g d =
      Zjet S (z.color.geo E) P a g (min d a) := by
    rcases le_total d a with hd | hd
    · rw [min_eq_left hd]
    · rw [min_eq_right hd, Zjet_top _ _ _ _ _ hd, Zjet_top _ _ _ _ _ le_rfl]
  rw [eq]
  refine le_of_tendsto (((continuous_Zjet ..).tendsto _).mono_left
    (nhdsWithin_le_nhds (s := Set.Iio (min d (a : ℝ))))) ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  obtain ⟨r,hru,hr⟩ := exists_rat_btwn (Set.mem_Iio.mp hu)
  obtain ⟨hrd,hra⟩ := lt_min_iff.mp hr
  exact (mono a hru.le).trans ((ge_rat S P hz hp hs ht h g
    (Rat.cast_lt.mp hra)).trans (sup_le_sup
      (Hom.dmap_mono _ (mono b hrd.le)) (Hom.dmap_mono _ (mono b hrd.le))))

end

public theorem reflected [PointVoice] : Reflected where
  P_pkt_Zop S P _ _ hz hp _ _ _ hs g d := le S P hz hp hs g d
  P_pkt_Zop_sup S P _ _ hz hp _ _ _ _ hs ht h g d :=
    eq_sup S P hz hp hs ht h g d

end OAI.NumberTheory.BSD.Horiz
