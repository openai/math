module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Win
public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Atelier
public import OAI.NumberTheory.Langlands.LengthRanked
public import OAI.NumberTheory.Langlands.Sq.SqBasic
import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Atelier.Polish
import Mathlib.Tactic.LinearCombination

/-! Calls on model intervals. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Down

namespace Atelier

open scoped Ac

variable {G : Ac} [Abel G] [Measured G] {J : Type} (S : Atelier G J) (j : J)
  {X Y Z W : G} (x : S.M X) (y : S.M Y) (z : S.M Z) (w : S.M W)
  {f : Mor X Y} {g : Mor Y Z} {e : IsoA X Y}

omit [Measured G] in
/-- All models have bounded-above cut degree. -/
class Tame (S : Atelier G J) : Prop where
  bdd (j : J) {X : G} (x : S.M X) : ∃ c, ∀ U, S.d j x U ≤ c

omit [Measured G] in
theorem tariff [Tame S] : Tariff (S.d j x) :=
  ⟨Tame.bdd _ _, S.d_super j x⟩

omit [Measured G] in
theorem sub_inl : S.Sub j x (S.plus x y) bip.inl := by
  refine ⟨S.good_inl .., (bip.short_inl X Y).monic, ?_⟩
  rw [← Mor.push_top]
  exact EReal.coe_eq_coe_iff.mp ((S.proto j).d_inl x y _)

theorem net_plus (t U V) :
    net (S.d j (S.plus x y)) t (U.prod V) =
      net (S.d j x) t U + net (S.d j y) t V := by
  unfold net
  rw [S.d_plus, Sb.rk_eq, Length.sb_prod, Sb.rk_eq, Sb.rk_eq]
  ring

variable {S j x y z}

theorem Good.net_det (h : S.Good j x y f) (t) (U : Sb X) (V : Sb Y) :
    net (S.d j x) t U + net (S.d j y) t V ≤
    net (S.d j y) t (f.push U ⊔ V) + net (S.d j x) t (U ⊓ f.pull V) := by
  have r := f.gap_gc U V
  rw [gap_eq, gap] at r
  unfold net
  linear_combination h.det U V + t * r

theorem Sub.net_split (h : S.Sub j x y f) (k : S.Good j y z g)
    (e : ExactA f g) (t U) :
    net (S.d j y) t U ≤ net (S.d j x) t (f.pull U) + net (S.d j z) t (g.push U) := by
  have r := (len G).sb_push_add g U
  have d := k.push U
  rw [← e.range, ← Mor.push_pull] at r d
  rw [Length.sb_push_monic _ h.monic] at r
  rw [h.push] at d
  unfold net
  simp only [Sb.rk_eq]
  linear_combination d + t * r

variable [Tame S]

/-- Preservation of closed prefix optimizers. -/
theorem Good.sendsTip (hf : S.Good j x y f) {K L U : Sb X} {M N V : Sb Y} {t : ℝ}
    (lo : f.Sends K M) (hi : f.Sends L N)
    (h : Tip (S.d j x) K L t U)
    (k : Tip (S.d j y) M N t V) :
    f.Sends U V := by
  have c := hf.net_det t U V
  have a := h.max (S.tariff ..)
    (le_inf h.lo (show K ≤ f.pull V from fun _ hx => k.lo (lo hx)))
    (inf_le_left.trans h.hi)
  apply Mor.sends_iff_push.mpr
  refine le_sup_left.trans (k.ge (S.tariff ..) (k.lo.trans le_sup_right)
    (sup_le ((f.push_mono h.hi).trans (Mor.sends_iff_push.mp hi)) k.hi) ?_)
  linear_combination c + a

theorem Good.win_le (hf : S.Good j x y f) {K L : Sb X} {M N : Sb Y}
    (kl : K ≤ L) (mn : M ≤ N) (pull : L ⊓ f.pull M = K)
    (hi : f.Sends L N) (t) :
    win (S.d j x) K L t ≤ win (S.d j y) M N t := by
  apply Down.win_le kl
  intro U a b
  have c := hf.net_det t U M
  have i : U ⊓ f.pull M = K :=
    ((inf_le_inf_right _ b).trans_eq pull).antisymm (le_inf a (pull ▸ inf_le_right))
  rw [i] at c
  apply le_trans _ ((S.tariff ..).le_win le_sup_right
    (sup_le ((f.push_mono b).trans (Mor.sends_iff_push.mp hi)) mn) t)
  unfold gain
  linear_combination c

theorem Good.back_le (hf : S.Good j x y f) {K L : Sb X} {M N : Sb Y}
    (kl : K ≤ L) (mn : M ≤ N) (push : f.push L ⊔ M = N)
    (lo : f.Sends K M) (t) :
    back (S.d j y) M N t ≤ back (S.d j x) K L t := by
  apply Down.back_le mn
  intro V a b
  have c := hf.net_det t L V
  have i : f.push L ⊔ V = N :=
    (sup_le (push ▸ le_sup_left) b).antisymm (push ▸ sup_le_sup_left a _)
  rw [i] at c
  apply le_trans _ ((S.tariff ..).le_back
    (le_inf kl (show K ≤ f.pull V from fun _ hx => a (lo hx))) inf_le_left t)
  unfold gain
  linear_combination c

theorem Sub.win_split (h : S.Sub j x y f) (k : S.Good j y z g)
    (e : ExactA f g) {K L : Sb Y} (kl : K ≤ L) (t)
    (base : net (S.d j y) t K =
      net (S.d j x) t (f.pull K) + net (S.d j z) t (g.push K)) :
    win (S.d j y) K L t ≤
      win (S.d j x) (f.pull K) (f.pull L) t + win (S.d j z) (g.push K) (g.push L) t := by
  apply win_le kl
  intro U a b
  apply le_trans _ (add_le_add
    ((S.tariff ..).le_win (f.pull_mono a) (f.pull_mono b) t)
    ((S.tariff ..).le_win (g.push_mono a) (g.push_mono b) t))
  unfold gain
  linear_combination h.net_split k e t U - base

variable (S j x y)

omit [Measured G] in
private theorem pull_inl (U : Sb X) (V : Sb Y) :
    bip.inl.pull (U.prod V) = U :=
  Sb.ext fun a => by simp

theorem win_plus {K L : Sb X} (kl : K ≤ L) {M N : Sb Y} (mn : M ≤ N) (t) :
    win (S.d j (S.plus x y)) (K.prod M) (L.prod N) t =
      win (S.d j x) K L t + win (S.d j y) M N t := by
  apply le_antisymm
  · simpa only [pull_inl, Sb.push_snd_prod] using
      (S.sub_inl j x y).win_split (S.good_snd ..) (bip.short_inl X Y).exact
        (Sb.prod_mono kl mn) t (by rw [S.net_plus, pull_inl, Sb.push_snd_prod])
  apply le_sub_iff_add_le.mp
  apply win_le kl
  intro U a b
  rw [le_sub_iff_add_le, add_comm]
  apply le_sub_iff_add_le.mp
  apply win_le mn
  intro V c d
  rw [le_sub_iff_add_le]
  apply le_trans _ ((S.tariff ..).le_win (Sb.prod_mono a c) (Sb.prod_mono b d) t)
  unfold gain
  rw [S.net_plus, S.net_plus]
  exact le_of_eq (by ring)

theorem back_plus {K L : Sb X} (kl : K ≤ L) {M N : Sb Y} (mn : M ≤ N) (t) :
    back (S.d j (S.plus x y)) (K.prod M) (L.prod N) t =
      back (S.d j x) K L t + back (S.d j y) M N t := by
  unfold back gain
  rw [S.win_plus _ _ _ kl mn, S.net_plus, S.net_plus]
  ring

end Atelier

/-! ## Changes of presentation -/

namespace Atelier

open scoped Ac

variable {G : Ac} [Abel G] [Measured G] {J : Type} (S : Atelier G J) (j : J)
  {X Y Z W : G} (x : S.M X) (y : S.M Y) (z : S.M Z) (w : S.M W)
  {f : Mor X Y} {g : Mor Y Z} {e : IsoA X Y}

omit [Measured G] in
/-- Saturated structure on an interval of a model. -/
def Part (x : S.M X) (y : S.M Y) (q : Sq X Y) :=
  (S.proto S.tr).Sat x y q

variable {S x y z} {q : Sq X Y} {r : Sq Y Z}

omit [Measured G] in
theorem Sub.part (h : S.Sub S.tr x y f) : S.Part y x (.mono f h.monic) :=
  (sub_mono _).mp h

omit [Measured G] in
theorem Qu.part (h : S.Qu S.tr x y f) : S.Part x y (.epi f h.epic) :=
  (qu_epi _).mp h

omit [Measured G] in
theorem part_refl (S : Atelier G J) (x : S.M X) : S.Part x x (.refl _) :=
  (S.proto _).sat_refl _

omit [Measured G] in
theorem part_span (S : Atelier G J) (x : S.M X) (q : Sq X Y) :
    S.Part x (S.span x q) q := S.sat_span ..

theorem rk_pull (q : Sq X Y) (U : Sb Y) : rk (q.pull U) = rk q.lo + rk U := by
  have e (V : Sb Y) : rk (q.pull V) = rk V + rk q.proj.ker := by
    rw [q.pull_eq, Sb.rk_eq, Length.sb_push_monic _ q.hi.incl_monic, Length.sb_pull,
      q.proj_epic.range, inf_top_eq]; rfl
  rw [e, show q.lo = q.pull ⊥ from rfl, e, Sb.rk_bot, zero_add, add_comm]

namespace Part

variable (h : S.Part x y q)
include h

omit [Measured G] in
theorem sat : (S.proto j).Sat x y q := sat_all h j

omit [Measured G] in
theorem seq (k : S.Part y z r) : S.Part x z (q.seq r) := (h.sat _).seq k

omit [Measured G] in
theorem prod {p : Sq Z W} {w : S.M W} (k : S.Part z w p) :
    S.Part (S.plus x z) (S.plus y w) (q.prod p) := (h.sat _).prod k

omit [Measured G] in
theorem pull (U : Sb Y) :
    S.d j x (q.pull U) = S.d j x q.lo + S.d j y U := by
  apply EReal.coe_eq_coe_iff.mp
  rw [EReal.coe_add]; exact (h.sat j).pull U

omit [Measured G] in
theorem total : S.d j x q.hi = S.d j x q.lo + S.d j y ⊤ := h.pull j ⊤

theorem gain_pull (t U V) :
    gain (S.d j x) t (q.pull U) (q.pull V) = gain (S.d j y) t U V := by
  rw [gain_eq, gain_eq, h.pull, h.pull, rk_pull, rk_pull]
  ring

variable [S.Tame] {K L : Sb Y}

theorem win_pull (t) (kl : K ≤ L) :
    win (S.d j x) (q.pull K) (q.pull L) t = win (S.d j y) K L t := by
  apply le_antisymm
  · apply win_le (q.pull_mono kl)
    intro U a b
    have e := q.pull_push_of_mem ((q.lo_le_pull _).trans a) (b.trans (q.pull_le_hi _))
    rw [← e] at a b ⊢
    rw [h.gain_pull]
    exact (S.tariff ..).le_win (q.pull_le_pull.mp a) (q.pull_le_pull.mp b) t
  · apply win_le kl
    intro U a b
    rw [← h.gain_pull]
    exact (S.tariff ..).le_win (q.pull_mono a) (q.pull_mono b) t

theorem tip {t} {U : Sb Y} (p : Tip (S.d j x) (q.pull K) (q.pull L) t (q.pull U)) :
    Tip (S.d j y) K L t U := by
  have a := q.pull_le_pull.mp p.lo
  have b := q.pull_le_pull.mp p.hi
  refine ⟨a,b, ?_, ?_⟩
  · rw [← h.gain_pull, p.eq, h.win_pull j t (a.trans b)]
  · have e := p.cap
    rw [rk_pull,rk_pull,add_sub_add_left_eq_sub,
      show win _ _ _ = win (S.d j y) K L from funext (fun t => h.win_pull j t (a.trans b))] at e
    exact e

end Part
end Atelier
end OAI.NumberTheory.Langlands.FundamentalCurve.Down
