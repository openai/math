module
public import OAI.NumberTheory.BSD.RADCOM.C02.Stamp.Shorten
public import OAI.NumberTheory.BSD.RADCOM.C02.Stamp.Mix

/-!
# Mixing hands

Given an outer ultrafilter on samples, we mix hands to obtain one on
the combined sample. It suffices that layout taxes are uniformly bounded
from above by real values (per layout). This gives uniformly bounded
real excess relative to the ordinary price, so prices have limits;
then use the elementary stability of price rules under such limits.

We mix also shortening packages.
-/

@[expose] public noncomputable section

open OAI.NumberTheory.Transcendence.Tensor (Plane)
open OAI.NumberTheory.ExtendedRiemannHypothesis (View)
open Filter
open OAI.NumberTheory.HeckeWeil.T
open scoped Classical
open OAI.NumberTheory.BSD.RADCOM.Layout

open scoped Topology

namespace OAI.NumberTheory.BSD.RADCOM.Stamp

section Flow

open Money

variable {I : Type*} {A : Type*} {u : Ultrafilter A} {v : A → Ultrafilter I}

/-- Prices converge to a price on the combined sample. -/
def Flows (u : Ultrafilter A) (v : A → Ultrafilter I)
    (x : ∀ a, WithBot (Money (v a))) (X : WithBot (Money (u.bind v))) : Prop :=
  ∃ p : I → WithBot ℝ, bill (u.bind v) p = X ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ a in u,
      x a ≤ bill (v a) p + ↑(Money.cast (v a) ε) ∧
      bill (v a) p ≤ x a + ↑(Money.cast (v a) ε)

lemma flow_bill (p : I → WithBot ℝ) : Flows u v (fun a => bill (v a) p) (bill (u.bind v) p) :=
  ⟨p,rfl,fun ε hε => Eventually.of_forall fun _ => by
    rw [and_self]
    exact le_add_of_nonneg_right (WithBot.coe_nonneg.mpr (cast_pos.mpr hε).le)⟩

lemma flow_mk (p : I → ℝ) : Flows u v (fun a => ↑(Money.mk (v a) p)) (↑(Money.mk (u.bind v) p)) := by
  simpa only [bill_coe] using flow_bill (u := u) (v := v) (fun i => ↑(p i))

namespace Flows

variable {x y : ∀ a, WithBot (Money (v a))} {X Y : WithBot (Money (u.bind v))}

lemma le (hx : Flows u v x X) (hy : Flows u v y Y) (h : ∀ᶠ a in u, x a ≤ y a) : X ≤ Y := by
  obtain ⟨p,rfl,hp⟩ := hx
  obtain ⟨q,rfl,hq⟩ := hy
  rw [bill_le]
  intro ε hε
  change ∀ᶠ a in u, ∀ᶠ i in v a, p i ≤ q i + ↑ε
  have pos : 0 < ε/3 := by positivity
  filter_upwards [hp _ pos,hq _ pos,h] with a pa qa ha
  have l := pa.2.trans (add_le_add (ha.trans qa.1) le_rfl)
  rw [add_assoc, ← WithBot.coe_add, ← map_add, ← mk_const, ← bill_coe, ← bill_add] at l
  filter_upwards [bill_le.mp l _ pos] with i li
  rwa [add_assoc, ← WithBot.coe_add, show ε/3+ε/3+ε/3=ε by ring] at li

lemma eq (hx : Flows u v x X) (hy : Flows u v y Y) (h : ∀ᶠ a in u, x a = y a) : X = Y :=
  le_antisymm (hx.le hy (h.mono fun _ e => e.le)) (hy.le hx (h.mono fun _ e => e.ge))

lemma congr (hx : Flows u v x X) (h : ∀ᶠ a in u, x a = y a) : Flows u v y X := by
  obtain ⟨p,e,f⟩ := hx
  refine ⟨p,e,fun ε hε => ?_⟩
  filter_upwards [h,f ε hε] with a ha f
  rwa [← ha]

lemma add (hx : Flows u v x X) (hy : Flows u v y Y) :
    Flows u v (fun a => x a + y a) (X + Y) := by
  obtain ⟨p,rfl,hp⟩ := hx
  obtain ⟨q,rfl,hq⟩ := hy
  refine ⟨_,bill_add ..,fun ε hε => ?_⟩
  filter_upwards [hp _ (half_pos hε), hq _ (half_pos hε)] with a px qy
  rw [bill_add, ← add_halves ε, map_add, WithBot.coe_add]
  constructor
  · rw [add_add_add_comm (bill _ _)]
    exact add_le_add px.1 qy.1
  · rw [add_add_add_comm (x a)]
    exact add_le_add px.2 qy.2

end Flows

lemma flow_lse {w : ℝ} (hw : 0 ≤ w) {B : Type} [Fintype B]
    {x : ∀ a, B → WithBot (Money (v a))} {X : B → WithBot (Money (u.bind v))}
    (h : ∀ b, Flows u v (fun a => x a b) (X b)) :
    Flows u v (fun a => lse w (x a)) (lse w X) := by
  choose p e q using h
  rw [← funext e, lse_bill hw]
  refine ⟨_,rfl,fun ε hε => ?_⟩
  filter_upwards [eventually_all.mpr fun b => q b _ hε] with a ha
  rw [← lse_bill hw, ← lse_add_const hw, ← lse_add_const hw]
  exact ⟨lse_mono hw (fun b => (ha b).1), lse_mono hw (fun b => (ha b).2)⟩

lemma flow_cast {f : A → ℝ} {c : ℝ} (h : Tendsto f u (𝓝 c)) :
    Flows u v (fun a => ↑(Money.cast (v a) (f a))) (↑(Money.cast (u.bind v) c)) := by
  refine ⟨fun _ => ↑c, bill_coe .., fun ε hε => ?_⟩
  filter_upwards [h.eventually (Icc_mem_nhds (sub_lt_self c hε)
    (lt_add_of_pos_right _ hε))] with a ha
  rw [bill_coe, mk_const]
  simp only [← WithBot.coe_add, WithBot.coe_le_coe, ← map_add, Money.cast_le]
  exact ⟨ha.2,sub_le_iff_le_add.mp ha.1⟩

lemma exists_real_limit {f : A → ℝ} {lo hi : ℝ}
    (p : ∀ᶠ a in u, f a ∈ Set.Icc lo hi) :
    ∃ c, Tendsto f u (𝓝 c) := by
  obtain ⟨c,_,q⟩ := (isCompact_Icc (a := lo) (b := hi)).ultrafilter_le_nhds
    (u.map f) (le_principal_iff.mpr p)
  exact ⟨c,q⟩

lemma Flows.excess {x y : ∀ a, WithBot (Money (v a))} {X}
    (hx : Flows u v x X) (lo : ∀ a, x a ≤ y a) {b : ℝ}
    (hi : ∀ a, y a ≤ x a + ↑(Money.cast (v a) b)) : ∃ c : ℝ,
      Flows u v y (X + ↑(Money.cast (u.bind v) c)) := by
  have q (a : A) : ∃ r ∈ Set.Icc 0 (max b 0), x a + ↑(Money.cast (v a) r) = y a := by
    specialize lo a; specialize hi a
    rcases eq_or_ne (x a) ⊥ with h|h
    · rw [h, WithBot.bot_add] at hi
      exact ⟨0,⟨le_rfl,le_max_right ..⟩, by rw [h, WithBot.bot_add, hi.antisymm bot_le]⟩
    obtain ⟨Y,e⟩ := WithBot.ne_bot_iff_exists.mp (ne_bot_of_gt
      ((bot_lt_iff_ne_bot.mpr h).trans_le lo))
    obtain ⟨Z,d⟩ := WithBot.ne_bot_iff_exists.mp h
    rw [← d, ← e] at lo hi ⊢
    rw [WithBot.coe_le_coe, ← sub_nonneg] at lo
    rw [← WithBot.coe_add, WithBot.coe_le_coe, ← sub_le_iff_le_add'] at hi
    obtain ⟨r,h⟩ := st_exists_between ((map_zero (Money.cast (v a))).le.trans lo) hi
    rw [h, Money.cast_nonneg] at lo
    rw [h, Money.cast_le] at hi
    exact ⟨r,⟨lo,le_max_of_le_left hi⟩,by rw [← WithBot.coe_add,← h, add_sub_cancel]⟩
  choose f p e using q
  obtain ⟨c,t⟩ := exists_real_limit (u := u) (Eventually.of_forall p)
  exact ⟨c,(hx.add (flow_cast t)).congr (Eventually.of_forall e)⟩

end Flow

variable {K : Type} [Field K] [CharZero K] {I : Type 1} {S : Setup K I}
  {τ : Type} {D : Decor τ} {L : Layout τ} {s : Spec S}

variable {A : Type*} {u : Ultrafilter A} {s' : A → Spec S}

lemma flow_ordinary (g : I → Card K D L) :
    Flows u (fun a => (s' a).u) (fun a => (s' a).ordinary D g)
      ((Spec.mix u s').ordinary D g) := flow_bill _

namespace Hand

def Mixes (e : ∀ a, Hand (s' a) D) (E : Hand (Spec.mix u s') D) : Prop :=
  ∀ {L : Layout τ} {g : I → Card K D L}, Caged S.u g →
    Flows u (fun a => (s' a).u) (fun a => (e a).val g) (E.val g)

def TaxBounded (e : ∀ a, Hand (s' a) D) : Prop :=
  ∀ L, ∃ c : ℝ, ∀ a, (e a).tax L ≤ Money.cast (s' a).u c

lemma mix_exists [ScoreAPI] (u : Ultrafilter A) (e : ∀ a, Hand (s' a) D)
    (bounded : TaxBounded e) : ∃ E : Hand (Spec.mix u s') D, Mixes e E := by
  let s := Spec.mix u s'
  have p {L : Layout τ} (g : I → Card K D L) :
      ∃ X : WithBot (Money s.u), Caged S.u g →
        Flows u (fun a => (s' a).u) (fun a => (e a).val g) X ∧ (X ≠ ⊥ ↔ Live S.u g) := by
    by_cases h : Caged S.u g
    swap
    · exact ⟨⊥, fun hx => (h hx).elim⟩
    obtain ⟨b,q⟩ := bounded L
    have hi (a) : (e a).val g ≤ (s' a).ordinary D g + ↑(Money.cast (s' a).u (b+b)) := by
      refine ((e a).val_upper h).trans (add_le_add le_rfl (WithBot.coe_le_coe.mpr ?_))
      rw [map_add]
      refine add_le_add (le_trans ?_ (q a)) (q a)
      rw [← WithBot.coe_le_coe, ← val_tax, ← val_tax]
      exact (e a).dominates (caged_idCard ..)
    obtain ⟨c,hc⟩ := (flow_ordinary (u := u) g).excess (fun a => (e a).dominates h) hi
    refine ⟨_,fun _ => ⟨hc,?_⟩⟩
    change s.ordinary D g + ↑(Money.cast s.u c) ≠ ⊥ ↔ _
    rw [WithBot.add_ne_bot, and_iff_left WithBot.coe_ne_bot]
    exact (s.raw D).ne_bot h
  choose v q using @p
  refine ⟨{ val := v
            ne_bot := fun h => (q _ h).2
            dominates := fun h => (flow_ordinary _).le (q _ h).1
              (Eventually.of_forall fun a => (e a).dominates h)
            empty := fun h => (q _ h).1.eq (flow_ordinary _)
              (Eventually.of_forall fun a => (e a).empty h)
            prod := fun h k => (q _ (h.mul k)).1.eq ((q _ h).1.add (q _ k).1)
              (Eventually.of_forall fun a => (e a).prod h k)
            rename := fun h r => (q _ (h.rename r)).1.eq (q _ h).1
              (Eventually.of_forall fun a => (e a).rename h r)
            cheaper := ?_ }, fun h => (q _ h).1⟩
  intro L g h c hg hh p
  exact (q _ hg).1.le ((q _ hh).1.add (flow_mk (fun t : S.Pair => c t.1)))
    (Eventually.of_forall fun a => (e a).cheaper hg hh p)

variable {e : ∀ a, Hand (s' a) D} {E : Hand (Spec.mix u s') D}

lemma Mixes.direct [WidthAPI] (mix : Mixes e E) {J : ℝ}
    (p : ∀ a, (e a).Direct J) : E.Direct J := by
  intro L g X Y sites w hg split t
  refine (mix hg).eq ?_ (Eventually.of_forall fun a => p a hg split t)
  refine flow_lse (ge_of_tendsto t (Eventually.of_forall fun _ => width_nonneg _)) ?_
  intro b
  cases b
  · exact mix (g := fun i => (g i).set (Y i)) hg
  · exact mix (g := fun i => (g i).set (X i)) hg

lemma Mixes.tax (mix : Mixes e E) (L) :
    Flows u (fun a => (s' a).u) (fun a => ↑((e a).tax L)) (↑(E.tax L) : WithBot (Money (Spec.mix u s').u)) := by
  simp only [← val_tax]
  exact mix (caged_idCard ..)

variable [ScoreAPI] [WidthAPI] [GetsAPI]

lemma Mixes.adjusted (mix : Mixes e E) {q : Ticket D K I} {b} (p : q.Valid S b) :
    Tendsto (fun a => q.adjusted (e a)) u (𝓝 (q.adjusted E)) := by
  obtain ⟨c,h⟩ := exists_real_limit (u := u) (f := fun a => q.adjusted (e a))
    (lo := -b) (hi := b) (Eventually.of_forall fun a => abs_le.mp (p.abs_adjusted _))
  have eq : E.val q.card =
      ↑(Money.cast (Spec.mix u s').u c) + ↑(q.baseCash (Spec.mix u s')) + ↑(E.tax q.L) := by
    exact (mix p.card_caged).eq (((flow_cast h).add
      (flow_mk (fun t : S.Pair => q.base t.1 t.2))).add (mix.tax _))
      (Eventually.of_forall fun a => by rw [p.val, WithBot.coe_add, WithBot.coe_add]; rfl)
  rw [p.val, ← WithBot.coe_add, ← WithBot.coe_add, WithBot.coe_eq_coe] at eq
  simp only [add_left_inj, Money.cast_inj] at eq
  rwa [eq]

lemma Mixes.wrap (mix : Mixes e E) (bounded : TaxBounded e)
    (wrap : ∀ a, Nonempty (Wrap (e a))) : Nonempty (Wrap E) := by
  let w a := (wrap a).some
  have bd (J : ℝ) : TaxBounded (fun a => (w a).hand J) := by
    intro L
    simp only [Wrap.tax]
    exact bounded L
  choose F p using fun J => mix_exists u _ (bd J)
  refine ⟨⟨F, fun hJ => Mixes.direct (@p _) (fun a => (w a).direct hJ), ?_, ?_, ?_⟩⟩
  · intro J H hJ h L g hg
    exact (p H hg).le (p J hg) (Eventually.of_forall fun a => (w a).anti hJ h hg)
  · intro J L
    exact WithBot.coe_injective ((Mixes.tax (@p J) L).eq (mix.tax L)
      (Eventually.of_forall fun a => by rw [Wrap.tax]))
  · intro J hJ q b hb valid
    exact ⟨le_of_tendsto_of_tendsto' (mix.adjusted valid) (Mixes.adjusted (@p J) valid)
      (fun a => ((w a).adj hJ hb valid).1),
      le_of_tendsto_of_tendsto' (Mixes.adjusted (@p J) valid) ((mix.adjusted valid).add_const _)
        (fun a => ((w a).adj hJ hb valid).2)⟩

end Hand
end OAI.NumberTheory.BSD.RADCOM.Stamp
