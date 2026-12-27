module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rect.Transit


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P2.Rect

open Arc
variable {C : Type*} [Category* C]
variable {I : Type} [Finite I]

attribute [local instance 2000] Preorder.smallCategory

open SharedCat
open BirchSwinnertonDyer.CategoryTheory.Subobject
open _root_.CategoryTheory.Subobject hiding inf inf_le_left inf_le_right le_inf sup sInf sInf_le le_sInf sSup sSup_le le_sSup
variable [Abelian C]


variable [Length C] [Length.Complete C]
variable {V : Net (I → Pole) C} {o : I → ℝ} {c : ℝ}
variable {B D E : I → Pole} {i j : I} {P Q : Pole} {q : Seam}
variable {τ : ℝ} {r : Rig τ}
variable {J : Type} [Finite J]
variable {e : J ↪ I} {z : I} {x y : J} {X : J → Pole} {θ : ℝ}

omit [Finite I] in
theorem Letter.trim_le [Finite I] (B : I → Pole) (l : Letter I) : l.trim B ≤ B := by
  cases l with
  | bot | top => exact le_rfl
  | edge i hp => exact lower_le B i hp

omit [Finite I] in
theorem safe_high [Finite I] {o : I → ℝ} {B : I → Pole} {θ : ℝ}
    (hb : High θ o B) (k : Subtype (Safe θ o B)) :
    High θ o ((safeLetters θ o B k).trim B) := by
  rcases k with ⟨(_|_|_),h⟩
  · exact hb
  · exact hb
  · exact h

omit [Finite I] in
theorem puts_trim [Finite I] {J : Type} [Finite J] (e : J ↪ I) (B X) (l : Letter J) :
    (l.map e).trim (puts e B X) = puts e B (l.trim X) := by
  cases l with
  | bot | top => rfl
  | edge => simp [Letter.map,Letter.trim,lower]

variable {L R : I → Pole} {s t : SeamTuple J Seam}

omit [Finite J] in
lemma imprint_project [Finite J] {e : J ↪ I} {L : I → Pole}
    (m : BoxLaw o V) (hb : 0 < rest o B (Set.range e))
    (A : I → Pole) (X) (s : SeamTuple J Seam) (le : ∀ k, k ∉ Set.range e → mass (L k) = 0) :
    select (Letter.map e) (imprint V (s.extend e) L (puts e A X)) =
      (rest o A (Set.range e) / rest o B (Set.range e)) • imprint (slice V e B) s (L ∘ e) X := by
  have u : puts e A X + L = puts e (A+L) (X + L ∘ e) := by
    funext k
    by_cases h : k ∈ Set.range e
    · obtain ⟨k,rfl⟩ := h
      simp
    · simp [h]
  rw [imprint,imprint,u,← stamp_slice]
  apply stamp_scale
  have a : rest o (A+L) (Set.range e) = rest o A (Set.range e) :=
    rest_congr (fun k h => by rw [Pi.add_apply,map_add,le k h,add_zero])
  rw [m.ranks_slice_scale e hb.ne' (A+L),a]

lemma near_project (m : BoxLaw o V) (hb : 0 < rest o B (Set.range e))
    (hx : High θ (o ∘ e) X)
    {G : (I → Pole) → Prop} {δ : ℝ} (near : NearRanks o c G δ
      (imprint V (s.extend e) L) (imprint V (t.extend e) R))
    (le : ∀ k, k ∉ Set.range e → mass (L k) = 0)
    (re : ∀ k, k ∉ Set.range e → mass (R k) = 0)
    {A : I → Pole} (ha : 0 < rest o A (Set.range e))
    (good : ∀ Y, Y ≤ X → High θ (o ∘ e) Y → G (puts e A Y)) :
    StatsNear (δ * (c * rest o B (Set.range e) * vol (o ∘ e) X))
      (select (safeLetters θ (o ∘ e) X) (imprint (slice V e B) s (L ∘ e) X))
      (select (safeLetters θ (o ∘ e) X) (imprint (slice V e B) t (R ∘ e) X)) := by
  have h := near _ (good _ le_rfl hx) (Letter.map e ∘ safeLetters θ (o ∘ e) X) (fun k => by
    rw [Function.comp_apply,puts_trim]
    exact good _ (Letter.trim_le _ _) (safe_high hx k))
  rw [← select_select, ← select_select,imprint_project m hb A X s le,
    imprint_project m hb A X t re,select_smul,select_smul,vol_puts] at h
  refine StatsNear.cancel (div_pos ha hb) ?_
  rw [mul_left_comm _ δ,← mul_assoc _ _ (vol ..),mul_left_comm _ c,
    div_mul_cancel₀ _ hb.ne',mul_assoc c]
  exact h

open Filter Topology in
lemma exact_of_near {K : Type} {d f : Stats K} (a b : ℝ)
    (h : ∀ τ, 0 < τ → τ ≤ 1/100 → StatsNear (a*τ*b) d f) :
    d = f := by
  have g : Tendsto (fun τ => a*τ*b) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using ((tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi 0)
      (show Tendsto (fun τ => τ) (𝓝 (0:ℝ)) (𝓝 0) from tendsto_id)).const_mul a).mul_const b
  apply StatsNear.eq
  apply StatsNear.limit g
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (Iic_mem_nhds (by norm_num : (0:ℝ) < 1/100))] using h

lemma rest_pos (S : Set I) (w : ∀ i, i ∉ S → 0 < wd o B i) :
    0 < rest o B S :=
  fp_pos fun i => (w _ i.property).trans_le (le_posPart _)

omit [Finite J] in
private lemma ambient [Finite J] {e : J ↪ I} {z : I}
    (o : I → ℝ) (hz : z ∉ Set.range e) {m : ℝ} (hm : 0 < m) :
    ∃ A, 0 < rest o A (Set.range e) ∧ ∀ X, wd o (puts e A X) z = m := by
  choose A w using fun i => exists_width (P := Pole) (o i) m
  exact ⟨A,rest_pos _ (fun i _ => hm.trans_eq (w i).symm),
    fun X => by rw [wd,puts_out _ _ _ hz,w]⟩

lemma oneAx_comp (e : J ↪ I) (x P) :
    oneAx (e x) P ∘ e = oneAx x P := by
  funext k
  by_cases h : k = x
  · simp [h]
  · simp [h,e.injective.ne h]

omit [Finite I] in
lemma wd_puts [Finite I] {J : Type} [Finite J] (o : I → ℝ) (e : J ↪ I) (A X) (x) :
    wd o (puts e A X) (e x) = wd (o ∘ e) X x := by rw [wd,puts_apply]; rfl

omit [Finite I] in
private lemma spare_ne [Finite I] {J : Type} [Finite J] {e : J ↪ I} {z : I}
    (hz : z ∉ Set.range e) (x) : z ≠ e x := by
  rintro rfl; exact hz ⟨_,rfl⟩

lemma packet_independent (k : RankEq o V o V) (h : i ≠ j) (p p' : Packet q) :
    p.mark V i j = p'.mark V i j := by
  funext B
  apply stamp_eq
  apply k.eq
  constructor
  · intro l
    rw [Pi.add_apply,Pi.add_apply,map_add,map_add,p.weight h,p'.weight h]
  · intro l
    rw [Pi.add_apply,Pi.add_apply,Pole.pin_add,Pole.pin_add,
       (p.anchor _ _ _).pin_eq,(p'.anchor _ _ _).pin_eq]

namespace Loaded
variable (l : Loaded o c V)
include l

omit l [Finite J] in
lemma sliced [Finite J] (l : Loaded o c V) (e : J ↪ I) (B) :
    Loaded (o ∘ e) (c * rest o B (Set.range e)) (slice V e B) :=
  ⟨l.toMeasured.slice e B,KLaw.slice l.law e B⟩

variable (hb : 0 < rest o B (Set.range e)) (hz : z ∉ Set.range e)
include hb hz

theorem invariant :
    RankEq (o ∘ e) (slice V e B) (o ∘ e) (slice V e B) := by
  apply Matches.of_single
  intro X x P ha hw
  rw [show put x X (X x+P) = X + oneAx x P from by
    funext j; by_cases h : j = x <;> simp [h]]
  have mw {K : Type} [Finite K] (k j : K) : mass (oneAx k P j) = (0:ℝ) := by
    by_cases h : j = k
    · rw [h,oneAx_self,hw]
    · simp [h]
  have mm := (l.sliced e B).toMeasured
  refine ranks_eq_of_high (θ := mass P⁺ + 1) mm mm
    (fun j => by rw [mw,sub_self]) ?_ X
  intro Y hy
  apply exact_of_near 40 (c * rest o B (Set.range e) * vol (o ∘ e) Y)
  intro τ pos ht
  obtain ⟨m,hm,n⟩ := l.anchor (spare_ne hz x).symm pos ht ha hw
  obtain ⟨A,a,w⟩ := ambient o hz hm
  rw [← SeamTuple.extend_zero e] at n
  have p := near_project l.box hb hy n
    (fun _ _ => mw _ _) (fun _ _ => mw _ _) a
    (fun U _ hu => ⟨by rw [wd_puts]; exact (hu x).le,w U⟩)
  have out : oneAx z P ∘ e = 0 := funext fun j => oneAx_ne (spare_ne hz j).symm P
  rw [out,oneAx_comp,imprint_zero,imprint,stamp_zero] at p
  exact p.symm

theorem superb :
    Superb (o ∘ e) (c * rest o B (Set.range e)) (slice V e B) := by
  have self := l.invariant hb hz
  have g := l.sliced e B
  apply superb_of_single g.toMeasured self
  intro x y h q hp hn
  obtain ⟨p⟩ := Packet.exists_packet hp hn
  refine shiftGood_of_high (θ := q.mu + 1) g.toMeasured self
    (SeamTuple.pair_nonneg _ _ hp) (g.full h hp hn) (p.anchor _ _) (p.weight h) ?_
  intro X hx
  apply exact_of_near 43 (c * rest o B (Set.range e) * vol (o ∘ e) X)
  intro τ pos ht
  have w1 : 1 ≤ q.mu + 1 := by linarith [mu_nonneg hp]
  have ws : 0 ≤ wd (o ∘ e) X y := zero_le_one.trans (w1.trans (hx y).le)
  obtain ⟨m,hm,p',n⟩ := l.transit (spare_ne hz x).symm (e.injective.ne h) (spare_ne hz y)
    pos ht hp hn ws
  obtain ⟨A,a,w⟩ := ambient o hz hm
  have good (U) (u : U ≤ X) (hu : High (q.mu + 1) (o ∘ e) U) :
      Zone o (e x) z (e y) q (wd (o ∘ e) X y) m (puts e A U) :=
    ⟨⟨by rw [wd_puts]; exact (hu x).le, w U⟩, by
      rw [wd_puts]; exact ⟨w1.trans (hu y).le,width_mono _ (u y)⟩⟩
  rw [Packet.mark, ← SeamTuple.extend_pair,← imprint_zero,
      ← SeamTuple.extend_zero e] at n
  have k := near_project l.box hb hx n (fun _ ht => by
      rw [p'.shift_ne (spare_ne ht x) (spare_ne ht y),map_zero])
    (fun _ _ => map_zero mass) a good
  have t : p'.shift (e x) (e y) ∘ e = p'.shift x y :=
    congrArg₂ (· + ·) (oneAx_comp e x _) (oneAx_comp e y _)
  rw [t,← Packet.mark,packet_independent self h p' p,
      show (0 : I → Pole) ∘ (e : J → I) = (0 : J → Pole) from rfl,imprint_zero] at k
  exact k.symm

end Loaded

end BSD.P2.Rect

end OAI.NumberTheory.BirchSwinnertonDyer
