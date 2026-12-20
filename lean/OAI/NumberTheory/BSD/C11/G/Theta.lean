module

public import OAI.NumberTheory.BSD.C11.G.Pair
public import OAI.NumberTheory.BSD.C09.Chart.Subquot
import OAI.NumberTheory.RankCircuits.Cash

/-!
# Changing frame

Suppose `p` and `q` exhibit Y as a subquotient of W. Assume
their domains (upper endpoints) are disjoint, so we can compare
the two presentations in their direct sum. Inside this sum
`theta p q` is the equality relation (represented as differences).
The key is a degree lower bound on this one cut in W (obtained
in the original chart, then retained in the relaxed plane degree).
It allows sliding cuts of Y×X between the two presentations in the mixed chart.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.C11.G

open HeckeWeil.AR ShaFiniteness Stage Obj
variable {C : Stage} {W X Y : C.Obj}

section

variable (p q : W.Subquot Y)

def theta : W.Cut :=
  (inl ..).comap (p.r.cut ⊔ q.r.cut)

lemma theta_comm : theta p q = theta q p := by rw [theta, theta, sup_comm]

lemma mem_theta {w} :
    w ∈ theta p q ↔ ∃ a b y, p.r a y ∧ q.r b y ∧ w = a - b := by
  change (w,(0:Y)) ∈ p.r.cut ⊔ q.r.cut ↔ _
  rw [Cut.mem_sup]

  constructor
  · rintro ⟨⟨a,y⟩,ha,⟨b,z⟩,hb,h⟩
    obtain ⟨h₁,h₂⟩ := Prod.ext_iff.mp h
    refine ⟨a, -b, y, ha, ?_, by rw [sub_neg_eq_add]; exact h₁.symm⟩
    rw [eq_neg_of_add_eq_zero_left (show y + z = 0 from h₂)]
    exact q.r.cut.neg_mem hb
  · rintro ⟨a,b,y,ha,hb,rfl⟩
    exact ⟨(a,y),ha,(-b,-y),q.r.cut.neg_mem hb,
      Prod.ext (sub_eq_add_neg a b).symm (add_neg_cancel y)⟩

lemma theta_mk {a b y} (ha : p.r a y) (hb : q.r b y) : a - b ∈ theta p q :=
  (mem_theta ..).mpr ⟨_,_,_,ha,hb,rfl⟩

lemma theta_le : theta p q ≤ p.pull ⊤ ⊔ q.pull ⊤ := by
  intro w hw
  obtain ⟨a,b,y,ha,hb,rfl⟩ := (mem_theta ..).mp hw
  apply Cut.sub_mem
  · exact (show p.pull ⊤ ≤ _ from le_sup_left) (p.mem_pull_top.mpr ⟨_,ha⟩)
  · exact (show q.pull ⊤ ≤ _ from le_sup_right) (q.mem_pull_top.mpr ⟨_,hb⟩)

lemma theta_sup : theta p q ⊔ q.pull ⊤ = p.pull ⊤ ⊔ q.pull ⊤ := by
  refine le_antisymm (sup_le (theta_le ..) le_sup_right) (sup_le ?_ le_sup_right)
  intro w hw
  obtain ⟨y,hy⟩ := p.mem_pull_top.mp hw
  obtain ⟨b,hb⟩ := q.cover.hit y
  exact Cut.mem_sup.mpr ⟨_, theta_mk p q hy hb,
    b, q.mem_pull_top.mpr ⟨_,hb⟩, sub_add_cancel w b⟩

lemma ker_le_theta : p.pull ⊥ ≤ theta p q := by
  intro w hw
  rw [← sub_zero w]
  exact theta_mk p q (p.mem_pull_bot.mp hw) q.r.zeros

lemma theta_inf (hd : p.pull ⊤ ⊓ q.pull ⊤ = ⊥) :
    theta p q ⊓ p.pull ⊤ = p.pull ⊥ := by
  refine le_antisymm ?_ (le_inf (ker_le_theta ..) (p.pull_mono bot_le))
  intro w hw
  obtain ⟨a,b,y,ha,hb,rfl⟩ := (mem_theta ..).mp hw.1
  have h : b ∈ p.pull ⊤ ⊓ q.pull ⊤ := by
    refine ⟨?_, q.mem_pull_top.mpr ⟨_,hb⟩⟩
    rw [← sub_sub_cancel a b]
    exact Cut.sub_mem _ (p.mem_pull_top.mpr ⟨_,ha⟩) hw.2
  rw [hd, Cut.mem_bot] at h
  subst b
  obtain rfl := q.cover.unique hb q.r.zeros
  rw [sub_zero]
  exact p.mem_pull_bot.mpr ha

end

/-! Lift a cut through a presentation of the first factor. -/

def feed (p : W.Subquot Y) (R : (Y ×ₒ X).Cut) : (W ×ₒ X).Cut :=
  (p.prod (.refl X)).pull R

lemma mem_feed (p : W.Subquot Y) (R : (Y ×ₒ X).Cut) (w x) :
    (w,x) ∈ feed p R ↔ ∃ y, p.r w y ∧ (y,x) ∈ R := by
  rw [feed, Subquot.mem_pull]
  simp only [Subquot.prod_r, Subquot.refl_r]
  constructor
  · rintro ⟨⟨y,_⟩,⟨h,rfl⟩,k⟩
    exact ⟨y,h,k⟩
  · rintro ⟨y,h,k⟩
    exact ⟨(y,x), ⟨h,rfl⟩, k⟩

lemma feed_prod (p : W.Subquot Y) (U : Y.Cut) (V : X.Cut) :
    feed p (U.prod V) = (p.pull U).prod V := by simp [feed]

lemma feed_top (p : W.Subquot Y) :
    feed p (⊤ : (Y ×ₒ X).Cut) = (p.pull ⊤).prod ⊤ := by
  simpa using feed_prod p ⊤ (⊤ : X.Cut)

lemma feed_bot (p : W.Subquot Y) :
    feed p (⊥ : (Y ×ₒ X).Cut) = (p.pull ⊥).prod ⊥ := by
  rw [← feed_prod]
  congr 1
  ext
  simp only [Cut.mem_prod, Cut.mem_bot]
  exact Prod.ext_iff

lemma feed_sup (p : W.Subquot Y) (R S : (Y ×ₒ X).Cut) :
    feed p (R ⊔ S) = feed p R ⊔ feed p S :=
  Subquot.pull_sup ..

lemma feed_inf (p : W.Subquot Y) (R S : (Y ×ₒ X).Cut) :
    feed p (R ⊓ S) = feed p R ⊓ feed p S :=
  Subquot.pull_inf ..

lemma len_feed (p : W.Subquot Y) (R : (Y ×ₒ X).Cut) :
    len (feed p R) - len (p.pull ⊥) = len R := by
  have h : len (feed p R) - len (feed p (⊥ : (Y ×ₒ X).Cut)) = _ := Subquot.len_pull ..
  simpa [feed_bot] using h


lemma feed_le_feed (p : W.Subquot Y) {R S : (Y ×ₒ X).Cut} :
    feed p R ≤ feed p S ↔ R ≤ S :=
  Subquot.pull_le_pull ..

lemma feed_le (p : W.Subquot Y) (R : (Y ×ₒ X).Cut) :
    feed p R ≤ (p.pull ⊤).prod ⊤ := by rw [← feed_top, feed_le_feed]; exact le_top

lemma le_feed (p : W.Subquot Y) (R : (Y ×ₒ X).Cut) :
    (p.pull ⊥).prod ⊥ ≤ feed p R := by rw [← feed_bot, feed_le_feed]; exact bot_le

lemma inr_feed (p : W.Subquot Y) (R : (Y ×ₒ X).Cut) :
    (inr ..).comap (feed p R) = (inr ..).comap R := by
  ext x
  change ((0:W),x) ∈ feed p R ↔ ((0:Y),x) ∈ R
  rw [mem_feed]
  constructor
  · rintro ⟨y, h, k⟩
    obtain rfl := p.cover.unique h p.r.zeros
    exact k
  · exact fun h => ⟨0,p.r.zeros,h⟩

lemma snd_feed (p : W.Subquot Y) (R : (Y ×ₒ X).Cut) :
    (snd ..).map (feed p R) = (snd ..).map R := by
  ext x
  simp only [Hom.mem_map]
  constructor
  · rintro ⟨⟨w,_⟩,h,rfl⟩
    obtain ⟨y,-,hy⟩ := (mem_feed ..).mp h
    exact ⟨_,hy,rfl⟩
  · rintro ⟨⟨y,_⟩,h,rfl⟩
    obtain ⟨w,hw⟩ := p.cover.hit y
    exact ⟨_, (mem_feed ..).mpr ⟨y,hw,h⟩, rfl⟩

lemma prod_sup (U U' : W.Cut) (V V' : X.Cut) :
    U.prod V ⊔ U'.prod V' = (U ⊔ U').prod (V ⊔ V') := by
  ext ⟨w,x⟩
  simp only [Cut.mem_sup, Cut.mem_prod]
  constructor
  · rintro ⟨a,ha,b,hb,e⟩
    obtain ⟨e₁,e₂⟩ := Prod.ext_iff.mp e
    exact ⟨⟨_,ha.1,_,hb.1,e₁⟩,⟨_,ha.2,_,hb.2,e₂⟩⟩
  · rintro ⟨⟨a,ha,b,hb,e⟩, ⟨c,hc,d,hd,f⟩⟩
    exact ⟨(a,c),⟨ha,hc⟩,(b,d),⟨hb,hd⟩,Prod.ext e f⟩

lemma prod_inf (U U' : W.Cut) (V V' : X.Cut) :
    U.prod V ⊓ U'.prod V' = (U ⊓ U').prod (V ⊓ V') := by
  ext
  simp only [Cut.mem_inf, Cut.mem_prod]
  exact and_and_and_comm

section
variable (p q : W.Subquot Y) (R : (Y ×ₒ X).Cut)

lemma feed_slide_le :
    feed p R ≤ (theta p q).prod ⊥ ⊔ feed q R := by
  rintro ⟨w,x⟩ h
  obtain ⟨y,hy,k⟩ := (mem_feed ..).mp h
  obtain ⟨v,hv⟩ := q.cover.hit y
  exact Cut.mem_sup.mpr ⟨(w-v,0), ⟨theta_mk p q hy hv,rfl⟩,
    (v,x), (mem_feed ..).mpr ⟨y,hv,k⟩, Prod.ext (sub_add_cancel ..) (zero_add _)⟩

lemma feed_slide :
    (theta p q).prod ⊥ ⊔ feed p R = (theta p q).prod ⊥ ⊔ feed q R := by
  refine le_antisymm (sup_le le_sup_left (feed_slide_le ..)) (sup_le le_sup_left ?_)
  rw [theta_comm]
  exact feed_slide_le ..

lemma feed_cap (hd : p.pull ⊤ ⊓ q.pull ⊤ = ⊥) :
    (theta p q).prod ⊥ ⊓ feed p R = (p.pull ⊥).prod ⊥ := by
  apply le_antisymm
  · refine le_trans (inf_le_inf_left _ (feed_le ..)) ?_
    rw [prod_inf, theta_inf p q hd, bot_inf_eq]
  · refine le_inf ?_ (le_feed ..)
    exact fun _ h => ⟨ker_le_theta p q h.1,h.2⟩

lemma feed_restrict [C.Full] (hd : p.pull ⊤ ⊓ q.pull ⊤ = ⊥) :
    ((theta p q).prod ⊥ ⊔ feed p R) ⊓ (q.pull ⊤).prod ⊤ = feed q R := by
  rw [feed_slide, theta_comm, sup_comm, sup_inf_assoc_of_le _ (feed_le q R)]
  rw [prod_inf, theta_inf q p ((inf_comm ..).trans hd), bot_inf_eq,
      sup_eq_left.mpr (le_feed ..)]

lemma feed_join :
    ((theta p q).prod ⊥ ⊔ feed p R) ⊔ (q.pull ⊤).prod ⊤ =
      (p.pull ⊤ ⊔ q.pull ⊤).prod ⊤ := by
  rw [feed_slide, sup_assoc, sup_eq_right.mpr (feed_le ..), prod_sup, theta_sup, bot_sup_eq]

end

variable [C.Full]

/-- A strict subquotient presentation. -/
structure Level (D : Degree W.Cut) (E : Degree Y.Cut) (F : Degree (W ×ₒ Y).Cut)
    (p : W.Subquot Y) : Prop where
  bot : D.reg (p.pull ⊥)
  pull (U) : D.extd (p.pull U) = D.extd (p.pull ⊥) + E.extd U
  graph : F.extd p.r.cut = D.extd (p.pull ⊤)

/-- A degree lower bound on the theta cut; allows sliding from p to q. -/
structure Slider (D : Degree W.Cut) (p q : W.Subquot Y) : Prop where
  disjoint : p.pull ⊤ ⊓ q.pull ⊤ = ⊥
  bot : D.reg (p.pull ⊥)
  target : D.reg (q.pull ⊤)
  sum : D.reg (p.pull ⊤ ⊔ q.pull ⊤)
  theta_reg : D.reg (theta p q)
  bound : D.d (p.pull ⊤ ⊔ q.pull ⊤) + D.d (q.pull ⊥) ≤
          D.d (theta p q) + D.d (q.pull ⊤)


namespace Slider

variable {D : Degree W.Cut} {p q : W.Subquot Y}
variable (s : Slider D p q)
include s

lemma target_bot : D.reg (q.pull ⊥) := by
  rw [← theta_inf q p ((inf_comm ..).trans s.disjoint), theta_comm]
  exact D.reg_inf s.theta_reg s.target

lemma extends_degree {D' : Degree W.Cut} (hr : ∀ U, D.reg U → D'.reg U)
    (he : ∀ U, D.reg U → D'.d U = D.d U) : Slider D' p q where
  disjoint := s.disjoint
  bot := hr _ s.bot
  target := hr _ s.target
  sum := hr _ s.sum
  theta_reg := hr _ s.theta_reg
  bound := by
    rw [he _ s.sum, he _ s.target_bot, he _ s.theta_reg, he _ s.target]
    exact s.bound

lemma transfer {E : Degree X.Cut} {F : Degree (W ×ₒ X).Cut} (pair : Pair D E F)
    (R : (Y ×ₒ X).Cut) (hr : F.reg (feed p R)) :
    F.d (feed p R) - D.d (p.pull ⊥) ≤ F.d (feed q R) - D.d (q.pull ⊥) := by
  have h := pair.reg s.theta_reg E.reg_bot
  have h₁ := F.supermod h hr
  have h₂ := F.supermod (F.reg_sup h hr) (pair.reg s.target E.reg_top)
  rw [feed_cap p q R s.disjoint,
      pair.d_prod s.bot E.reg_bot, pair.d_prod s.theta_reg E.reg_bot] at h₁
  rw [feed_restrict p q R s.disjoint, feed_join, pair.d_prod s.sum E.reg_top,
      pair.d_prod s.target E.reg_top] at h₂
  cash only [h₁,h₂,s.bound]

end Slider


namespace Level

variable {D : Degree W.Cut} {E : Degree Y.Cut} {F : Degree (W ×ₒ Y).Cut}
variable {p q : W.Subquot Y} (hp : Level D E F p)
include hp

lemma reg_pull (U) : D.reg (p.pull U) ↔ E.reg U := by
  rw [← D.extd_ne_bot, hp.pull, WithBot.add_ne_bot, D.extd_ne_bot, E.extd_ne_bot,
      and_iff_right hp.bot]

lemma top : D.reg (p.pull ⊤) := (hp.reg_pull _).mpr E.reg_top

lemma d_pull {U} (hu : E.reg U) : D.d (p.pull U) = D.d (p.pull ⊥) + E.d U := by
  apply WithBot.coe_eq_coe.mp
  rw [← D.extd_eq ((hp.reg_pull U).mpr hu), hp.pull, D.extd_eq hp.bot, E.extd_eq hu,
      WithBot.coe_add]

lemma reg_graph : F.reg p.r.cut := by
  rw [← F.extd_ne_bot, hp.graph, D.extd_ne_bot]
  exact hp.top

lemma d_graph : F.d p.r.cut = D.d (p.pull ⊤) := by
  apply WithBot.coe_eq_coe.mp
  rw [← F.extd_eq hp.reg_graph, hp.graph, D.extd_eq hp.top]

lemma slider (hq : Level D E F q) (pair : Pair D E F)
    (hd : p.pull ⊤ ⊓ q.pull ⊤ = ⊥)
    (ha : D.d (p.pull ⊤ ⊔ q.pull ⊤) ≤ D.d (p.pull ⊤) + D.d (q.pull ⊤)) :
    Slider D p q := by
  obtain ⟨h, -, h₁⟩ := pair.split_left (F.reg_sup hp.reg_graph hq.reg_graph)
  refine ⟨hd, hp.bot, hq.top, D.reg_sup hp.top hq.top, h, ?_⟩
  have h₂ := F.supermod hp.reg_graph hq.reg_graph
  have e : p.r.cut ⊓ q.r.cut = ⊥ := by
    apply bot_unique
    rintro ⟨w,y⟩ ⟨a,b⟩
    have z : w ∈ p.pull ⊤ ⊓ q.pull ⊤ :=
      ⟨p.mem_pull_top.mpr ⟨y,a⟩, q.mem_pull_top.mpr ⟨y,b⟩⟩
    rw [hd, Cut.mem_bot] at z
    subst w
    exact Prod.ext rfl (p.cover.unique a p.r.zeros)
  rw [e, F.d_bot, hp.d_graph, hq.d_graph] at h₂
  have k : (snd ..).map p.r.cut = ⊤ := by
    apply top_unique
    intro y _
    obtain ⟨w,hw⟩ := p.cover.hit y
    exact Hom.mem_map.mpr ⟨(w,y),hw,rfl⟩
  rw [Hom.map_sup, k, top_sup_eq] at h₁
  unfold theta
  cash only [h₁,h₂,ha,hq.d_pull E.reg_top]

end Level

end OAI.NumberTheory.BSD.C11.G
