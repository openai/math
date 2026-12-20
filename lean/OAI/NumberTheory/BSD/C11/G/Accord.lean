module
public import OAI.NumberTheory.BSD.C11.G.Theta
public import OAI.NumberTheory.BSD.C11.G.Gamma
public import OAI.NumberTheory.BSD.C05.Energy.Grad.Matrix
import OAI.NumberTheory.RankCircuits.Cash

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.C11.G

open HeckeWeil.AR ShaFiniteness Stage Obj Paints Plane
open scoped RealInnerProductSpace

variable {C : Stage} {W X Y : C.Obj}

/-- Four presentations of Y as subquotient of W. -/
structure Present (W Y : C.Obj) where
  q (pos pm : Bool) : W.Subquot Y
  cross (p m : Bool) : W ⟶ₒ W
  carries (p m : Bool) : (q true p).Sq (q false m) (cross p m) Y.id

namespace Present
variable (P : Present W Y)

/-- Stick to this one positive frame as primary. -/
def base := P.q true false

/-- Section cut, which will be identified in the rank ultralimit. -/
def mark : Bool → Bool → W.Cut
  | true, p => (P.q true p).pull ⊤
  | false, m => (P.q false m).pull ⊥

/-- Presentation relation. -/
def graph (pos pm : Bool) : (W ×ₒ Y).Cut := (P.q pos pm).r.cut

end Present

/-- Relation cuts compatible with frame comparisons. In a positive
frame they lie over the mark; in a negative frame they contain it. -/
structure Pattern (mark : Bool → Bool → W.Cut) (cross : Bool → Bool → W ⟶ₒ W)
    (r : ℝ) (L : Bool → Bool → (W ×ₒ X).Cut) : Prop where
  pos (p) : L true p ≤ (mark true p).prod ⊤
  neg (m) : (mark false m).prod ⊥ ≤ L false m
  length (pos pm) : len (L pos pm) = len (mark pos pm) + if pos then 0 else r
  map (p m) : ((cross p m).prodMap X.id).map (L true p) ≤ L false m

lemma len_graph (q : W.Subquot Y) : len q.r.cut = len (q.pull ⊤) := by
  have h : (inl ..).comap q.r.cut = q.pull ⊥ := by
    ext w
    rw [Subquot.mem_pull_bot]
    rfl
  have k : (snd ..).map q.r.cut = ⊤ := by
    apply top_unique
    intro y _
    obtain ⟨w,hw⟩ := q.cover.hit y
    exact Hom.mem_map.mpr ⟨(w,y),hw,rfl⟩
  rw [Pair.len_left, h, k]
  cash only [q.len_pull ⊤]

lemma Present.pattern (P : Present W Y) : Pattern P.mark P.cross Y.vol P.graph where
  pos p := by
    rintro ⟨w,y⟩ h; exact ⟨(P.q ..).mem_pull_top.mpr ⟨y,h⟩, trivial⟩
  neg m := by
    rintro ⟨w,y⟩ h
    have hy : y = 0 := h.2
    subst y
    exact (P.q ..).mem_pull_bot.mp h.1
  length pos pm := by
    rw [Present.graph, len_graph]
    cases pos
    · change _ = len ((P.q false pm).pull ⊥) + len (⊤ : Y.Cut)
      cash only [(P.q false pm).len_pull ⊤]
    · simp [Present.mark]
  map p m := by
    rw [Hom.gc]
    rintro ⟨w,y⟩ h
    exact P.carries p m h

/-- Descend from the positive frame. -/
def descend (q : W.Subquot Y) (U : (W ×ₒ X).Cut) : (Y ×ₒ X).Cut :=
  (q.prod (.refl X)).part U

private lemma mem_part (q : W.Subquot Y) (U) (y) :
    y ∈ q.part U ↔ ∃ w ∈ U, q.r w y := by
  simp only [Subquot.part, Hom.mem_map, Hom.mem_comap]
  constructor
  · rintro ⟨a,ha,rfl⟩
    exact ⟨_,ha,q.incl_proj a⟩
  · rintro ⟨w,hw,h⟩
    obtain ⟨a,rfl,rfl⟩ := q.r_iff.mp h
    exact ⟨a,hw,rfl⟩

lemma mem_descend (q : W.Subquot Y) (U : (W ×ₒ X).Cut) (y x) :
    (y,x) ∈ descend q U ↔ ∃ w, (w,x) ∈ U ∧ q.r w y := by
  rw [descend, mem_part]
  simp only [Subquot.prod_r, Subquot.refl_r]
  constructor
  · rintro ⟨⟨w,x'⟩, h, k, rfl⟩
    exact ⟨w,h,k⟩
  · rintro ⟨w,h,k⟩
    exact ⟨(w,x),h,k,rfl⟩

lemma descend_feed (q : W.Subquot Y) (R : (Y ×ₒ X).Cut) :
    descend q (feed q R) = R :=
  Subquot.part_pull ..

lemma le_feed_descend (q : W.Subquot Y) {U : (W ×ₒ X).Cut}
    (h : U ≤ (q.pull ⊤).prod ⊤) :
    U ≤ feed q (descend q U) := by
  rintro ⟨w,x⟩ hw
  obtain ⟨y,hy⟩ := q.mem_pull_top.mp (h hw).1
  exact (mem_feed ..).mpr ⟨y,hy,(mem_descend ..).mpr ⟨w,hw,hy⟩⟩

namespace Pattern
variable {P : Present W Y} {L : Bool → Bool → (W ×ₒ X).Cut}
variable (h : Pattern P.mark P.cross Y.vol L)
include h

lemma len' (pos pm) :
    len (L pos pm) = len ((P.q pos pm).pull ⊥) + Y.vol := by
  rw [h.length]
  cases pos
  · rfl
  · simp only [Present.mark, ite_true, add_zero]
    change _ = _ + len (⊤ : Y.Cut)
    cash only [(P.q true pm).len_pull ⊤]

lemma bridge (p m) :
    feed (P.q false m) (descend (P.q true p) (L true p)) ≤ L false m := by
  rintro ⟨w,x⟩ hw
  obtain ⟨y,hy,h'⟩ := (mem_feed ..).mp hw
  obtain ⟨v,hv,k⟩ := (mem_descend ..).mp h'
  let u := P.cross p m v
  have hu : (P.q false m).r u y := P.carries p m k
  have ha : (w-u,(0:X)) ∈ L false m := by
    apply h.neg m
    refine ⟨(P.q false m).mem_pull_bot.mpr ?_,rfl⟩
    rw [← sub_self y]
    exact Corr.sub hy hu
  have hb : (u,x) ∈ L false m :=
    h.map p m (Hom.mem_map.mpr ⟨(v,x),hv,rfl⟩)
  have hc := (L false m).add_mem ha hb
  change (w-u+u,0+x) ∈ _ at hc
  rwa [sub_add_cancel, zero_add] at hc

variable [C.Full]

lemma compare_pair (p m) :
    let R := descend (P.q true p) (L true p)
    len R = Y.vol ∧ feed (P.q true p) R = L true p ∧ feed (P.q false m) R = L false m := by
  intro R
  have hp : L true p ≤ feed (P.q true p) R := le_feed_descend _ (h.pos p)
  have hm : feed (P.q false m) R ≤ L false m := h.bridge p m
  have hr : len R = Y.vol := by
    cash only [len_mono hp, len_mono hm, h.len' true p, h.len' false m,
      len_feed (P.q true p) R, len_feed (P.q false m) R]
  refine ⟨hr, (eq_of_len_eq hp ?_).symm, eq_of_len_eq hm ?_⟩
  · cash only [hr,h.len' true p,len_feed (P.q true p) R]
  · cash only [hr,h.len' false m,len_feed (P.q false m) R]

end Pattern

variable [C.Full]

def Present.common (P : Present W Y) (L : Bool → Bool → (W ×ₒ X).Cut) :
    (Y ×ₒ X).Cut := descend P.base (L true false)

namespace Pattern
variable {P : Present W Y} {L : Bool → Bool → (W ×ₒ X).Cut}
variable (h : Pattern P.mark P.cross Y.vol L)
include h

lemma len_common : len (P.common L) = Y.vol :=
  (h.compare_pair false false).1

lemma feed_common (pos pm) : feed (P.q pos pm) (P.common L) = L pos pm := by
  cases pos
  · exact (h.compare_pair false pm).2.2
  · obtain ⟨_,hp,hq⟩ := h.compare_pair pm false
    have he : P.common L = descend (P.q true pm) (L true pm) := by
      rw [← descend_feed (P.q false false) (P.common L),
        show feed (P.q false false) (P.common L) = _ from (h.compare_pair false false).2.2,
        ← hq, descend_feed]
    rw [he]
    exact hp

lemma feed_base : feed P.base (P.common L) = L true false :=
  h.feed_common _ _

end Pattern


/-! ## Plane degrees -/

variable {β : Set.Ioc (0 : ℝ) 1}

def probeTrans (flip pos pm : Bool) : Plane := Herm.outer (transverse flip pos pm)

lemma probeTrans_nonneg (flip pos pm) : 0 ≤ probeTrans flip pos pm := outer_nonneg _

/-- Input inequalities read on the matched system. -/
structure Accord (flip : Bool) (P : Present W Y) (D : PlaneDegree β W.Cut) : Prop where
  bot : D.reg (P.base.pull ⊥)
  top : D.reg (P.base.pull ⊤)
  slider (pos pm) : ¬(pos = true ∧ pm = false) →
    Slider (D.pp (probeTrans flip pos pm)) (P.q pos pm) P.base
  degree (pos pm) :
    let d := (D.pp (probeTrans flip pos pm)).d
    d ((P.q pos pm).pull ⊥) =
      if pos then -(d (P.base.pull ⊤) - d (P.base.pull ⊥)) else 0

namespace Accord

variable {flip : Bool} {P : Present W Y} {D : PlaneDegree β W.Cut}
variable (h : Accord flip P D)

/-- Degree induced on Y via the base presentation. -/
def target : PlaneDegree β Y.Cut :=
  D.restrict P.base.pull h.bot h.top P.base.pull_inf P.base.pull_sup


lemma reg_target (U) : h.target.reg U ↔ D.reg (P.base.pull U) := Iff.rfl

lemma dm_target {U} (hu : D.reg (P.base.pull U)) :
    h.target.dm U = D.dm (P.base.pull U) - D.dm (P.base.pull ⊥) := by
  rw [MatrixDegree.dm, target, MatrixDegree.d_restrict D hu]
  rfl

lemma pp_target {A} (hA : 0 ≤ A) :
    h.target.pp A =
      (D.pp A).restrict P.base.pull h.bot h.top P.base.pull_inf P.base.pull_sup :=
  MatrixDegree.view_restrict D (sw_nonneg β hA) ..

include h

lemma reg (pos pm) : D.reg ((P.q pos pm).pull ⊥) := by
  by_cases hp : pos = true ∧ pm = false
  · obtain ⟨rfl,rfl⟩ := hp
    exact h.bot
  · exact (h.slider pos pm hp).bot

lemma extends_degree {D' : PlaneDegree β W.Cut} (hr : ∀ U, D.reg U → D'.reg U)
    (he : ∀ U, D.reg U → D'.dm U = D.dm U) : Accord flip P D' where
  bot := hr _ h.bot
  top := hr _ h.top
  slider pos pm hp := (h.slider pos pm hp).extends_degree hr (fun U hu => by
    rw [D'.d_pp (probeTrans_nonneg ..), D.d_pp (probeTrans_nonneg ..), he _ hu])
  degree pos pm := by
    have h₀ := h.degree pos pm
    simp only [D.d_pp (probeTrans_nonneg ..)] at h₀
    simp only [D'.d_pp (probeTrans_nonneg ..)]
    rw [he _ (h.reg pos pm), he _ h.top, he _ h.bot]
    exact h₀

end Accord


/-- Mixed comparison input, in the degree at the plane limit. -/
structure Mixed (P : Present W Y) (D : PlaneDegree β W.Cut) (E : PlaneDegree β X.Cut) where
  mass : X.vol = Y.vol
  zero : E.dm ⊤ = 0
  F : PlaneDegree β (W ×ₒ X).Cut
  pair : Pairing D E F
  L : Bool → Bool → (W ×ₒ X).Cut
  pattern : Pattern P.mark P.cross Y.vol L
  reg (pos pm) : F.reg (L pos pm)
  nonneg (pos pm) : 0 ≤ F.dm (L pos pm)

namespace Mixed

variable {flip : Bool} {P : Present W Y} {D : PlaneDegree β W.Cut}
variable {E : PlaneDegree β X.Cut}
variable (m : Mixed P D E) (h : Accord flip P D)

/-- The comparison relation Γ inside Y×X. -/
def cut : (Y ×ₒ X).Cut := P.common m.L

lemma feed_cut (pos pm) : feed (P.q pos pm) m.cut = m.L pos pm :=
  m.pattern.feed_common pos pm

lemma feed_base : feed P.base m.cut = m.L true false :=
  m.pattern.feed_base

/-- Degree on Y×X induced from W×X. -/
def mixed : PlaneDegree β (Y ×ₒ X).Cut :=
  m.F.restrict (feed P.base)
    (by rw [feed_bot]; exact m.pair.reg h.bot E.reg_bot)
    (by rw [feed_top]; exact m.pair.reg h.top E.reg_top)
    (feed_inf _) (feed_sup _)


lemma reg_mixed {U} : (m.mixed h).reg U ↔ m.F.reg (feed P.base U) := Iff.rfl

lemma dm_mixed {U} (hu : m.F.reg (feed P.base U)) :
    (m.mixed h).dm U = m.F.dm (feed P.base U) - D.dm (P.base.pull ⊥) := by
  rw [MatrixDegree.dm, mixed, MatrixDegree.d_restrict m.F hu]
  change m.F.dm _ - m.F.dm (feed P.base ⊥) = _
  rw [feed_bot, m.pair.dm_prod h.bot E.reg_bot, E.dm_bot, add_zero]

lemma pairing : Pairing h.target E (m.mixed h) where
  reg_prod {U V} := by rw [m.reg_mixed, feed_prod, m.pair.reg_prod, h.reg_target]
  dm_prod {U V} hu hv := by
    rw [h.reg_target] at hu
    rw [m.dm_mixed, feed_prod, m.pair.dm_prod hu hv, h.dm_target hu]
    · abel
    · rw [feed_prod]
      exact m.pair.reg hu hv

lemma reg_feed : m.F.reg (feed P.base m.cut) := by
  rw [m.feed_base]
  exact m.reg ..

lemma reg_cut : (m.mixed h).reg m.cut := (m.reg_mixed h).mpr m.reg_feed

lemma transverse (pos pm) :
    let T := probeTrans flip pos pm
    (if pos then ⟪T, h.target.dm ⊤⟫ else 0) ≤ ⟪T, (m.mixed h).dm m.cut⟫ := by
  intro T
  have hT : 0 ≤ T := probeTrans_nonneg ..
  rw [m.dm_mixed h m.reg_feed, inner_sub_right,
      ← m.F.d_pp hT, ← D.d_pp hT]
  let p := P.q pos pm

  have e : (if pos then ⟪T, h.target.dm ⊤⟫ else 0) =
      -(D.pp T).d (p.pull ⊥) := by
    rw [h.dm_target h.top, inner_sub_right, ← D.d_pp hT, ← D.d_pp hT]
    have de : (D.pp T).d (p.pull ⊥) = _ := h.degree pos pm
    rw [de]
    split
    · exact (neg_neg _).symm
    · exact neg_zero.symm
  rw [e]
  apply le_trans (b := (m.F.pp T).d (feed p m.cut) - (D.pp T).d (p.pull ⊥))
  · rw [← zero_sub]
    apply sub_le_sub_right
    rw [m.F.d_pp hT, m.feed_cut]
    exact inner_nonneg hT (m.nonneg ..)
  · by_cases hp : pos = true ∧ pm = false
    · obtain ⟨rfl,rfl⟩ := hp
      exact le_rfl
    apply (h.slider pos pm hp).transfer (m.pair.pp hT)
    rw [m.feed_cut]
    exact m.reg ..


def gamma : Gamma flip E h.target where
  mass := m.mass
  zero := m.zero
  mixed := m.mixed h
  pair := m.pairing h
  cut := m.cut
  length := m.pattern.len_common.trans m.mass.symm
  reg := m.reg_cut h
  at_A := by
    rw [A_transverse, real_inner_smul_left _ ((m.mixed h).dm m.cut) _, inner_add_left]
    exact mul_nonneg (by norm_num) (add_nonneg
      (m.transverse h false false) (m.transverse h false true))
  at_B := by
    rw [B_transverse, real_inner_smul_left _ (h.target.dm ⊤) _,
      real_inner_smul_left _ ((m.mixed h).dm m.cut) _, inner_add_left, inner_add_left]
    exact mul_le_mul_of_nonneg_left (add_le_add
      (m.transverse h true false) (m.transverse h true true)) (by norm_num)

lemma kernel_gamma : (m.gamma h).kernel = (inr ..).comap (m.L true false) := by
  rw [← m.feed_base, inr_feed]
  rfl

lemma image_gamma : (m.gamma h).image = (snd ..).map (m.L true false) := by
  rw [← m.feed_base, snd_feed]
  rfl

end Mixed
end OAI.NumberTheory.BSD.C11.G
