module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Assembly.Station
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Assembly.Lab
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.FreqBox.Tiling
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pool

/-!
# Costs and period rules on primary tapes after pins

Period transports up the width slide, which pushes the cut of
any pure box prior to the cut of the mixed prior. This gives cost
control with the reduced width. For uniform mixed prior bounds
tile into pieces individually controlled by this estimate.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter

namespace BSD.P2.Assembly
open Primary SharedCat

variable {ι : Type} [Fintype ι] [DecidableEq ι] {p : Problem ι}
    {r : Option Level → ℝ}

namespace Lab
open _root_.CategoryTheory CategoryTheory Subobject _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Count

variable {Q : Pole}

/-- Period after a slide. -/
lemma slide_period (R : Register p) (h : R.world.Local r R.coords)
    (hq : Pin R.F Q) {w} (ew : p.W - Q.width = w) (hw : 0 < w) :
    Period r (Set.Iic R.F) w R.loc (fun B => R.cut (Q+B)) := by
  have e : p.W - w = Q.width := ew ▸ sub_sub_cancel ..
  have le := sub_nonneg.mp (e.symm ▸ hq.width)
  let i := R.world.slide R.coords w p.W Q
  have mi : Mono i := R.world.mono_slide _ hq e
  have maps : (R.world.loc R.coords w).Maps R.loc (push i) := by
    have := mono_feed (hq.at_gap R.coords e) (scalar_inj ..)
    exact h.push _
  have anchor (a : Pole) (ha : a.IsAnchor) :
      R.cut (Q+a) = push i (R.world.cut R.coords w a) := by
    rw [splitCut _ hq.val.1 ha,Register.cut,
      World.cut_pin _ _ _ hq.val.1,World.cut_anchor _ _ _ ha,World.cut_anchor _ _ _ ha]
    have hp : pull i (R.world.anchor R.coords p.W a) = R.world.anchor R.coords w a :=
      R.world.pull_anchor hw.le le (hq.at_gap _ e) (scalar_inj ..) a
    rw [← hp,push_pull,R.world.image_slide _ hq e]
  have pin (a : Pole) (ha : Pin R.F a) :
      R.cut (Q+a) = push i (R.world.cut R.coords w a) := by
    rw [Register.cut,World.cut_pin _ _ _ (hq.add ha).val.1,
      World.cut_pin _ _ _ ha.val.1,R.world.push_slide_pin _ hq ha e]
  have box (B : FreqBox) (t) := anchor _ (B.isAnchor_pole t)
  let per := h.period hw
  refine {cost := ?_, span := ?_, cross := ?_, digit := ?_}
  · intro B t hw ok
    rw [box]
    exact maps.costLe (per.cost B t hw ok)
  · intro _ B _ s t C f test hs act ok
    let hom : InfHom _ _ := ⟨push i, push_inf i⟩
    have e' := map_finset_inf' hom hs (fun j => R.world.cut R.coords w ((C j).pole (f j)))
    simp_rw [anchor 0 (.zero),box]
    exact e' ▸ (maps.span (per.span test hs act ok))
  · intro a j B C u ok b lt act
    rw [box,box]
    exact maps.le (per.cross a j B C u ok b lt act)
  · intro a x t s ok ht lt hw
    have hs := ht.trans lt
    rw [pin _ ⟨smul_nonneg hs.le (Sector.pole_nonneg _),
      (a.target.isPin_pole.smul _),(a.atLevel_target ok).smul _⟩,
      anchor _ ((a.pool_isAnchor x).smul _)]
    exact maps.le (per.digit a x ok ht lt ((mul_le_of_le_one_right hs.le a.target_width_le).trans hw))

variable (l : Lab p r) {A : Pole}

lemma growsTint (t : Tint) :
    ∀ᶠ n in l.u, t.Allowed (Set.Iic (l.reg n).F) := by
  cases t with
  | all => exact .of_forall (fun _ => trivial)
  | single F _ => exact l.grows.eventually (eventually_ge_atTop F)

lemma period (hq : 0 ≤ Q) (hp : Q.IsPin)
    (hw : 0 < p.W - Q.width) :
    ∀ᶠ n in l.u, Period r (Set.Iic (l.reg n).F) (p.W-Q.width)
      (l.reg n).loc (fun B => (l.reg n).cut (Q+B)) := by
  filter_upwards [l.growsPole Q] with n hn
  exact slide_period _ (l.tests n) ⟨hq,hp,hn⟩ rfl hw

lemma cost_pin (n) (hp : A.IsPin) :
    (l.reg n).loc.costLe ((l.reg n).cut A) 0 := by
  rw [Register.cut,World.cut_pin _ _ _ hp]
  exact (l.tests n).costLe_fmap _ _

lemma cost_jet (n i x a) :
    (l.reg n).loc.costLe (((l.reg n).jet i x).level a) 0 := by
  rw [Register.jet_level]
  exact (l.tests n).costLe_fmap _ _

end Lab

def Fee (r : Option Level → ℝ) (w : ℝ) (A : Pole) (c : ℝ) :=
  0 ≤ A ∧ ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {p : Problem ι}
    (l : Lab p r) {Q : Pole}, 0 ≤ Q → Q.IsPin → p.W - Q.width = w →
      ∀ᶠ n in l.u, (l.reg n).loc.costLe ((l.reg n).cut (Q+A)) c

namespace Fee

variable {w : ℝ} {A B : Pole}

lemma pin (ha : 0 ≤ A) (h : A.IsPin) : Fee r w A 0 :=
  ⟨ha,fun l _ _ hp _ => .of_forall (fun n => l.cost_pin n (hp.add h))⟩

lemma box {b : FreqBox} (hw : b.μ ≤ w) (t) :
    Fee r w (b.pole t) (b.bound t r w) := by
  refine ⟨b.pole_nonneg _,fun l _ hq hp e => ?_⟩
  subst w
  filter_upwards [l.period hq hp (b.μ_pos.trans_le hw),l.growsTint t]
    with n hn ht
  exact hn.cost b t hw ht

lemma empty (ha : 0 ≤ A) (hw : w ≤ 0) : Fee r w A 0 := by
  refine ⟨ha, fun l Q hq hp e => ?_⟩
  filter_upwards [l.growsPole Q,l.growsPole (Q+A)] with n h1 h2
  have h := sub_nonpos.mp (e.trans_le hw)
  have h' := h.trans (Pole.width_le_width (le_add_of_nonneg_right ha))
  rw [Register.cut_bot _ (add_nonneg hq ha) h2 h',← Register.cut_bot _ hq h1 h]
  exact l.cost_pin n hp

lemma sup {a b : ℝ} (ha : Fee r w A a) (hb : Fee r w B b) :
    Fee r w (A ⊔ B) (a+b) := by
  refine ⟨ha.1.trans le_sup_left,fun l Q hq hp e => ?_⟩
  filter_upwards [ha.2 l hq hp e,hb.2 l hq hp e,l.growsPole (Q+A),l.growsPole (Q+B)]
    with n h1 h2 h3 h4
  rw [add_sup, Register.cut_sup _ (add_nonneg hq ha.1) h3 (add_nonneg hq hb.1) h4]
  exact (l.tests n).costLe_inf h1 h2

lemma sup_ex (ha : ∃ a, Fee r w A a) (hb : ∃ b, Fee r w B b) :
    ∃ c, Fee r w (A ⊔ B) c := by
  obtain ⟨a,ha⟩ := ha
  obtain ⟨b,hb⟩ := hb
  exact ⟨_,ha.sup hb⟩

open FreqBox in
lemma exists_fee (r : Option Level → ℝ) (w) (ha : 0 ≤ A) :
    ∃ c, Fee r w A c := by
  rcases le_or_gt w 0 with hw|hw
  · exact ⟨_, empty ha hw⟩
  have e : A = A.pin ⊔ A.anchor := by
    apply Pole.ext'
    · intro x
      simpa using (sup_eq_left.mpr (ha (.inl x))).symm
    · intro x
      simpa using (sup_eq_right.mpr (ha (.inr x))).symm
  rw [e]
  refine sup_ex ⟨_,pin (Pole.pin_nonneg ha) (by simp)⟩ ?_
  obtain ⟨_,hl⟩ := A.anchor.exists_atLevel
  obtain ⟨s,t,h⟩ := exists_tiling_small (Pole.anchor_nonneg ha) (by simp) hl hw
  rcases s.eq_empty_or_nonempty with rfl|hne
  · rw [t.eq_sum,Finset.sum_empty]
    exact ⟨_,pin le_rfl (.zero)⟩
  rw [t.eq_sup' hne]
  exact Finset.sup'_induction (p := fun B => ∃ c, Fee r w B c)
    hne Tile.pole (fun _ ha _ hb => sup_ex ha hb) (fun i hi => ⟨_,box (h i hi) _⟩)

end Fee

open Classical in
def tariff (r : Option Level → ℝ) : Tariff where
  r := r
  fee w A := if h : 0 ≤ A then (Fee.exists_fee r w h).choose else 0

lemma Price.ok {A w c} (h : Price (tariff r) w A c) : Fee r w A c := by
  cases h with
  | fee ha =>
    simp only [tariff,_root_.dite_eq_left ha]
    exact Exists.choose_spec _
  | pin ha hp => exact .pin ha hp
  | box hw => exact .box hw _

namespace Lab
variable (l : Lab p r) {Q A B : Pole}

lemma fee (ha : 0 ≤ A) :
    ∃ c, ∀ᶠ n in l.u, (l.reg n).loc.costLe ((l.reg n).cut A) c := by
  obtain ⟨c,h⟩ := Fee.exists_fee r p.W ha
  exact ⟨c,by simpa using h.2 l le_rfl (.zero) (by simp)⟩

lemma test_span (hq : 0 ≤ Q) (hp : Q.IsPin)
    {v} (h : Span (p.W-Q.width) v A B) :
    ∀ᶠ n in l.u, (l.reg n).loc.span v ((l.reg n).cut Q)
      ((l.reg n).cut (Q+A)) ((l.reg n).cut (Q+B)) := by
  cases h with
  | @test _ D _ s t C f test hs act =>
    have hw := (mul_pos D.pos (logPeriod_pos _)).trans_le act
    filter_upwards [l.growsPole Q,l.period hq hp hw,l.growsTint t,
      eventually_all.mpr (fun i : s => l.growsPole ((C i).pole (f i)))]
      with n hl per ht hm
    let R := l.reg n
    have e := (inf_sup' (fun P => 0 ≤ P ∧ P.AtLevel R.F) (fun P => R.cut (Q+P))
      (fun hx hy => ⟨⟨hx.1.trans le_sup_left,hx.2.sup hy.2⟩,by
        rw [add_sup]
        exact R.cut_sup (add_nonneg hq hx.1) (hl.add hx.2) (add_nonneg hq hy.1) (hl.add hy.2)⟩)
      hs (fun i => (C i).pole (f i))
      (fun i hi => ⟨(C i).pole_nonneg _,hm ⟨i,hi⟩⟩)).2
    rw [e]
    simpa using per.span test hs act ht

end Lab
end BSD.P2.Assembly

end OAI.NumberTheory.BirchSwinnertonDyer
