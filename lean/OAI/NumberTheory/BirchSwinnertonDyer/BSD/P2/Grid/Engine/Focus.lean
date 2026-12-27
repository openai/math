module

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Canvas.Display
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Grid.Domination
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Grid.Approx

/-!
# Recovering jets
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Grid

open _root_.CategoryTheory CategoryTheory Subobject SharedCat

universe v u

namespace Engine
open Chassis

variable {K : Type} [Fintype K] {pens : K → Pencil}
  {C : Type u} [Category.{v} C] [Abelian C] [LengthInf C] {X Y : C}
  (G : Engine pens X)

open Filter Topology _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Count

variable [DecidableEq K] [SubobjectComplete C] [SubobjectUpper C]
  {p : Pole} {F F' : Level} {a : K → ℚ}
  {k : K} {x : (pens k).Point} {w : Weight}
  (l : Low p) (wa : Wide a)

variable {L : Site F pens} {c : ℝ}

/-! ## All prolongations -/

def lit (L : Site F pens) (k : K) (ad : L.Admits p w c) : Term (Atom F pens p) :=
  .atom (.spot L k ad)

/-- Minimum of the corresponding literals over all prolongations. -/
def lights (T : Tower L F') (k : K) (ad : L.Admits p w c) :=
  bunch fun i ↦ lit (T.lift i) k (T.admits i ad)

abbrev clip (L : Site F pens) (k : K) (ad : L.Admits p w c) (a) :=
  (G.table L k l ad a).score

variable [Length.Complete (LengthInf.Fin C)]

include wa in
lemma prolong (T : Tower L F') (ad : L.Admits p w c) :
    (lights T k ad).eval (G.view l a) = G.clip l L k ad a := by
  ext t : 1
  rw [lights,level_bunch]
  simp only [lit,Term.eval,view,clip]
  rcases le_or_gt t c with ht|ht
  · apply UnderRoof.ext
    rw [UnderRoof.cut_iInf]
    simp_rw [G.table_cut _ k _ _ (wa k).le ht]
    rw [← inf_iInf,G.reflect_lifts _ T]
  · simp [Table.bot _ ht]

lemma copy {B : Scene F pens} (hp : 0 < p.width) (e g : Term (Atom F pens p))
    (h : e.eval B.pattern ≤ g.eval B.pattern) :
    e.eval (G.view l B.a) ≤ g.eval (G.view l B.a) := by
  intro t
  rw [← inf_eq_left]
  refine eq_of_le_of_size_eq inf_le_left ?_
  have eq := G.local_law (B := B) l hp (e.inf g) t
  simpa only [Term.eval,inf_eq_left.mpr h,Score.level_inf,G.local_law l hp] using eq.symm

/-! ## Infimum definition -/

inductive Look (p : Pole) (k : K) (x : (pens k).Point) (c : ℝ)
| cap
| lens {F : Level} (L : Site F pens) (e : L.pt k = x) {w : Weight} (ad : L.Admits p w c)

def see : Look p k x (a k) → Score (UnderRoof (G.roof p a))
  | .cap => Score.const (a k)
  | .lens L _ ad => G.clip l L k ad a

omit [Length.Complete (LengthInf.Fin C)] in
include wa in
lemma see_pos (r : Look p k x (a k)) : Score.const 0 ≤ G.see l r := by
  cases r
  · exact Score.const_mono (Rat.cast_pos.mpr (wa k)).le
  · exact (Table.bounds _).1

instance : Nonempty (Look p k x c) := ⟨.cap⟩

def jet (l : Low p) (wa : Wide a) (k : K) (x : (pens k).Point) :=
  (inf_score_exists (G.see_pos l wa (k := k) (x := x))).choose

section
omit [Length.Complete (LengthInf.Fin C)]
lemma level (k x t) :
    (G.jet l wa k x).level t = ⨅ r : Look p k x (a k), (G.see l r).level t :=
  (inf_score_exists (G.see_pos l wa)).choose_spec _

lemma jet_le (e : L.pt k = x) (ad : L.Admits p w (a k)) :
    G.jet l wa k x ≤ G.clip l L k ad a :=
  fun t ↦ (G.level l wa k x t).trans_le (iInf_le (fun r ↦ (G.see l r).level t) (Look.lens L e ad))

lemma jet_bounds (k x) :
    Score.const 0 ≤ G.jet l wa k x ∧ G.jet l wa k x ≤ Score.const (a k) := by
  constructor
  · exact fun t ↦ (G.level l wa k x t).ge.trans' (le_iInf fun _ ↦ G.see_pos l wa _ t)
  · exact fun t ↦ (G.level l wa k x t).trans_le (iInf_le (fun r : Look p k x (a k) ↦ (G.see l r).level t) .cap)

lemma jet_bot {t : ℝ} (ht : ↑(a k) < t) :
    (G.jet l wa k x).level t = ⊥ := by
  simpa [Score.level_const,ht.not_ge] using (G.jet_bounds l wa k x).2 t
end

variable (B : Scene F pens) {A : Set (Site F pens)}

/-- Uniform finite recovery, simultaneously in the room and in the engine.
Comparison on all prolongations gives the upper bound by full jet + ε. -/
lemma finite_jet (full : ∀ k, (pens k).IsFull)
    (good : (pens k).GoodPoint x F) (h : Abundant k x A)
    (adm : ∀ L∈A, L.Admits p w (B.a k)) {ε : ℝ} (he : 0 < ε) :
    ∃ (s : Finset (Site F pens)) (hs : ∀ L∈s, L∈A) (_ : Nonempty (s : Type)),
      let d := bunch fun L : s ↦ lit L.val k (adm _ (hs _ L.prop))
      Caps (B.jet p k x) (d.eval B.pattern) ε ∧
      Caps (G.jet l B.wide k x) (d.eval (G.view l B.a)) ε := by
  obtain ⟨s,hs,ne,back⟩ := B.back k (p := p) (w := w) good h he
  have : Nonempty (s : Type) := ne.to_subtype
  let ad (L : s) := adm _ (hs _ L.prop)
  have pt (L : s) := h.focus _ (hs _ L.prop)
  refine ⟨s,hs,‹_›,⟨fun t ↦ ?_, fun t ↦ ?_⟩, fun t ↦ ?_, fun t ↦ ?_⟩
  · rw [level_bunch]
    exact le_iInf fun L ↦ B.jet_le _ _ (ad L) good (pt L) _
  · rw [Score.level_shift,level_bunch]
    exact le_trans (iInf_mono fun L ↦ le_iInf fun _ ↦ le_rfl)
      (back le_rfl B.spare (fun L ↦ .refl _) (fun L _ ↦ ad L) t)
  · rw [level_bunch]
    exact le_iInf fun L ↦ G.jet_le l B.wide (pt L) (ad L) _
  rw [Score.level_shift,level,level_bunch]
  refine le_iInf fun r ↦ ?_
  cases r with
  | cap =>
    let L : s := Classical.ofNonempty
    exact iInf_le_of_le L (((G.table _ k l (ad L) B.a).bounds.2 t).trans
      ((Score.const _).antitone (sub_le_self t he.le)))
  | @lens F₁ M e v admit =>
    have := B.arith
    obtain ⟨F',hh,hg,hg'⟩ := ((eventually_high full k x).and
      ((eventually_ge_atTop F).and (eventually_ge_atTop F₁))).exists
    let B' := B.change hh.spare
    let T (L : s) := (tower_exists hg L.val).some
    obtain ⟨S⟩ := tower_exists hg' M
    have eq := G.copy (B := B') l admit.width_pos
      (bunch fun L ↦ lights (T L) k (ad L)) ((lights S k admit).shift ε) (by
        intro u
        rw [Term.eval,Score.level_shift,lights,level_bunch,level_bunch]
        simp_rw [lights,level_bunch]
        exact (back hg hh.spare T (fun L i ↦ (T L).admits i (ad L)) _).trans
          (le_iInf fun i ↦ B'.jet_le _ _ (S.admits i admit) hh.ready.good
            (by rw [S.pt,e]) _)) t
    rw [level_bunch,Term.eval,Score.level_shift] at eq
    simp_rw [G.prolong l B'.wide] at eq
    exact eq

instance weight_ne : Nonempty Weight :=
  ⟨⟨1/2,by norm_num,by norm_num⟩⟩

def Small (w : Weight) (p : Pole) (c : ℝ) :=
  0 < p.width → w.val * c ≤ p.width

lemma tiny (p) (hc : 0 < c) : ∀ᶠ w in atBot, Small w p c := by
  rcases le_or_gt p.width 0 with h|h
  · exact Eventually.of_forall fun _ pos ↦ False.elim (pos.not_ge h)
  obtain ⟨b,bp,hb⟩ := exists_between (lt_min zero_lt_one (div_pos h hc))
  exact eventually_atBot.mpr ⟨⟨b,bp,(lt_min_iff.mp hb).1⟩, fun w hw _ ↦
    ((lt_div_iff₀ hc).mp ((show w.val ≤ b from hw).trans_lt (lt_min_iff.mp hb).2)).le⟩

omit [Fintype K] [DecidableEq K] in
lemma Small.admits (h : Small w p c) (hp : 0 < p.width) (hc : 0 < c)
    (t : L.S.Touch p 0) : L.Admits p w c :=
  ⟨t,hc,(mul_le_of_le_one_right (mul_pos w.prop.1 hc).le (Spread.mass_le _)).trans (h hp)⟩

section
omit [Length.Complete (LengthInf.Fin C)]

abbrev cut (k x t) := ((G.jet l wa k x).level t).cut

lemma cut_wire (k x t) : G.cut l wa k x t ≤ G.W p a :=
  ((G.jet ..).level _).below

lemma boxed (k x t) : G.Boxed a (G.cut l wa k x t) :=
  ⟨p,G.cut_wire ..⟩

lemma cut_bot {t : ℝ} (ht : ↑(a k) < t) : G.cut l wa k x t = ⊥ := by
  simp [cut,jet_bot _ _ _ ht]

lemma cut_band (small : Small w p (a k)) (touch : L.S.Touch p 0) (e : L.pt k = x) (t) :
    G.cut l wa k x t ≤ G.band L (.single k w) a (w.val*t) := by
  rcases le_or_gt p.width 0 with h|h
  · exact (G.cut_wire ..).trans ((G.W_bot h).trans_le bot_le)
  rcases lt_or_ge (a k : ℝ) t with ht|ht
  · exact (G.cut_bot l wa ht).trans_le bot_le
  refine (UnderRoof.le_iff.mp (G.jet_le l wa e
    (small.admits h (Rat.cast_pos.mpr (wa k)) touch) t)).trans ?_
  rw [clip,G.table_cut _ _ _ _ (wa k).le ht]
  exact inf_le_right
end

variable [∀ k, (pens k).IsArith] (full : ∀ k, (pens k).IsFull)
include full

abbrev stage (wa : Wide a) (u : Factorial) (sp : Spare F pens) : Scene F pens :=
  ⟨a,wa,u,fun _ ↦ inferInstance,sp⟩

lemma le_cut (high : High F k x) (h : Abundant k x A) (small : Small w p (a k))
    {t : ℝ} (ht : t ≤ a k) {R : Subobject X} (r : R ≤ G.W p a)
    (yes : ∀ L∈A, R ≤ G.band L (.single k w) a (w.val*t)) :
    R ≤ G.cut l wa k x t := by
  rcases le_or_gt p.width 0 with hp|hp
  · exact r.trans ((G.W_bot hp).trans_le bot_le)
  refine le_level_cut fun t' ht' ↦ ?_
  obtain ⟨s,hs,ne,-,_,cap⟩ := G.finite_jet l (stage wa default high.spare) full high.ready.good
    (h.touch p) (fun L hL ↦ small.admits hp (Rat.cast_pos.mpr (wa k)) hL.2) (sub_pos.mpr ht')
  specialize cap t
  rw [Score.level_shift,sub_sub_cancel,level_bunch] at cap
  refine le_trans ?_ (UnderRoof.le_iff.mp cap)
  rw [UnderRoof.cut_iInf]
  refine le_iInf fun L ↦ ?_
  simp only [lit,Term.eval,view,stage]
  rw [G.table_cut _ _ _ _ (wa k).le ht]
  exact le_inf r (yes _ (hs _ L.prop).1)

/-! ## Links and products -/

variable {p' q : Pole} (l' : Low p') {b d : K → ℚ} (wb : Wide b)
  {G} {H : Engine pens Y} {f : X ⟶ Y}

lemma move (h : G.Link H f q d) (reach : p + q ≤ p') (reach' : a + d ≤ b) (widen : a ≤ b)
    (k x t) :
    push f (G.cut l wa k x t) ≤ H.cut l' wb k x t := by
  rcases lt_or_ge (a k : ℝ) t with ht|ht
  · simp [G.cut_bot l wa ht]
  obtain ⟨_,high⟩ := (eventually_high full k x).exists
  obtain ⟨w,w₁,w₂⟩ := ((tiny p (Rat.cast_pos.mpr (wa k))).and
    (tiny p' (Rat.cast_pos.mpr (wb k)))).exists
  have h' : G.Link H f q (b-a) :=
    { h with wire := fun _ _ ↦ (h.wire ..).trans (H.W_mono le_rfl
      (add_le_add_right (le_sub_iff_add_le'.mpr reach') _)) }
  refine H.le_cut l' wb full high ((high.abundant.touch p).touch q) w₂
    (ht.trans (Rat.cast_le.mpr (widen _)))
    (((push_mono _ (G.cut_wire ..)).trans (h.wire ..)).trans (H.W_mono reach reach')) ?_
  rintro L ⟨⟨pt,touch⟩,tq⟩
  refine (push_mono _ (G.cut_band l wa w₁ touch pt t)).trans ?_
  simpa using (h'.bridge tq).map (.single k w) a (w.val*t)

lemma reflect (h : G.Link H f q 0) (monic : G.Faithful f) (width : q.width ≤ 0) (k x t) :
    G.W p a ⊓ pull f (H.cut l' wa k x t) ≤ G.cut l wa k x t := by
  rcases lt_or_ge (a k : ℝ) t with ht|ht
  · rw [H.cut_bot l' wa ht,G.cut_bot l wa ht]; exact monic p a
  obtain ⟨_,high⟩ := (eventually_high full k x).exists
  obtain ⟨w,w₁,w₂⟩ := ((tiny p (Rat.cast_pos.mpr (wa k))).and
    (tiny p' (Rat.cast_pos.mpr (wa k)))).exists
  refine G.le_cut l wa full high ((high.abundant.touch p').touch q) w₁ ht inf_le_left ?_
  rintro L ⟨⟨pt,touch⟩,tq⟩
  exact (inf_le_inf (G.W_le_bottom_depth ..)
    (pull_mono _ (H.cut_band l' wa w₂ touch pt t))).trans
    (h.reflect _ monic tq width ..)

lemma product {Z : C} {D : Engine pens Z} (P : G.Pairing H D) (lq : Low q)
    (le : p + p' ≤ q) (k x t t') :
    P.pair (G.cut l wa k x t) (H.cut l' wb k x t') ≤
      D.cut lq (wa.add wb.nonneg) k x (t+t') := by
  rcases lt_or_ge (a k : ℝ) t with ht|ht
  · rw [G.cut_bot l wa ht]
    refine ((P.mono bot_le (H.cut_wire ..)).trans (P.wire (-p') p' a b)).trans ?_
    rw [D.W_bot (by simp)]; exact bot_le
  rcases lt_or_ge (b k : ℝ) t' with ht'|ht'
  · rw [H.cut_bot l' wb ht']
    refine ((P.mono (G.cut_wire ..) bot_le).trans (P.wire p (-p) a b)).trans ?_
    rw [D.W_bot (by simp)]; exact bot_le
  obtain ⟨_,high⟩ := (eventually_high full k x).exists
  obtain ⟨w,w₁,w₂,w₃⟩ := ((tiny p (Rat.cast_pos.mpr (wa k))).and
    ((tiny p' (Rat.cast_pos.mpr (wb k))).and
      (tiny q (Rat.cast_pos.mpr (wa.add wb.nonneg k))))).exists
  refine D.le_cut _ _ full high ((high.abundant.touch p).touch p') w₃
    (by simpa using add_le_add ht ht') (((P.mono (G.cut_wire ..) (H.cut_wire ..)).trans
      (P.wire ..)).trans (D.W_mono le le_rfl)) ?_
  rintro L ⟨⟨pt,g⟩,g'⟩
  rw [mul_add]
  exact P.band _ _ (G.boxed ..) (H.boxed ..) (G.cut_band _ _ w₁ g pt _) (H.cut_band _ _ w₂ g' pt _)

/-! ## Final expression laws -/

variable (G)
open CountCat

open Classical in
def flags : Marker pens → Score (UnderRoof (G.roof p a))
  | .jet k x => G.jet l wa k x
  | .pin d => if hd : d.IsPin ∧ 0 < d then (G.well l a).score hd.2 else 0

omit [∀ k, (pens k).IsArith] in
lemma approx (hp : 0 < p.width) (e : Term (Marker pens))
    (h : ∀ m ∈ e.vars, Prepared F m) :
    Approx B.pattern (G.view l B.a) (e.eval (B.canvas.mark pens B.a (base p)))
      (e.eval (G.flags l B.wide)) := by
  refine Approx.expr e (fun m hm ↦ ?_)
  specialize h m hm
  cases m with
  | jet k x =>
    have high : High F k x := ⟨B.spare,h⟩
    intro ε he
    obtain ⟨_,small⟩ := (tiny p (Rat.cast_pos.mpr (B.wide k))).exists
    obtain ⟨_,_,_,claim⟩ := G.finite_jet l B full high.ready.good (high.abundant.touch p)
      (fun L hL ↦ small.admits hp (Rat.cast_pos.mpr (B.wide k)) hL.2) he
    exact ⟨_, claim⟩
  | pin d =>
    rw [flags]; split
    next hd => exact Approx.exact (.atom (.pin d ⟨hd.1,h hd⟩ hd.2)) rfl rfl
    next hd => exact Approx.exact (.const 0) (pinScore_eq_zero hd) rfl

omit [DecidableEq K] in
lemma exists_field (e : Term (Marker pens)) :
    ∃ F, Spare F pens ∧ ∀ m ∈ e.vars, Prepared F m :=
  ((eventually_spare full).and
    ((eventually_all_finset e.vars).mpr fun m _ ↦ eventually_prepared full m)).exists

omit full in
lemma measure {e : Term (Marker pens)} (he : ∀ m ∈ e.vars, Prepared F m) (p t) :
    size ((e.eval (B.canvas.mark pens B.a (base p))).level t) =
      area B.a * reference B.u pens B.a p.width e t := by
  rw [Canvas.size_eval _ (base_valid ..) (fun m hm ↦ (he m hm).atLevel),
    B.volume,width_base, show B.canvas.c = 1 by rfl, div_one]

omit [DecidableEq K] [SubobjectComplete C] [SubobjectUpper C]
  [Length.Complete (LengthInf.Fin C)] [∀ k, (pens k).IsArith] full in
lemma empty (hp : p.width ≤ 0) (U : UnderRoof (G.roof p a)) :
    U.cut = ⊥ := bot_unique (U.below.trans (G.W_bot hp).le)

theorem law (u : Factorial) (e : Term (Marker pens)) (t) :
    size ((e.eval (G.flags l wa)).level t) =
      G.density * area a * reference u pens a p.width e t := by
  obtain ⟨F,s,he⟩ := exists_field full e
  let B := stage wa u s
  rw [mul_assoc]
  refine Eq.trans ?_ (congrArg (G.density * ·) (measure B he p t))
  rcases lt_or_ge 0 p.width with hp|hp
  · exact ((G.approx l B full hp e he).closed
      (R := fun x y ↦ G.density * size x = size y) t
      (isClosed_eq (continuous_const.mul (continuous_size.comp continuous_fst))
        (continuous_size.comp continuous_snd)) (fun d ↦ G.local_law l hp d t)).symm
  · have null (U : Subobject (B.room p)) : size U = 0 := by
      apply le_antisymm ((size_mono le_top).trans ?_) (size_nonneg _)
      rw [size_top,B.len,posPart_of_nonpos hp,mul_zero]
    rw [null,mul_zero,UnderRoof.size_eq,G.empty hp,rsize_bot]

variable {G}

theorem preserve (h : G.Link H f 0 0)
    (e : Term (Marker pens)) (t) :
    push f ((e.eval (G.flags l wa)).level t).cut ≤
      ((e.eval (H.flags l wa)).level t).cut := by
  have mono (p a) : push f (G.roof p a).cut ≤ (H.roof p a).cut := by
    simpa using h.wire p a
  refine push_eval (mono p a) (fun m s ↦ ?_) e t
  cases m with
  | jet => exact move l wa full l wa h (by simp) (by simp) le_rfl ..
  | pin d =>
    rw [flags,flags]; split
    · exact mono (p - s⁺ • d) a
    · exact push_const_cut (mono p a) 0 _

theorem project (h : G.Link H f 0 0) (epi : ∀ p a, push f (G.W p a) = H.W p a)
    (e : Term (Marker pens)) (t) :
    push f ((e.eval (G.flags l wa)).level t).cut =
      ((e.eval (H.flags l wa)).level t).cut := by
  rcases le_or_gt p.width 0 with hp|hp
  · rw [G.empty hp,H.empty hp,push_bot]
  obtain ⟨F,s,he⟩ := exists_field full e
  let B := stage wa default s
  refine eq_of_rsize (preserve l wa full h e t) ((e.eval (H.flags l wa)).level t).finite ?_
  rw [← UnderRoof.size_eq,H.law l wa full default,mul_assoc]
  refine (congrArg (H.density * ·) (measure B he p t)).symm.trans_le ?_
  exact (G.approx l B full hp e he).closed
    (R := fun x y ↦ H.density * size x ≤ rsize (push f y.cut)) t
    (isClosed_le (continuous_const.mul (continuous_size.comp continuous_fst))
      ((continuous_weight _ f).comp continuous_snd)) (fun d ↦ domination_push l h epi hp d t)

variable (C)

/-- Rigidity for one axis. -/
def winter (full : ∀ k, (pens k).IsFull) : Winter C pens where
  flags G _ _ := G.flags
  pin _ _ _ _ _ _ h := _root_.dite_eq_left h
  invalid _ _ _ _ _ _ h := _root_.dite_eq_right h
  bounds G _ _ := G.jet_bounds
  law u _ G _ _ l wa e t := by
    simpa only [UnderRoof.size_eq,Snow.test] using G.law l wa full u e t
  move h _ _ _ _ l wa l' wb := move l wa full l' wb h
  reflect h m w _ _ _ l wa l' := reflect l wa full l' h m w
  project h epi _ _ l wa := project l wa full h epi
  product P _ _ _ _ _ l wa l' wb := product l wa full l' wb P

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Grid.Engine
