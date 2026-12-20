module

public import OAI.NumberTheory.BSD.C05.Energy.Grad.MatrixFlag
public import OAI.NumberTheory.BSD.C05.Energy.Grad.Stairs
public import OAI.NumberTheory.BSD.C05.Energy.EI
public import OAI.NumberTheory.BSD.C11.A.Bridge.FullEnergy

/-!
# Transport and energy

We transport requests along grade maps. Evaluation and energy only increase;
evaluation is unchanged on aligned flags under grading or refinement.
Full embeddings preserve all energy data including EI.
-/

public section
set_option autoImplicit false
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness

namespace OAI.NumberTheory.BSD.Paints

variable {P : Paint} {L M : Type*} [RankLat L] [RankLat M]
variable {q r : Request P L} {f : L → M}

namespace Request

lemma map_id_apply (q : Request P L) : map id q = q := by
  rw [repr q, map_add, map_bare, map_sum]
  simp only [map_atom, id_eq]

lemma map_map_apply {N : Type*} [RankLat N] (g : F M → F N) (f : F L → F M) (q : Request P L) :
    map g (map f q) = map (g ∘ f) q := by
  rw [repr q]
  simp only [map_add, map_bare, map_sum, map_atom, Function.comp_apply]

lemma map_pushF_bid {c : ℝ} (hf : Push c f)
    {ι : Type*} [Fintype ι] (X : P.Swatch) (U : ι → L) (a : ι → ℝ) :
    map (pushF f) (bid X U a) = bid X (f ∘ U) a := by
  simp only [bid, map_ask, indic, hf.pushF_ind, Function.comp_apply]

lemma toll_le_grade (hf : Grade 1 f) (hq : 0 ≤ q) (x : F L) :
    q.toll x ≤ (map (pushF f) q).toll (pushF f x) := by
  rw [toll, toll, map_tally]
  exact tally_mono hq fun y _ => by simpa only [one_mul] using hf.le_pair_pushF y x

lemma toll_map_eq {φ : F L → F M} {x : F L} (hp : ∀ y, pair (φ y) (φ x) = pair y x)
    (q : Request P L) : (map φ q).toll (φ x) = q.toll x := by
  simp only [toll, map_tally, hp]

lemma toll_map_embed (hf : Embed 1 f) (q : Request P L) (x : F L) :
    (map (pushF f) q).toll (pushF f x) = q.toll x :=
  toll_map_eq (fun y => (hf.pair_pushF y x).trans (one_mul _)) q

end Request

namespace MatrixDegree

open Request

variable {D : MatrixDegree P L} {E : MatrixDegree P M}

lemma Finite.usable (h : D.Finite) : D.Usable := ⟨1, P.pd_one, h P.one_nonneg⟩

lemma OK.usable (h : D.OK q) (hp : P.PD q.1) : D.Usable := ⟨_, hp, h.view⟩

lemma eval_map_eq {φ : F L → F M} {x : F L} (hs : E.spread (φ x) = D.spread x)
    (hp : ∀ y, pair (φ y) (φ x) = pair y x) (q : Request P L) :
    E.eval (Request.map φ q) (φ x) = D.eval q x := by
  rw [eval, eval, map_fst, hs, toll_map_eq hp]

lemma pay_map_eq {φ : F L → F M} (hs : ∀ x ∈ q.2.support, E.spread (φ x) = D.spread x)
    (he : ∀ x ∈ r.2.support, E.eval (Request.map φ q) (φ x) = D.eval q x)
    (e : P.Euler) :
    E.pay e (Request.map φ q) (Request.map φ r) = D.pay e q r := by
  rw [pay_eq_right, pay_eq_right, map_fst, map_fst, map_tally, map_tally]
  rw [tally_congr he]
  exact congrArg (fun a => _ + a + _) (tally_congr fun x hx => by rw [hs x hx])

namespace GradeMap

variable (hf : D.GradeMap E f)
include hf

lemma eval_le_regular (hq : 0 ≤ q) {x : F L} (hx : D.Regular x)
    (hy : E.Regular (pushF f x)) :
    D.eval q x ≤ E.eval (Request.map (pushF f) q) (pushF f x) :=
  add_le_add (P.dot_mono_right hq.1 (hf.spread_le_regular hx hy))
    (toll_le_grade hf.toGrade hq x)

lemma eval_le (hq : 0 ≤ q) {x : F L} (hx : D.Simple x) :
    D.eval q x ≤ E.eval (Request.map (pushF f) q) (pushF f x) :=
  hf.eval_le_regular hq hx.regular (hf.simple hx).regular

lemma obj_le (hq : 0 ≤ q) {x : F L} (hx : D.Simple x) :
    D.obj q x ≤ E.obj (Request.map (pushF f) q) (pushF f x) := by
  rw [obj, obj, hf.toGrade.size_pushF_sq, one_mul]
  exact sub_le_sub (hf.eval_le hq hx) le_rfl

lemma pay_le (hq : q.On D.Simple) (hr : r.On D.Simple) (e : P.Euler) :
    D.pay e q r ≤ E.pay e (Request.map (pushF f) q) (Request.map (pushF f) r) := by
  rw [pay_eq_right, pay_eq_right, map_fst, map_fst, map_tally, map_tally]
  refine add_le_add (add_le_add le_rfl ?_) ?_
  · exact tally_mono hq.nonneg fun x hx =>
      P.dot_mono_right hr.nonneg.1 (hf.spread_le (hq.good x hx))
  · exact tally_mono hr.nonneg fun x hx => hf.eval_le hq.nonneg (hr.good x hx)

lemma channel (hq : 0 ≤ q) : (D.channel q).GradeMap (E.channel (Request.map (pushF f) q)) f where
  toGrade := hf.toGrade
  reg := hf.reg
  d_le {u} hu := by
    rw [D.d_channel hq hu, E.d_channel (Request.map_nonneg _ hq) (hf.reg hu), map_fst]
    rw [indic, indic, ← hf.toGrade.toPush.pushF_ind]
    exact add_le_add (P.dot_mono_right hq.1 (hf.d_le hu)) (toll_le_grade hf.toGrade hq _)
  d_top := by
    rw [D.d_channel hq D.reg_top, E.d_channel (Request.map_nonneg _ hq) E.reg_top,
      map_fst, hf.d_top, indic, indic, ind_top, ind_top]
    simp only [toll, map_tally, pair_anchor, hf.toGrade.len_pushF, one_mul]

lemma finite (h : E.Finite) : D.Finite :=
  fun _ hX => (hf.view _).finite (h hX)

lemma usable (h : E.Usable) : D.Usable := by
  obtain ⟨X,hX,hfX⟩ := h
  exact ⟨X,hX,(hf.view X).finite hfX⟩

variable (hq : 0 ≤ q) (h : E.OK (Request.map (pushF f) q))
include hq h

lemma ok : D.OK q :=
  ⟨hq,(hf.channel hq).finite h.finite⟩

lemma energy_le : D.energy q ≤ E.energy (Request.map (pushF f) q) :=
  (hf.channel hq).energy_le h.finite

lemma opt_dist_sq :
    dist (E.opt (Request.map (pushF f) q)) (pushF f (D.opt q)) ^ 2 ≤
      2 * (E.energy (Request.map (pushF f) q) - D.energy q) :=
  (hf.channel hq).probe_dist_sq h.finite

lemma opt_eq (hle : E.energy (Request.map (pushF f) q) ≤ D.energy q) :
    E.opt (Request.map (pushF f) q) = pushF f (D.opt q) :=
  (hf.channel hq).probe_eq h.finite hle

end GradeMap

/-! ## Full embeddings -/

namespace FullEmbedding

variable (hf : D.FullEmbedding E f)
include hf

lemma eval (q : Request P L) (x : F L) :
    E.eval (Request.map (pushF f) q) (pushF f x) = D.eval q x :=
  eval_map_eq (hf.spread x) (fun y => (hf.embed.pair_pushF y x).trans (one_mul _)) q

lemma obj (q : Request P L) (x : F L) :
    E.obj (Request.map (pushF f) q) (pushF f x) = D.obj q x := by
  rw [MatrixDegree.obj, MatrixDegree.obj, hf.eval, hf.embed.toGrade.size_pushF_sq, one_mul]

lemma pay (e : P.Euler) (q r : Request P L) :
    E.pay e (Request.map (pushF f) q) (Request.map (pushF f) r) = D.pay e q r :=
  pay_map_eq (fun x _ => hf.spread x) (fun x _ => hf.eval _ x) e

lemma tax (q : Request P L) :
    E.tax (Request.map (pushF f) q) = D.tax q :=
  hf.pay 0 q q

lemma channel (hq : 0 ≤ q) :
    (D.channel q).FullEmbedding (E.channel (Request.map (pushF f) q)) f :=
  Degree.FullEmbedding.mk' hf.embed
    (fun u hu => ⟨(hf.reg u).mpr hu, by
      rw [D.d_channel hq hu, E.d_channel (Request.map_nonneg _ hq) ((hf.reg u).mpr hu),
        map_fst, hf.d, indic, indic, ← hf.embed.toPush.pushF_ind, toll_map_embed hf.embed]⟩)
    (fun v hv => by
      obtain ⟨u,rfl⟩ := hf.surj hv
      exact ⟨u,(hf.reg u).mp hv,rfl⟩)

lemma finite_iff : E.Finite ↔ D.Finite :=
  ⟨hf.gradeMap.finite, fun h _ hX => (hf.view _).finite_iff.mpr (h hX)⟩

lemma usable_iff : E.Usable ↔ D.Usable :=
  exists_congr fun X => and_congr Iff.rfl (hf.view X).finite_iff

lemma ok_iff (hq : 0 ≤ q) : E.OK (Request.map (pushF f) q) ↔ D.OK q :=
  ⟨hf.gradeMap.ok hq, fun h =>
    ⟨Request.map_nonneg _ hq, (hf.channel hq).finite_iff.mpr h.finite⟩⟩

lemma energy (hq : 0 ≤ q) : E.energy (Request.map (pushF f) q) = D.energy q :=
  (hf.channel hq).energy

lemma opt (h : D.OK q) :
    E.opt (Request.map (pushF f) q) = pushF f (D.opt q) :=
  (hf.channel h.nonneg).probe h.finite

lemma maximizer_iff (hq : 0 ≤ q) (x : F L) :
    E.Maximizer (Request.map (pushF f) q) (pushF f x) ↔ D.Maximizer q x := by
  constructor
  · rintro ⟨h,hx,he⟩
    rw [hf.obj, hf.energy hq] at he
    exact ⟨(hf.ok_iff hq).mp h, (hf.regular x).mp hx, he⟩
  · rintro ⟨h,hx,he⟩
    exact ⟨(hf.ok_iff hq).mpr h, (hf.regular x).mpr hx, by rw [hf.obj, hf.energy hq, he]⟩

variable {e : P.Euler}

private lemma lift_cuts {ι : Type} {V : ι → M} (hV : ∀ j, E.reg (V j)) :
    ∃ U, (∀ j, D.reg (U j)) ∧ f ∘ U = V := by
  choose U hu using (fun j => hf.surj (hV j))
  exact ⟨U, fun j => (hf.reg _).mp (by rw [hu]; exact hV j), funext hu⟩

private lemma dec_eqv (e : P.Euler) {ι : Type} [Fintype ι]
    {X Y : P.Swatch} (hx : 0 ≤ X) (hy : 0 ≤ Y)
    (U : ι → L) {a b : ι → ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    let V := f ∘ U
    E.energy (bid X V a) + E.pay e (bid X V a) (bid Y V b) ≤
      E.energy (bid X V a + bid Y V b) ↔
    D.energy (bid X U a) + D.pay e (bid X U a) (bid Y U b) ≤
      D.energy (bid X U a + bid Y U b) := by
  have hq := bid_nonneg U hx ha
  have hr := bid_nonneg U hy hb
  dsimp only
  rw [← map_pushF_bid hf.embed.toPush X, ← map_pushF_bid hf.embed.toPush Y,
    hf.pay, hf.energy hq, ← map_add, hf.energy (add_nonneg hq hr)]

lemma basic_iff : E.Basic e ↔ D.Basic e := by
  constructor
  · intro he
    refine ⟨hf.finite_iff.mp he.finite, he.symm, ?_⟩
    intro ι _ U hU X Y hx hy a b ha hb
    apply (hf.dec_eqv _ hx hy U ha hb).mp
    exact he.dec (fun j => (hf.reg _).mpr (hU j)) hx hy ha hb
  · intro he
    refine ⟨hf.finite_iff.mpr he.finite, he.symm, ?_⟩
    intro ι _ V hV X Y hx hy a b ha hb
    obtain ⟨U,hU,rfl⟩ := hf.lift_cuts hV
    exact (hf.dec_eqv _ hx hy U ha hb).mpr (he.dec hU hx hy ha hb)

private lemma mix_eqv (e : P.Euler) {ι : Type} [Fintype ι] (U : ι → L)
    (i : P.I) (x y : P.axis i → ℝ)
    {a b : ι → ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (c : ι → ℝ) :
    let V := f ∘ U
    let X := P.probe i x
    let Y := P.probe i y
    let Z := P.mix i x y
    E.energy (bid X V a) +
      (E.pay e (bid X V a) (bid Y V b) - P.k i * E.tax (bid Z V c)) ≤
      E.energy (bid X V a + bid Y V b) ↔
    D.energy (bid X U a) +
      (D.pay e (bid X U a) (bid Y U b) - P.k i * D.tax (bid Z U c)) ≤
      D.energy (bid X U a + bid Y U b) := by
  have hq := bid_nonneg U (P.probe_nonneg i x) ha
  have hr := bid_nonneg U (P.probe_nonneg i y) hb
  simp only [← map_pushF_bid hf.embed.toPush]
  rw [hf.pay, hf.tax, hf.energy hq, ← map_add, hf.energy (add_nonneg hq hr)]

lemma ei_iff : E.EI e ↔ D.EI e := by
  constructor
  · intro he
    refine ⟨hf.basic_iff.mp he.toBasic, ?_⟩
    intro ι _ U hU i x y a b c ha hb hc
    apply (hf.mix_eqv _ U i x y ha hb c).mp
    exact he.mix (fun j => (hf.reg _).mpr (hU j)) i x y ha hb hc
  · intro he
    refine ⟨hf.basic_iff.mpr he.toBasic, ?_⟩
    intro ι _ V hV i x y a b c ha hb hc
    obtain ⟨U,hU,rfl⟩ := hf.lift_cuts hV
    exact (hf.mix_eqv _ U i x y ha hb c).mpr (he.mix hU i x y ha hb hc)

end FullEmbedding

/-! ## Grading and refinement -/

variable (D) {g h : Grading L} {hg : D.GradingRegular g} {hh : D.GradingRegular h}

lemma eval_grade {x : F L} (ha : g.AlignedF x) (q : Request P L) :
    (D.graded hg).eval (Request.map g.gradeF q) (g.gradeF x) = D.eval q x :=
  eval_map_eq (D.spread_grade ha) (fun y => g.pair_gradeF y ha) q

lemma obj_grade {x : F L} (ha : g.AlignedF x) (q : Request P L) :
    (D.graded hg).obj (Request.map g.gradeF q) (g.gradeF x) = D.obj q x := by
  rw [obj, obj, D.eval_grade ha, g.size_gradeF]

lemma obj_concat {x : F g.Gr} (ho : g.OrderedF x) (q : Request P L) :
    D.obj q (g.concatF x) = (D.graded hg).obj (Request.map g.gradeF q) x := by
  rw [← D.obj_grade (hg := hg) (g.alignedF_concatF ho), g.gradeF_concatF ho]

lemma pay_grade (hq : ∀ x ∈ q.2.support, g.AlignedF x)
    (hr : ∀ x ∈ r.2.support, g.AlignedF x) (e : P.Euler) :
    (D.graded hg).pay e (Request.map g.gradeF q) (Request.map g.gradeF r) = D.pay e q r :=
  pay_map_eq (fun x hx => D.spread_grade (hq x hx)) (fun x hx => D.eval_grade (hr x hx) q) e

lemma ok_grade (hq : 0 ≤ q) (he : (D.graded hg).OK (Request.map g.gradeF q)) :
    D.OK q :=
  (D.gradeMap_grade hg).ok hq he

lemma energy_le_grade (hq : 0 ≤ q) (he : (D.graded hg).OK (Request.map g.gradeF q)) :
    D.energy q ≤ (D.graded hg).energy (Request.map g.gradeF q) :=
  (D.gradeMap_grade hg).energy_le hq he

lemma obj_le_grade (hg : D.GradingRegular g) (hq : 0 ≤ q) {x : F L} (hx : D.Simple x) :
    D.obj q x ≤ (D.graded hg).obj (Request.map g.gradeF q) (g.gradeF x) :=
  (D.gradeMap_grade hg).obj_le hq hx

section
variable (w : g.Refinement h)

lemma eval_refine {x : F g.Gr} (hx : (D.graded hg).Regular x) (ha : w.AlignedF x)
    (u : Request P g.Gr) :
    (D.graded hh).eval (Request.map w.gradeF u) (w.gradeF x) = (D.graded hg).eval u x :=
  eval_map_eq (D.spread_refine w hx ha) (fun y => w.pair_gradeF y ha) u

lemma obj_refine {x : F g.Gr} (hx : (D.graded hg).Regular x) (ha : w.AlignedF x)
    (u : Request P g.Gr) :
    (D.graded hh).obj (Request.map w.gradeF u) (w.gradeF x) = (D.graded hg).obj u x := by
  rw [obj, obj, D.eval_refine w hx ha, w.size_gradeF]

variable {u : Request P g.Gr}

lemma ok_refine (hg : D.GradingRegular g)
    (hu : 0 ≤ u) (he : (D.graded hh).OK (Request.map w.gradeF u)) :
    (D.graded hg).OK u :=
  (D.gradeMap_refine w hg hh).ok hu he

lemma energy_le_refine (hg : D.GradingRegular g)
    (hu : 0 ≤ u) (he : (D.graded hh).OK (Request.map w.gradeF u)) :
    (D.graded hg).energy u ≤ (D.graded hh).energy (Request.map w.gradeF u) :=
  (D.gradeMap_refine w hg hh).energy_le hu he

lemma obj_le_refine (hh : D.GradingRegular h)
    (hu : 0 ≤ u) {x : F g.Gr} (hx : (D.graded hg).Simple x) :
    (D.graded hg).obj u x ≤ (D.graded hh).obj (Request.map w.gradeF u) (w.gradeF x) :=
  (D.gradeMap_refine w hg hh).obj_le hu hx

include w in
lemma usable_of_refine (hg : D.GradingRegular g) (hu : (D.graded hh).Usable) :
    (D.graded hg).Usable :=
  (D.gradeMap_refine w hg hh).usable hu

end
end MatrixDegree

namespace Request
variable {g h k : Grading L}

lemma map_refine_refl (q : Request P g.Gr) : map (Grading.Refinement.refl g).gradeF q = q := by
  rw [show (Grading.Refinement.refl g).gradeF = id from
    funext fun _ => Grading.Refinement.gradeF_refl _, map_id_apply]

lemma map_refine_trans (r : g.Refinement h) (s : h.Refinement k) (q : Request P g.Gr) :
    map (r.trans s).gradeF q = map s.gradeF (map r.gradeF q) := by
  rw [map_map_apply, show _ = s.gradeF ∘ r.gradeF from funext (r.gradeF_trans s)]

lemma map_refine_grade (r : g.Refinement h) (q : Request P L) :
    map r.gradeF (map g.gradeF q) = map h.gradeF q := by
  rw [map_map_apply, show r.gradeF ∘ g.gradeF = h.gradeF from funext r.gradeF_gradeF]

end Request
end OAI.NumberTheory.BSD.Paints
