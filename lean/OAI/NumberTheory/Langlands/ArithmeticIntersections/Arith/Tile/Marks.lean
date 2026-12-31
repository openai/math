module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Tile.Tiles
import OAI.NumberTheory.Langlands.ScoreAlgebra
import OAI.NumberTheory.Langlands.ScoreTensorGrid

/-!
# Marks
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Tile

open Filter Place
open scoped Ac _root_.Topology
variable {R : Arith} {X Y Z W : R.Bundle} {v : R.Place} [v.Central]

variable [Coherent R]

/-- The generic color reads the idempotent block at weight `w` with
tolerance `d`, relative to `F₀`. -/
structure Mark (F F₀ : Score X.Cut) (p : Endo X) (w d : ℝ) : Prop where
  idem : p ≫ₐ p = p
  out : (R.gen.map p).ScoreCost F F₀ (w + d)
  into : (R.gen.map p).ScoreCost F₀ F (-w + d)

/-- Local mark relative to the unpainted cost. -/
structure Tint (A : v.Paint X) (p : Endo X) (w d : ℝ) : Prop where
  idem : p ≫ₐ p = p
  out (e) : A.call 0 e (v.atL.map p) (w + d) ≤ 0
  into (e) : (0 : v.Paint X).call A e (v.atL.map p) (-w + d) ≤ 0

variable {F F₀ : Score X.Cut} {G G₀ : Score Y.Cut}
  {A : v.Paint X} {B : v.Paint Y}
  {p : Endo X} {q : Endo Y} {a b d d' t : ℝ}
  {P : Endo X → ℝ → Prop} {Q : Endo Y → ℝ → Prop}

lemma Mark.tensor (hp : Mark F F₀ p a d) (hq : Mark G G₀ q b d') :
    Mark (F.tensor G) (F₀.tensor G₀) (p ⊗ₐ q) (a+b) (d+d') where
  idem := (tMap_seq_tMap ..).trans (by rw [hp.idem,hq.idem])
  out := by
    rw [map_tensor]
    exact (hp.out.tensor hq.out).mono (by linarith)

  into := by
    rw [map_tensor]
    exact (hp.into.tensor hq.into).mono (by linarith)

lemma Mark.add_back (hp : Mark F 0 p a d)
    (h : (R.gen.map p).ScoreCost F₀ F₀ 0) : Mark (F + F₀) F₀ p a d where
  idem := hp.idem
  out := by simpa using hp.out.add_score h
  into := by simpa using hp.into.add_score h

variable {f : Mor X.gen Y.gen}

lemma Mark.forward (hp : Mark F F₀ p a d) (hq : Mark G G₀ q b d)
    (h : f.ScoreCost F G t) :
    (R.gen.map p ≫ₐ f ≫ₐ R.gen.map q).ScoreCost F₀ G₀ (t-a+b+2*d) :=
  (hp.into.seq (h.seq hq.out)).mono (by linarith)

set_option backward.isDefEq.respectTransparency.types false in
lemma Mark.backward (hx : Stock X (fun p => ∃ w, P p w))
    (hy : Stock Y (fun q => ∃ w, Q q w))
    (mx : ∀ p a, P p a → Mark F F₀ p a d)
    (my : ∀ q b, Q q b → Mark G G₀ q b d)
    (k : ∀ p a, P p a → ∀ q b, Q q b →
      (R.gen.map p ≫ₐ f ≫ₐ R.gen.map q).ScoreCost F₀ G₀ (t-a+b)) :
    f.ScoreCost F G (t+2*d) := by
  refine hy.generic_target ?_
  rintro q ⟨b,hq⟩
  refine hx.generic_source ?_
  rintro p ⟨a,hp⟩
  have px := mx p a hp
  have qy := my q b hq
  have h := px.out.seq ((k p a hp q b hq).seq qy.into)
  rw [Mor.seq_assoc, Mor.seq_assoc, ← AF.map_seq, qy.idem, ← Mor.seq_assoc,
    ← AF.map_seq, px.idem] at h
  exact h.mono (by linarith)

section
variable [LocalSingAPI R]

/-- Vanishing of call. -/
def Lite (e : v.Eval) (A : v.Paint X) (B : v.Paint Y) (f) (t) :=
  A.Valid ∧ B.Valid ∧ A.call B e f t ≤ 0

variable {e : v.Eval}

omit [Coherent R]

lemma Lite.mono {f} (h : Lite e A B f a) (le : a ≤ b) : Lite e A B f b :=
  ⟨h.1,h.2.1,((h.1.shape h.2.1 ..).anti le).trans h.2.2⟩

lemma Lite.seq {f g} {C : v.Paint Z}
    (h : Lite e A B f a) (k : Lite e B C g b) : Lite e A C (f ≫ₐ g) (a+b) :=
  ⟨h.1,k.2.1,(h.1.seq h.2.1 k.2.1 ..).trans (add_nonpos h.2.2 k.2.2)⟩

lemma Tint.exit (hp : Tint A p a d) (hA : A.Valid) :
    Lite e A 0 (v.atL.map p) (a + d) :=
  ⟨hA,Paint.valid_zero,hp.out e⟩
lemma Tint.enter (hp : Tint A p a d) (hA : A.Valid) :
    Lite e 0 A (v.atL.map p) (-a + d) :=
  ⟨Paint.valid_zero,hA,hp.into e⟩
lemma Tint.stay (hp : Tint A p a d) (hA : A.Valid) :
    Lite e A A (v.atL.map p) (2*d) := by
  have h := (hp.exit (e := e) hA).seq (hp.enter hA)
  rw [← AF.map_seq, hp.idem] at h
  exact h.mono (by linarith)

lemma lite_flat {f : Paint.Hom v X Y} :
    Lite e 0 0 f t ↔ v.singCall e f t ≤ 0 := by
  simp [Lite, Paint.valid_zero, Paint.call_flat]

lemma Tint.forward (hp : Tint A p a d) (hq : Tint B q b d)
    {f} (h : Lite e A B f t) :
    v.singCall e (v.atL.map p ≫ₐ f ≫ₐ v.atL.map q) (t-a+b+2*d) ≤ 0 :=
  lite_flat.mp (((hp.enter h.1).seq (h.seq (hq.exit h.2.1))).mono (by linarith))


lemma Tint.backward {f : Paint.Hom v X Y} (hA : A.Valid) (hB : B.Valid)
    (hx : Stock X (fun p => ∃ w, P p w))
    (hy : Stock Y (fun q => ∃ w, Q q w))
    (hd : 0 ≤ d)
    (mx : ∀ p a, P p a → Tint A p a d)
    (my : ∀ q b, Q q b → Tint B q b d)
    (k : ∀ p a, P p a → ∀ q b, Q q b →
      v.singCall e (v.atL.map p ≫ₐ f ≫ₐ v.atL.map q) (t-a+b) ≤ 0) :
    A.call B e f (t+2*d) ≤ 0 := by
  have nn : 0 ≤ 2*d := by positivity
  refine hy.local_target hA hB nn (fun q ⟨b,h⟩ => ((my q b h).stay hB).2.2) ?_
  rintro q ⟨b,hq⟩
  refine hx.local_source hA hB nn (fun p ⟨a,h⟩ => ((mx p a h).stay hA).2.2) ?_
  rintro p ⟨a,hp⟩
  have px := mx p a hp
  have qy := my q b hq
  have h := (px.exit hA).seq ((lite_flat.mpr (k p a hp q b hq)).seq (qy.enter hB))
  rw [Mor.seq_assoc, Mor.seq_assoc, ← AF.map_seq, qy.idem, ← Mor.seq_assoc,
    ← AF.map_seq, px.idem] at h
  exact (h.mono (by linarith)).2.2


variable [SlopeTensor R]

lemma Lite.tensor {f} {C : v.Paint Z} {D : v.Paint W} {g}
    (h : Lite e A B f a) (k : Lite e C D g b) :
    Lite e (A.tensor C) (B.tensor D) (f ⊗ₐ g) (a+b) :=
  ⟨h.1.tensor k.1, h.2.1.tensor k.2.1,
    (h.1.tensor_le h.2.1 k.1 k.2.1 ..).trans <| add_nonpos
      (mul_nonpos_of_nonneg_of_nonpos (R.rank_nonneg _) h.2.2)
      (mul_nonpos_of_nonneg_of_nonpos (R.rank_nonneg _) k.2.2)⟩

omit [LocalSingAPI R] in
lemma paint_zero_tensor :
    (0 : v.Paint X).tensor (0 : v.Paint Y) = 0 := by
  unfold Paint.tensor
  congr
  funext n
  apply IsoA.ext
  exact tMap_aid ..

lemma Tint.tensor (hp : Tint A p a d) (hq : Tint B q b d')
    (hA : A.Valid) (hB : B.Valid) :
    Tint (A.tensor B) (p ⊗ₐ q) (a+b) (d+d') where
  idem := (tMap_seq_tMap ..).trans (by rw [hp.idem,hq.idem])
  out e := by
    erw [v.atL_tensor_map, ← paint_zero_tensor]
    exact (((hp.exit hA).tensor (hq.exit hB)).mono (by linarith)).2.2
  into e := by
    erw [v.atL_tensor_map, ← paint_zero_tensor]
    exact (((hp.enter hA).tensor (hq.enter hB)).mono (by linarith)).2.2

end

lemma score_closure (h : ∀ δ > 0, f.ScoreCost F G (t+δ)) : f.ScoreCost F G t := by
  intro s
  rw [G.ge_eq]
  exact le_iInf₂ fun u hu => (h (s-t-u) (by linarith) s).trans (G.ge_antitone (by linarith))

lemma tensor_zero :
    (0 : Score X.Cut).tensor (0 : Score Y.Cut) = 0 := by
  simp [Score.zero_def, Score.tensor]

lemma flat_cost_iff :
    f.ScoreCost 0 0 t ↔ f = 0 ∨ 0 ≤ t := by
  constructor
  · intro h
    rcases le_or_gt 0 t with h'|h'
    · exact .inr h'
    · have r : f.range ≤ ⊥ := by
        simpa [Score.zero_def, Score.ge_constant, h'.not_ge] using h 0
      left
      refine (len_faithful R.G).rk_eq_zero.mp ?_
      change rk f.range = 0
      rw [le_bot_iff.mp r,Sb.rk_bot]
  · rintro (rfl|h)
    · exact Mor.zero_scoreCost _ _ _
    · exact f.scoreCost_zero.mono h

lemma Mark.trivial (hd : 0 ≤ d) : Mark F F (aid _) 0 d where
  idem := by simp
  out := by simpa using! (Mor.aid_scoreCost F).mono hd
  into := by simpa using! (Mor.aid_scoreCost F).mono hd

/-- Calibrated paint by simultaneous tiles. -/
structure Calib (A : v.Paint X) (F : Score X.Cut) : Prop where
  valid : A.Valid
  stock (d : ℝ) (hd : 0 < d) :
    Stock X (fun p => ∃ w, Mark F 0 p w d ∧ Tint A p w d)

variable [LocalSingAPI R]

namespace Calib

lemma zero : Calib (0 : v.Paint X) 0 where
  valid := Paint.valid_zero
  stock d hd := by
    have le (e) : (0 : v.Paint X).call 0 e (v.atL.map (aid _)) d ≤ 0 := by
      rw [AF.map_aid,Paint.valid_zero.aid_call,
        max_eq_right (neg_nonpos.mpr hd.le), mul_zero]
    exact Stock.of_one ⟨_,Mark.trivial hd.le,by simp,by simpa using le,by simpa using le⟩

lemma tensor [SlopeTensor R] (h : Calib A F) (k : Calib B G) :
    Calib (A.tensor B) (F.tensor G) where
  valid := h.valid.tensor k.valid
  stock d hd := by
    refine (h.stock _ (half_pos hd)).tensor (k.stock _ (half_pos hd)) ?_
    rintro p q ⟨a,hp,lp⟩ ⟨b,hq,lq⟩
    have m := hp.tensor hq
    rw [tensor_zero, add_halves] at m
    exact ⟨a+b,m,by simpa using! lp.tensor lq h.valid k.valid⟩

omit [LocalSingAPI R] in
/-- The calibrated choice need not itself choose the same boosts. -/
lemma repaint (h : Calib A F) {A' : v.Paint X} (c : A'.Colored F) : Calib A' F where
  valid := c.valid
  stock d hd := (h.stock d hd).mono fun p ⟨a,m,_⟩ =>
    ⟨a,m,m.idem,fun e => (c.out p _ m.out e).le,fun e => (c.into p _ m.into e).le⟩

end Calib

omit [LocalSingAPI R] in
lemma Mark.tint (m : Mark F 0 p a d) (c : A.Colored F) : Tint A p a d :=
  ⟨m.idem,fun e => (c.out p _ m.out e).le,fun e => (c.into p _ m.into e).le⟩

abbrev rend (v : R.Place) [v.Central] (X Y : R.Bundle) :=
  Rendering.showArrow v.atL X Y

section
omit [LocalSingAPI R] [Coherent R]

lemma can_gen (u : Mor X.inB Y.inB) : Rendering.Can v.atL X Y (R.gen.map u) :=
  Rendering.can_integral v.atL (A := X) (B := Y) u

lemma rend_gen (u : Mor X.inB Y.inB) : rend v X Y (R.gen.map u) = v.atL.map u :=
  Rendering.showArrow_integral v.atL (A := X) (B := Y) u

lemma rend_rect (can : Rendering.Can v.atL X Y f) :
    rend v X Y (R.gen.map p ≫ₐ f ≫ₐ R.gen.map q) =
    v.atL.map p ≫ₐ rend v X Y f ≫ₐ v.atL.map q := by
  have l := Rendering.showArrow_seq (can_gen p) (can.seq (can_gen q))
  exact l.trans (congrArg₂ _ (rend_gen p) ((Rendering.showArrow_seq can (can_gen q)).trans
    (congrArg₂ _ rfl (rend_gen q))))

end

omit [Coherent R] in
lemma call_closure {e} {g} (hA : A.Valid) (hB : B.Valid)
    (h : ∀ δ > 0, A.call B e g (t+δ) ≤ 0) : A.call B e g t = 0 := by
  refine le_antisymm (le_of_tendsto ((hA.shape hB e g).continuous.continuousWithinAt
    (s := Set.Ioi t)) ?_) ((hA.shape hB ..).nonneg _)
  exact (eventually_mem_nhdsWithin).mono fun s hs => by simpa using h (s-t) (sub_pos.mpr hs)

namespace Calib

open Probability.Langlands

set_option backward.isDefEq.respectTransparency.types false in
lemma rendering (h : Calib A F) (k : Calib B G) (e)
    (can : Rendering.Can v.atL X Y f) (hb : v.HasBound (rend v X Y f) 0)
    (cost : f.ScoreCost F G t) :
    A.call B e (rend v X Y f) t = 0 := by
  refine call_closure h.valid k.valid ?_
  intro δ hδ
  let d := δ / 4
  have hd : 0 < d := by unfold d; positivity
  rw [show t+δ = t+2*d+2*d by dsimp [d]; ring]
  refine Tint.backward h.valid k.valid (h.stock d hd) (k.stock d hd) hd.le
    (fun _ _ hp => hp.2) (fun _ _ hq => hq.2) ?_
  intro p a hp q b hq
  rcases flat_cost_iff.mp (hp.1.forward hq.1 cost) with hz|hn
  · have z : rend v X Y 0 = 0 := by simpa using (rend_gen (v := v) (0 : Mor X.inB Y.inB))
    rw [← rend_rect can,hz,z,← Paint.call_flat]
    exact (Paint.valid_zero.zero Paint.valid_zero ..).le
  · exact ((v.hasBound_iff_singCall ..).mp
      (((v.hasBound_atL p).seq (hb.seq (v.hasBound_atL q))).mono (by linarith)) e).le

lemma dom (h : Calib A F) (k : Calib B G) (e) {u : Mor X.inB Y.inB}
    (cost : (R.gen.map u).ScoreCost F G t) :
    A.call B e (v.atL.map u) t = 0 := by
  rw [← rend_gen]
  exact h.rendering k e (can_gen u) (by rw [rend_gen]; exact v.hasBound_atL _) cost

lemma colored (h : Calib A F) : A.Colored F where
  valid := h.valid
  out _ _ hp e := h.dom zero e hp
  into _ _ hp e := zero.dom h e hp

lemma choice (h : Calib A F) : Calib (v.paint X F) F :=
  h.repaint (Classical.epsilon_spec (show ∃ B : v.Paint X, B.Colored F from ⟨A,h.colored⟩))

private lemma free (h : Calib A F) {A' : v.Paint X} (h' : Calib A' F) (e) :
    A.call A' e (aid _) 0 = 0 := by
  rw [← AF.map_aid v.atL]
  exact h.dom h' e (by rw [AF.map_aid]; exact Mor.aid_scoreCost _)

private lemma same_le (h : Calib A F) (k : Calib B G) {A' : v.Paint X} {B' : v.Paint Y}
    (h' : Calib A' F) (k' : Calib B' G) (e g t) :
    A.call B e g t ≤ A'.call B' e g t := by
  have l := h.valid.seq h'.valid k.valid e (aid _) g 0 t
  have r := h'.valid.seq k'.valid k.valid e g (aid _) t 0
  rw [Mor.aid_seq,zero_add,h.free h',zero_add] at l
  rw [Mor.seq_aid,add_zero,k'.free k,add_zero] at r
  exact l.trans r

lemma call (h : Calib A F) (k : Calib B G) (e g) :
    v.cellCall e X Y F G g = A.call B e g :=
  funext fun _ => le_antisymm (h.choice.same_le k.choice h k ..)
    (h.same_le k h.choice k.choice ..)


set_option backward.isDefEq.respectTransparency.types false in
private lemma neutral (hX : X.Neutral) (hY : Y.Neutral)
    (u : Mor X.inB Y.inB) {e : v.Eval}
    (h : v.singCall e (v.atL.map u) t ≤ 0) :
    (R.gen.map u).ScoreCost 0 0 t := by
  rw [flat_cost_iff]
  rw [Place.singCall,v.singLaw_neutral e hX hY,callPayoff_smul_measure,
    callPayoff_dirac,zero_sub] at h
  let r := (len R.G).rk (R.gen.map u)
  have nn : 0 ≤ r := (len R.G).rk_nonneg _
  change (ENNReal.ofReal r).toReal * _ ≤ 0 at h
  rw [ENNReal.toReal_ofReal nn] at h
  rcases eq_or_lt_of_le nn with e|lt
  · exact .inl ((len_faithful R.G).rk_eq_zero.mp e.symm)
  · right
    by_contra! n
    exact (mul_pos lt (lt_max_of_lt_left (neg_pos.mpr n))).not_ge h

lemma agree (h : Calib A F) (k : Calib B G) (e)
    (hX : X.Neutral) (hY : Y.Neutral) (u : Mor X.inB Y.inB) :
    A.call B e (v.atL.map u) t = 0 ↔ (R.gen.map u).ScoreCost F G t := by
  refine ⟨fun hu => score_closure ?_, h.dom k e⟩
  intro δ hδ
  let d := δ / 4
  have hd : 0 < d := by unfold d; positivity
  rw [show t+δ = t+2*d+2*d by dsimp [d]; ring]
  refine Mark.backward (h.stock d hd) (k.stock d hd)
    (fun _ _ hp => hp.1) (fun _ _ hq => hq.1) ?_
  intro p a hp q b hq
  rw [← AF.map_seq,← AF.map_seq,show t+2*d-a+b = t-a+b+2*d by ring]
  apply neutral hX hY _ (e := e)
  rw [AF.map_seq,AF.map_seq]
  exact hp.2.forward hq.2 ⟨h.valid,k.valid,hu.le⟩

end Calib

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Tile
