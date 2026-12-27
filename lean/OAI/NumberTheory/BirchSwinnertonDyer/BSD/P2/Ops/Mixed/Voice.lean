module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Mixed.Apron
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Test
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pencil.FullSeries
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Mixed.Echo
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Mixed.Muse
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pole.Pins
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Wing.Wing

/-!
## Section piece, before left endpoints

Here we define the piece for an ordinary rectangle and arbitrary
twist; a left endpoint is folded into that twist later. This is a
patch of the sheet, *realized* at any enlarged budget in the
following sense: a representative that echoes the actual image in
that rectangle. Use echo transportation to prove the basic
inclusions for pieces this way.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Mixed

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits SharedCat Filter Twist
attribute [local instance 2000] Preorder.smallCategory

variable {K : Type} [Fintype K] [DecidableEq K]
variable {P : K → Pencil} {u : Factorial} (T : TilePackage u P)
variable {X Y Z : Rectangle K} {s t : Twist P} {L : ℝ}

def realized (X : Rectangle K) (t : Twist P) (p : T.T.W.Patch) (Y : Rectangle K) : Prop :=
  X.1.anchor = Y.1.anchor ∧ Maps X Y t ∧
  ∃ A : Subobject (T.T.W.obj Y), T.T.W.put A = p ∧
    Echo T A (fun F => imageSubobject (mu u F X Y t))

def real (X : Rectangle K) (t : Twist P) (p : T.T.W.Patch) : Prop :=
  ∃ Y, realized T X t p Y

lemma size_mu (u : Factorial) (m : Maps X Y t) :
    ∀ᶠ F in atTop, size (imageSubobject (mu u F X Y t)) = X.vol := by
  filter_upwards [m.mono_mu u] with F m
  rw [size_imageSubobject, rk_of_mono, tape_len]

section Compare
variable [∀ i, (P i).IsArith] {T} {p q : T.T.W.Patch}

lemma realized.up (h : realized T X t p Y) (l : Y ≤ Z)
    (a : Y.1.anchor = Z.1.anchor) :
    realized T X t p Z := by
  obtain ⟨b,m,A,k,e⟩ := h
  refine ⟨b.trans a, by simpa using m.comp (.zero l), _,
    (T.T.W.put_push l A).trans k, (e.push l a).congr ?_⟩
  filter_upwards [mu_comp u m (.zero l)] with F c
  rw [← Subobject.image_comp, c, add_zero]

lemma real.size (h : real T X t p) : p.size = X.vol := by
  obtain ⟨Y,-,m,A,rfl,e⟩ := h
  obtain ⟨F,a,b⟩ := (e.size_eq.and (size_mu u m)).exists
  rw [Sheet.size_put, a, b]

lemma jointly (h : real T X s p) (k : real T Y t q) (a : X.1.anchor = Y.1.anchor) :
    ∃ Z, realized T X s p Z ∧ realized T Y t q Z := by
  obtain ⟨M,b,h⟩ := h
  obtain ⟨N,c,k⟩ := k
  refine ⟨M ⊔ N, realized.up ⟨b,h⟩ le_sup_left ?_, realized.up ⟨c,k⟩ le_sup_right ?_⟩ <;>
    rw [Prod.fst_sup, Pole.anchor_sup, ← b, ← c, a, sup_idem]

lemma real.into (m : Maps X Y s) (h : real T X (t+s) p) (k : real T Y t q)
    (a : X.1.anchor = Y.1.anchor) : p ≤ q := by
  obtain ⟨Z, ⟨-,-,A,rfl,e⟩, -,n,B,rfl,f⟩ := jointly h k a
  apply T.T.W.put_mono (e.le f _)
  filter_upwards [mu_comp u m n] with F c
  rw [add_comm]
  have := imageSubobject_comp_le (mu u F X Y s) (mu u F Y Z t)
  rwa [c] at this

lemma real.change (h : real T X s p) (k : real T X t q)
    (c : ∀ {Z}, Maps X Z s → ∀ F, mu u F X Z s = mu u F X Z t) : p = q := by
  obtain ⟨Z, ⟨-,m,A,rfl,e⟩, -,-,B,rfl,f⟩ := jointly h k rfl
  apply congrArg T.T.W.put
  exact e.eq f (.of_forall fun F => congrArg (fun v => imageSubobject v) (c m F))

lemma real.unique (h : real T X s p) (k : real T X s q) : p = q :=
  h.change k (fun _ _ => rfl)

end Compare

/-! **Enlarged representatives.** Use a witness of exact budget in
the chosen ambient; this form will ease placing split sides and
sampling sums in a prescribed common rectangle. -/

public structure Budget (X : Rectangle K) (t : Twist P) (L : ℝ) (Y : Rectangle K) : Prop where
  ok : t.fee ≤ L
  room : X + t.enlarge L = Y

@[expose] public def tone (Y : Rectangle K) (t : Twist P) (L : ℝ) : Subobject (T.T.W.obj Y) :=
  ⨅ i : Test P, (i.expr.eval (T.T.mark Y)).level (i.threshold t L)

open Classical in
public def voice (X : Rectangle K) (t : Twist P) : T.T.W.Patch :=
  if 0 ≤ X.2 then T.T.W.put (tone T (X + t.enlarge t.fee) t t.fee) else ⊥

namespace Budget
variable (b : Budget X t L Y)
include b

lemma anchor : X.1.anchor = Y.1.anchor := by
  rw [← b.room, Prod.fst_add, Pole.anchor_add]
  dsimp [enlarge]; rw [(Pole.isPin_H.smul L).anchor_eq, add_zero]

lemma maps : Maps X Y t := .basic ((add_le_add le_rfl
  (sharp_le (t.height_le_fee.trans b.ok))).trans_eq b.room)

variable [∀ i, (P i).IsArith]

lemma lower (u : Factorial) (i : Test P) :
    ∀ᶠ F in atTop, imageSubobject (mu u F X Y t) ≤
      (i.expr.eval (leaf P u F Y)).level (i.threshold t L) := by
  rw [← b.room]
  exact mu_test u X b.ok i

lemma echo (full : ∀ i, (P i).IsFull) (hx : 0 ≤ X.2) :
    Echo T (tone T Y t L) (fun F => imageSubobject (mu u F X Y t)) := by
  refine .intersection ?_ (fun i => .gate i.expr (i.threshold t L)) (b.lower u) ?_
  · exact (Descends.top.push b.maps).congr (.of_forall fun _ => Subobject.push_top _)
  · intro ε he
    obtain ⟨A,h⟩ := mu_close u X full b.ok hx he
    rw [b.room] at h
    use A
    filter_upwards [h, size_mu u b.maps] with F h s
    rwa [Finset.inf_eq_iInf, s]

lemma gives (full : ∀ i, (P i).IsFull) (hx : 0 ≤ X.2) :
    real T X t (T.T.W.put (tone T Y t L)) :=
  ⟨Y,b.anchor,b.maps,_,rfl,b.echo T full hx⟩

omit [∀ i, (P i).IsArith] in
lemma nil (hx : ¬0 ≤ X.2) : real T X t ⊥ := by
  have e : X.vol = 0 := Rectangle.vol_eq_zero.mpr fun h => hx (fun i => (h.2 i).le)
  refine ⟨Y,b.anchor,b.maps,_,T.T.W.put_bot Y,Echo.bot.congr ?_⟩
  filter_upwards [size_mu u b.maps] with F h
  exact (size_eq_zero.mp (h.trans e)).symm

end Budget

public lemma voice_empty (t) (h : ¬ 0 ≤ X.2) : voice T X t = ⊥ := _root_.ite_eq_right h

lemma tone_mono (h : X ≤ Y) (t L) :
    (tone T X t L).push (T.T.W.incl h) ≤ tone T Y t L := by
  refine le_iInf fun i => ?_
  apply le_trans _ (push_level T h _ _)
  exact Subobject.push_mono _ (iInf_le _ i)

public lemma voice_mono (h : X ≤ Y) (t) : voice T X t ≤ voice T Y t := by
  unfold voice
  split
  · rename_i hx
    rw [_root_.ite_eq_left (hx.trans h.2), ← T.T.W.put_push (add_le_add h le_rfl), Sheet.put_le_put]
    exact tone_mono ..
  · exact bot_le

variable [∀ i, (P i).IsArith]
variable (full : ∀ i, (P i).IsFull)
include full

lemma voice_real (X t) : real T X t (voice T X t) := by
  have b : Budget X t t.fee (X + t.enlarge t.fee) := ⟨le_rfl,rfl⟩
  unfold voice
  split
  · exact b.gives T full ‹_›
  · exact b.nil T ‹_›

public section

lemma Budget.voice_at (b : Budget X t L Y) (hx : 0 ≤ X.2) :
    voice T X t = T.T.W.put (tone T Y t L) :=
  (voice_real T full ..).unique (b.gives T full hx)

lemma voice_size (X t) : (voice T X t).size = X.vol := (voice_real T full ..).size

lemma voice_clears (X) (e : s.Clears t) :
    voice T X s = voice T X t :=
  (voice_real T full ..).change (voice_real T full ..) (fun _ _ => mu_clears _ _ e)

lemma voice_add_Y (X t) {y : K → ℚ} (hy : 0 ≤ y) :
    voice T X (t + shiftY P y) = voice T X t := by
  refine (voice_real T full ..).change (voice_real T full ..) ?_
  intro Z m F
  apply mu_add_Y _ _ hy
  simpa [width_shiftY _ hy,add_assoc] using m.wide

lemma voice_into {q : Rectangle K} (m : Maps X (X+q) s) (a : q.1.IsPin) (t) :
    voice T X (t+s) ≤ voice T (X+q) t :=
  real.into m (voice_real T full ..) (voice_real T full ..)
    (by rw [Prod.fst_add, Pole.anchor_add, a.anchor_eq, add_zero])

lemma voice_cost (X t s) :
    voice T X (t+s) ≤ voice T (X+s.sharp) t :=
  voice_into T full (.basic le_rfl) (Pole.isPin_H.smul _) t

end

/-! With just a left endpoint twist: identify with the Apron patch
in the *sharp*, not enlarged, rectangle. -/

variable {a : Bar K}

open Canvas

public lemma voice_apron (ha : a.Early) :
    voice T a.wide (shiftX P a.left) = Apron.patch T a := by
  by_cases hx : 0 ≤ a.wide.2; swap
  · rw [voice_empty _ _ hx, Apron.patch_empty _ _ hx]
  let s : Shift a.wide.2 a.1.2 := ⟨a.left,0,ha,le_rfl,hx,by simp⟩
  have d : a.wide + (shiftX P a.left).sharp = a.1 := by
    rw [sharp_def]
    apply Prod.ext <;> simp [enlarge,width_shiftX _ ha]
  refine (voice_real T full ..).unique ⟨a.1,rfl,.basic d.le,_,
    (Apron.patch_eq T a).symm,(Echo.gate ..).congr ?_⟩
  have e (i x) : s.offset P i x = Apron.step (P i) (a.left i) x := by
    simp [s,Shift.offset,Apron.step]
  have g : ∀ᶠ F in atTop, ∀ i, ∀ x ∈ (P i).divX.support, (P i).GoodPoint x F :=
    eventually_all.mpr fun i => (eventually_all_finset _).mpr fun _ _ => Pencil.eventually_goodPoint ..
  filter_upwards [g,std_valid a.1.1,mu_shift P u s a.1.1] with F g h m
  rw [Apron.gate_read]
  have k := congrArg (fun v => imageSubobject v) m.symm
  refine Eq.trans ?_ k
  rw [s.image h _ _ g]
  · simp only [e]
    rfl
  · intro i x hx
    rw [e]
    simp [Apron.step,Finsupp.notMem_support_iff.mp hx]

/-! **Splitting.** Use `Wing.cover` with the line of thresholds in
each test. To justify its transport hypothesis, pass to the ordinary
model, split on the uniform mesh there, and transport the single
resulting bound back. -/

variable {x v w : TSec P} {r : ℚ≥0} {m : ℕ} {S : Fin m → Bend}

lemma tone_split (he : x.s = v.s + w.s) (hc : ClosedCover S) (hx : 0 ≤ X.2)
    (b : Budget X (t+twist x r) L Y)
    (d : ∀ J : Bend, Budget (X+(J.debit v w r).1) (t+J.side v w r)
      (L - J.fee v w r (Real.log 2)) Y) :
    tone T Y (t+twist x r) L ≤ Finset.univ.sup (fun j =>
      tone T Y (t+(S j).side v w r) (L - (S j).fee v w r (Real.log 2))) := by
  refine Wing.cover.{1} Test.expr
    (fun i J => i.threshold (t+J.side v w r) (L - J.fee v w r (Real.log 2)))
    (fun i => i.threshold_split ..) (T.T.mark Y) _ ?_ hc
  intro n hn s e h
  refine (b.echo T full hx).le (.gate ..) ?_
  filter_upwards [mu_split u (Bend.uniform_cover hn) he (fun j => (d _).maps),
    eventually_all.mpr (fun j : Fin n => (eventually_all_finset s).mpr (fun i _ =>
      (d (Bend.uniform j)).lower u i))] with F m l
  exact m.trans (iSup_le fun j => (Finset.le_inf (l j)).trans (h _ _ j))

public lemma voice_split (X t) (r : ℚ≥0)
    (he : x.s = v.s + w.s) (hc : ClosedCover S) :
    voice T X (t+twist x r) ≤ Finset.univ.sup (fun j =>
      voice T (X + ((S j).debit v w r).1) (t+(S j).side v w r)) := by
  by_cases hx : 0 ≤ X.2; swap
  · rw [voice_empty _ _ hx]; exact bot_le
  let L := max (t+twist x r).fee (t.fee + r * (Real.log 2 + max (coarse v) (coarse w)))
  let Y := X + (t+twist x r).enlarge L
  have b : Budget X (t+twist x r) L Y := ⟨le_max_left ..,rfl⟩
  have d (J : Bend) : Budget (X+(J.debit v w r).1) (t+J.side v w r)
      (L - J.fee v w r (Real.log 2)) Y :=
    ⟨fee_side J (le_max_right ..), by rw [add_assoc,debit_enlarge he]⟩
  rw [b.voice_at T full hx, Sheet.put_le_iff]
  refine (tone_split T full he hc hx b d).trans (Finset.sup_le fun j hj => ?_)
  rw [← Sheet.put_le_iff]
  apply Finset.le_sup_of_le hj
  exact ((d (S j)).voice_at T full (add_nonneg hx fun i => mul_nonneg
    (mul_nonneg (by positivity) (S j).gap_pos.le) (by positivity))).ge

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Mixed
