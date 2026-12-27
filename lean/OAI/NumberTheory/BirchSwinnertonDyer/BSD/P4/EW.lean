module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sections
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Cruise

/-! # Shore-arrow estimates at prescribed cutoffs -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open _root_.CategoryTheory CategoryTheory _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound



open Depth

namespace Shore

variable {R : P2.Realization} {I J : Type}
variable {u v a b a' b' : I → ℝ}


structure Span (v a b : I → ℝ) : Prop where
  left : Lin v a
  right : Lin v b
  le : a ≤ b

namespace Span

lemma zero (v : I → ℝ) : Span v 0 0 :=
  ⟨.const ..,.const ..,le_rfl⟩

lemma const (v : I → ℝ) {x y : ℝ} (h : x ≤ y) :
    Span v (fun _ => x) (fun _ => y) :=
  ⟨.const ..,.const ..,fun _ => h⟩

lemma comp (h : Span v a b) (r : J → I) :
    Span (v ∘ r) (a ∘ r) (b ∘ r) :=
  ⟨h.left.comp r,h.right.comp r,fun _ => h.le _⟩

lemma mono (h : Span v a b) {v'} (m : Lin v' v) : Span v' a b :=
  ⟨h.left.mono m,h.right.mono m,h.le⟩

lemma add (h : Span v a b) (k : Span v a' b') :
    Span v (a+a') (b+b') :=
  ⟨h.left.add k.left,h.right.add k.right,add_le_add h.le k.le⟩


lemma glue_lin (d : I → Prop)
    (h : Lin (fun i : {i // d i} => v i) (fun i => a i))
    (k : Lin (fun i : {i // ¬d i} => v i) (fun i => a i)) :
    Lin v a := by
  obtain ⟨c,hc,h⟩ := h
  obtain ⟨e,_,k⟩ := k
  refine ⟨max c e,hc.trans (le_max_left ..), fun i => ?_⟩
  by_cases p : d i
  · exact (h ⟨i,p⟩).trans (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity))
  · exact (k ⟨i,p⟩).trans (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity))

lemma glue (d : I → Prop)
    (h : Span (fun i : {i // d i} => v i) (fun i => a i) (fun i => b i))
    (k : Span (fun i : {i // ¬d i} => v i) (fun i => a i) (fun i => b i)) :
    Span v a b :=
  ⟨glue_lin d h.left k.left, glue_lin d h.right k.right, fun i =>
    Classical.byCases (fun p => h.le ⟨i,p⟩) (fun p => k.le ⟨i,p⟩)⟩

end Span

section
variable {X Y Z : I → L R}

abbrev RT (u : I → ℝ) (X : I → L R) :=
  RTame R.W.tameA u (fun i => (X i).seq)

abbrev Weight (u : I → ℝ) (l : I → Label) (f : ∀ i, X i ⟶ Y i) :=
  RWt R.W.tameA .L u l (fun i => (f i).mat)


/-- Arithmetic depth estimate with geometric budget. -/
structure ARuns (u v a b : I → ℝ) (f : ∀ i, X i ⟶ Y i) : Prop where
  span : Span v a b
  cruise : ∃ l, Cruise v a b l ∧ Weight u l f

namespace ARuns

variable {f g : ∀ i, X i ⟶ Y i}

lemma congr (h : ARuns u v a b f) (e : ∀ i, f i = g i) :
    ARuns u v a b g :=
  funext e ▸ h

lemma reindex (h : ARuns u v a b f) (r : J → I) :
    ARuns (u ∘ r) (v ∘ r) (a ∘ r) (b ∘ r) (fun j => f (r j)) :=
  let ⟨_,t,hf⟩ := h.cruise
  ⟨h.span.comp r,_,t.reindex r,hf.reindex r⟩

lemma mono (h : ARuns u v a b f) {u' v'} (hu : Poly u' u) (hv : Lin v' v) :
    ARuns u' v' a b f :=
  let ⟨_,t,hf⟩ := h.cruise
  ⟨h.span.mono hv,_,t.mono hv,hf.mono hu⟩

lemma envelope (h : ARuns u v a b f) :
    ∃ c, 0 ≤ c ∧ Weight u (Cruise.envelope v h.span.le c) f :=
  let ⟨_,t,hf⟩ := h.cruise
  let ⟨_,hc,le⟩ := t.le_envelope
  ⟨_,hc,hf.weaken le⟩


lemma regular (h : ARuns u v a b f) (m : Poly u v) :
    ∃ l, Cruise v a b l ∧ Regular u l ∧ Weight u l f :=
  let ⟨_,_,hf⟩ := h.envelope
  ⟨_, .envelope_cruise .., Cruise.envelope_regular (h.span.left.poly.mono m)
    (h.span.right.poly.mono m) m _ _, hf⟩

lemma widen (h : ARuns u v a b f) (s : Span v a' b') (x : a' ≤ a) (y : b ≤ b') :
    ARuns u v a' b' f :=
  let ⟨c,_,hf⟩ := h.envelope
  ⟨s,_,.envelope_cruise v s.le c, hf.weaken fun i => ⟨x i,y i,le_rfl⟩⟩

lemma zero (s : Span v a b) (hx : RT u X) (hy : RT u Y) :
    ARuns u v a b (fun i => (0 : X i ⟶ Y i)) :=
  ⟨s,_,.envelope_cruise v s.le 0, RWt.zero hx hy⟩

lemma id (v : I → ℝ) (hx : RT u X) :
    ARuns u v 0 0 (fun i => 𝟙 (X i)) :=
  ⟨.zero _,_,.basic v,RWt.id hx⟩

lemma neg (h : ARuns u v a b f) : ARuns u v a b (fun i => -f i) :=
  let ⟨_,t,hf⟩ := h.cruise
  ⟨h.span,_,t,hf.neg⟩


lemma comp {g : ∀ i, Y i ⟶ Z i} (h : ARuns u v a b f) (k : ARuns u v a' b' g)
    (m : Poly u v) :
    ARuns u v (a+a') (b+b') (fun i => f i ≫ g i) :=
  let ⟨_,t,mf,hf⟩ := h.regular m
  let ⟨_,s,mg,hg⟩ := k.regular m
  ⟨h.span.add k.span,_,t.mul s h.span.left.neg.exp,hf.comp_L hg mf mg⟩

lemma glue (d : I → Prop)
    (h : ARuns (fun i : {i // d i} => u i) (fun i => v i) (fun i => a i) (fun i => b i) (fun i => f i))
    (k : ARuns (fun i : {i // ¬d i} => u i) (fun i => v i) (fun i => a i) (fun i => b i) (fun i => f i)) :
    ARuns u v a b f := by
  have s := Span.glue d h.span k.span
  obtain ⟨c,_,p⟩ := h.envelope
  obtain ⟨e,_,q⟩ := k.envelope
  refine ⟨s,_,.envelope_cruise v s.le (max c e), RWt.glue d ?_ ?_⟩
  · exact p.weaken fun _ => ⟨le_rfl,le_rfl,Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity))⟩
  · exact q.weaken fun _ => ⟨le_rfl,le_rfl,Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity))⟩

end ARuns
end

/-- Worst forward propagation. -/
def bow (a b x : ℝ) : ℝ :=
  min (Real.exp a * x) (Real.exp b * x)


namespace bow
variable {a b c d x e : ℝ}

lemma positive (h : a ≤ b) (hx : 0 ≤ x) : bow a b x = Real.exp a * x :=
  min_eq_left (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr h) hx)

lemma negative (h : a ≤ b) (hx : x ≤ 0) : bow a b x = Real.exp b * x :=
  min_eq_right (mul_le_mul_of_nonpos_right (Real.exp_le_exp.mpr h) hx)

@[simp] lemma id (x : ℝ) : bow 0 0 x = x := by simp [bow]

lemma widen (h : a ≤ b) (s : c ≤ a) (t : b ≤ d) (x) :
    bow c d x ≤ bow a b x := by
  rcases le_total 0 x with p|p
  · rw [positive (s.trans (h.trans t)) p, positive h p]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr s) p
  · rw [negative (s.trans (h.trans t)) p, negative h p]
    exact mul_le_mul_of_nonpos_right (Real.exp_le_exp.mpr t) p

lemma comp (h : a ≤ b) (k : c ≤ d) (x) :
    bow c d (bow a b x) = bow (a+c) (b+d) x := by
  rcases le_total 0 x with p|p
  · rw [positive h p, positive k (by positivity), positive (add_le_add h k) p, Real.exp_add]
    ring
  · rw [negative h p, negative k (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le p),
      negative (add_le_add h k) p, Real.exp_add]
    ring


lemma loss (h : a ≤ b) (x) (he : 0 ≤ e) :
    bow a b x - Real.exp b * e ≤ bow a b (x - e) := by
  unfold bow
  rw [mul_sub,mul_sub]
  exact le_min (sub_le_sub (min_le_left ..)
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr h) he))
    (sub_le_sub_right (min_le_right ..) _)

end bow

namespace Hom
variable {X Y Z : Shore R} {f : X ⟶ Y} {g : Y ⟶ Z} {a b c d e t : ℝ} {w : Place ℚ}

def Zone (f : X ⟶ Y) (w : Place ℚ) (a b e : ℝ) : Prop :=
  ∀ p, w = .finite p → ∀ x, f.Allows p x (bow a b x - e)

lemma Zone.mono (h : f.Zone w a b e) (s : e ≤ t) : f.Zone w a b t :=
  fun p hp x => (h p hp x).mono le_rfl (sub_le_sub_left s _)

lemma Zone.comp (h : f.Zone w a b e) (k : g.Zone w c d t)
    (hab : a ≤ b) (hcd : c ≤ d) (he : 0 ≤ e) :
    (f ≫ g).Zone w (a+c) (b+d) (Real.exp d * e + t) := by
  intro p hp x
  rw [← bow.comp hab hcd,← sub_sub]
  exact ((h p hp x).comp (k p hp _)).mono le_rfl
    (sub_le_sub_right (bow.loss hcd _ he) _)

end Hom

variable {X Y Z : I → Shore R} {f : ∀ i, X i ⟶ Y i}
variable {q r t : I → ℝ} {w : I → Place ℚ}

structure EW (u v : I → ℝ) (w : I → Place ℚ) (q r a b : I → ℝ)
    (f : ∀ i, X i ⟶ Y i) : Prop where
  reaches : ∀ i, (f i).Reaches (q i) (r i)
  betti : ARuns u v a b (fun i => (f i).betti)
  la : ARuns u v a b (fun i => (reaches i).rep.localMap (w i))
  zone : ∃ e, ExpLin v e ∧ ∀ i, (f i).Zone (w i) (a i) (b i) (e i)

namespace EW

variable (h : EW u v w q r a b f)
include h

lemma span : Span v a b := h.betti.span

lemma congr {g : ∀ i, X i ⟶ Y i} (k : ∀ i, f i = g i) :
    EW u v w q r a b g :=
  funext k ▸ h

lemma reindex (s : J → I) :
    EW (u ∘ s) (v ∘ s) (w ∘ s) (q ∘ s) (r ∘ s) (a ∘ s) (b ∘ s) (fun j => f (s j)) :=
  let ⟨_,m,z⟩ := h.zone
  ⟨_,h.betti.reindex s,h.la.reindex s,_,m.comp s,fun _ => z _⟩


lemma mono {u' v'} (hu : Poly u' u) (hv : Lin v' v) : EW u' v' w q r a b f :=
  let ⟨_,m,z⟩ := h.zone
  ⟨_,h.betti.mono hu hv,h.la.mono hu hv,_,m.mono hv,z⟩

lemma widen (s : Span v a' b') (x : a' ≤ a) (y : b ≤ b') :
    EW u v w q r a' b' f :=
  let ⟨_,m,z⟩ := h.zone
  ⟨_,h.betti.widen s x y, h.la.widen s x y, _,m,fun i p hp d =>
    (z i p hp d).mono le_rfl (sub_le_sub_right (bow.widen (h.span.le i) (x i) (y i) d) _)⟩

lemma comp {g : ∀ i, Y i ⟶ Z i} (k : EW u v w r t a' b' g)
    (m : Poly u v) :
    EW u v w q t (a+a') (b+b') (fun i => f i ≫ g i) := by
  refine ⟨fun i => (h.reaches i).comp (k.reaches i), h.betti.comp k.betti m,
    (h.la.comp k.la m).congr fun i => ?_,?_⟩
  · rw [← (h.reaches i).rep_comp (k.reaches i)]
    rfl
  obtain ⟨_,p,pf⟩ := h.zone
  obtain ⟨_,d,dg⟩ := k.zone
  exact ⟨_,(k.span.right.exp.mul p.abs).add d,fun i =>
    ((pf i).mono (le_abs_self _)).comp (dg i) (h.span.le i) (k.span.le i) (abs_nonneg _)⟩


lemma rep {m : ∀ i, (X i).sea (q i) ⟶ (Y i).sea (r i)}
    (k : ∀ i, (f i).Rep (m i)) :
    ARuns u v a b (fun i => (m i).localMap (w i)) :=
  h.la.congr fun i => by rw [(h.reaches i).spec.unique (k i)]

omit h in
lemma of_rep {m : ∀ i, (X i).sea (q i) ⟶ (Y i).sea (r i)}
    (k : ∀ i, (f i).Rep (m i))
    (betti : ARuns u v a b (fun i => (f i).betti))
    (la : ARuns u v a b (fun i => (m i).localMap (w i)))
    {e} (he : ExpLin v e)
    (z : ∀ i, (f i).Zone (w i) (a i) (b i) (e i)) :
    EW u v w q r a b f where
  reaches i := (k i).reaches
  betti := betti
  la := la.congr fun i => by rw [← (k i).unique (k i).reaches.spec]
  zone := ⟨_,he,z⟩

lemma neg : EW u v w q r a b (fun i => -f i) :=
  let ⟨_,m,z⟩ := h.zone
  .of_rep (fun i => (h.reaches i).spec.neg) h.betti.neg h.la.neg m
    (fun i p hp x => (z i p hp x).neg)

omit h in
lemma glue (d : I → Prop)
    (p : EW (fun i : {i // d i} => u i) (fun i => v i) (fun i => w i)
      (fun i => q i) (fun i => r i) (fun i => a i) (fun i => b i) (fun i => f i))
    (n : EW (fun i : {i // ¬d i} => u i) (fun i => v i) (fun i => w i)
      (fun i => q i) (fun i => r i) (fun i => a i) (fun i => b i) (fun i => f i)) :
    EW u v w q r a b f where
  reaches i := Classical.byCases (fun t => p.reaches ⟨i,t⟩) (fun t => n.reaches ⟨i,t⟩)
  betti := .glue d p.betti n.betti
  la := .glue d p.la n.la
  zone := by
    classical
    obtain ⟨e,m,x⟩ := p.zone
    obtain ⟨g,k,y⟩ := n.zone
    refine ⟨fun i => if h : d i then e ⟨i,h⟩ else g ⟨i,h⟩, ?_,fun i => ?_⟩
    · apply Span.glue_lin d
      · exact (Lin.congr m fun i => by simp [i.property])
      · exact (Lin.congr k fun i => by simp [i.property])
    · dsimp only
      split
      · next t => exact x ⟨i,t⟩
      · next t => exact y ⟨i,t⟩

end EW

/-- Object-side tame estimates at a cutoff. -/
structure Deck (u : I → ℝ) (w : I → Place ℚ) (q : I → ℝ) (X : I → Shore R) : Prop where
  betti : RT u (fun i => (X i).B)
  la : RT u (fun i => (X i).LA (q i) (w i))

lemma Deck.reindex (h : Deck u w q X) (s : J → I) :
    Deck (u ∘ s) (w ∘ s) (q ∘ s) (fun j => X (s j)) :=
  ⟨h.betti.reindex s,h.la.reindex s⟩

lemma Tame.deck_of_poly (h : Tame u X) (mq : Poly u q)
    (mw : Moderate u (fun i => (w i).sizeR)) :
    Deck u w q X :=
  ⟨h.basis.coords.LA,((h.frame mq).band mw).coords.LA⟩

lemma EW.zero (s : Span v a b) (hx : Deck u w q X) (hy : Deck u w r Y) :
    EW u v w q r a b (fun i => (0 : X i ⟶ Y i)) :=
  .of_rep (fun _ => .zero) (.zero s hx.betti hy.betti) (.zero s hx.la hy.la)
    (.const _ 0) (fun _ _ _ _ => .zero)

lemma EW.id (v : I → ℝ) (hx : Deck u w q X) :
    EW u v w q q 0 0 (fun i => 𝟙 (X i)) :=
  .of_rep (fun _ => .id _ _) (.id v hx.betti) (.id v hx.la)
    (.const _ 0) (fun _ _ _ _ => .id (by simp))

lemma ARuns.drop {A B : I → L R} {g : ∀ i, A i ⟶ B i}
    {m : ∀ i, (A i).seq ⟶ (B i).seq}
    (t : DSeq.Tame R.W.tameA u m)
    (eq : ∀ i, (m i).mat = (g i).mat)
    {e} (he : ExpLin v e) (d : ∀ i, (m i).Drop (e i)) :
    ARuns u v 0 0 g := by
  let l (i : I) := Label.single 0 (|e i|+1) (by positivity)
  refine ⟨.zero _,l,⟨fun _ => rfl,fun _ => rfl,he.abs.add (.const ..)⟩,
    (t.rwt (.const _ 1) ?_).congr eq⟩
  intro i y x h
  simp [l]
  rw [← sub_le_iff_le_add]
  exact ((d i h).trans (le_abs_self _)).trans (le_add_of_nonneg_right zero_le_one)

lemma Tame.incEW (h : Tame u X) (v : I → ℝ) (mq : Poly u q) (mr : Poly u r)
    (mw : Moderate u (fun i => (w i).sizeR)) (k : q ≤ r) :
    EW u v w q r 0 0 (fun i => 𝟙 (X i)) := by
  refine .of_rep (fun i => .rise _ (k i)) (.id v (h.deck_of_poly mq mw).betti)
    (.drop (h.wet_inc mq mr k mw) (fun _ => rfl) (.const _ (0+1)) ?_)
    (.const _ 0) (fun _ _ _ _ => .id (by simp))
  exact fun i => Wide.Band.Hom.Fits.shift_drop (by simpa using (X i).fits (k i) (w i)) _ _

lemma EW.post (h : EW u v w q r a b f) (m : Poly u v)
    (hy : Tame u Y) (mr : Poly u r) (mt : Poly u t)
    (mw : Moderate u (fun i => (w i).sizeR)) (k : r ≤ t) :
    EW u v w q t a b f := by
  simpa using h.comp (hy.incEW v mr mt mw k) m

end Shore

open Shore Wide

lemma Calm.Good.ew {I : Type} {R : P2.Realization} {u v q : I → ℝ}
    {w : I → Place ℚ} {X Y : I → Calm R} {f : ∀ i, X i ⟶ Y i}
    {a} (h : Good u f a) (ha : PoleCtrl v a)
    (mq : Poly u q) (mw : Moderate u (fun i => (w i).sizeR)) :
    EW u v w q q 0 0 (fun i => (f i).carry) := by
  refine .of_rep (fun i => (f i).rep (q i))
    (.drop h.bettiLA (fun _ => rfl) ((ha.eval (fun _ => Shore.arch)).add (.const ..))
      (fun i => (h.flat i).bettiLA))
    (.drop (h.wet mq mw) (fun _ => rfl) ((ha.eval w).add (.const ..))
      (fun i => Band.Hom.Fits.shift_drop (h.flat i _ _) _ _))
    (ha.eval w) ?_
  intro i p hp x
  rw [hp, Calm.carry_allows _ (q i)]
  simpa using h.flat i (q i) (.finite p) x

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
