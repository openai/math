module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.DiagonalProbe
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Diagonal.DiskStep
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PlaceOver.PlaceOverCompact
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.LengthBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Diagonal.Scene


namespace OAI.NumberTheory.BirchSwinnertonDyer

@[expose] public noncomputable section

namespace BSD.P2.Wire

open _root_.CategoryTheory CategoryTheory SharedCat Diagonal
variable {C : Type*} [Category* C] [Abelian C]

variable (W : Wire C) (v : AbsPlace)

/-- Order at least h. -/
def Order (f : W.Union) (h : ℝ) : Prop :=
  ∀ t < h, ∃ p, f ∈ W.span p ∧ t < -p (.inl v)

variable {W v} {p : Pole} {f g : W.Union} {a b h : ℝ}

lemma order_of_mem (hf : f ∈ W.span p) (v : AbsPlace) :
    W.Order v f (-p (.inl v)) := fun _ ht => ⟨_,hf,ht⟩

lemma order_of_slack (ho : ∀ a < h, W.Order v f a) : W.Order v f h := by
  intro t ht
  obtain ⟨b,hb,h⟩ := exists_between ht
  exact ho b h t hb

lemma Order.mono (ho : W.Order v f b) (h : a ≤ b) : W.Order v f a :=
  fun _ ht => ho _ (ht.trans_le h)

lemma order_zero (h : ℝ) : W.Order v 0 h := by
  intro t ht
  exact ⟨(-h) • Pole.atBase v.base, zero_mem _, by simpa [Pole.atBase_inl]⟩

lemma Order.add (hf : W.Order v f h) (hg : W.Order v g h) : W.Order v (f+g) h := by
  intro t ht
  obtain ⟨p,hp,hp'⟩ := hf t ht
  obtain ⟨q,hq,hq'⟩ := hg t ht
  exact ⟨p ⊔ q, add_mem (W.span_mono le_sup_left hp) (W.span_mono le_sup_right hq),
    by rwa [Pole.sup_apply, neg_sup, lt_inf_iff, and_iff_right hp']⟩

lemma Order.neg (hf : W.Order v f h) : W.Order v (-f) h := by
  intro t ht
  obtain ⟨p,hp,hp'⟩ := hf t ht
  exact ⟨_,neg_mem hp,hp'⟩

lemma Order.sub (hf : W.Order v f h) (hg : W.Order v g h) : W.Order v (f-g) h := by
  rw [sub_eq_add_neg]; exact hf.add hg.neg

lemma Order.cost (hf : W.Order v f h) {E : W.Operator} (hc : Sheet.Cost E p) :
    W.Order v (E f) (h-p (.inl v)) := by
  intro t ht
  obtain ⟨q,hq,hq'⟩ := hf _ (lt_sub_iff_add_lt.mp ht)
  exact ⟨_,hc q hq,by linarith [Pole.add_apply q p (.inl v)]⟩

private lemma open_nonpos (r : Pole) : IsOpen {v | r (.inl v) ≤ 0} := by
  obtain ⟨F,hF⟩ := r.exists_atLevel
  simp_rw [← hF.down_res]
  exact (isOpen_discrete {w | r.down F w ≤ 0}).preimage (AbsPlace.continuous_res F)

/-- If each local request can be met, they can be met simultaneously. -/
lemma mem_of_local {q : Pole} (hf : f ∈ W.span p)
    (h : ∀ z, p (.inr z) ≤ q (.inr z))
    (hv : ∀ v, ∃ r, f ∈ W.span r ∧ r (.inl v) ≤ q (.inl v)) :
    f ∈ W.span q := by
  let s := ⋃ w ∈ (p-q).baseSupport, {v : AbsPlace | v.base = w}
  have hs : IsCompact s := (p-q).finite_baseSupport.isCompact_biUnion fun w _ =>
    isCompact_iff_compactSpace.mpr (inferInstanceAs (CompactSpace (PlaceOver w)))
  let U (r : {r // f ∈ W.span r}) := {v | r.val (.inl v) ≤ q (.inl v)}
  have ho (r) : IsOpen (U r) := by
    simpa [U] using open_nonpos (r.1-q)
  have hc : s ⊆ ⋃ r, U r := by
    intro v _
    obtain ⟨r, hr, h⟩ := hv v
    exact Set.mem_iUnion.mpr ⟨⟨r,hr⟩,h⟩
  have hd : Directed (· ⊆ ·) U := by
    rintro ⟨r,hr⟩ ⟨d,hdd⟩
    refine ⟨⟨r ⊓ d, by rw [W.span_inf]; exact ⟨hr,hdd⟩⟩, ?_, ?_⟩ <;>
      simp only [U, Pole.inf_apply, Set.subset_def, _root_.Set.mem_ofPred_eq]
    · exact fun _ => inf_le_of_left_le
    · exact fun _ => inf_le_of_right_le
  let : Nonempty {r // f ∈ W.span r} := ⟨⟨p,hf⟩⟩
  obtain ⟨⟨r,hr⟩,hr'⟩ := hs.elim_directed_cover U ho hc hd
  refine W.span_mono (show p ⊓ r ≤ q from ?_) (by rw [W.span_inf]; exact ⟨hf,hr⟩)
  rintro (v|z)
  · rcases le_or_gt (p (.inl v)) (q (.inl v)) with h|h
    · exact inf_le_of_left_le h
    refine inf_le_of_right_le (hr' ?_)
    exact Set.mem_iUnion₂.mpr ⟨_,⟨v,(sub_pos.mpr h).ne',rfl⟩,rfl⟩
  · exact inf_le_of_left_le (h z)

lemma mem_of_gain {c : Pole} (hf : f ∈ W.span p) (hc : c.IsPin)
    (ho : ∀ v, 0 < c (.inl v) → W.Order v f (-p (.inl v) + c (.inl v)))
    {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) : f ∈ W.span (p-r • c) := by
  apply mem_of_local hf (fun z => by simp [hc z])
  intro v
  rw [Pole.sub_apply, Pole.smul_apply]
  by_cases h : 0 < c (.inl v)
  · obtain ⟨q,hq,h'⟩ := ho v h (-p (.inl v) + r*c (.inl v))
      (by linarith [mul_lt_mul_of_pos_right hr' h])
    exact ⟨q,hq,by linarith⟩
  exact ⟨p,hf,by linarith [mul_nonpos_of_nonneg_of_nonpos hr (not_lt.mp h)]⟩

variable [Length C] {k : ℝ}

lemma width_pos (hw : W.HasLengths k) (hn : f ≠ 0) (hf : f ∈ W.span p) :
    0 < p.width := by
  by_contra! h
  have : (⊤ : Subobject (W.obj p)) = ⊥ := by
    rw [← size_eq_zero, size_top, hw, posPart_eq_zero.mpr h, mul_zero]
  rw [← W.put_top, this, W.put_bot] at hf
  exact hn hf

/-- Width rule: if locally the order gains a pin c then the stage width
must suffice to accommodate c, or the element is zero. -/
lemma width_rule (hw : W.HasLengths k) (hn : f ≠ 0) (hf : f ∈ W.span p)
    {c : Pole} (hc : c.IsPin)
    (ho : ∀ v, 0 < c (.inl v) → W.Order v f (-p (.inl v) + c (.inl v))) :
    c.width ≤ p.width := by
  by_contra! h
  have hp := width_pos hw hn hf
  have h' := hp.trans h
  have := width_pos hw hn (mem_of_gain hf hc ho
    (div_nonneg hp.le h'.le) ((div_lt_one h').mpr h))
  rw [Pole.width_sub, Pole.width_smul, div_mul_cancel₀ _ h'.ne', sub_self] at this
  exact lt_irrefl _ this

end BSD.P2.Wire

end


public noncomputable section

namespace BSD.P2.Diagonal.Ruler
open _root_.CategoryTheory CategoryTheory SharedCat SharedCat.FM Filter

variable {C : Type*} [Category* C] [Abelian C] [Length C] [Length.Complete C]
variable {W : Wire C} {P : Pencil} {a : ℚ} (X : Ruler P a W)
variable {v : AbsPlace} (hv : P.Sound v)

def free (x : P.Point) (u : ℚ) : Card P a :=
  (Card.adapted (a:=a) X.land hv x u).choose

@[simp] lemma free_x (x u) : (X.free hv x u).x = x :=
  (Card.adapted (a:=a) X.land hv x u).choose_spec.1
@[simp] lemma free_t (x u) : (X.free hv x u).t = u :=
  (Card.adapted (a:=a) X.land hv x u).choose_spec.2.1
@[simp] lemma free_fee (x u) : (X.free hv x u).fee (.inl v) = 0 :=
  (Card.adapted (a:=a) X.land hv x u).choose_spec.2.2

@[expose] def axis (x : P.Point) (u : ℚ) : W.Operator :=
  X.probe (X.free hv x u)

lemma safe (x u) {f h} (hf : W.Order v f h) : W.Order v (X.axis hv x u f) h := by
  simpa using! hf.cost (X.cost (X.free hv x u))

/-- Lower bound on the one-variable potential.
We ask at all nonnegative rational depths (also above a: identity). -/
@[expose] def Pot (f : W.Union) (x : P.Point) (l h : ℝ) :=
  ∀ u : ℚ, 0 ≤ u → W.Order v (X.axis hv x u f) (h - l*u)

variable {p : Pole} {F : Level} {f : W.Union} {x y : P.Point}

lemma mem_put_jet (t : ℝ) :
    f ∈ W.put ((X.jet p x).level t) ↔ f ∈ W.span p ∧ f ∈ X.deep x t := by
  constructor
  · rw [W.mem_put]; rintro ⟨g,h,rfl⟩
    exact ⟨W.emb_mem_span g,(X.emb_mem_deep ..).mpr h⟩
  · rw [W.mem_span]; rintro ⟨⟨g,rfl⟩,h⟩
    rwa [W.emb_mem_put, ← X.emb_mem_deep]

lemma axis_zero (t) : X.axis hv x t f = 0 ↔ f ∈ X.deep x t := by
  simp [axis,X.probe_zero]

lemma sub_axis (x) (t : ℚ) (f) : f - X.axis hv x t f ∈ X.deep x t := by
  simpa [axis] using X.sub_probe (X.free hv x t) f

variable {l m h r j ε : ℝ}

private abbrev large : Filter (Pole × Level) := atTop.curry atTop

omit [Length C] [Length.Complete C] in
private lemma eventually_span (f : W.Union) (c : Pole) :
    ∀ᶠ z in large, f ∈ W.span (z.1-c) := by
  obtain ⟨p,g,rfl⟩ := W.exists_emb f
  rw [eventually_curry_iff]
  exact (eventually_ge_atTop (p+c)).mono fun _ le => Eventually.of_forall fun _ =>
    W.span_mono (le_sub_iff_add_le.mpr le) (W.emb_mem_span g)

include X in
private lemma read_root (v F p h) :
    W.put ((W.depth p (here v F)).level h) = W.span (p - h⁺ • here v F) := by
  rw [Wire.depth_level_clip (X.len.below p) (here_pos ..),
    W.clipCut_of_le (sub_le_self _ (smul_nonneg (posPart_nonneg _) (here_pos ..).le)), W.put_cut]

include X in
private lemma order_of_root (hf : f ∈ W.put ((W.depth p (here v F)).level h)) :
    W.Order v f (h - p (.inl v)) := by
  rw [X.read_root] at hf
  refine (Wire.order_of_mem hf v).mono ?_
  simp [neg_sub, le_posPart]

include X in
private lemma eventually_root (hf : W.Order v f h) (he : 0 < ε) :
    ∀ᶠ z in large, f ∈ W.put ((W.depth z.1 (here v z.2)).level (h + (z.1 (.inl v) - ε))) := by
  obtain ⟨q,hq,b⟩ := hf _ (sub_lt_self _ he)
  rw [eventually_curry_iff]
  filter_upwards [eventually_ge_atTop q] with p le
  filter_upwards [q.eventually_atLevel, p.eventually_atLevel] with F qF pF
  rw [X.read_root]
  refine W.span_mono ?_ hq
  rintro (w|u)
  · rw [Pole.sub_apply,Pole.smul_apply,here_apply]
    split
    next e =>
      rw [qF.place e,pF.place e,mul_one,le_sub_comm]
      exact sup_le (by linarith) (sub_nonneg.mpr (le _))
    · simpa using le (.inl w)
  · simpa [here_pin v F u] using le (.inr u)

private lemma pot_of_phi (hl : 0 ≤ l)
    (hf : f ∈ W.put ((X.phi v F p x l).level h)) :
    X.Pot hv f x l (h - p (.inl v)) := by
  intro u _
  have := W.put_mono (Stencil.extract _ _ hl _ (u : ℝ)) hf
  rw [W.put_sup,Sheet.Patch.mem_sup] at this
  obtain ⟨g,hg,z,hz,rfl⟩ := this
  rw [X.mem_put_jet, ← X.axis_zero hv] at hz
  rw [map_add,hz.2,add_zero,sub_right_comm]
  exact X.safe hv _ _ (X.order_of_root hg)

/-- Reverse direction with slack, by the finite stencil estimate. -/
private lemma eventually_phi (hl : 0 ≤ l) (he : 0 < ε)
    (hf : X.Pot hv f x l h) :
    ∀ᶠ z in large, f ∈ W.put ((X.phi v z.2 z.1 x l).level (h + (z.1 (.inl v) - 2*ε))) := by
  obtain ⟨M⟩ := Stencil.exists_stencil X.pos hl he
  filter_upwards [eventually_span f 0, (eventually_all_finset M.nodes).mpr (fun u hu =>
    X.eventually_root (hf u (M.range u hu).1) he)]
  rintro ⟨p,F⟩ hs high
  dsimp only at *
  rw [sub_zero] at hs
  rw [show h + (p (.inl v) - 2*ε) = h + (p (.inl v) - ε) - ε by ring]
  apply W.put_mono (M.dual _ _ (X.full p x) (X.level_zero p x) _)
  obtain ⟨g,rfl⟩ := (W.mem_span ..).mp hs
  rw [W.emb_mem_put, FM.mem_finset_inf]
  intro u hu
  rw [← W.emb_mem_put, W.put_sup, Sheet.Patch.mem_sup, add_sub_right_comm]
  exact ⟨_, high u hu, _, (X.mem_put_jet _).mpr
    ⟨sub_mem hs (W.put_le_span _ (high u hu)), X.sub_axis hv x u _⟩, add_sub_cancel ..⟩

private lemma pot_closed (h' : ∀ j < h, X.Pot hv f x l j) :
    X.Pot hv f x l h := by
  intro u hu
  apply Wire.order_of_slack
  intro b hb
  simpa using h' _ (lt_sub_iff_add_lt.mp hb) u hu

variable {ι : Type*} [Fintype ι]

/-- Disk law on the ruler. -/
lemma disk {x : ι → P.Point} {l h : ι → ℝ}
    (d : DiskLaw P v a x l h y m j) (hl : ∀ i, 0 ≤ l i) (hm : 0 ≤ m)
    (hf : ∀ i, X.Pot hv f (x i) (l i) (h i)) :
    X.Pot hv f y m j := by
  apply pot_closed
  intro j' hj
  let ε := (j-j')/4
  have he : 0 < ε := div_pos (sub_pos.mpr hj) (by norm_num)
  obtain ⟨c,cn,hc⟩ := X.secant_dsl hv d hl hm he
  obtain ⟨p,hp⟩ := (eventually_curry_iff.mp <|
    (eventually_span f c).and <|
      eventually_all.mpr (fun i => X.eventually_phi hv (hl i) he (hf i))).exists
  obtain ⟨F,hsec,hs,hf'⟩ := ((hc p).and hp).exists
  dsimp only at hs hf'
  rw [show j' = j + (p (.inl v) - 2*ε) - ε - ε - p (.inl v) by unfold ε; ring]
  apply X.pot_of_phi hv (F:=F) hm
  apply W.put_mono (hsec _)
  rw [W.put_inf,W.clipCut_of_le (sub_le_self _ cn),W.put_cut]
  refine ⟨hs,?_⟩
  obtain ⟨g,rfl⟩ := (W.mem_span ..).mp (W.span_mono (sub_le_self _ cn) hs)
  apply (W.emb_mem_put ..).mpr
  rw [← Finset.inf_univ_eq_iInf,FM.mem_finset_inf]
  exact fun i _ => (W.emb_mem_put ..).mp (hf' i)

lemma common (hl : 0 ≤ l) (hc : P.chord v x y ≤ Real.exp (-l)) :
    X.Pot hv f x l r ↔ X.Pot hv f y l r :=
  ⟨fun h => X.disk hv (DiskLaw.common hv hc r) (fun _ => hl) hl (fun _ => h),
    fun h => X.disk hv (DiskLaw.common hv ((hv.metric.chord_comm ..).trans_le hc) r)
      (fun _ => hl) hl (fun _ => h)⟩

end BSD.P2.Diagonal.Ruler

namespace BSD.P2.Diagonal

/-- A potential is finite with the indicated value. -/
@[expose] def Value (o : ℝ → Prop) (g : ℝ) := o g ∧ ∀ {t}, o t → t ≤ g

lemma exact_value {o : ℝ → Prop} (mono : ∀ {a b}, o a → b ≤ a → o b)
    (closed : ∀ {g}, (∀ t < g, o t) → o g)
    (ne : ∃ t, o t) {h} (bad : ¬ o h) :
    ∃ g < h, Value o g := by
  let s := {t | o t}
  have lt {t} (ht : o t) : t < h := lt_of_not_ge fun le => bad (mono ht le)
  have bd : BddAbove s := ⟨h, fun _ ht => (lt ht).le⟩
  have hi : o (sSup s) := by
    apply closed
    intro t ht
    obtain ⟨x,hx,gt⟩ := exists_lt_of_lt_csSup ne ht
    exact mono hx gt.le
  exact ⟨_, lt hi, hi, fun ht => le_csSup bd ht⟩

namespace Ruler
open _root_.CategoryTheory CategoryTheory SharedCat SharedCat.FM Filter

variable {C : Type*} [Category* C] [Abelian C] [Length C] [Length.Complete C]
variable {W : Wire C} {P : Pencil} {a : ℚ} {X : Ruler P a W}
variable {v : AbsPlace} {hv : P.Sound v}

open Real
variable {f : W.Union} {x y : P.Point} {g l t b h d r : ℝ}

lemma Pot.mono (hf : X.Pot hv f x l g) (hle : d ≤ g) : X.Pot hv f x l d :=
  fun u hu => (hf u hu).mono (by gcongr)

lemma pot_order (hf : W.Order v f g) (hl : 0 ≤ l) : X.Pot hv f x l g :=
  fun u hu => (X.safe hv _ _ hf).mono (sub_le_self _ (by positivity))

lemma value (hl : 0 ≤ l) (bad : ¬ X.Pot hv f x l g) :
    ∃ d < g, Value (X.Pot hv f x l) d := by
  obtain ⟨p,z,rfl⟩ := W.exists_emb f
  exact exact_value Pot.mono (X.pot_closed hv)
    ⟨_, pot_order (Wire.order_of_mem (W.emb_mem_span z) v) hl⟩ bad

lemma Pot.rise (hf : X.Pot hv f x l g) (hh : 0 ≤ h) (hd : f ∈ X.deep x d) :
    X.Pot hv f x (l+h) (g+h*d) := by
  intro u hu
  rcases le_total d (u:ℝ) with le|le
  · exact (hf u hu).mono (by linarith [mul_le_mul_of_nonneg_left le hh])
  rw [(X.axis_zero hv _).mpr (X.deep_anti x le hd)]
  exact Wire.order_zero _

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- Superharmonicity, in secant form. -/
lemma fan (hg : Value (X.Pot hv f x l) g)
    (q : ι → P.Point) (hq : ∀ i, P.chord v x (q i) ≤ exp (-l))
    (sep : Pairwise fun i j => exp (-l) ≤ P.chord v (q i) (q j))
    (ht : 0 ≤ t) (le : t ≤ l) (hb : 0 ≤ b) (he : b*t ≤ h)
    (back : X.Pot hv f x (l-t) r)
    (s : ι → ℝ) (next : ∀ i, X.Pot hv f (q i) (l+h) (g+s i)) :
    ∑ i, s i ≤ b*(g-r) + a*(h-b*t) := by
  have hl := ht.trans le
  have hh := (mul_nonneg hb ht).trans he
  have high := X.disk hv (DiskLaw.fan hv q hq sep ht hb he r (fun i => g+s i))
    (by rintro (_|i); exact sub_nonneg.mpr le; exact add_nonneg hl hh)
    hl (f:=f) (by rintro (_|i); exact back; exact next _)
  have sz : (0:ℝ) < Fintype.card ι + b := by positivity
  have hi := (div_le_iff₀ sz).mp (hg.2 high)
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hi
  linarith

lemma fan_total (hg : Value (X.Pot hv f x l) g) (hl : 0 ≤ l) (hh : 0 ≤ h)
    (q : ι → P.Point) (hq : ∀ i, P.chord v x (q i) ≤ exp (-l))
    (sep : Pairwise fun i j => exp (-l) ≤ P.chord v (q i) (q j))
    (s : ι → ℝ) (next : ∀ i, X.Pot hv f (q i) (l+h) (g+s i)) :
    ∑ i, s i ≤ a*h := by
  simpa using fan hg q hq sep le_rfl hl le_rfl (by simpa)
    (by simpa using hg.1 : X.Pot hv f x (l-0) g) s next

lemma pair (hg : Value (X.Pot hv f x l) g) (hl : 0 < l) (hh : 0 ≤ h)
    (he : P.chord v x y = exp (-l)) (back : X.Pot hv f x 0 r)
    {s t} (next : X.Pot hv f x (l+h) (g+s)) (other : X.Pot hv f y (l+h) (g+t)) :
    (s+t)*l ≤ h*(g-r) := by
  let q : Bool → P.Point := fun i => cond i x y
  have hq (i) : P.chord v x (q i) ≤ exp (-l) := by
    cases i <;> simp [q,he,exp_nonneg]
  have sep : Pairwise fun i j => exp (-l) ≤ P.chord v (q i) (q j) := by
    intro i j ne
    cases i <;> cases j <;> try exact False.elim (ne rfl)
    · exact he.ge.trans (hv.metric.chord_comm ..).le
    · exact he.ge
  have eq := div_mul_cancel₀ h hl.ne'
  have hi := fan hg q hq sep hl.le le_rfl (div_nonneg hh hl.le) eq.le
    (by rwa [sub_self] : X.Pot hv f x (l-l) r) (fun i => cond i s t)
    (by rintro (_|_); exact other; exact next)
  rw [← le_div_iff₀ hl]
  simpa [eq,div_mul_eq_mul_div] using hi

variable {S : Finset P.Point} {D : Pattern P}

/-- Reading the slope budget beyond all baseline points separated at root. -/
lemma budget (hl : 0 < l) (hh : 0 ≤ h) (he : P.chord v x y = exp (-l))
    (hf : f ∈ X.van D)
    (hx : x ∈ S) (hd : D.support ⊆ S)
    (sep : (S : Set P.Point).Pairwise fun i j => P.chord v i j = 1)
    (next : X.Pot hv f y (l+h) d) :
    X.Pot hv f x l (d-h*((a:ℝ)-Pattern.mass D)) := by
  classical
  by_contra bad
  obtain ⟨g,lt,hg⟩ := value hl.le bad
  obtain ⟨r,-,hr⟩ := value le_rfl (fun hi => bad <| by
    simpa using hi.rise hl.le (by simp : f ∈ X.deep x 0))
  rw [X.mem_van] at hf
  let s (z) := l * (D z) + (if z = x then g-r-l*(D x) else 0)
  let : Nonempty (↥S) := ⟨⟨x,hx⟩⟩
  have high : ∑ z ∈ S, s z ≤ a*l := by
    rw [← S.sum_attach s]
    refine fan_total hr le_rfl hl.le (Subtype.val : S → _)
      (fun _ => by simp [P.chord_le_one]) ?_ (fun z => s z) ?_
    · intro i j ne
      rw [sep i.2 j.2 (fun e => ne (Subtype.ext e))]
      simp
    rintro ⟨z,_⟩
    dsimp only [s]
    split
    · rename_i eq
      rw [eq,zero_add]
      exact hg.1.mono (by linarith)
    · rw [add_zero]
      exact ((X.common hv le_rfl (by simp [P.chord_le_one])).mp hr.1).rise hl.le (hf z)
  have mass : (↑(Pattern.mass D):ℝ) = ∑ z ∈ S, (D z : ℝ) := by
    rw [Pattern.mass_def,D.sum_of_support_subset hd _ (by simp),Rat.cast_sum]
  simp only [s, Finset.sum_add_distrib,Finset.sum_ite_eq', hx, _root_.ite_true, ← Finset.mul_sum,
    ← mass] at high
  have hi := pair hg hl hh he hr.1 (hg.1.rise hh (hf x))
    (next.mono (le_of_eq (add_sub_cancel g d)))
  linarith [mul_lt_mul_of_pos_right lt hl, mul_le_mul_of_nonneg_left high hh]

variable {Y : Ruler P a W}

lemma Comm.apply (h : X.Comm Y) (k j) (f) :
    X.probe k (Y.probe j f) = Y.probe j (X.probe k f) :=
  LinearMap.congr_fun (h k j).eq f

end Ruler
end BSD.P2.Diagonal

end
end OAI.NumberTheory.BirchSwinnertonDyer
