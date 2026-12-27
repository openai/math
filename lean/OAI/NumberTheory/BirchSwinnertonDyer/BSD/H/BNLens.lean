module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Reel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ArrayPrice

/-!
# Pricing in a lens (ensemble of local tensor functionals at a zoom)
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter Topology

namespace BSD.H

open BSD.Flat
variable {ι κ K L M N D : Type}

/-- Local TFs we need for the pressure applications. -/
structure LocalTF [NormedField K] (t : Temp) (p : TF Point K) : Prop where
  realizes : p.Realizes
  temp : p.AtTemp (t : ℝ)
  large : p.Large
  invariant (g : Base → Base) (hg : Isometry g) : p.Invariant (Space.map g)

structure Ensemble (K : Type) [NormedField K] (t : Temp) where
  Ω : Type
  mean : Mean Ω
  p : Ω → TF Point K
  tf (i) : LocalTF t (p i)

structure Lens (ι K : Type) [NormedField K] extends Zoom ι where
  atStep (i : ι) : Ensemble K (t i)

variable [NormedField K]

namespace Zoom

/-- Compatible with at least one local TF. No uniform bound. -/
def Live (z : Zoom ι) [Finite L] (F : Reel ι K L) : Prop :=
  ∀ᶠ i in z.ul, ∃ p, LocalTF (z.t i) p ∧ (F i).Bdd p

end Zoom

namespace Ensemble

variable {t : Temp} [Finite L] [Finite M] [Finite N]

instance (E : Ensemble K t) : Nonempty E.Ω := E.mean.nonempty

structure OK (E : Ensemble K t) (A : Factor Point K L) : Prop where
  bdd (i) : A.Bdd (E.p i)
  dom : Dom (fun i ↦ A.cost (E.p i))

def avg (E : Ensemble K t) (A : Factor Point K L) : ℝ :=
  E.mean fun i ↦ A.cost (E.p i)

variable {E : Ensemble K t} {A : Factor Point K L} {B : Factor Point K M}
  {C : Factor Point K N}

lemma OK.congr (h : E.OK A) (e : ∀ i, B.price (E.p i) = A.price (E.p i)) :
    E.OK B ∧ E.avg B = E.avg A := by
  have a i := (e i).trans (h.bdd i).price_eq
  have b : (fun i ↦ B.cost (E.p i)) = (fun i ↦ A.cost (E.p i)) :=
    funext fun i ↦ Factor.cost_of_eq (a i)
  exact ⟨⟨fun i ↦ Factor.bdd_of_eq (a i), b.symm ▸ h.dom⟩, congrArg _ b⟩

lemma OK.mono (h : E.OK A) (g : E.OK B) (le : ∀ i, A.price (E.p i) ≤ B.price (E.p i)) :
    E.avg A ≤ E.avg B :=
  E.mean.mono h.dom g.dom fun i ↦
    (h.bdd i).le_iff.mp ((le i).trans_eq (g.bdd i).price_eq)

lemma OK.sandwich (h : E.OK A) (g : E.OK B)
    (lo : ∀ i, A.price (E.p i) ≤ C.price (E.p i))
    (hi : ∀ i, C.price (E.p i) ≤ B.price (E.p i)) :
    E.OK C := by
  have b i : C.Bdd (E.p i) :=
    ⟨ne_bot_of_le_ne_bot (h.bdd i).ne_bot (lo i),
      ne_top_of_le_ne_top (g.bdd i).ne_top (hi i)⟩
  refine ⟨b, h.dom.sandwich g.dom ?_ ?_⟩
  all_goals intro i
  · exact (h.bdd i).le_iff.mp ((lo i).trans_eq (b i).price_eq)
  · exact (b i).le_iff.mp ((hi i).trans_eq (g.bdd i).price_eq)

lemma OK.transfer {B : Factor Point K L} (h : E.OK A) {a b : ℝ}
    (e : ∀ i, B.price (E.p i) ∈ Set.Icc (A.price (E.p i) + a) (A.price (E.p i) + b)) :
    E.OK B ∧ E.avg B - E.avg A ∈ Set.Icc a b := by
  have t i := (h.bdd i).transfer (e i).1 (e i).2
  let f := (fun i ↦ B.cost (E.p i)) - (fun i ↦ A.cost (E.p i))
  have d : Dom f := (Dom.const a).sandwich (Dom.const b)
    (fun i ↦ (t i).2.1) (fun i ↦ (t i).2.2)
  refine ⟨⟨fun i ↦ (t i).1, ?_⟩, ?_⟩
  · simpa [f] using d.add h.dom
  · rw [avg, avg, ← map_sub]
    exact ⟨E.mean.ge d fun i ↦ (t i).2.1, E.mean.le d fun i ↦ (t i).2.2⟩

end Ensemble

namespace Lens
variable [Finite L] [Finite M] [Finite N]

/-- Mean local cost, before passage to limit. -/
def avg (l : Lens ι K) (F : Reel ι K L) (i : ι) : ℝ := (l.atStep i).avg (F i)

def press (l : Lens ι K) (F : Reel ι K L) : ℝ :=
  limUnder l.ul (l.avg F)

def inc (l : Lens ι K) (F G : Reel ι K L) : ℝ := l.press (F*G) - l.press F

structure Good (l : Lens ι K) (F : Reel ι K L) : Prop where
  ok : ∀ᶠ i in l.ul, (l.atStep i).OK (F i)
  limit : Tendsto (l.avg F) l.ul (𝓝 (l.press F))

structure Range (l : Lens ι K) (F G : Reel ι K L) (a b : ℝ) : Prop where
  good : l.Good (F * G)
  lo : a ≤ l.inc F G
  hi : l.inc F G ≤ b

variable {l : Lens ι K} {F G H : Reel ι K L} {P : Reel ι K M} {Q : Reel ι K N} {a b : ℝ}

lemma Good.live (h : l.Good F) : l.Live F := by
  filter_upwards [h.ok] with i ok
  inhabit (l.atStep i).Ω
  exact ⟨_, (l.atStep i).tf default, ok.bdd _⟩

lemma good_of_tendsto (ok : ∀ᶠ i in l.ul, (l.atStep i).OK (F i))
    (lim : Tendsto (l.avg F) l.ul (𝓝 a)) : l.Good F ∧ l.press F = a :=
  have eq : l.press F = a := lim.limUnder_eq
  ⟨⟨ok, eq.symm ▸ lim⟩, eq⟩

lemma exists_limit {u : Ultrafilter ι} {f : ι → ℝ}
    (bdd : ∀ᶠ i in (u : Filter ι), f i ∈ Set.Icc a b) :
    ∃ c ∈ Set.Icc a b, Tendsto f u (𝓝 c) :=
  isCompact_Icc.ultrafilter_le_nhds' (u.map f) bdd

lemma good_of_bdd (ok : ∀ᶠ i in l.ul, (l.atStep i).OK (F i))
    (bdd : ∀ᶠ i in l.ul, l.avg F i ∈ Set.Icc a b) :
    l.Good F ∧ l.press F ∈ Set.Icc a b := by
  obtain ⟨_, h, lim⟩ := exists_limit bdd
  obtain ⟨g, rfl⟩ := good_of_tendsto ok lim
  exact ⟨g,h⟩

lemma good_of_between (ok : ∀ᶠ i in l.ul, (l.atStep i).OK (F i))
    {f g : ι → ℝ} (hf : Tendsto f l.ul (𝓝 a)) (hg : Tendsto g l.ul (𝓝 b))
    (bdd : ∀ᶠ i in l.ul, l.avg F i ∈ Set.Icc (f i) (g i)) :
    l.Good F ∧ l.press F ∈ Set.Icc a b := by
  obtain ⟨_, a'⟩ := exists_lt a
  obtain ⟨_, b'⟩ := exists_gt b
  have h := (good_of_bdd ok <| by
    filter_upwards [bdd, hf.eventually (le_mem_nhds a'), hg.eventually (ge_mem_nhds b')]
      with i p x y
    exact ⟨le_trans x p.1, le_trans p.2 y⟩).1
  exact ⟨h, le_of_tendsto_of_tendsto hf h.limit (bdd.mono fun _ ↦ And.left),
    le_of_tendsto_of_tendsto h.limit hg (bdd.mono fun _ ↦ And.right)⟩

/-- "Pointwise": eventually, for every local tensor functional in the sample. -/
def Each (l : Lens ι K) (R : ι → TF Point K → Prop) : Prop :=
  ∀ᶠ i in l.ul, ∀ j, R i ((l.atStep i).p j)

lemma each_tf (l : Lens ι K) : l.Each (fun i p ↦ LocalTF (l.t i) p) :=
  .of_forall fun i ↦ (l.atStep i).tf

lemma each_of {R} (h : ∀ᶠ i in l.ul, ∀ p, LocalTF (l.t i) p → R i p) :
    l.Each R :=
  h.mono fun i g j ↦ g _ ((l.atStep i).tf j)

lemma Good.bdd (h : l.Good F) : l.Each fun i p ↦ (F i).Bdd p :=
  h.ok.mono fun _ ↦ Ensemble.OK.bdd

lemma press_eq (e : l.Each fun i p ↦ (F i).price p = (P i).price p) :
    l.press F = l.press P := by
  unfold press limUnder
  congr 1
  apply Filter.map_congr
  filter_upwards [e] with i eq
  simp only [avg, Ensemble.avg, Factor.cost, eq]

lemma press_congr (e : F =ᶠ[l.ul] G) : l.press F = l.press G := by
  apply press_eq
  filter_upwards [e] with i eq
  rw [eq]
  intro; rfl

lemma Good.of_eq (h : l.Good F) (e : l.Each fun i p ↦ (P i).price p = (F i).price p) :
    l.Good P ∧ l.press P = l.press F := by
  have a := h.ok.mp (e.mono fun _ g s ↦ Ensemble.OK.congr s g)
  refine good_of_tendsto (a.mono fun _ ↦ And.left) ?_
  exact h.limit.congr' (a.mono fun _ p ↦ p.2.symm)

lemma Good.congr (h : l.Good F) (e : F =ᶠ[l.ul] G) : l.Good G :=
  (h.of_eq (e.mono fun _ eq _ ↦ by simp [eq])).1

lemma Good.mono (h : l.Good F) (g : l.Good P)
    (e : l.Each fun i p ↦ (F i).price p ≤ (P i).price p) :
    l.press F ≤ l.press P := by
  refine le_of_tendsto_of_tendsto h.limit g.limit ?_
  filter_upwards [h.ok, g.ok, e] with i f p le
  exact f.mono p le

lemma Good.sandwich (h : l.Good F) (g : l.Good P)
    (lo : l.Each fun i p ↦ (F i).price p ≤ (Q i).price p)
    (hi : l.Each fun i p ↦ (Q i).price p ≤ (P i).price p) :
    l.Good Q := by
  have ok : ∀ᶠ i in l.ul, (l.atStep i).OK (Q i) := by
    filter_upwards [h.ok, g.ok, lo, hi] with i f p lo hi
    exact f.sandwich p lo hi
  refine (good_of_between ok h.limit g.limit ?_).1
  filter_upwards [ok, h.ok, g.ok, lo, hi] with i q f p lo hi
  exact ⟨f.mono q lo, q.mono p hi⟩

lemma Good.transfer (h : l.Good F) {x y : ι → ℝ}
    (hx : Tendsto x l.ul (𝓝 a)) (hy : Tendsto y l.ul (𝓝 b))
    (e : l.Each fun i p ↦ (G i).price p ∈
      Set.Icc ((F i).price p + x i) ((F i).price p + y i)) :
    l.Good G ∧ l.press G - l.press F ∈ Set.Icc a b := by
  have ev := (h.ok.and e).mono fun _ p ↦ p.1.transfer p.2
  have t := good_of_between (ev.mono fun _ ↦ And.left) (hx.add h.limit)
    (hy.add h.limit) (ev.mono fun _ p ↦
      ⟨le_sub_iff_add_le.mp p.2.1, sub_le_iff_le_add.mp p.2.2⟩)
  exact ⟨t.1, le_sub_iff_add_le.mpr t.2.1, sub_le_iff_le_add.mpr t.2.2⟩

lemma Good.range (h : l.Good F) {x y : ι → ℝ}
    (hx : Tendsto x l.ul (𝓝 a)) (hy : Tendsto y l.ul (𝓝 b))
    (e : l.Each fun i p ↦ (F i * G i).price p ∈
      Set.Icc ((F i).price p + x i) ((F i).price p + y i)) :
    l.Range F G a b :=
  let t := h.transfer (G := F*G) hx hy e
  ⟨t.1,t.2.1,t.2.2⟩

lemma inc_mul (l : Lens ι K) (F G H : Reel ι K L) :
    l.inc F (G*H) = l.inc F G + l.inc (F*G) H := by
  simp only [inc, mul_assoc]; ring

@[simp] lemma inc_one (l : Lens ι K) (F : Reel ι K L) : l.inc F 1 = 0 := by simp [inc]

lemma inc_congr {F' G'} (f : F =ᶠ[l.ul] F') (g : G =ᶠ[l.ul] G') :
    l.inc F G = l.inc F' G' :=
  congrArg₂ (· - ·) (press_congr (f.mul g)) (press_congr f)

lemma inc_record {x} {s : L → D} (h : l.Holds F x s) :
    l.inc F (Reel.record x s) = 0 :=
  sub_eq_zero.mpr (press_congr h.mul_record)

lemma Good.one (h : l.Good F) : l.Range F 1 0 0 := ⟨by simpa,by simp,by simp⟩

lemma Range.weaken (h : l.Range F G a b) {a' b'} (ha : a' ≤ a) (hb : b ≤ b') :
    l.Range F G a' b' :=
  ⟨h.good,ha.trans h.lo,h.hi.trans hb⟩

lemma Range.eq (h : l.Range F G a a) : l.inc F G = a := h.hi.antisymm h.lo

lemma Range.congr (h : l.Range F G a b) {F' G'}
    (f : F =ᶠ[l.ul] F') (g : G =ᶠ[l.ul] G') :
    l.Range F' G' a b :=
  ⟨h.good.congr (f.mul g), inc_congr f g ▸ h.lo, inc_congr f g ▸ h.hi⟩

lemma Range.mul (h : l.Range F G a b) {c d} (g : l.Range (F*G) H c d) :
    l.Range F (G*H) (a+c) (b+d) :=
  ⟨by rw [←mul_assoc]; exact g.good,
    by rw [inc_mul]; exact add_le_add h.lo g.lo,
    by rw [inc_mul]; exact add_le_add h.hi g.hi⟩

end Lens

namespace Zoom

def reindex (z : Zoom ι) (u : Ultrafilter κ) (r : κ → ι) (hr : Tendsto r u z.ul) :
    Zoom κ where
  u := u
  t j := z.t (r j)
  grow := z.grow.comp hr

def prodU (z : Zoom ι) (v : Ultrafilter κ) : Ultrafilter (κ × ι) :=
  v.bind fun j ↦ z.u.map (Prod.mk j)

lemma tendsto_prodU (z : Zoom ι) (v : Ultrafilter κ) :
    Tendsto Prod.snd (z.prodU v : Filter (κ × ι)) z.ul := by
  intro s h
  change ∀ᶠ _ in (v : Filter κ), s ∈ z.ul
  exact .of_forall fun _ ↦ h

def product (z : Zoom ι) (v : Ultrafilter κ) : Zoom (κ × ι) :=
  z.reindex _ _ (z.tendsto_prodU v)

lemma eventually_product {z : Zoom ι} {v : Ultrafilter κ} {p : κ × ι → Prop} :
    (∀ᶠ x in (z.product v).ul, p x) ↔
    ∀ᶠ j in (v : Filter κ), ∀ᶠ i in z.ul, p (j,i) :=
  Iff.rfl

end Zoom

namespace Lens

def reindex (l : Lens ι K) (u : Ultrafilter κ) (r : κ → ι) (hr : Tendsto r u l.ul) :
    Lens κ K where
  toZoom := l.toZoom.reindex u r hr
  atStep j := l.atStep (r j)

variable [Finite L] {l : Lens ι K} {a b : ℝ} {u : Ultrafilter κ}

section
variable {r : κ → ι}

@[simp] lemma press_reindex (hr : Tendsto r u l.ul) (F : Reel ι K L) :
    (l.reindex u r hr).press (Reel.reindex r F) = l.press F := by
  have h : map r u = l.ul := (Ultrafilter.coe_inj (f := u.map r)).mpr <|
    Ultrafilter.coe_le_coe.mp hr
  unfold press limUnder
  rw [← h, map_map]
  rfl

@[simp] lemma inc_reindex (hr : Tendsto r u l.ul) (F G : Reel ι K L) :
    (l.reindex u r hr).inc (Reel.reindex r F) (Reel.reindex r G) = l.inc F G := by
  rw [inc, ← map_mul, press_reindex, press_reindex]; rfl

lemma Good.reindex {F : Reel ι K L} (h : l.Good F) (hr : Tendsto r u l.ul) :
    (l.reindex u r hr).Good (Reel.reindex r F) :=
  ⟨hr.eventually h.ok, by rw [press_reindex]; exact h.limit.comp hr⟩

lemma Range.reindex {F G : Reel ι K L} (h : l.Range F G a b) (hr : Tendsto r u l.ul) :
    (l.reindex u r hr).Range (Reel.reindex r F) (Reel.reindex r G) a b :=
  ⟨h.good.reindex hr, by rw [inc_reindex]; exact h.lo, by rw [inc_reindex]; exact h.hi⟩

end

def product (l : Lens ι K) (u : Ultrafilter κ) : Lens (κ × ι) K :=
  l.reindex _ _ (l.tendsto_prodU u)

variable {F G : κ → Reel ι K L}

lemma good_product_of_limit (h : ∀ᶠ j in (u : Filter κ), l.Good (F j))
    (lim : Tendsto (fun j ↦ l.press (F j)) u (𝓝 a)) :
    (l.product u).Good (fun x ↦ F x.1 x.2) ∧
    (l.product u).press (fun x ↦ F x.1 x.2) = a := by
  refine good_of_tendsto ?_ ?_
  · exact Zoom.eventually_product.mpr (h.mono fun _ p ↦ p.ok)
  · rw [tendsto_nhds]
    intro s ho ha
    apply (Zoom.eventually_product (z := l.toZoom)).mpr
    filter_upwards [h, lim.eventually (ho.mem_nhds ha)] with j g m
    exact g.limit.eventually (ho.mem_nhds m)

lemma good_product (h : ∀ᶠ j in (u : Filter κ), l.Good (F j))
    (bdd : ∀ᶠ j in (u : Filter κ), l.press (F j) ∈ Set.Icc a b) :
    (l.product u).Good (fun x ↦ F x.1 x.2) ∧
    Tendsto (fun j ↦ l.press (F j)) u (𝓝 ((l.product u).press (fun x ↦ F x.1 x.2))) := by
  obtain ⟨c, -, lim⟩ := exists_limit bdd
  obtain ⟨g,rfl⟩ := good_product_of_limit h lim
  exact ⟨g,lim⟩

lemma limit_of_product (h : ∀ᶠ j in (u : Filter κ), l.Good (F j))
    (g : (l.product u).Good (fun x ↦ F x.1 x.2)) :
    Tendsto (fun j ↦ l.press (F j)) u (𝓝 ((l.product u).press (fun x ↦ F x.1 x.2))) := by
  apply tendsto_order.2
  constructor
  · intro x hx
    obtain ⟨y,xy,hy⟩ := exists_between hx
    have e := (Zoom.eventually_product (z := l.toZoom) (v := u)).mp
      (g.limit.eventually (le_mem_nhds hy))
    exact (h.and e).mono fun _ p ↦ xy.trans_le (ge_of_tendsto p.1.limit p.2)
  · intro x hx
    obtain ⟨y,hy,yx⟩ := exists_between hx
    have e := (Zoom.eventually_product (z := l.toZoom) (v := u)).mp
      (g.limit.eventually (ge_mem_nhds hy))
    exact (h.and e).mono fun _ p ↦ lt_of_le_of_lt (le_of_tendsto p.1.limit p.2) yx

lemma range_product (h : ∀ᶠ j in (u : Filter κ), l.Good (F j))
    (g : (l.product u).Good (fun x ↦ F x.1 x.2))
    (r : ∀ᶠ j in (u : Filter κ), l.Range (F j) (G j) a b) :
    (l.product u).Range (fun x ↦ F x.1 x.2) (fun x ↦ G x.1 x.2) a b ∧
    Tendsto (fun j ↦ l.inc (F j) (G j)) u
      (𝓝 ((l.product u).inc (fun x ↦ F x.1 x.2) (fun x ↦ G x.1 x.2))) := by
  obtain ⟨c,hc,lim⟩ := exists_limit
    (f := fun j ↦ l.inc (F j) (G j)) (r.mono fun _ p ↦ ⟨p.lo,p.hi⟩)
  have e := lim.add (limit_of_product h g)
  simp only [inc, sub_add_cancel] at e
  obtain ⟨good,eq⟩ := good_product_of_limit (r.mono fun _ p ↦ p.good) e
  have ec : (l.product u).inc (fun x ↦ F x.1 x.2) (fun x ↦ G x.1 x.2) = c :=
    sub_eq_iff_eq_add.mpr eq
  subst c
  exact ⟨⟨good, hc.1, hc.2⟩, lim⟩

end Lens

end BSD.H

end OAI.NumberTheory.BirchSwinnertonDyer
