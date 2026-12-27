module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.PF.Stock
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Roof
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Price.ArchPrice
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Box.Table
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.ProductCost
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Thin

/-!
# Pricing a stock

Endpoints are slim, and the ceiling has at most exponentially
large volume. We do not control pole sizes at the ceiling or
the fineness of the subdivision used there.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory
namespace BSD.P5

open P3.Vol P2 P4 Box _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Real Tablet

variable {R : Realization} {K : Type} [Fintype K]

variable {I : Type} {t : I → ℝ}

lemma cheap_soft {P : Probe} [P.Saturated]
    {X Y : I → Lat P} {f : ∀ i, X i ⟶ Y i} {r : I → ℝ}
    (nn : ∀ i, 0 ≤ r i) (a b : ℝ) (hb : 0 ≤ b)
    (h : ∀ i s, ocost (f i).arch (a*s) ≤ ENNReal.ofReal (r i * (b*soft s))) :
    Cheap t (fun i => tag (r i) (f i)) := by
  refine Affordable.tag_iff.mpr ?_
  intro M
  obtain ⟨c,l⟩ := allocation (.const t b) M
  refine ⟨_,((lin_pace t).const_mul c).const_mul a, fun i => ?_⟩
  rw [abs_of_nonneg (nn i),price_lat]
  refine ⟨mul_nonneg (nn i) (exp_pos _).le, (h _ _).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left ?_ hb).trans (l i)) (nn i)))⟩
  rw [neg_mul]; exact (log_le_sub_one_of_pos (by positivity)).trans (by simp)

lemma batch_cost {D : I → R.Rect}
    {J : I → Type} [∀ i, Fintype (J i)]
    {E : ∀ i, J i → R.Rect}
    {p : ∀ i k, R.V (D i) ⟶ R.V (E i k)}
    {l : ∀ i k, R.V (E i k) ⟶ R.V (D i)}
    (g : ∀ i, Grid (D i) (E i) (p i) (l i))
    {f : ∀ i k, R.V (E i k) ⟶ R.V (E i k)}
    (h : SubQ (fun z : Sigma J => t z.1)
      (fun z => tag (E z.1 z.2).volume (f z.1 z.2))) :
    SubQ t (fun i => tag (D i).volume (∑ k, p i k ≫ f i k ≫ l i k)) := by
  have n i := (D i).volume_nonneg
  have r : Cheap t (fun i => tag (D i).volume (Lat.liftPi (p i))) :=
    cheap_soft n 1 1 zero_le_one fun i s => by simpa using (g i).read s
  have w : Cheap t (fun i => tag (D i).volume (Lat.descPi (l i))) :=
    cheap_soft n 2 2 (by norm_num) fun i => (g i).write
  have m : SubQ t (fun i => tag (D i).volume (Lat.mapPi (f i))) := by
    refine Affordable.tag_mono (h.gather ?_) ?_
    · intro i s b c nn
      rw [price_lat,Lat.mapPi_arch,Ban.ocost_mapPi,
        ENNReal.ofReal_sum_of_nonneg (fun k _ => nn k)]
      exact ⟨Finset.sum_nonneg fun _ _ => nn _, Finset.sum_le_sum fun k _ =>
        ((price_lat ..).mp (c k)).2⟩
    intro i
    simp [abs_of_nonneg (volume_nonneg _),(g i).vol]
  refine (r.subQ.comp (m.comp w.subQ)).congr fun i => ?_
  change Lat.liftPi _ ≫ Lat.mapPi _ ≫ Lat.descPi _ = _
  simp [Lat.descPi_eq_sum,Preadditive.comp_sum]

namespace PF

lemma widen {D : R.Rect} (j : K ↪ ℝ) {p : K → Pole}
    (l : ∀ k, D (j k) ≤ p k)
    (w : ∀ k, (p k).width ≤ 2 * (D (j k)).width) :
    ∃ E ≥ D, E.volume ≤ D.volume * 2^(Fintype.card K) ∧ ∀ k, E (j k) = p k := by
  classical
  suffices ∀ s : Finset K, ∃ E ≥ D, E.volume ≤ D.volume * 2^s.card ∧
      ∀ k, E (j k) = if k ∈ s then p k else D (j k) from by simpa using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨D,le_rfl,by simp,by simp⟩
  | @insert k s m ih =>
    obtain ⟨E,e,v,u⟩ := ih
    have b : E (j k) = D (j k) := by simp [u,m]
    refine ⟨E.update (j k) (p k),e.trans (le_update_self.mpr (b.symm ▸ l k)), ?_,?_⟩
    · rw [Finset.card_insert_of_notMem m,pow_succ, ← mul_assoc]
      refine le_trans ?_ (mul_le_mul_of_nonneg_right v (by norm_num))
      rw [volume_update,volume_one_axis E E (j k) (fun _ _ => rfl),
        b,mul_comm _ (2:ℝ), ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (volume_nonneg _)
      rw [ratio,ratio, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right (max_le ((w k).trans
        (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)))
        (mul_nonneg (by norm_num) (le_max_right _ _))) (ref_pos _).le
    intro h
    by_cases a : h = k
    · simp [a]
    simp [j.injective.ne a,u,a]

variable {C : Context}

lemma Bar.Units.packed {D E : C.R.Rect} {b : Bar} {j}
    (h : b.Units D j) (w : E j = (b.top D j) j) :
    Packed C.R.VDiagram (Box.physical E) {realAxis j} 2 (E:=D.physical) (F:=D.physical)
      (h.op C.native) := by
  have a := h.one.onAxes realAxis
  have c := h.two.onAxes realAxis
  have x : (b.top D j).physical (realAxis j) = E.physical (realAxis j) := by
    simpa [Box.physical] using w.symm
  exact (((Packed.inc _ c.left).comp ((Packed.proj _ a (Set.mem_singleton _) x).comp
    (Packed.inc _ a.left))).comp (Packed.proj _ c (Set.mem_singleton _) x))

namespace Stock

variable {v : Panel ℝ K} {D : C.R.Rect} (T : Stock v D)

lemma packed (u : T.mesh.α) (inj : Function.Injective v.j) :
    ∃ E ≥ (T.region u).physical,
      E.volume ≤ (T.region u).physical.volume * 2^(Fintype.card K) ∧
      Packed C.R.VDiagram E (Set.range (realAxis ∘ v.j)) 2
        (E := (T.region u).physical) (F := (T.region u).physical) (T.round C.native u) := by
  let j : K ↪ ℝ := ⟨v.j,inj⟩
  have h k := T.sized u k
  obtain ⟨E,e,w,a⟩ := widen j (fun k => (h k).two.left (j k)) (fun k => by
    erw [((T.bar u k).rise _ (j k)).on_axis,Pole.width_add,two_mul]
    exact add_le_add le_rfl (h k).pad)
  refine ⟨_,Box.physical_mono e,?_,?_⟩
  · simpa [Box.physical] using w
  exact Packed.prod C.R.VDiagram (j.trans realAxis) (f:=T.leaf C.native u)
    (fun k => Bar.Units.packed (h k) (a k))

omit [Fintype K] in
lemma grid :
    Grid T.ceiling.physical (fun u => (T.region u).physical)
      (fun u => (T.region_slice u).split.proj C.native)
      (fun u => inc C.native (T.region_slice u).toRise.le) where
  piece u := ⟨_,_,(T.region_slice u).split.onAxes realAxis,rfl,rfl⟩
  apart _ _ := T.mesh.orth rfl C.native
  sum := T.mesh.recovery rfl C.native
  vol := by
    simp only [Box.physical,volume_onAxes]; exact T.mesh.volumes rfl

variable {J : I → Type} [∀ i, Fintype (J i)]
    {v : ∀ i, Panel ℝ (J i)} {D : I → C.R.Rect} (T : ∀ i, Stock (v i) (D i))

lemma region_cost
    (sz : Lin t (fun i => Fintype.card (J i)))
    (inj : ∀ i, Function.Injective (v i).j)
    (u : ∀ i, (T i).mesh.α) :
    SubQ t (fun i => tag ((T i).region (u i)).physical.volume
      ((T i).round C.native (u i))) := by
  choose E e w p using fun i => (T i).packed (u i) (inj i)
  refine (subQ_packed (fun i => ⟨_,realAxis.injective.comp (inj i)⟩) sz e e p).retag
    (Slim.pow sz 2) (fun i => ?_)
  simpa [abs_of_nonneg (volume_nonneg _)] using w i

lemma path_cost
    (sz : Lin t (fun i => Fintype.card (J i)))
    (inj : ∀ i, Function.Injective (v i).j)
    (vol : ExpLin t (fun i => (T i).ceiling.volume))
    (dn : ExpLin t (fun i => (D i).volume)) :
    SubQ t (fun i => (T i).path C.native) := by
  have a : SubQ t (fun i => inc C.native (T i).slice.toRise.le) :=
    .of_price (.const _ _ 0) fun i => inc_price (Box.physical_mono (T i).slice.toRise.le)
  have b : Cheap t (fun i => tag (D i).physical.volume ((T i).slice.split.proj C.native)) := by
    refine cheap_soft (fun _ => volume_nonneg _) 1 1 zero_le_one (fun i s => ?_)
    rw [one_mul,one_mul]
    exact C.R.proj_cost ((T i).slice.split.onAxes realAxis) _
  have aa := region_cost (fun p : Σ i, (T i).mesh.α => T p.1) (sz.comp Sigma.fst)
    (fun _ => inj _) (fun p => p.2)
  have bb := batch_cost (t:=t) (fun i => (T i).grid)
    (f:=fun i => (T i).round C.native) aa
  have c : SubQ t (fun i => (T i).batch C.native) :=
    bb.untag (by simpa [Box.physical] using vol)
  exact a.comp (c.comp (b.subQ.untag (by simpa [Box.physical] using dn)))

end Stock
end PF

end BSD.P5

namespace BSD.P4.Context
open P2 P5 P3.Vol Box

variable {C : Context} {I : Type} {t : I → ℝ} {D E : I → C.R.Rect}

lemma sim_subQ
    (l : Slim t D) (r : Slim t E)
    {f : ∀ i, C.specs.obj (D i) ⟶ C.specs.obj (E i)}
    {g : ∀ i, C.native.obj (D i) ⟶ C.native.obj (E i)}
    (s : ∀ i, C.Sim (f i) (g i)) (h : SubQ t g) :
    SubQ t f := by
  let K i := (E i).physical.Index × (D i).physical.Index
  let U := Sigma K
  have a := (l.physical.comp (Sigma.fst (β:=K))).row_subQ (fun p => p.2.2)
  have b := (r.physical.comp (Sigma.fst (β:=K))).col_subQ (fun p => p.2.1)
  refine Ban.affordable_evalRaw (ρ:=C.R.W.actArchA) (F:=f) l.specs r.specs ?_
  have y := a.comp ((h.reindex Sigma.fst).comp b)
  change SubQ (fun p : U => t p.1) (fun p => C.R.rep.emb ((f p.1).matrix p.2.1 p.2.2))
  exact y.congr (fun p => ((s p.1).hits ..).symm)

public lemma subQ_specs_inc (l : Slim t D) (r : Slim t E)
    (j : ∀ i, D i ≤ E i) :
    SubQ t (fun i => inc C.specs (j i)) :=
  sim_subQ l r (fun _ => .inc _ _)
    (.of_price (.const _ _ 0) fun i => inc_price (Box.physical_mono (j i)))

public lemma split_specs_inc (l : Slim t D) (r : Slim t E)
    (j : ∀ i, D i ≤ E i) :
    ∃ f, SubQ t f ∧ ∀ i, inc C.specs (j i) ≫ f i = 𝟙 _ := by
  have k i := Box.physical_mono (j i)
  refine ⟨fun i => back C.R.rectW (k i), ?_, fun i => inc_back C.R.rectW (k i)⟩
  let p i := ∀ j, (0 : ℝ) ≤ mass ((D i).physical j)
  refine .cases p ?_ (Affordable.zero.congr (fun i => by symm; exact dite_eq_right i.property))
  let v (i : Subtype p) := (hasReturn (k i) i.property).some
  exact (sim_subQ (r.comp Subtype.val) (l.comp Subtype.val)
    (fun i => ⟨C.R.rep.hits_eval (v i).valid⟩)
    ((l.physical.comp Subtype.val).return_subQ (r.physical.comp Subtype.val) (fun _ => k _) v)).congr
      (fun i => by symm; exact dite_eq_left i.property)

end BSD.P4.Context

namespace BSD.P5.PF.Stock
open P2 P4 _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

variable {C : Context} {I : Type} {t : I → ℝ}
variable {J : I → Type} [∀ i, Fintype (J i)]
    {v : ∀ i, Panel ℝ (J i)} {D : I → C.R.Rect}

/-- At slim endpoints we can work in the raw scalar gauge. -/
public lemma subQ_path (T : ∀ i, Stock (v i) (D i))
    (sz : Lin t (fun i => Fintype.card (J i)))
    (inj : ∀ i, Function.Injective (v i).j)
    (vol : ExpLin t (fun i => (T i).ceiling.volume))
    (slim : Box.Slim t D) :
    SubQ t (fun i => (T i).path C.specs) :=
  Context.sim_subQ slim slim (fun i => (T i).sim)
    (path_cost T sz inj vol slim.volume)

end BSD.P5.PF.Stock

end OAI.NumberTheory.BirchSwinnertonDyer
