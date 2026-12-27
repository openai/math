module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.XTide.Etch
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.MixedDetect
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Tactic.Tactic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.WeightBasic

/-! # Laurent division by precision interpolation -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.XTide

open CategoryTheory BSD.Bound Wide BSD.Depth DSeq BSD.P3.Vol

variable {V : Type} [Nontrivial V] {v : V}
variable {C : Type*} [Category* C] [Preadditive C] [CostCat C]

variable {I : Type} {h : V → ℝ} {c : ℝ}
variable {u q r : I → ℝ} {X : I → XTide v C} {D : ∀ i, Playback (X i)}
namespace Round

variable (p : Round h c u D q r)

variable {g : ∀ i, ((X i).L (r i) v).prop ⟶ ((X i).L (q i) v).prop}

def TraceRow (g : ∀ i, ((X i).L (r i) v).prop ⟶ ((X i).L (q i) v).prop)
    (y : I → ℤ) : Prop :=
  Read.Fits (weightSys C) u (fun i => y i) (fun i => budget c (r i))
    (fun i => ((D i).table (r i)).book h)
    (fun i => p.printAt i (y i)) (fun i => (g i).mat (y i))

/-- A propagator matching the specified window classes. -/
structure Trace (g : ∀ i, ((X i).L (r i) v).prop ⟶ ((X i).L (q i) v).prop) : Prop where
  price : PWt u (fun i => label c (r i)) 0 (fun i => (g i).mat)
  row {J : Type} {w : J → ℝ} (e : J → I) (me : Poly w fun j => u (e j))
    {y : J → ℤ} (my : Moderate w fun j => y j) :
    (p.test e me).TraceRow (fun j => g (e j)) y

lemma trace : ∃ g, p.Trace g := by
  let L i := (X i).L (q i) v
  let e : (Σ i, (L i).ι) → I := Sigma.fst
  let y : (Σ i, (L i).ι) → ℤ := fun a => a.2
  let w a := |u (e a)| + ell (y a)
  have me : Poly w fun a => u (e a) := by unfold w; growth_bound
  have my : Moderate w fun a => y a := by unfold w; growth_bound
  have P := p.test e me
  have rich := P.good.rich P.mr
  obtain ⟨f,fit⟩ := rich.fit (budget_rate P.mr my c) (P.gradated my)
  let F i : Mat ((X i).L (r i) v) (L i) := Mat.of fun j => f ⟨i,j⟩
  have m : PWt u (fun i => label c (r i)) 0 F := by
    apply pwt_rows (p.good.rich p.mr).format (p.good.rich p.mq).format (regular p.mr c)
    simp only [label,Label.s_single,Label.single_K,neg_zero,Real.exp_zero,one_mul]
    exact fit.rowWt rich
  refine ⟨fun i => ⟨F i, _, (), m.pbound i⟩, m, ?_⟩
  intro J z a ma b mb K x d md
  exact fit (fun i => ⟨a (d i), b (d i)⟩) (md.trans ((ma.abs.add mb.ell).comp d))

namespace Trace

variable {p}

lemma test (hg : p.Trace g) {J : Type} {w : J → ℝ} (a : J → I) (ma : Poly w fun j => u (a j)) :
    (p.test a ma).Trace (fun j => g (a j)) where
  price := (hg.price.reindex a).mono ma
  row _ me _ my := hg.row _ (me.trans (ma.comp _)) my

variable (hg : p.Trace g) {s : ∀ i, Span (X i) (q i) (r i)} (ms : Span.Small h u s)
    {n : I → ℕ} (mn : Moderate u fun i => n i)
    (width : ∀ i, (n i : ℝ) ≤ (s i).length)

include hg ms mn width

private lemma single {y : I → ℤ} (my : Moderate u fun i => y i) :
    Accord u (fun i => fee c (r i) (n i))
      (fun i => ((p.m i).openAt v (s i).lo ≫ g i) (y i) ())
      (fun i => p.etch i (s i) (y i)) := by
  let k i := y i + (n i : ℤ) + 1
  let a (i) : Page (.one (r i)) (X i) := ⟨(),(s i).a,(s i).lo,trivial⟩
  have ma : Poly u (fun i => (a i).ht h) := Page.ht_poly.mpr ⟨p.mr,ms.a⟩
  have mk : Moderate u (fun i => k i) := by
    simp only [k, Int.cast_add, Int.cast_one, Int.cast_natCast]
    exact (my.add mn).add (.const ..)
  have fit : p.TraceRow g y := hg.row id (.refl _) my
  have rich := p.good.rich p.mr
  have exp := p.good.expand p.mr ms.a (fun i => (s i).lo)
  obtain ⟨l,ml,through⟩ := exp.proper.fwd (.const _ (0:ℤ))
  have h₁ : Accord u (scale c r y k)
      (fun i => ((p.m i).openAt v (s i).lo ≫ g i) (y i) ())
      (fun i => p.printAt i (y i) (k i) (a i)) := by
    refine Read.Fits.error fit rich (budget_rate p.mr my c)
      id (.refl _) k mk _ _ exp.colWt ml
      (fun i j hj => (through i).eq_zero le_rfl hj)
      (fun i => ((p.m i).openAt v (s i).lo).hasSum (g i) _ ()) ?_
    intro t mt e me th
    refine (p.gradated my id (.refl _) k mk k mk (fun _ => le_rfl)
        t a mt ma e (fun _ => 𝟙 _) me WSys.Good.id
        (fun i j hj => (th i j hj).trans (Category.id_comp _).symm)).congr fun i =>
        congrArg (_ - ·) (Category.id_comp _)
  have wk i : gap (y i) (k i) = n i := by
    simp [gap,k]
    ring_nf; simp
  have h₂ := p.compare my (n := k) (p.window my mk a ms.a) ms
    (fun _ => (Span.shoot_length ..).ge)
    (fun i => (wk i).le.trans (width i)) (fun _ => le_rfl)
  simp only [Data.inc_refl,Category.id_comp] at h₂
  refine (h₁.trans h₂).weight.of_le fun i => ?_
  simp only [scale, fee, k, Int.cast_add, Int.cast_one, Int.cast_natCast, Read.decay]
  apply div_le_div_of_nonneg_right _ (budget_pos ..).le
  linarith [le_max_left ((y i : ℝ) + n i + 1 - y i) 0]

/-- At precision `n/L` our reconstructed arrow replays section division
on Laurent expansions. Here the `Span` specifies exactly how we enlarge
the pole-vector (at least `n` at infinity). -/
lemma replay :
    Approximates u (fun i => fee c (r i) (n i))
      (fun i => (p.m i).openAt v (s i).lo ≫ g i)
      (fun i => p.mark i v (s i)) := by
  refine Costing.of_entries (((p.openAt p.mr v ms.a (fun i => (s i).lo)).post
    ⟨_, hg.price⟩).sub (p.markPrice ms v)) (p.fee_moderate mn) ?_
  let e : MEntry (fun i => core (((X i).X (r i)).E (s i).a)) (fun i => (X i).L (q i) v) → I :=
    Entry.i
  exact (hg.test e (Entry.poly u)).single (s := fun i => s (e i))
    ⟨(ms.a.comp _).mono (Entry.poly _), (ms.b.comp _).mono (Entry.poly _)⟩
    ((mn.comp _).mono (Entry.poly _)) (fun _ => width _)
    (y := Entry.dy) (Entry.moderate_y _)

omit hg ms mn width

private lemma product {X Y Z : I → DSeq C}
    {f : ∀ i, (X i).prop ⟶ (Y i).prop}
    {g : ∀ i, (Y i).prop ⟶ (Z i).prop}
    (mf : PWt u (fun i => label c (r i)) 0 (fun i => (f i).mat))
    (mg : PWt u (fun i => label c (r i)) 0 (fun i => (g i).mat)) :
    PWt u (fun i => label c (r i)) 0 (fun i => (f i ≫ g i).mat) :=
  ((mf.comp mg).weaken mf.regular (by intro i; simp [Label.le_iff,label])).of_le
    (fun _ => (add_zero _).le)

include hg mn

variable {a : I → Pole V}

private lemma right_window (ma : SmallPole h u a) (ha : High X r a) :
    Approximates u (fun i => fee c (r i) (n i))
      (fun i => (p.m i).openAt v (ha i) ≫ g i ≫ p.step i)
      (fun i => (p.m i).openAt v (ha i)) := by
  have ms := p.castOut ma ha mn
  simp only [← Category.assoc]
  exact ((hg.replay ms mn (fun i => (X i).rise_v ..)).post ⟨_, p.stepPrice⟩).trans
    (p.mark_step ms (fun i => (X i).rise_v ..) v)

private lemma left_window (ma : SmallPole h u a) (ha : High X q a) :
    Approximates u (fun i => fee c (r i) (n i))
      (fun i => (p.m i).openAt v (ha i) ≫ p.step i ≫ g i)
      (fun i => (p.m i).openAt v (ha i)) := by
  obtain ⟨b,mb,hr,l,w⟩ := p.enlarge ma ha
  have hq : High X q b := fun i => (ha i).mono (l i)
  have ms := p.castOut mb hr mn
  refine (((hg.replay ms mn (fun i => (X i).rise_v ..)).pre (p.push mb hq hr)).pre w).cost.congr
    fun i => ?_
  beta_reduce
  rw [← Category.assoc ((p.pin i).push ..), ← Full.open_step, Category.assoc _ _ (g i),
    ← Category.assoc, Full.incl_open, mark,
    ← Category.assoc ((p.pin i).push ..),
    (p.pin i).push_pull (p.e i) (Span.castOut _ _ _ (hr i) (n i)) (hq i), Full.incl_open, Full.incl_open]

omit mn

lemma left : ∀ i, p.step i ≫ g i = 𝟙 _ :=
  p.recall p.mq (product p.stepPrice hg.price)
    (fun _ me _ mn => (hg.test _ me).left_window mn)

lemma right : ∀ i, g i ≫ p.step i = 𝟙 _ :=
  p.recall p.mr (product hg.price p.stepPrice)
    (fun _ me _ mn => (hg.test _ me).right_window mn)

end Trace
end Round
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.XTide
