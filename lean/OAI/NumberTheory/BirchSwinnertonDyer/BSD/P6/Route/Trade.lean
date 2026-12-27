module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Route.Tile
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Model
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Route.QMat.Canvas
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.MomentBasic

/-!
# Finite global transition formulas and restriction
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Route

open CategoryTheory BSD.Bound BSD.P3.Vol

variable {C : Type*} [Category C] [Preadditive C] [Linear ℝ C] [CostCat C] [CostLinear ℝ C]
variable {W : C}

open Log

variable {I J : Type*} {b : PMBase W I} {c : PMBase W J} {r : J → I}


section
variable {K : Type} [Fintype K] [DecidableEq K]

@[instance_reducible] def QShape.sigma (F : K → QShape b) : QShape b where
  sh i := Shape.sigma (fun k => (F k).sh i)
  size := by
    apply mSize_iff.mpr
    change Moderate _ (fun i => ↑(Fintype.card (Σ k, (F k).sh i)))
    simp only [Fintype.card_sigma,Nat.cast_sum]
    generalize (Finset.univ : Finset K) = s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact .const _ _
    | @insert k s hk ih =>
      simp only [Finset.sum_insert hk]
      exact (mSize_iff.mp (F k).size).add ih

namespace QMat
variable (F : K → QShape b) (p : Reindex b.ctrl r c.ctrl)

def inj (k : K) : QMat (F k) (.sigma F) :=
  push (fun _ x => ⟨k,x⟩)

def proj (k : K) : QMat (.sigma F) (F k) :=
  select (fun _ x => ⟨k,x⟩)

lemma pull_inj (k) :
    (inj F k).pull p = inj (fun k => (F k).pull p) k := rfl

lemma pull_proj (k) :
    (proj F k).pull p = proj (fun k => (F k).pull p) k := rfl

end QMat
end

lemma QMat.pull_sum (p : Reindex b.ctrl r c.ctrl)
    {X Y : QShape b} {K : Type*} (s : Finset K) (f : K → QMat X Y) :
    (∑ k ∈ s, f k).pull p = ∑ k ∈ s, (f k).pull p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k s hk ih => rw [Finset.sum_insert hk,pull_add,ih,Finset.sum_insert hk]

/-- Term shapes on the three triples. -/
structure Hull (b : PMBase W I) where
  pos : Fresh → ℤ → QShape b
  L : Tri → ℤ → QShape b

namespace Hull

variable (Z : Hull b)

abbrev B (i) := Z.pos (.b i)
abbrev A (i) := Z.pos (.c i)

abbrev tile (i n) := Z.B i n * Z.L i n

abbrev pane (m : ℤ) (x : Grade (Vertex m)) := Z.tile x.1 x.2

abbrev deck (m : ℤ) := QShape.sigma (Z.pane m)

@[instance_reducible] def pull (p : Reindex b.ctrl r c.ctrl) : Hull c where
  pos q n := (Z.pos q n).pull p
  L i n := (Z.L i n).pull p

end Hull

/-- Auxiliary matrices in blocks. -/
@[ext] structure Trade (Z : Hull b) where
  post (q r n) : QMat (Z.pos q n) (Z.pos r n)
  η (i n) : QMat (Z.L i n) (Z.B i n)
  e (i n) : QMat (Z.A i n) (Z.L i n)

namespace Trade

variable {Z : Hull b} (T : Trade Z)

abbrev over (i j n) : QMat (Z.B i n) (Z.B j n) := T.post _ _ _
abbrev direct (i j n) : QMat (Z.B j n) (Z.A i n) := T.post _ _ _

def under (i j n) : QMat (Z.L j n) (Z.L i n) :=
  T.e i n * T.direct i j n * T.η j n

def cross (i j n) : QMat (Z.tile i n) (Z.tile j n) :=
  (T.over i j n).tensor (T.under i j n).t

def step (i a n) : QMat (Z.tile i n) (Z.tile (dest i a) n) :=
  match a with
  | .first => T.cross i _ n
  | .last => T.cross i _ n
  | .both => T.cross (earlier i) (later i) n * T.cross i (earlier i) n

abbrev block (m a i) (x : Vertex m) : QMat (Z.pane m (i,x)) (Z.pane m (dest i a,x)) :=
  T.step i a x

def span (m : ℤ) (a : Lane) : QMat (Z.deck m) (Z.deck m) :=
  ∑ i, ∑ x, QMat.inj (Z.pane m) (dest i a,x) * (T.block m a i x * QMat.proj (Z.pane m) (i,x))

def sail (m) : QMat (Z.deck m) (Z.deck m) :=
  T.span m .first + T.span m .last - T.span m .both

def column (m) : QMat 1 (Z.deck m) :=
  ∑ a : Vertex m, QMat.inj (Z.pane m) (0,a) * (T.η 0 a).column

variable (p : Reindex b.ctrl r c.ctrl)

def pull : Trade (Z.pull p) where
  post q s n := (T.post q s n).pull p
  η i n := (T.η i n).pull p
  e i n := (T.e i n).pull p

lemma pull_under (i a n) : (T.under i a n).pull p = (T.pull p).under i a n := by
  rw [under,QMat.pull_mul,QMat.pull_mul]; rfl

lemma pull_cross (i a n) : (T.cross i a n).pull p = (T.pull p).cross i a n := by
  rw [cross,QMat.pull_tensor,QMat.pull_t,pull_under]; rfl

lemma pull_step (i a n) : (T.step i a n).pull p = (T.pull p).step i a n := by
  cases a <;> simp only [step,QMat.pull_mul,pull_cross]

lemma pull_block (m a i x) : (T.block m a i x).pull p = (T.pull p).block m a i x :=
  T.pull_step p _ _ _

lemma pull_span (m a) : (T.span m a).pull p = (T.pull p).span m a := by
  simp only [span,QMat.pull_sum,QMat.pull_mul,pull_block]
  rfl

lemma pull_sail (m) : (T.sail m).pull p = (T.pull p).sail m := by
  rw [sail,QMat.pull_sub,QMat.pull_add,pull_span,pull_span,pull_span]; rfl

lemma pull_column (m) : (T.column m).pull p = (T.pull p).column m := by
  simp only [column,QMat.pull_sum,QMat.pull_mul,QMat.pull_column]
  rfl

end Trade

namespace Harbor
variable {D : Local W} {k : ℤ} (H : Harbor D k)

@[instance_reducible] def hull : Hull (point W) where
  pos q n := cut W ((H.pos (.made q)).l n)
  L i n := cut W (H.L i n).list

def trade : Trade H.hull where
  post q r n := (H.T (.made q) (.made r) n).fin
  η i n := ((H.t i).η n).fin
  e i n := ((H.t i).e n).fin

lemma trade_cross (i j n) :
    H.trade.cross i j n = (H.over i j n).fin.tensor (H.under i j n).fin.t := rfl

lemma trade_step (i a n) :
    H.trade.step i a n = (H.upper i a n).fin.tensor (H.base i a n).fin.t := by
  cases a
  · rfl
  · rfl
  · have hc := mixedZone (ne_earlier i) (ne_later i) (earlier_lt_later i).ne
    have h := ((H.works_over i (earlier i)).support n).fin.comm
      (H.keeps_under (earlier i) (later i) n).fin.t
      (fun _ hx _ hy => D.comm hc.symm (D.rel_le _ _ hx) (D.rel_le _ _ hy))
    rw [Trade.step, trade_cross, trade_cross, h.tensor_mul, base, Cargo.rev_fin,
      QMat.rev, QMat.t_t]
    rfl

end Harbor

/-! The reporting relation for Spot pairs at a point. -/
variable {X Y Z U : RList}

/-- Untilt before compressing. -/
def exposeAt (s : Spot X) (t : Spot Y) (f : RM W X Y) :
    PMMF W t.sh s.sh :=
  fun n i j => Real.exp (-t.lvl (t.ι n i) - -s.lvl (s.ι n j)) • f (t.ι n i) (s.ι n j)

/-- Given finite matrix agrees with the actual matrix
in soft precision on Spot prefixes. -/
def Reports (s : Spot X) (t : Spot Y) (f : RM W X Y)
    (M : QMat (spotShape W s) (spotShape W t)) : Prop :=
  M.Represents (exposeAt s t f)

abbrev Port.spot (P : Port) : Spot P.list :=
  Spot.slope _ P.slope

lemma Cargo.reports {P Q : Port} (f : Cargo W P Q) :
    Reports P.spot Q.spot f.actual f.fin :=
  f.repr

namespace Reports
variable {s : Spot X} {t : Spot Y} {v : Spot Z} {w : Spot U}
  {f g : RM W X Y} {M N : QMat (spotShape W s) (spotShape W t)}

lemma rep (h : Reports s t f M) : M.Represents (exposeAt s t f) := h

lemma zero : Reports s t (0 : RM W X Y) 0 := by
  refine QMat.Represents.zero.congr ?_
  funext n i j
  rw [exposeAt, RM.zero_apply, smul_zero]
  rfl

lemma add (hf : Reports s t f M) (hg : Reports s t g N) :
    Reports s t (f+g) (M+N) := by
  refine (hf.rep.add hg.rep).congr ?_
  funext n i j
  rw [exposeAt.eq_def _ _ (f+g), RM.add_apply, smul_add]
  rfl

lemma sum {f : I → RM W X Y} {M : I → QMat (spotShape W s) (spotShape W t)}
    [Fintype I] (h : ∀ i, Reports s t (f i) (M i)) :
    Reports s t (∑ i, f i) (∑ i, M i) := by
  classical
  generalize (Finset.univ : Finset I) = z
  induction z using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact .zero
  | @insert i z hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (h i).add ih

lemma flip (hf : Reports s t f M) : Reports t.flip s.flip f.t M.t := by
  refine hf.rep.t.congr ?_
  funext n i j
  change exposeAt s t f n j i = _
  rw [exposeAt,exposeAt,RM.t_apply]
  simp [sub_eq_add_neg,add_comm]

lemma pair {g : RM W Z U} {N : QMat (spotShape W v) (spotShape W w)}
    (hf : Reports s t f M) (hg : Reports v w g N) :
    Reports (s.prod v) (t.prod w) (f.pair g) (M.tensor N) := by
  refine (hf.rep.tensor hg.rep).congr ?_
  funext n i j
  change exposeAt s t f n i.1 j.1 * exposeAt v w g n i.2 j.2 = _
  rw [exposeAt,exposeAt,exposeAt,smul_mul_smul_comm,←Real.exp_add,
    Spot.ι_prod,Spot.ι_prod,Spot.lvl_prod,Spot.lvl_prod,RM.pair_apply]
  ring_nf

lemma cup (hf : Reports s t f M) (hr : f.Rapid) :
    Reports Spot.unit (t.prod s.flip) (f.cup hr) M.column := by
  refine hf.rep.column.congr ?_
  funext n i j
  rw [exposeAt,exposeAt,RM.cup_apply]
  simp [sub_eq_add_neg,add_comm]

section
open Portico

variable {K : Type} [Fintype K] [DecidableEq K] {L : K → RList}
  (S : ∀ k, Spot (L k)) (k : K)

lemma inj {f : RM W X (L k)} {M : QMat (spotShape W s) (spotShape W (S k))}
    (hf : Reports s (S k) f M) :
    Reports s (Spot.sigma S) (Portico.inj W L k * f)
      (QMat.inj (fun i => spotShape W (S i)) k * M) := by
  refine ((QMat.Represents.push _).mul hf.rep).congr ?_
  funext n i j
  obtain ⟨l,x⟩ := i
  rw [exposeAt.eq_def _ _ (Portico.inj W L k * f),Spot.ι_sigma,Spot.lvl_sigma,
    ← proj_apply, MF.mul_apply,Matrix.mul_apply]
  by_cases h : l = k
  · subst l
    rw [proj_same,Finset.sum_eq_single x]
    · rw [MF.insert_apply,_root_.ite_eq_left rfl,one_mul]; rfl
    · intro y _ hy
      rw [MF.insert_apply,_root_.ite_eq_right,zero_mul]
      exact fun e => hy (eq_of_heq (Sigma.mk.inj e).2)
    · simp
  · rw [proj_ne h,RM.zero_apply,smul_zero]
    refine Finset.sum_eq_zero fun y _ => ?_
    rw [MF.insert_apply,_root_.ite_eq_right,zero_mul]
    exact fun e => h (congrArg Sigma.fst e.symm)

lemma proj {f : RM W (L k) Y} {M : QMat (spotShape W (S k)) (spotShape W t)}
    (hf : Reports (S k) t f M) :
    Reports (Spot.sigma S) t (f * Portico.proj W L k)
      (M * QMat.proj (fun i => spotShape W (S i)) k) := by
  refine (hf.rep.mul (QMat.Represents.select _)).congr ?_
  funext n i j
  obtain ⟨l,x⟩ := j
  rw [exposeAt.eq_def _ _ (f * Portico.proj W L k),Spot.ι_sigma,Spot.lvl_sigma,
    ← mul_inj_apply,RM.mul_assoc, MF.mul_apply,Matrix.mul_apply]
  by_cases h : k = l
  · subst l
    rw [proj_inj,RM.mul_one,Finset.sum_eq_single x]
    · rw [MF.select_apply,_root_.ite_eq_left rfl,mul_one]; rfl
    · intro y _ hy
      rw [MF.select_apply,_root_.ite_eq_right,mul_zero]
      exact fun e => hy (eq_of_heq (Sigma.mk.inj e).2)
    · simp
  · rw [proj_inj_ne _ _ h,RM.mul_zero,RM.zero_apply,smul_zero]
    refine Finset.sum_eq_zero fun y _ => ?_
    rw [MF.select_apply,_root_.ite_eq_right,mul_zero]
    exact fun e => h (congrArg Sigma.fst e)

end

lemma sub (hf : Reports s t f M) (hg : Reports s t g N) :
    Reports s t (f-g) (M-N) := by
  refine (hf.rep.sub hg.rep).congr ?_
  funext n i j
  rw [exposeAt.eq_def _ _ (f-g), RM.sub_apply, smul_sub]
  rfl

end Reports

/-- Corner-compress the selected model representative. -/
def berthClip {l m : I → Shape} (p : I → End W) (P : PMMF W m l) : PMMF W m l :=
  fun i x y => sconst (p i) * P i x y * sconst (p i)

theorem Reports.agree {s : Spot X} {t : Spot Y}
    {f : RM W X Y} {M : QMat (spotShape W s) (spotShape W t)}
    (hf : Reports s t f M)
    {P : PMMF W t.sh s.sh} (hp : M.Represents P)
    {A : Subalgebra ℝ (End W)} {v : Veil W} (ha : v.Ready A) (hs : f.Supported A) :
    ModelAgrees s t (berthClip (fun _ => v.p) P) (v.hide f) := by
  let K := Σ n, t.sh n × s.sh n
  have h : Decays (fun i : K => ell i.1) 0 (fun i => i.1)
      (fun i => ModelError s t P f i.1 i.2.1 i.2.2) := by
    have ha := small_entries (hp.rel hf.rep) (fun i : K => i.1)
      (fun i => i.2.1) (fun i => i.2.2)
    let l (i : K) := t.lvl (t.ι i.1 i.2.1) - s.lvl (s.ι i.1 i.2.2)
    refine ((ha.boost l (g := fun _ => 0) (fun _ => Nat.cast_nonneg _) (fun _ => le_rfl)
      zero_lt_one ?_).of_le (fun _ => (add_zero _).ge)).congr (fun i => ?_)
    · obtain ⟨A,hA,a⟩ := t.bound_pos
      obtain ⟨B,hB,b⟩ := s.bound_pos
      intro c hc
      obtain ⟨M₀,_,hm⟩ := mul_sqrt_le (A+B) hc
      refine ⟨M₀,fun i => (le_trans ?_ (hm i.1))⟩
      rw [mul_zero,add_zero,add_mul]
      unfold l
      rw [sub_eq_add_neg]
      apply add_le_add
      · exact (le_abs_self _).trans ((a _).trans (mul_le_mul_of_nonneg_left
          (Nat.cast_le.mpr (t.r_le ..)) hA.le))
      · exact (neg_le_abs _).trans ((b _).trans (mul_le_mul_of_nonneg_left
          (Nat.cast_le.mpr (s.r_le ..)) hB.le))
    · rw [MF.sub_apply,Matrix.sub_apply,ModelError,smul_sub,exposeAt,
        smul_smul, ← Real.exp_add]
      simp [l]
  have h' : Decays (fun i : K => ell i.1) 0 (fun i => i.1)
      (fun i => ModelError s t (berthClip (fun _ => v.p) P) (v.hide f) i.1 i.2.1 i.2.2) := by
    have r := ((Decays.const v.tame).mul h).mul (Decays.const v.tame)
    simp only [zero_add, add_zero] at r
    refine r.congr fun i => ?_
    rw [ModelError, ModelError, berthClip, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc,
      ← RM.diag_mul_apply _ v.tame, ← RM.mul_diag_apply _ _ v.tame,
      RM.mul_assoc, ha.flip hs, ← Veil.hide, v.hide_hide]
  obtain ⟨B,c,hB,hc,hw⟩ := h'.pm
  exact ⟨B+1, c, by linarith, hc, hw.relax (fun _ => le_rfl)
    (fun _ => le_add_of_nonneg_right zero_le_one)⟩

namespace Harbor
variable {D : Local W} {k : ℤ} (H : Harbor D k)

@[instance_reducible] def tileSpot (i n) : Spot (H.tile i n n) :=
  ((H.B i).port n).spot.prod (H.L i n).spot.flip

lemma reports_step (i a n) :
    Reports (H.tileSpot i n) (H.tileSpot (dest i a) n)
      (H.step i a n n) (H.trade.step i a n) := by
  rw [H.step_pair, H.trade_step]
  exact (H.upper i a n).reports.pair (H.base i a n).reports.flip

lemma reports_cup (i n) :
    Reports Spot.unit (H.tileSpot i n)
      (H.cup i n) (H.trade.η i n).column :=
  ((H.t i).η n).reports.cup (H.rapid_η i n)

abbrev mark (x : Grade (Vertex k)) : Spot (H.pane (deckPlan k) x) :=
  H.tileSpot x.1 x.2

abbrev deckSpot : Spot H.deckS := Spot.sigma H.mark

lemma reports_span (a) :
    Reports H.deckSpot H.deckSpot
      (H.span (deckPlan k) a) (H.trade.span k a) := by
  unfold span Trade.span strand
  refine Reports.sum (fun i => Reports.sum (fun x => ?_))
  refine Reports.inj H.mark (dest i a,x) ?_
  refine Reports.proj H.mark (i,x) ?_
  exact H.reports_step i a x

lemma reports_sail :
    Reports H.deckSpot H.deckSpot
      (H.sail (deckPlan k)) (H.trade.sail k) :=
  ((H.reports_span .first).add (H.reports_span .last)).sub (H.reports_span .both)

lemma reports_column :
    Reports Spot.unit H.deckSpot H.column (H.trade.column k) := by
  unfold column Trade.column
  refine Reports.sum (fun a => ?_)
  refine Reports.inj H.mark (0,a) ?_
  exact H.reports_cup 0 a

/-- Make the finite model. Use representatives of the transition formulas,
clipped to the corner; thus can take restrictions from global formulas. -/
@[instance_reducible] def model
    {T : PMMF W (H.hull.deck k).sh (H.hull.deck k).sh}
    {h : PMMF W (H.hull.deck k).sh 1}
    (hT : (H.trade.sail k).Represents T)
    (hh : (H.trade.column k).Represents h) : H.detector.Model where
  G := H.levelGrid (deckPlan k)
  step := H.detector_step
  col := by
    obtain ⟨_,p,e⟩ := H.detector_column
    exact e.relax p.le
  spot := H.deckSpot
  T := berthClip (fun _ => D.p aux ()) T
  h := berthClip (fun _ => D.p aux ()) h
  agree_T := by
    have := H.reports_sail.agree hT H.loom.ready H.loom.faint_T.supp
    exact this
  agree_h := by
    have := H.reports_column.agree hh H.loom.ready H.loom.faint_h.supp
    exact this

end Harbor
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Route
