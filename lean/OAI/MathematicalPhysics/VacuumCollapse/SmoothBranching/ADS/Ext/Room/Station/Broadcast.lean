module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Budget.BudgetOps
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Stage.StageContrib
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloDaylight
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Station.Wink
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Station.Drive
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ax
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Spot.Man
import Mathlib.Analysis.Calculus.SmoothSeries

/-!
# Stationary sessions through the years

For secular estimates and the final limit passage, the annual
certificates are simple real inequalities. In addition a filtering
witness ('label') gives control of all higher derivatives at a new zoom,
with no need to retain the old zoom.

Cf. ADS `rell` (preparation), `rattach` §The stationary twin at the inner
edges. Here we track summable changes, widths, and stationarity certificates
explicitly for the real log as well as in K.
This file:

* single-session ingress and egress, including the real edit
  inequalities (`Ticket`, `Edit`, `Reader.edit`);
* annual certificates (`Receipt`, `Splice`);
* economics of dawn and renewal (at both early and late zooms),
  including world-shop conditions.

Second half of this file ('Station on air'):
implementation on the bus; convergence in the log.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Station

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section
open scoped KArith
section

open Ultra ZoomCalc
open Cal EE.Spot Ell
open scoped Matrix.Norms.Elementwise ContDiff
open scoped FastInstances FastInstances.Elementwise

/-- Positive scale, with its price at a zoom. -/
structure Rate [Zoom] (p : ℝ) (a : Hy ℝ) : Prop where
  pos : Ev (0 < a)
  exact : a ≐[thin] stepR p

namespace Rate

variable [Zoom] {p : ℝ} {a : Hy ℝ} (h : Rate p a)
include h

lemma beat {q : ℝ} {b : Hy ℝ} (hb : b ≲[thin] stepR q) (lt : p < q) :
    Ev (b ≤ a) :=
  strict_bill hb h.exact.2 (h.pos.mono fun x => x.le) lt

lemma compare {q : ℝ} {b : Hy ℝ} (g : Rate q b) (lt : p < q) :
    Ev (b ≤ a) := h.beat g.exact.1 lt

lemma inv : Rate (-p) a⁻¹ where
  pos := h.pos.mono (fun x => inv_pos.mpr x)
  exact := by simp_rw [stepR_neg]; exact h.exact.inv

lemma strict {q : ℝ} (lt : q < p) : a ≺[thin] stepR q :=
  fun b => stepR_thin_strict_iff.mpr lt (b.trans h.exact.1)

lemma moderate : Moderate a := Moderate.of_thin h.exact.1

lemma tiny (hp : 0 < p) (c : ℝ) (hc : 0 < c) : Ev (a < c) := by
  have b := h.strict hp
  simp_rw [stepR_zero] at b
  exact (b.strict.lt_mul hc).mono (fun lt => by simpa using (le_abs_self a).trans_lt lt)

lemma huge (hp : p < 0) (c : ℝ) : Ev (c < a) := by
  have b := h.inv.tiny (neg_pos.mpr hp) ((|c|+1)⁻¹) (by positivity)
  filter_upwards [h.pos,b] with _ ha hb
  exact (le_abs_self _).trans_lt ((lt_add_one _).trans ((inv_lt_inv₀ ha (by positivity : (0:ℝ) < |c|+1)).mp hb))

end Rate

/-! ## Transporting the source -/

/-- Packed with a filtering label, valid through increases of bandwidth
(`δ` shrinks). -/
structure Packed (δ : ℝ) (S : FieldM) : Prop where
  source : SourceM S
  support : Function.support S ⊆ rawShell 0.35
  label : ∃ σ : ℝ, δ ≤ σ ∧
    ∃ f : FieldM, Continuous f ∧ (∀ x, ‖f x‖ ≤ σ⁻¹) ∧
      S = filterRaw σ⁻¹ (fun _ => σ) f

lemma Packed.mono {δ γ : ℝ} {S : FieldM} (p : Packed δ S) (le : γ ≤ δ) :
    Packed γ S :=
  let ⟨σ,hσ,h⟩ := p.label
  { p with label := ⟨σ,le.trans hσ,h⟩ }

section
open Ax

private abbrev aisle := rawShell 0.345

private lemma aisle_region : Region aisle where
  radial _ h := by
    change |srad _ - 3| ≤ _ at h
    constructor <;> karith [abs_le.mp h]
  time t x h := by change |srad _ - 3| ≤ _; rw [srad_shiftT]; exact h
  axial z x h := by change |srad _ - 3| ≤ _; rw [srad_rot]; exact h
  rev x h := by change |srad _ - 3| ≤ _; rw [srad_rev]; exact h

private lemma guard {δ : ℝ} (lo : 0 < δ) (hi : δ < 0.001)
    {x u : V 4} (hu : ‖u‖ ≤ 1)
    (hx : x + δ • u ∈ aisle) : x ∈ rawShell 0.35 := by
  have h := belt_srad_lip (x + δ • u) x
  rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg lo.le] at h
  change |srad _ - 3| ≤ _ at hx
  change |srad x - 3| ≤ _
  apply abs_le.mpr
  constructor <;> karith [abs_le.mp hx,abs_le.mp h,lo * hu,hi]

variable [FilterTheory]

private lemma pack {δ : ℝ} (lo : 0 < δ) (hi : δ < 0.001)
    {f : FieldM} (g : SourceM f) (k : Function.support f ⊆ aisle)
    (bound : ∀ x, ‖f x‖ ≤ δ⁻¹) :
    Packed δ (filterRaw δ⁻¹ (fun _ => δ) f) := by
  have hc := g.cd.continuous
  have s : Function.support (filterRaw δ⁻¹ (fun _ => δ) f) ⊆ rawShell 0.35 := by
    intro x hx
    by_contra hout
    apply hx
    rw [filterRaw_local (h := fun _ => 0) δ⁻¹,filterRaw_const]
    exact fun u hu => not_not.mp fun h => hout (guard lo hi hu (k h))
  exact {
    label := ⟨δ,le_rfl,f,hc,bound,rfl⟩
    support := s
    source := {
      cd := filterRaw_contDiff _ (fun _ => lo) hc
      support := fun _ h => raw_ring (raw_expand (s h) (by karith))
      symm := filterRaw_symm _ _ hc g.symm
      rev := filterRaw_rev _ _ hc g.rev
      toric := fun _ =>
        ⟨fun t => filterRaw_shiftT _ _ _ hc (fun x => (g.toric x).time t) _,
         fun z => filterRaw_rot _ _ rfl z hc (fun x => (g.toric x).axial z) _⟩
    }
  }

end

variable [Zoom]

private lemma aisle_clear [AxK.Theory] {S : KFieldM} (k : Kept 0.34 S) :
    Ell.Clear (Function.support S) (fun [_] => aisle) := by
  refine ⟨0, ?_⟩
  rintro x ⟨v,hx,hv⟩
  apply Set.disjoint_left.mpr
  intro y hy hs
  have g := (srad_disc hy).abs_lt (show Low 0 (0.001:K) by zprice [])
  rw [abs_of_pos (by karith : (0:K)<0.001)] at g
  have hx' : x ∈ shell 0.342 := by
    change |AxK.srad x - 3| ≤ _
    rw [abs_le]
    constructor <;> karith [abs_lt.mp g,on_shell (k hs)]
  have := inside_shell (a := 0.345) hx read_decimal (by karith) hx'
  exact ev_not.mp hv this

section
variable [TransferTheory] [FilterTheory] {δ : Hy ℝ} {t : ℝ}

lemma packed_width (d : Rate t δ) {Sr : Hy FieldM} (p : Ev (Packed δ Sr)) :
    RateZ Sr (Set.univ : Set (KV 4)) (-t) t := by
  obtain ⟨σ,hσ⟩ := ev_exists.mp (p.mono fun x => x.label)
  have le := hσ.mono fun x => x.1
  have pos := (d.pos.and le).mono fun x => x.1.trans_le x.2
  obtain ⟨f,hf⟩ := ev_exists.mp (hσ.mono fun x => x.2)
  have low := d.exact.2.trans (.of_le (d.pos.mono fun x => x.le) le)
  have hi : σ⁻¹ ≲[thin] stepR (-t) := by
    refine Budget.Bound.trans ?_ d.inv.exact.1
    exact .of_le (pos.mono fun x => (inv_pos.mpr x).le)
      ((d.pos.and le).mono fun x => inv_anti₀ x.1 x.2)
  have r : RateZ (filterRaw σ⁻¹ (fun _ => σ) f) (Set.univ : Set (KV 4)) (-t) t := by
    refine boxRateZ_const_iff.mp (filterRaw_boxRate (.of_thin hi)
      (pos.mono fun x _ => x) (hf.mono fun x => x.1) (fun _ => low) ?_)
    intros
    exact Budget.Bound.trans (.of_le (.of_forall (fun [_] => norm_nonneg _))
      (hf.mono fun x => x.2.1 _)) hi
  intro a ha x hx n
  obtain ⟨e,b⟩ := r ha hx n
  exact ⟨(hf.and e).mono fun z => (congrArg (fun S => ContDiffAt ℝ n S x) z.1.2.2).mpr z.2,
    Budget.Bound.trans (.of_ev_eq (hf.mono fun z => congrArg (fun S => ‖iteratedFDeriv ℝ n S x‖) z.2.2)) b⟩

end

/-! ## Exporting estimates

Stationarity and compact support address the global point quantifier
in the real certificates. Thus K prices give uniform estimates there.
-/

section
variable {A R : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    [NormedAddCommGroup R] [NormedSpace ℝ R] [Reps A R] [RepsCart A R]
    {F : KV 4 → A} {f : Hy (V 4 → R)} {p q : ℝ} {c : Hy ℝ}

lemma raw_bound (model : ModelsOn F f Set.univ) (fold : Ev (Folded f)) (pay : Price p F)
    (budget : Rate q c) (lt : q < p) :
    Ev (∀ x, ‖f x‖ ≤ c) := by
  have := Folded.global (j := 0) (c := c) fold
  simp only [norm_iteratedFDeriv_zero] at this
  apply this
  intro x v h
  exact budget.beat ((model (Set.mem_univ x) h).price_norm_iff.mp (pay x)) lt

lemma shadow_bound (model : ModelsOn F f Set.univ) (budget : Rate q c)
    (g : Ev (∀ x, ‖f x‖ ≤ c)) : Price q F :=
  fun x =>
    (model (Set.mem_univ x) (Reads.rep x)).price_norm_iff.mpr
      (Budget.Bound.trans (.of_le (.of_forall (fun [_] => norm_nonneg _))
        (g.mono fun g => g _)) budget.exact.1)

/-- Small through `n` derivatives uniformly. -/
def Ticket (f : V 4 → R) (n : ℕ) (b : ℝ) : Prop :=
  ∀ j ≤ n, ∀ x, ‖iteratedFDeriv ℝ j f x‖ ≤ b

lemma raw_ticket [TransferTheory] (model : ModelsOn F f Set.univ)
    (tame : TameZ f (Set.univ : Set (KV 4)))
    (fold : Ev (Folded f)) {w : ℝ} (width : 0 ≤ w) (hol : ∀ x, Hol F (disc w x))
    (pay : Price p F) {n : ℕ} (budget : Rate q c) (lt : q < p - n*w) :
    Ev (Ticket f n c) := by
  have g (j) (hj : j ≤ n) : Ev (∀ x, ‖iteratedFDeriv ℝ j f x‖ ≤ c) := by
    apply Folded.global fold
    intro x y h
    have r := TransferTheory.rate_of_hol (model.mono (Set.subset_univ _))
      (tame.mono (Set.subset_univ _)) (hol x) (fun z _ => pay z)
    have rj : (j:ℝ) ≤ n := by exact_mod_cast hj
    exact budget.beat (r mem_disc_self h j).2 (by karith [lt,rj * width])
  unfold Ticket
  exact (Filter.eventually_all_finite (Set.finite_le_nat n)).mpr g

end

/-! ## Packing output -/

section

variable [Request] [Design] [Forecast]
    [KRespond] [Respond] [Threshold]
    [AxK.Theory] [CRToolsTheory] [BoxTheory] [TransferTheory]

namespace Console

variable {c : Console} (lic : c.Licensed)
include lic

lemma exportable [FilterTheory] {S : KFieldM} (o : c.Output S)
    {t : ℝ} {δ : Hy ℝ} (d : Rate t δ) (space : c.width c.N < t) :
    ∃ Sr : Hy FieldM, MatchesM S Sr ∧ Ev (Packed δ Sr) := by
  obtain ⟨_,r₀⟩ := lic.exists_reader le_rfl o.candidate
  obtain ⟨f,m,k⟩ := BoxTheory.makeM_clear r₀.ksource (.of_forall fun [_] => aisle_region)
    (aisle_clear o.support)
  have pos := r₀.nonneg.trans_lt space
  have cheap := raw_bound m.models (m.source.mono fun x => fold_source x) r₀.cheap
    d.inv (by karith [space,r₀.width])
  let Sr : Hy FieldM := filterRaw δ⁻¹ (fun _ => δ) f
  have p : Ev (Packed δ Sr) := by
    filter_upwards [d.pos,d.tiny pos 0.001 (by norm_num),m.source,k,cheap]
    exact fun _ a b h => pack a b h
  refine ⟨_,⟨p.mono (fun p => p.source),?_,(packed_width d p).tame⟩,p⟩
  intro x _ y hy
  exact ModelsOn.filtered (r := fun _ => c.width c.N) (a := x)
    (m.models.mono (Set.subset_univ _))
    (by rw [box_const]; exact r₀.hol x)
    (m.source.mono fun h => h.cd.continuous)
    (d.inv.huge (by karith [pos]))
    (fun _ => d.strict space)
    (by rw [box_const]; exact mem_disc_self) hy

section
omit lic [AxK.Theory] [CRToolsTheory] [BoxTheory] [TransferTheory]

/-- Deliverable, in terms of raw source and its shadow. -/
structure Print (c : Console) (δ : Hy ℝ) (Sr : Hy FieldM) : Prop
    extends c.Licensed, c.Output (project Sr) where
  packed : Ev (Packed δ Sr)
  reader : c.reader (c.width c.N) (project Sr) Sr

lemma Print.change {δ : Hy ℝ} {Sr : Hy FieldM} (s : Print c δ Sr) :
    Price (c.start - c.gain) (project Sr - c.S) :=
  s.candidate.change.mono (by
    change _ ≤ c.start - 5*c.booth.loss
    karith [s.covers (i := c.N) le_rfl])

end

lemma print [FilterTheory] [SessionTheory] {t : ℝ} {δ : Hy ℝ}
    (d : Rate t δ) (space : c.width c.N < t) :
    ∃ Sr, Print c δ Sr := by
  obtain ⟨S,o⟩ := SessionTheory.run lic
  obtain ⟨Sr,m,p⟩ := exportable lic o d space
  have : project Sr = S := funext fun x => m.models.shadowZ_eq (Set.mem_univ x)
  subst S
  exact ⟨Sr,lic,o,p,lic.read le_rfl o.candidate m⟩

end Console
end

/-! ## Dry edits -/

section
omit [Zoom]

lemma lower_order (j : ℕ) : (j : WithTop ℕ∞) ≤ ∞ := by
  exact_mod_cast le_top (a := (j:ℕ∞))

structure SmoothTicket (f : FieldM) (n : ℕ) (b : ℝ) : Prop where
  cd : ContDiff ℝ ∞ f
  bound : Ticket f n b

namespace SmoothTicket
variable {f g : FieldM} {n : ℕ} {b c : ℝ}

lemma mono (t : SmoothTicket f n b) {m : ℕ} (hn : m ≤ n) (h : b ≤ c) :
    SmoothTicket f m c :=
  ⟨t.cd,fun j hj x => (t.bound j (hj.trans hn) x).trans h⟩

lemma add (t : SmoothTicket f n b) (s : SmoothTicket g n c) :
    SmoothTicket (f+g) n (b+c) := by
  refine ⟨t.cd.add s.cd,fun j hj x => ?_⟩
  rw [iteratedFDeriv_add_apply (t.cd.of_le (lower_order j)).contDiffAt
    (s.cd.of_le (lower_order j)).contDiffAt]
  exact (norm_add_le _ _).trans (add_le_add (t.bound j hj x) (s.bound j hj x))

end SmoothTicket

variable [Respond]

structure Edit (g : Ground ℝ) (L : ℝ) (S : FieldM) (L' : ℝ) (T : FieldM)
    (n : ℕ) (b : ℝ) : Prop where
  y : Y 0.01 g.h b (S - T)
  source : SmoothTicket (S-T) n b
  metric : SmoothTicket (g.mist L S - g.mist L' T) n b

namespace Edit
variable {g : Ground ℝ} {L L' L'' : ℝ} {S T U : FieldM} {n : ℕ} {b c : ℝ}

lemma mono (e : Edit g L S L' T n b) {m : ℕ} (hn : m ≤ n) (h : b ≤ c) :
    Edit g L S L' T m c :=
  ⟨e.y.mono h,e.source.mono hn h,e.metric.mono hn h⟩

lemma trans (e : Edit g L S L' T n b) (e' : Edit g L' T L'' U n c) :
    Edit g L S L'' U n (b+c) where
  y := sub_add_sub_cancel S T U ▸ e.y.add e'.y
  source := sub_add_sub_cancel S T U ▸ e.source.add e'.source
  metric := by simpa only [sub_add_sub_cancel] using e.metric.add e'.metric

end Edit
end

variable [Respond] [Threshold]

namespace Reader

variable {W : World} {w : ℝ} {Λ Λ' : K} {L L' : Hy ℝ} {S T : KFieldM}
  {Sr Tr : Hy FieldM}
variable (r : Reader W w Λ L S Sr) (t : Reader W w Λ' L' T Tr)
include r t

lemma folded : Ev (Folded (W.ground.mist L Sr - W.ground.mist L' Tr)) :=
  (r.book.and t.book).mono fun b => Ground.folded_mist_sub b.1.solid b.2.solid

omit t in
lemma switch (read : Reads Λ' L') (low : Ev (|L'| ≤ reserve W.θ)) :
    Reader W w Λ' L' S Sr :=
  { r with
    read := read
    book := (r.book.and low).mono fun b => { b.1 with cosmo := b.2 } }

variable [AxK.Theory] [KRespond] [TransferTheory] [CRToolsTheory] [HotTheory]

lemma models_gap : ModelsOn (W.G.kmist Λ S - W.G.kmist Λ' T)
    (W.ground.mist L Sr - W.ground.mist L' Tr) Set.univ :=
  fun _ h _ rx => (r.models h rx).sub (t.models h rx)

lemma edit [BoxTheory] [ElemTheory]
    {p q : ℝ} (low : Price p (Λ - Λ')) (change : Price p (S - T))
    {b : Hy ℝ} (cost : Rate q b) {n : ℕ}
    (gt : q < p - 2*w - n*w) :
    Ev (Edit W.ground L Sr L' Tr n b) := by
  have m := r.matchS.sub t.matchS
  have holy : ∀ x, Hol (S-T) (disc w x) := fun x => (r.hol x).sub (t.hol x)
  obtain ⟨f,hf,h⟩ := r.buyM m r.width holy change
  have src := m.source.mono fun e => fold_source e
  have charge := cost.beat hf (by karith [r.nonneg,gt,(Nat.cast_nonneg (α := ℝ) n) * r.nonneg])
  have take := raw_ticket m.models m.tame src r.nonneg holy change cost
    (n := n) (by karith [gt,r.nonneg])
  have take' := raw_ticket (r.models_gap t) (r.tame.sub t.tame) (r.folded t) r.nonneg
    (fun x => (r.regular.hol x).sub (t.regular.hol x)) (r.lip t low change) cost gt
  filter_upwards [src,r.folded t,h,charge,take,take'] with _ a b y c u v
  exact ⟨y.mono c,⟨a.cd,u⟩,b.cd,v⟩

omit t

omit r [AxK.Theory] [KRespond] [TransferTheory] [CRToolsTheory] [HotTheory]
    [Respond] [Threshold] [Zoom] in
private lemma fold_sourceV {H : FieldV} (g : SourceV H) : Folded H where
  cd := g.cd
  time t x := g.time x t
  outside x h := by
    by_contra n
    karith [(g.support n).2,h]

lemma raw_div [Cal.ZoomTheory]
    {p q : ℝ} (div : Price p (divDen (W.G.kmist Λ S) S))
    {b : Hy ℝ} (cost : Rate q b) (lt : q < p) :
    Ev (∀ x, ‖divDen (W.ground.cr L Sr) Sr x‖ ≤ b) :=
  raw_bound r.constraint.models (r.constraint.source.mono fun h => fold_sourceV h) div cost lt

end Reader

/-! ## Reading drift from dry edits -/

section
omit [Respond] [Threshold]

private lemma drift_of_ticket [TransferTheory] {V F : KFieldM} {f : Hy FieldM}
    (model : ModelsOn (F - V) f Set.univ)
    (tame : TameZ f (Set.univ : Set (KV 4)))
    {p : K} {b : Hy ℝ} (read : Reads p b)
    (cost : Ev (Ticket f 6 b)) :
    Drift V (fun _ => F) p := by
  intro n hn x v _ hv i j
  change |iterZ n (fun x => (F-V) ((LinearMap.snd K K (KV 4)) x)) x v i j| ≤ _
  rw [iterZ_linear]
  let w : Hy (Fin n → (Fin 4 → ℝ)) := fun [_] k l => min 1 (max (-1) (rep ((v k).2 l)))
  have r : Reads (fun k => (v k).2) w := by
    intro k l
    obtain ⟨h,h'⟩ := abs_le.mp (hv k l)
    simpa only [max_eq_right h,min_eq_right h'] using
      Reads.oneK.min (Reads.oneK.neg.max (Reads.rep ((v k).2 l)))
  have m := model.reads_iterZ tame .univ (Reads.rep x.2) r
  apply (m.entry i j).abs.le read
  filter_upwards [cost] with _ h
  rw [← Real.norm_eq_abs]
  apply (Matrix.norm_entry_le_entrywise_sup_norm _).trans
  apply (ContinuousMultilinearMap.le_opNorm (iteratedFDeriv ℝ n f (rep x.2)) w).trans
  refine (mul_le_of_le_one_right (norm_nonneg _) ?_).trans (h n hn _)
  refine Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun k _ => ?_
  rw [pi_norm_le_iff_of_nonneg zero_le_one]
  exact fun _ => abs_le.mpr ⟨le_min (by norm_num) (le_max_left ..),min_le_left ..⟩

end

lemma Reader.reel [AxK.Theory] [TransferTheory] [KRespond] [CRToolsTheory] [HotTheory]
    [Request] [Design] [Block] {W : World} {w : ℝ} {Λ : K} {L : Hy ℝ} {S} {Sr : Hy FieldM}
    (r : Reader W w Λ L S Sr)
    {a : K} {b : Hy ℝ} (read : Reads (a ^ s 799) b)
    (edit : Ev (Edit W.ground L Sr 0 W.ground.S 6 b)) :
    Reel W.G.venue a (W.G.kmist Λ S) (W.ground.mist L Sr) := by
  refine ⟨r.models,r.tame,fun x hx => Ground.kmist_dark hx,?_⟩
  rw [← r.rest]
  let t := r.home.mono r.width
  exact drift_of_ticket (r.models_gap t) (r.tame.sub t.tame) read (edit.mono fun e => e.metric.bound)

lemma Reader.div_switch
    [AxK.Theory] [KRespond] [TransferTheory] [CRToolsTheory] [HotTheory]
    [ElemTheory] [ArcTheory] [Cal.ZoomTheory] [Silo.Warden.LowTheory]
    {W : World} {w : ℝ} {Λ Λ' : K} {L L' : Hy ℝ} {S} {Sr : Hy FieldM}
    (r : Reader W w Λ L S Sr) (t : Reader W w Λ' L' S Sr)
    {p q : ℝ} (hp : Price p (W.G.kmist Λ S - W.G.kmist Λ' S))
    (div : Price q (divDen (W.G.kmist Λ' S) S))
    (le : q ≤ p - 2*w) :
    Price q (divDen (W.G.kmist Λ S) S) := by
  have c := r.warm_plain.christ_sub t.warm_plain r.nonneg hp
  intro x
  simpa only [sub_add_cancel] using
    ((div_change_price (c x) (r.cheap x)).mono (by karith [le,r.width])).add (div x)

section

/-- Recovery in the inner annulus. -/
lemma Console.Print.price_inner [KRespond] [Request] [Design] [Forecast]
    {c : Console} {δ : Hy ℝ} {Sr : Hy FieldM} (s : Print c δ Sr)
    (blank : c.reserve = .blank c.goal)
    (load : ∀ g, Eligible c.dial c.arena c.seed c.N g →
      ∀ x ∈ shell 0.35, AxK.srad x ≤ 2.881 →
      x ∈ c.arena.deep c.N ∧ Price c.goal (c.load g x))
    (x : KV 4) (hx : AxK.srad x ≤ 2.88) :
    Price c.goal (project Sr x) := by
  by_cases h : x ∈ shell 0.35
  swap
  · rw [s.reader.kept.eq h]; exact .zero
  obtain ⟨deep,e⟩ := load _ s.result.toEligible x h (by karith [hx])
  have h' : x ∈ shell 0.36 := shell_subset (by karith) h
  have g := (s.result.renew s.toArmed blank h' deep).sub e
  rw [add_sub_cancel_right] at g
  simpa only [sub_sub_cancel] using g.sub (s.result.ein_sub x h')

lemma Reader.raw_inner [AxK.Theory] {W : World} {w : ℝ} {Λ : K} {L : Hy ℝ}
    {S} {Sr : Hy FieldM} (r : Reader W w Λ L S Sr)
    {p q} (price : ∀ x, AxK.srad x ≤ 2.88 → Price p (S x))
    {b : Hy ℝ} (cost : Rate q b) (le : q < p) :
    Ev (∀ x, Ax.srad x ≤ 2.88 → ‖Sr x‖ ≤ b) := by
  apply ev_forall.mpr
  intro x
  apply ev_imp.mpr
  intro hx
  let y : Hy (V 4) := Ax.shiftT (-x 0) x
  have h : Ev (Ax.srad y ≤ 2.88) := by simpa only [y,Ax.srad_shiftT]
  have m : Moderate ‖y‖ :=
    (Moderate.const 5).of_bound (.of_le (.of_forall (fun [_] => norm_nonneg _))
      (h.mono fun h => deck_norm (by karith [h]) (add_neg_cancel _)))
  have ry := m.reads_ofZ (A := KV 4)
  have h' := price _ ((AxK.model_srad (Set.mem_univ _) ry).le read_decimal h)
  have g := cost.beat ((r.matchS.models (Set.mem_univ _) ry).price_norm_iff.mp h') le
  filter_upwards [g,r.matchS.source] with _ z e
  rwa [show Sr y = Sr x from (e.toric _).time _] at z

end

end

section

open Ultra ZoomCalc Stage
open Cal EE.Spot Ell
open scoped Matrix.Norms.Elementwise ContDiff
open scoped FastInstances FastInstances.Elementwise

/-! ## Annual certificates -/

variable [Request] [Design] [Forecast]

/-- The amounts printed in a year. -/
structure Meter where
  X : ℝ
  freq : 1 < X
  page : Menu
  /-- Filter scale. -/
  δ : ℝ

namespace Meter

variable (z : Meter)

def tank (θ : ℝ) : ℝ := reserve θ - z.X⁻¹
abbrev farPower (a : Menu) : ℝ := a.ratio * (100 * (a.v 234.8 : ℝ))

/-- Far requirement on divergence constraint. -/
def far : ℝ := z.X ^ (-farPower z.page)

/-- Allowed increment. -/
def change : ℝ := z.X ^ (-(z.page.v 234.6 : ℝ))

lemma pos : 0 < z.X := zero_lt_one.trans z.freq

lemma cheap (θ) : z.tank θ ≤ reserve θ := sub_le_self _ (inv_nonneg.mpr z.pos.le)

lemma cost : 0 < z.change := Real.rpow_pos_of_pos z.pos _

lemma bound : z.change ≤ z.X⁻¹ := by
  rw [change,← Real.rpow_neg_one]
  exact Real.rpow_le_rpow_of_exponent_le z.freq.le
    (neg_le_neg (by eprice []))

lemma far_bound : z.far ≤ z.X⁻¹ := by
  rw [far,← Real.rpow_neg_one]
  apply Real.rpow_le_rpow_of_exponent_le z.freq.le
  rw [neg_le_neg_iff]
  unfold farPower
  eprice []

lemma upgrade (v : Meter) (faster : 2*z.X ≤ v.X) (θ : ℝ) :
    v.change + z.tank θ ≤ v.tank θ := by
  have e := inv_anti₀ (mul_pos (by norm_num) z.pos) faster
  rw [mul_inv] at e
  unfold tank
  karith [e, v.bound]

end Meter

variable [Block]

/-- Common parameters throughout all years of one real log. -/
structure Fund where
  g : Ground ℝ
  θ : ℝ
  L : ℝ
  d : ℝ

variable [Respond] [Threshold]

structure Secure (f : Fund) : Prop extends Backed f.g f.θ where
  cosmo : |f.L| ≤ reserve f.θ
  drift : reserve f.θ ≤ f.d ^ s 799

/-- A single film source in the current budget. -/
structure Saved (f : Fund) (z : Meter) (S : FieldM) : Prop extends Packed z.δ S where
  edit : Edit f.g f.L S 0 f.g.S (s 220) (z.tank f.θ)

/-- Main checkpoint. -/
structure Receipt (f : Fund) (z : Meter) (T : Film ℝ) : Prop extends Secure f where
  base : Saved f z T.base
  twin : Saved f z T.twin
  change : Edit f.g f.L T.twin f.L T.base (z.page.v 220) z.change
  div : ∀ x, ‖divDen (f.g.cr f.L T.twin) T.twin x‖ ≤ z.far

/-- Across successive years. A checkpoint has enough information about
the incoming edit for the limit passage; also store the splice and the
vanishing cost for the inner annulus. -/
structure Splice (f : Fund) (z v : Meter) (T U : Film ℝ) : Prop extends Receipt f z T where
  link : U.base = T.twin
  wick : ∀ x, Ax.srad x ≤ 2.88 → ‖U.twin x‖ ≤ v.change

namespace Saved

variable {f : Fund} {z : Meter} {S : FieldM}

omit [Threshold] in
lemma y (s : Saved f z S) : Y 0.01 f.g.h (reserve f.θ) (S - f.g.S) :=
  s.edit.y.mono (z.cheap _)

lemma book (s : Saved f z S) (q : Secure f) : Book f.g f.θ f.L S :=
  ⟨q.toBacked,q.cosmo,s.source,s.y.mono (by karith [q.budget])⟩

lemma drift (s₀ : Saved f z S) (q : Secure f) :
    Edit f.g f.L S 0 f.g.S 6 (f.d ^ s 799) :=
  s₀.edit.mono (by eprice []) ((z.cheap _).trans q.drift)

end Saved

lemma Receipt.advance {f : Fund} {z v : Meter} {T : Film ℝ} (r : Receipt f z T)
    (faster : 2*z.X ≤ v.X) (order : s 220 ≤ v.page.v 220) (width : v.δ ≤ z.δ)
    {S : FieldM} (p : Packed v.δ S)
    (change : Edit f.g f.L S f.L T.twin (v.page.v 220) v.change)
    (div : ∀ x, ‖divDen (f.g.cr f.L S) S x‖ ≤ v.far) :
    Receipt f v ⟨T.twin,S⟩ := by
  have ok := z.upgrade v faster f.θ
  exact ⟨r.toSecure,
    ⟨r.twin.toPacked.mono width,r.twin.edit.mono le_rfl (by karith [ok,v.cost])⟩,
    ⟨p,((change.mono order le_rfl).trans r.twin.edit).mono le_rfl ok⟩,change,div⟩

variable [Zoom]

section
omit [Respond] [Threshold] [Request] [Design] [Forecast] [Block]

lemma simple_rate {p : ℝ} {a : Hy ℝ} (eq : Ev (a = stepR p)) : Rate p a where
  pos := eq.mono (fun e => by rw [e]; exact stepR_pos _)
  exact := .of_ev_eq eq

lemma power_rate {x : ℝ} {a : Hy ℝ} (eq : Ev (a = stepR (-x))) (p : ℝ) :
    Rate (x*p) (a ^ (-p)) := by
  apply simple_rate
  filter_upwards [eq] with _ e
  rw [e,stepR_eq,stepR_eq,← Real.rpow_mul (Zoom.pos.le),neg_mul_neg]

lemma Rate.comp {p q : ℝ} {a b : Hy ℝ} (g : Rate p a) (h : Rate q b) (lt : p < q) :
    Ev (2*b ≤ a) := by
  have e : b ≺[thin] a := (h.strict lt).trans_bound g.exact.2
  filter_upwards [e.strict.lt_mul (show (0:ℝ)<1/2 by norm_num),g.pos,h.pos] with _ e x y
  rw [abs_of_pos x,abs_of_pos y] at e
  karith [e]

end

abbrev update (y : Year) : ℝ := y.x * y.menu.v 234.6

/-- Reading the prices. -/
structure Metered (y : Year) (w : ℝ) (z : Hy Meter) : Prop where
  width : Rate w z.δ
  eq : Ev (z.X = stepR (-y.x))
  menu : Ev (z.page = y.menu)

section
omit [Respond] [Threshold]

omit [Request] [Design] [Forecast] [Block] in
lemma Rate.congr {p : ℝ} {a b : Hy ℝ} (g : Rate p a) (e : Ev (a = b)) : Rate p b where
  pos := (g.pos.and e).mono fun h => h.2 ▸ h.1
  exact := (.trans (.of_ev_eq (e.mono fun h => h.symm)) g.exact)

namespace Metered

omit [Block]

variable {y : Year} {w : ℝ} {z : Hy Meter} (h : Metered y w z)
include h

lemma X : Rate (-y.x) z.X := simple_rate h.eq

lemma far : Rate (100*y.farPay) z.far := by
  have e : 100*y.farPay = y.x * Meter.farPower y.menu := by
    unfold Year.farPay Year.f Meter.farPower; ring
  rw [e]
  exact (power_rate h.eq _).congr (h.menu.mono fun r => by rw [Meter.far,r])

lemma change : Rate (update y) z.change :=
  (power_rate h.eq _).congr (h.menu.mono fun r => by rw [Meter.change,r])

end Metered

def firstMeter : Hy Meter :=
  ⟨Lane.main.start,Lane.one_lt_start _,firstMenu,Lane.main.start ^ (-(c 74 : ℝ))⟩

abbrev firstTank : ℝ := Lane.main.startWt * c 74

def yearMeter (z : Mark) : Meter :=
  ⟨z.X,z.one_lt_X,z.page,
    if z.i = 0 then z.X ^ (-(c 74 : ℝ))
    else (z.shift (-1)).X ^ (-(c 77 : ℝ))⟩

omit [Zoom] in
lemma first_metered : @Metered _ _ _ Block.zoom openingYear firstTank firstMeter where
  width := power_rate (.of_forall (Lane.start_eq _)) _
  eq := .of_forall (Lane.start_eq _)
  menu := .of_forall (fun [_] => rfl)

variable [Bell] [AlmanacTables] [Desk] [Calendar]
open Desk Calendar

lemma age_zero : Ev (here.i = 0 ↔ (slip 0).age = 0) := by
  have g := run (i := 0) le_rfl
  by_cases h : (slip 0).age = 0
  · simpa only [h,iff_true,add_zero] using g.start h
  · have r : Ev (0 ≤ here.i + (0-1)) := g.prev h
    simp only [h,iff_false]
    exact r.mono fun r => by omega

lemma metered : Metered (slip 0).year (tankWidth (slip 0)) (yearMeter here) where
  eq := X_eq
  menu := page_eq
  width := by
    unfold tankWidth
    split
    · rename_i h
      exact (power_rate X_eq _).congr (age_zero.mono fun e => by simp [yearMeter,e.mpr h])
    · rename_i h
      apply (power_rate (X_shift (0-1)) _).congr
      exact age_zero.mono fun e => by simp [yearMeter,e,h]

abbrev tomorrowWidth := (slip 0).x * c 77

lemma next_metered : Metered (slip 1).year tomorrowWidth (yearMeter here.next) where
  eq := X_shift 1
  menu := page_shift 1
  width := by
    refine (power_rate X_eq _).congr ?_
    filter_upwards [stage] with _ h
    have e : here.next.i ≠ 0 := by change here.i+1 ≠ 0; omega
    have k : here.next.shift (-1) = here := by
      rw [Mark.next,← Mark.shift_add,add_neg_cancel,Mark.shift_zero]
    simp [yearMeter,e,k]

variable [Forecast.Ready]

lemma order_next : s 220 ≤ (slip 1).page.v 220 := by
  have e : Ev (firstMenu.v 220 ≤ (menu 1).v 220) := by
    filter_upwards [stage,first,page_shift 1] with _ h e p
    rw [← p,← e]
    exact here.book.sched.page_mono (show 0 ≤ here.i + 1 by omega) _
  rw [firstMenu_v (q := 220) (by decide)] at e
  exact ev_const.mp e

variable [Desk.Compact]

abbrev encore := Dial.renew (slip 0) (slip 1).year

local notation "tank" => tankWidth (slip 0)

/-- Arithmetic for a renewal. -/
structure PricesOK : Prop where
  fast : (slip 0).x < (slip 1).x
  first : tank ≤ encore.first
  width : encore.width encore.N < tomorrowWidth
  clear : 80 * (slip 0).year.farPay ≤ 100 * (slip 0).year.farPay - 0.01*tank
  start : encore.start ≤ 100 * (slip 0).year.farPay
  high : 100 * (slip 1).year.farPay < encore.goal
  wick : update (slip 1).year < encore.goal
  egress : update (slip 1).year < encore.start - encore.gain - 2*encore.width encore.N -
    ((slip 1).page.v 220) * encore.width encore.N

omit [Forecast.Ready] in
theorem prices_ok : PricesOK := by
  have lim : encore.width encore.N < 2*encore.first :=
    Dial.renew_armed.width_lt_twice (Nat.le_add_right _ _)
  constructor
  · eprice []
  · dsimp [tankWidth,encore,Dial.renew]
    split <;> eprice []
  · refine lim.trans ?_
    dsimp [encore,Dial.renew,tomorrowWidth]
    split <;> eprice []
  · unfold tankWidth; split <;> eprice []
  · dsimp [encore,Dial.renew]; eprice []
  · dsimp [encore,Dial.renew]; eprice []
  · dsimp [update,encore,Dial.renew]; eprice []
  · refine lt_of_lt_of_le ?_ (sub_le_sub
      (sub_le_sub le_rfl (mul_le_mul_of_nonneg_left lim.le (by norm_num)))
      (mul_le_mul_of_nonneg_left lim.le (by positivity)))
    dsimp [Dial.gain,update,encore,Dial.renew]; split <;> eprice []

/-- World clearance inherited through indefinitely many years.
The late-year case should lose nothing even when years become unlimited. -/
theorem space (lane_main : lane = .main) :
    clearanceFee * dw ≤ tank ∧
      (reserveN : ℝ) * (clearanceFee * dw) ≤ encore.first := by
  have h : (reserveN : ℝ)*clearanceFee ≤ lane.startWt := by
    rw [lane_main]
    unfold clearanceFee reserveN
    push_cast
    eprice [Lane.startWt_pos .main]
  have le (i) (r : Run i) : (reserveN : ℝ) * (clearanceFee * dw) ≤ (slip i).x := by
    karith [x_ge r,dw_nonneg * h]
  have r := run (i := 0) le_rfl
  have k : (reserveN : ℝ) * (clearanceFee * dw) ≤ tank := by
    unfold tankWidth
    split
    · exact (le _ r).trans (by eprice [])
    · rename_i h
      exact (le _ (r.prev h)).trans (by eprice [])
  refine ⟨?_, k.trans prices_ok.first⟩
  have p : 0 < tank := by unfold tankWidth; split <;> eprice []
  unfold reserveN at k
  push_cast at k
  karith [k,p]

end

end

section

open Ultra ZoomCalc Stage
open Cal EE.Spot Ell
open scoped Matrix.Norms.Elementwise ContDiff
open scoped FastInstances FastInstances.Elementwise

namespace Rate

variable [Zoom] {p q : ℝ} {a b : Hy ℝ} (r : Rate p a)
include r

lemma stamp : Calendar.Stamp p (K.of a) :=
  let h := r.moderate.reads
  let e := h.exactPrice_iff.mpr r.exact
  Calendar.Tag.of_exact e ((h.nonneg (r.pos.mono fun x => x.le)).lt_of_ne e.ne_zero.symm)

lemma rpow (n : ℝ) : Rate (p*n) (a ^ n) :=
  let h := r.stamp.read_rpow r.moderate.reads n
  ⟨r.pos.mono fun x => Real.rpow_pos_of_pos x _, h.1.exactPrice_iff.mp h.2.exactPrice⟩

lemma pow (n : ℕ) : Rate (p*n) (a ^ n) := by
  simpa only [Real.rpow_natCast] using r.rpow n

lemma mul (s : Rate q b) : Rate (p+q) (a*b) where
  pos := (r.pos.and s.pos).mono fun h => mul_pos h.1 h.2
  exact := by simp_rw [stepR_add]; exact r.exact.mul s.exact

lemma shrink (s : Rate q b) (lt : p < q) (c : ℝ) (hc : 0 < c) :
    Ev (b ≤ c*a) := by
  filter_upwards [((s.strict lt).trans_bound r.exact.2).strict.lt_mul hc,r.pos,s.pos]
    with _ h x y
  rw [abs_of_pos x,abs_of_pos y] at h; exact h.le

end Rate

variable [Request] [Design] [Forecast] [Block]

/-! ## The common fund -/

def physical : Hy ℝ := -3 * m ^ 2

section
variable [Backdrop] [Silo.Vista]

def localFund (p : Site) : Fund :=
  letI : UIdx := p.world
  ⟨p.ground,clearance,physical,d⟩

def dawnFund : Hy Fund := ⟨dawnGround,clearance,physical,d⟩

def dawnWorld : World := ⟨dawnGround,clearance,clearanceFee⟩
end

omit [Forecast] in
lemma fee_pos : 0 < clearanceFee := by unfold clearanceFee; eprice [Lane.startWt_pos .main]

section
omit [Forecast]

lemma d_rate : Rate 1 d :=
  simple_rate (.of_forall fun [_] => by rw [stepR_eq,Real.rpow_one]; rfl)

lemma d_power (p : ℝ) : Rate p (d ^ p) := by simpa only [one_mul] using d_rate.rpow p

lemma h_rate : Rate (s 400) h := d_power _

lemma m_rate : Rate (s 800) m := d_power _

def cosmos : K := -3 * (K.of m)^2

lemma cosmos_read : Reads cosmos physical :=
  (Reads.ofNat 3).neg.mul (m_rate.moderate.reads.pow _)

lemma cosmos_price : Price (2*(s 800 : ℝ)) cosmos := by
  unfold cosmos
  zprice [m_rate.stamp.price]

lemma clearance_rate : Rate clearanceFee clearance := d_power _

lemma reserve_rate : Rate (clearanceFee * 10^12) (reserve clearance) := by
  have e : (10^12:ℝ) = reserveN := by unfold reserveN; norm_num
  exact e.symm ▸ clearance_rate.pow _

open Filter Topology in
lemma dawn_fine [Ell.Respond] [Ell.KRespond] [Threshold] [SealTheory] :
    Ev (Fine h) := by
  have e := SealTheory.eventually_fine
  obtain ⟨u,hu,e⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp e
  exact (h_rate.pos.and (h_rate.tiny (by eprice []) _ hu)).mono fun p => e p

end

variable [Backdrop] [Silo.Vista] [Respond] [Threshold]

section

lemma secure [BackdropFit] [KRespond] [SealTheory] :
    Ev (Secure dawnFund) := by
  have tax := h_rate.rpow (-0.001)
  have cap := h_rate.rpow 0.05
  have room := h_rate.rpow 0.01
  have drift : Rate (1*(s 799 : ℝ)) (d ^ s 799) := d_rate.pow _
  have mar : Rate (clearanceFee * 5000000) (margin clearance) :=
    clearance_rate.pow (5*tieLoss)
  have mar' : Rate (clearanceFee * 10000000) (clearance^(10*tieLoss)) :=
    clearance_rate.pow (10*tieLoss)
  have c : Ev (|physical| ≤ reserve clearance) :=
    reserve_rate.beat
      ((Budget.SameOrder.abs_self _).1.trans (cosmos_read.price_iff.mp cosmos_price))
      (by dsimp [clearanceFee,Lane.startWt]; eprice [])
  filter_upwards [
    BackdropFit.checked,dawn_fine,clearance_rate.pos,
    h_rate.compare clearance_rate (by dsimp [clearanceFee,Lane.startWt]; eprice []),
    cap.tiny (by eprice []) 0.5 (by norm_num),
    room.shrink cap (by eprice []) 0.25 (by norm_num),
    room.shrink reserve_rate (by dsimp [clearanceFee,Lane.startWt]; eprice []) 0.125 (by norm_num),
    mar'.shrink reserve_rate (by eprice [fee_pos]) 0.25 (by norm_num),
    mar.comp (tax.mul reserve_rate) (by dsimp [clearanceFee,Lane.startWt]; eprice []),
    mar.tiny (by eprice [fee_pos]) 1e-110 (by norm_num),
    c,drift.compare reserve_rate (by dsimp [clearanceFee,Lane.startWt]; eprice [])
  ] with _ q fine pos tiny spin a b m cash p m' k
  refine ⟨⟨q,fine,SealTheory.rawOK fine,pos,tiny,spin,?_,?_,?_,p.le⟩,m',k⟩
  · change h ^ (0.05:ℝ) + 2 * reserve clearance ≤ h ^ (0.01:ℝ) / 2
    karith [a,b]
  · change 4 * reserve clearance ≤ clearance ^ (10*tieLoss)
    karith [m]
  · rw [mul_left_comm]
    exact cash

lemma dawn_shop [BackdropFit] [KRespond] [SealTheory] : Shop dawnWorld where
  toOpen := BackdropFit.isOpen
  backed := secure.mono fun s => s.toBacked
  value := clearance_rate.exact
  early _ := ⟨_,by eprice [],h_rate.stamp.price⟩

end

section
variable [Script] [Zoom] [Desk] [Desk.Compact] [Scenario]
attribute [local instance] Scenario.calendar
open Stage.Scenario

def current : World := ⟨point.ground,worldClearance,worldFee⟩

lemma current_shop [BackdropNoon]
    (lane_main : lane = .main) (cash : Ev (Secure (localFund point.toSite))) :
    Shop current where
  toOpen := BackdropNoon.isOpen lane_main
  backed := cash.mono fun s => s.toBacked
  value := by
    obtain ⟨r,h⟩ := Calendar.read_power clearanceFee
    change worldClearance ≐[thin] stepR (clearanceFee * Calendar.dw)
    simp_rw [mul_comm clearanceFee]
    exact r.exactPrice_iff.mp h.exactPrice
  early he := by
    have dpos : 0 < Calendar.dw := pos_of_mul_pos_right he fee_pos.le
    exact ⟨_,by eprice [dpos],(Calendar.read_power (s 400)).2.price⟩

omit [Respond] [Threshold]

lemma zero_late (h : current.e = 0) : Desk.Late := by
  have z : Calendar.dw = 0 := (mul_eq_zero.mp h).resolve_left fee_pos.ne'
  exact not_not.mp fun hn => one_ne_zero ((Calendar.dw_early hn).symm.trans z)

lemma lam_read [Aperture] : Reads hall.lam (localFund point.toSite).L :=
  (Reads.ofNat 3).neg.mul ((show Reads hall.m (Calendar.visit m) by
    change Reads (K.of (Calendar.visit m)) _
    rw [Calendar.read_mass.of_eq]; exact Calendar.read_mass).pow 2)

end

/-! ## Dawn prices -/

section
omit [Respond] [Threshold] [Backdrop] [Silo.Vista]

/-- Two extra prices at dawn: passing the divergence test, and the jump
in mist on switching the cosmological parameter. -/
abbrev passMark := 200 * openingYear.farPay
abbrev jump := 10^6 * openingYear.farPay

structure DawnPrices : Prop where
  budget : 10^12 * clearanceFee ≤ opening.first
  store : opening.width opening.N < firstTank
  update : openingYear.x < opening.start - opening.gain - 2*opening.width opening.N -
    s 220 * opening.width opening.N
  lambda : opening.start ≤ 2 * (s 800 : ℝ)
  cost : Ev (firstMeter.X⁻¹ ≤ firstMeter.tank clearance)
  jump : Station.jump ≤ 2 * (s 800 : ℝ) - 2*opening.width opening.N
  goal : passMark ≤ opening.goal
  passes : passMark ≤ Station.jump - 2*opening.width opening.N
  enough : 100 * openingYear.farPay < passMark

lemma dawn_prices [Forecast.Ready] : DawnPrices := by
  have w := (Dial.dawn_armed openingYear).width_lt_twice (i := opening.N) (Nat.le_add_right _ _)
  change opening.width opening.N < 2*((openingYear.x)*c 72) at w
  constructor
  · dsimp [opening,Dial.dawn,openingYear,Lane.startWt,clearanceFee]; eprice []
  · refine w.trans ?_
    unfold firstTank; dsimp [openingYear]
    eprice [Lane.startWt_pos .main]
  · refine lt_of_lt_of_le ?_ (sub_le_sub
      (sub_le_sub le_rfl (mul_le_mul_of_nonneg_left w.le (by norm_num)))
      (mul_le_mul_of_nonneg_left w.le (by positivity)))
    dsimp [opening,Dial.dawn,Dial.gain,Year.f,openingYear,Lane.startWt]
    eprice []
  · dsimp [opening,Dial.dawn,Year.f,openingYear,Lane.startWt]; eprice []
  · have h : clearanceFee * 10^12 < -(-openingYear.x) := by
      dsimp [clearanceFee,openingYear,Lane.startWt]; eprice []
    exact (reserve_rate.comp first_metered.X.inv h).mono fun e => by
      unfold Meter.tank; karith [e]
  · refine le_trans ?_ (sub_le_sub le_rfl (mul_le_mul_of_nonneg_left w.le (by norm_num)))
    dsimp [jump,Year.farPay,Year.f,openingYear,Lane.startWt]; eprice []
  · dsimp [passMark,opening,Dial.dawn]; eprice [openingYear.pos]
  · eprice [w,openingYear.pos]
  · eprice [openingYear.pos]

end

/-! ## At year zero -/

variable [Script] [Bell] [AlmanacTables]
attribute [local instance] Scenario.calendar
open Stage.Scenario Desk
open Calendar (slip)

section
variable [Zoom] [Desk] [Desk.Compact] [Scenario]

structure First : Prop where
  lane_main : lane = .main
  age : (slip 0).age = 0

namespace First

variable (h : First)
include h

omit [Respond] [Threshold]

section
omit [Backdrop] [Silo.Vista]

lemma early : ¬ Late := (Calendar.run le_rfl).early (by rw [h.age]; decide)

lemma zero : Ev (here.i = 0) := age_zero.mono fun g => g.mpr h.age

lemma at_main [i : UIdx] :
    point.toSite = ⟨.main,i,Scenario.env⟩ :=
  show (⟨lane,world,Scenario.env⟩ : Site) = _ by rw [h.lane_main,Scenario.actual h.early]

lemma values : Ev (here.X = Lane.main.start ∧ here.page = firstMenu) := by
  filter_upwards [h.zero,Scenario.point_clock] with i z d
  have b : here.book.start = _ := d.start
  rw [h.at_main] at b
  exact ⟨by rw [Mark.X,z,Album.X_zero]; exact b, by rw [Mark.page,z]; exact d.first⟩

lemma meter : Ev (yearMeter here = firstMeter) := by
  filter_upwards [h.zero,h.values] with i z v
  simp only [yearMeter,z,ite_true,firstMeter,v.1,v.2]

lemma start : (slip 0).x = Lane.main.startWt :=
  (Calendar.xw_start ((Calendar.run le_rfl).start h.age)).trans
    (congrArg Lane.startWt h.lane_main)

lemma slip_far : (slip 0).year.farPay = openingYear.farPay := by
  have e : (slip 0).page = firstMenu :=
    ev_const.mp ((page_eq.and h.values).mono fun p => p.1.symm.trans p.2.2)
  simp only [Year.farPay,Year.f,h.start,e]

lemma width : tankWidth (slip 0) = firstTank := by rw [tankWidth,ite_eq_left h.age,h.start]

lemma raw_film [DawnStock] (f : Hy Bus) :
    Ev (point.film f = ⟨DawnStock.S,DawnStock.S⟩) := by
  filter_upwards [h.zero] with i z
  rw [Input.film,ite_eq_left (show point.mark.i=0 from z),h.at_main]

end

lemma fund [UIdx] : localFund point.toSite = dawnFund := by rw [h.at_main]; rfl

end First
end

section
variable [Desk] [Desk.Compact] [Scenario]

omit [Respond] [Threshold]

lemma First.ground_eq (h : First) : ground = dawnGroundK :=
  congrArg Ground.shadow (funext fun _ => congrArg Fund.g h.fund)

lemma First.lambda [Aperture] (h : First) : hall.lam = cosmos :=
  lam_read.eq cosmos_read (.of_forall fun [_] => congrArg Fund.L h.fund)

end

end

section

open Ultra ZoomCalc
open Cal EE.Spot Ell
open scoped Matrix.Norms.Elementwise ContDiff
open scoped FastInstances FastInstances.Elementwise

/-! ## Helpers for reload -/

lemma Edit.refl [Respond] (g : Ground ℝ) (L : ℝ) (S : FieldM)
    (n : ℕ) {b : ℝ} (hb : 0 ≤ b) :
    Edit g L S L S n b := by
  have z : SmoothTicket 0 n b :=
    ⟨contDiff_const,fun _ _ _ => by simp [iteratedFDeriv_zero,hb]⟩
  constructor <;> rw [sub_self]
  · exact (Y.zero ..).mono hb
  · exact z
  · exact z

lemma Ticket.now {f : FieldM} {n : ℕ} {b} (t : Ticket f n b) (x) : ‖f x‖ ≤ b := by
  simpa only [norm_iteratedFDeriv_zero] using t 0 (by omega) x

variable [Zoom] [AxK.Theory] [Respond] [Threshold] [TransferTheory] [FilterTheory]

lemma reboot {W : World} (s : Shop W) {Λ : K} {L : Hy ℝ} (read : Reads Λ L)
    {t} {δ : Hy ℝ} (d : Rate t δ) (le : W.e ≤ t) {Sr : Hy FieldM}
    (packed : Ev (Packed δ Sr)) (b : Ev (Book W.ground W.θ L Sr)) :
    Reader W t Λ L (project Sr) Sr := by
  have w := packed_width d packed
  have m : ModelsOn (project Sr) Sr Set.univ := w.tame.models_shadowZ
  exact ⟨s,b,read,⟨packed.mono (fun p => p.source),m,w.tame⟩,
    support_shell m read_decimal (packed.mono fun p => p.support),le,
    fun _ => (w.mono (Set.subset_univ _)).hol_shadowZ⟩

end

/-!
# Station on air

Runs the stationary sessions (Control Room seals), secures age zero,
routes the annual certificates and contributes the stationary step to
compact iteration. This file supplies the classes of Screen that are
the machine responsibility. The activation classes (Program, License)
are inputs. Supplies `Wink` for the main run's stationary limit.

Cuts:

* `Negative` carries one chosen dawning.
* `Rerun` ahead of year zero.
* `Doors` for admission.
* `Cut` carries one chosen renewal.

Convergence after the run: see `Chronicle`; `Settles` for the smooth
passage through the real, summable certificates. We use the secular Y
budget plus the elliptic perturbation bound to identify the limit of
rendered metrics.
-/

section

open Ultra ZoomCalc

open Stage Silo
open Cal EE.Spot Ell
open scoped Matrix.Norms.Elementwise ContDiff
open scoped FastInstances FastInstances.Elementwise

lemma blank_reserved [Zoom] [Request] [Design] [Forecast] [Cal.ZoomTheory]
    {d : Dial} (arm : d.Armed) (A : Arena) (seed : Cloth K) :
    Reserved d A seed (.blank d.goal) := by
  have s : Stress (d.width 0) (A.probe 0) 0 := .zero
  refine ⟨s.toRegular,s.toKSymM,arm.ordered,fun _ _ _ hx => False.elim hx,
    fun _ _ => Set.empty_subset _,fun _ _ => Set.empty_subset _,?_,?_,?_,?_⟩
  · exact (show Price d.goal (0 : Cloth K) from .zero)
  · exact fun _ h => (h rfl).elim
  · intro i _ _ x _
    change Price _ (divDen seed 0 x)
    rw [div_zero,Pi.zero_apply]
    exact .zero
  · intro i _ lt
    change d.goal + 10*d.gain < d.ask i at lt
    exfalso
    karith [lt,d.ask_le i,d.gain_pos]

variable [Request] [Design] [Forecast] [Block]
    [Backdrop] [Vista] [Respond] [Threshold]

section
variable [DawnStock]

def balance : CheckTest := fun p _ s =>
  p.lane = .main →
  Receipt (localFund p.toSite) (yearMeter p.mark) (p.film s)

stage_check balance

def bridge : NoteTest := fun p _ s _ u =>
  p.lane = .main →
  Splice (localFund p.toSite) (yearMeter p.mark) (yearMeter p.next.mark)
    (p.film s) (p.next.film u)

stage_note bridge

variable [Script] [Cast] [NewStock]

def payload [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] : Hy (Film ℝ) :=
  ⟨(Scenario.point.film Hand.old).twin,NewStock.S⟩

stage_state 900000 payload

end

variable [KRespond]

/-! ## At dawn -/

section Matinee

variable [DawnProgram]
open DawnProgram

def matinee : Console where
  dial := opening
  toProgram := prog
  world := dawnWorld
  L := 0
  Λ := 0
  S := dawnGroundK.S
  Sr := dawnGround.S

/-- Cut on the session output. -/
class Negative [stock : DawnStock] : Prop where
  showtime : matinee.Print firstMeter.δ DawnStock.S

variable [Forecast.Ready] [AxK.Theory] [TransferTheory]
    [SealTheory] [BackdropFit] [CRToolsTheory] [HotTheory]

omit [Forecast.Ready] in
lemma opening_venue : matinee.seed = dawnVenueK := dawn_shop.rest

lemma opening_license [DawnLicense] : matinee.Licensed := by
  have e := dawn_prices.budget
  refine ⟨Dial.dawn_armed openingYear,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [opening_venue]; exact DawnLicense.toBooking
  · refine dawn_shop.home.mono ?_
    change clearanceFee ≤ opening.first
    karith [fee_pos,e]
  · exact dawn_shop.backed.mono fun b =>
      show Y _ _ _ (dawnGround.S - dawnGround.S) from
        (sub_self dawnGround.S).symm ▸ Y.zero.mono b.budget.le
  · change (reserveN : ℝ) * clearanceFee ≤ opening.first
    rwa [show (reserveN:ℝ) = 10^12 by norm_num [reserveN]]
  · rw [opening_venue]
    change Price _ (divDen dawnVenueK dawnGroundK.S)
    rw [BackdropFit.div]
    exact .zero
  · rw [opening_venue]; exact DawnLicense.reserved
  · exact fun h => (fee_pos.ne' h).elim

variable [BoxTheory]

section
variable [DawnLicense] [FilterTheory] [SessionTheory]

theorem opening_exists : ∃ Sr, matinee.Print firstMeter.δ Sr :=
  matinee.print opening_license first_metered.width dawn_prices.store

@[instance_reducible]
def makeNegativeStock : DawnStock := ⟨opening_exists.choose⟩

theorem negative_ok : Negative (stock := makeNegativeStock) :=
  letI := makeNegativeStock
  ⟨opening_exists.choose_spec⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Room.Station.makeNegativeStock
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Room.Station.negative_ok

end

variable [DawnStock] [Negative]
open Negative

local notation "w" => opening.width opening.N

omit [Forecast.Ready] [BoxTheory] [SealTheory] [BackdropFit] in
theorem lightbox : DawnHouse where
  light := showtime.reader.light fee_pos
  support := showtime.support
  close := showtime.change
  agree := fun _ hx => Ground.here hx

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Room.Station.lightbox

omit [Forecast.Ready] [BoxTheory] [AxK.Theory] [TransferTheory] [CRToolsTheory] [HotTheory] in
lemma midday : Reader dawnWorld w cosmos physical dawnS DawnStock.S :=
  showtime.reader.switch cosmos_read (secure.mono fun s => s.cosmo)

variable [ElemTheory]

omit [SealTheory] [BackdropFit] in
private lemma deposit {Λ : K} {L : Hy ℝ}
    (r : Reader dawnWorld w Λ L dawnS DawnStock.S)
    (cheap : Price (opening.start - opening.gain) Λ) :
    Ev (Edit dawnGround L DawnStock.S 0 dawnGround.S (s 220) (firstMeter.tank clearance)) := by
  have k := r.edit (showtime.income opening.N)
    (show Price _ (Λ-(0:K)) by rw [sub_zero]; exact cheap) showtime.change first_metered.X.inv
    (n := s 220) (by rw [neg_neg]; exact dawn_prices.update)
  exact (k.and dawn_prices.cost).mono fun b => b.1.mono le_rfl b.2

theorem program_at_dawn : DawnShow := by
  refine ⟨?_,showtime.reader.reel (d_rate.moderate.reads.pow _) ?_⟩
  · rw [← opening_venue]
    exact showtime.result
  · filter_upwards [deposit showtime.reader .zero, secure] with _ e s
    exact e.mono (by eprice []) ((firstMeter.cheap _).trans s.drift)

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Room.Station.program_at_dawn

local notation "gₘ" => dawnGroundK.kmist cosmos dawnS

omit [ElemTheory] in
lemma noon_jump : Price jump (gₘ - dawnMist) :=
  (midday.lip showtime.reader (by
    change Price _ (cosmos-0)
    rw [sub_zero]; exact cosmos_price)
    (by change Price _ (dawnS - dawnS); rw [sub_self]; exact .zero)).mono dawn_prices.jump

variable [ArcTheory] [Cal.ZoomTheory] [Warden.LowTheory]

lemma first_receipt : Ev (Receipt dawnFund firstMeter ⟨DawnStock.S,DawnStock.S⟩) := by
  have div := midday.div_switch showtime.reader noon_jump
    (showtime.result.div.mono dawn_prices.goal) dawn_prices.passes
  have high := midday.raw_div div first_metered.far dawn_prices.enough
  have save := deposit midday (cosmos_price.mono
    ((sub_le_self _ opening.gain_pos.le).trans dawn_prices.lambda))
  filter_upwards [secure,showtime.packed,save,high] with _ s p e h
  exact ⟨s,⟨p,e⟩,⟨p,e⟩, .refl _ _ _ _ firstMeter.cost.le,h⟩

/-- Ahead of year zero. -/
class Rerun : Prop where
  receipt : Ev (Receipt dawnFund firstMeter ⟨DawnStock.S,DawnStock.S⟩)
  models : ModelsOn dawnS DawnStock.S Set.univ
  warm : Warm firstTank (prog.arena.probe opening.N) gₘ
  close : Price jump (gₘ - dawnMist)

theorem rerun_ok [SlideTheory] : Rerun where
  receipt := first_receipt
  models := midday.matchS.models
  warm :=
    (midday.mono dawn_prices.store.le).warm_probed
      (showtime.terrain.track _ (Nat.le_add_right _ _))
      (showtime.watches_at le_rfl showtime.candidate)
      (fun e => (fee_pos.ne' e).elim)
  close := noon_jump

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Room.Station.rerun_ok

end Matinee

variable [Script] [Cast] [Bell] [AlmanacTables] [Aperture] [DawnStock]

open Stage.Scenario
attribute [local instance] Scenario.calendar
open Calendar (slip)

local notation "tank" => tankWidth (slip 0)
local notation "yr" => Slip.year (slip 0)
local notation "meter" => yearMeter Desk.here
local notation "due" => yearMeter Desk.here.next
local notation "priorFilm" => point.film Hand.old
local notation "hereFund" => localFund point.toSite
local notation "ReaderNow" => Reader current tank hall.lam point.hall.lam

/-! ## Admission at any age -/

section
variable [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand]

/-- Receipt data in K at the annual checkpoint. -/
structure Window : Prop extends Admission where
  receipt : Ev (Receipt hereFund meter priorFilm)
  reader : ReaderNow film.twin (priorFilm).twin
  fixed : Price (100 * Year.farPay yr) (divDen twinMist film.twin)

variable (m : lane = .main)
include m

omit [Aperture] in
lemma receipt_now [balance.Read] [DawnProgram] [Rerun] :
    Ev (Receipt hereFund meter priorFilm) := by
  by_cases z : (slip 0).age = 0
  · have h : First := ⟨m,z⟩
    filter_upwards [h.meter,h.raw_film Hand.old,Rerun.receipt] with _ u v g
    rwa [h.fund,u,v]
  filter_upwards [Hand.checkpoint,age_zero] with _ h e
  exact balance.Read.get _ _ _ (h (mt e.mp z)) m

variable [AxK.Theory] [TransferTheory] [CRToolsTheory] [HotTheory]

omit m [Cast] [Bell] [AlmanacTables] [DawnStock] [Hand] in
lemma Reader.broadcast {w} {S} {Sr : Hy FieldM}
    (r : Reader current w hall.lam point.hall.lam S Sr)
    (cash : Ev (Secure hereFund)) {z : Hy Meter}
    (save : Ev (Saved hereFund z Sr)) :
    Reel venue hall.d (ground.kmist hall.lam S) (point.ground.mist point.hall.lam Sr) :=
  r.reel (Calendar.scale_read.pow _)
    ((save.and cash).mono fun e => e.1.drift e.2)

variable [BackdropNoon] [FilterTheory] [Forecast.Ready]
    [ArcTheory] [Cal.ZoomTheory] [ElemTheory] [Warden.LowTheory] [KerrK.Theory]

lemma reopen (cash : Ev (Receipt hereFund meter priorFilm)) : Window := by
  have secure := cash.mono fun s => s.toSecure
  have base := cash.mono fun s => s.base
  have twin := cash.mono fun s => s.twin
  have shop := current_shop m secure
  have read {Sr : Hy FieldM} (save : Ev (Saved hereFund meter Sr)) : ReaderNow (project Sr) Sr :=
    reboot shop lam_read metered.width (space m).1
      (save.mono fun s => s.toPacked) ((save.and secure).mono fun p => p.1.book p.2)
  have rb := read base
  have rt := read twin
  have fixed := shadow_bound rt.constraint.models metered.far (cash.mono fun s => s.div)
  refine ⟨⟨rb.warm_plain,rt.warm_plain,rb.broadcast secure base,rt.broadcast secure twin,?_,
    (rt.clear fixed).mono prices_ok.clear⟩,cash,rt,fixed⟩
  exact (shadow_bound (rt.models_gap rb) metered.change
    (cash.mono fun s => s.change.metric.bound.now)).sub_symm

end

class Doors : Prop where
  open_now [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] : lane = .main → Window

section
variable [DawnProgram] [Rerun]

theorem doors_ok [AxK.Theory] [TransferTheory] [CRToolsTheory] [HotTheory]
    [BackdropNoon] [FilterTheory] [Forecast.Ready]
    [ArcTheory] [Cal.ZoomTheory] [ElemTheory] [Warden.LowTheory] [KerrK.Theory]
    [balance.Read] : Doors where
  open_now m := reopen m (receipt_now m)

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Room.Station.doors_ok

lemma premiere_now [Desk] [Desk.Compact] [Scenario] [Hand] (h : First) : Premiere := by
  have p (f : Hy FieldM) (e : Ev (f = DawnStock.S)) : project f = dawnS := by
    have k : ModelsOn dawnS f Set.univ :=
      fun _ hx y hy => (Rerun.models hx hy).congr (e.mono fun e => congrFun e.symm _)
    exact funext fun x => k.shadowZ_eq (Set.mem_univ x)
  have e := h.raw_film Hand.old
  have f : film = ⟨dawnS,dawnS⟩ :=
    congrArg₂ Film.mk (p (priorFilm).base (e.mono fun g => congrArg Film.base g))
      (p (priorFilm).twin (e.mono fun g => congrArg Film.twin g))
  refine ⟨h.ground_eq,f,?_,?_⟩
  · rw [h.width,twinMist,h.ground_eq,h.lambda,f]
    exact Rerun.warm
  · rw [h.slip_far,twinMist,h.ground_eq,h.lambda,f]
    exact Rerun.close

theorem box_ok [Doors] : BoxOffice where
  ticket m := (Doors.open_now m).toAdmission
  premiere m z := premiere_now ⟨m,z⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Room.Station.box_ok

end

/-! ## Running the renewal session -/

section

variable [Programmer]
open Programmer

section
variable [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand]

def night : Console where
  dial := renewal
  toProgram := program
  world := current
  L := point.hall.lam
  Λ := hall.lam
  S := film.twin
  Sr := (priorFilm).twin

lemma late_license [Cal.ZoomTheory] [Forecast.Ready]
    (m : lane = .main) (morn : Window) (l : ReturnBooking) :
    night.Licensed := by
  refine ⟨Dial.renew_armed,l.toBooking,morn.reader.mono prices_ok.first,
    morn.receipt.mono (fun e => e.twin.y),(space m).2,morn.fixed.mono prices_ok.start,?_,?_⟩
  · change Reserved renewal program.arena twinMist program.reserve
    rw [l.no_reserve]
    exact blank_reserved Dial.renew_armed _ _
  · intro e
    refine ⟨l.no_motion (zero_late e),?_⟩
    change renewal.goal ≤ program.reserve.fee
    rw [l.no_reserve]; exact le_rfl

/-- One successful renewal. -/
structure Take (Sr : Hy FieldM) : Prop extends Window where
  next : Ev (Receipt hereFund due ⟨(priorFilm).twin,Sr⟩)
  splice : Ev (Splice hereFund meter due priorFilm ⟨(priorFilm).twin,Sr⟩)
  session : Session renewal program.arena twinMist ground hall.lam program.load
    program.reserve (project Sr) (ground.kmist hall.lam (project Sr))
  reel : Reel venue hall.d (ground.kmist hall.lam (project Sr))
    (point.ground.mist point.hall.lam Sr)

end

class Cut [stock : NewStock] : Prop where
  success [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] :
    lane = .main → Take NewStock.S

variable [Cal.ZoomTheory] [Forecast.Ready]
    [AxK.Theory] [TransferTheory] [CRToolsTheory] [HotTheory] [BoxTheory] [ElemTheory]

section
variable [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand]

lemma record_take {Sr : Hy FieldM} (morn : Window) (l : ReturnBooking)
    (p : night.Print (due).δ Sr) : Take Sr := by
  have edit := p.reader.edit (p.income night.N)
    (by rw [sub_self]; exact .zero) p.change next_metered.change prices_ok.egress
  have div := p.reader.raw_div p.result.div next_metered.far prices_ok.high
  have wick := p.reader.raw_inner (p.price_inner l.no_reserve l.inner)
    next_metered.change prices_ok.wick
  have fast := next_metered.X.comp metered.X (neg_lt_neg prices_ok.fast)
  have width := metered.width.compare next_metered.width
    ((prices_ok.first.trans (encore.first_le_width _)).trans_lt prices_ok.width)
  have next : Ev (Receipt hereFund due ⟨(priorFilm).twin,Sr⟩) := by
    filter_upwards [morn.receipt,p.packed,edit,div,fast,width,next_metered.menu]
      with _ r q e d f w menu
    refine r.advance f ?_ w q ?_ d
    · rw [menu]; exact order_next
    · rw [menu]; exact e
  exact ⟨morn,next,(morn.receipt.and wick).mono (fun e => ⟨e.1,rfl,e.2⟩),p.result,
    p.reader.broadcast (next.mono fun r => r.toSecure) (next.mono fun r => r.twin)⟩

end

variable [Doors] [License] [FilterTheory] [SessionTheory]

lemma take_exists [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] :
    ∃ Sr, lane = .main → Take Sr := by
  by_cases m : lane = .main
  · have morn := Doors.open_now m
    have l := License.booking m
    obtain ⟨Sr,p⟩ := night.print (late_license m morn l) next_metered.width prices_ok.width
    exact ⟨Sr, fun _ => record_take morn l p⟩
  · exact ⟨0,fun h => (m h).elim⟩

@[instance_reducible]
def makeNewStock : NewStock where
  S := take_exists.choose

theorem cut_ok : Cut (stock := makeNewStock) :=
  letI := makeNewStock
  { success := take_exists.choose_spec }

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Room.Station.makeNewStock
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Room.Station.cut_ok

end

/-! ## On the bus -/

variable [NewStock]

section
variable [Written] [payload.Packed]

omit [Backdrop] [Vista] [Respond] [Threshold] [KRespond] [Bell] [AlmanacTables] [Aperture] in
lemma film_next [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] :
    Ev (point.next.film Written.new = payload) := by
  filter_upwards [Scenario.stage] with _ z
  have h : point.next.mark.i ≠ 0 := by change Desk.here.i + 1 ≠ 0; omega
  rw [Input.film,ite_eq_right h]
  exact Bus.get_eq payload.Packed.eqn

variable [Programmer] [Cut]

theorem check_ok : balance.Write where
  done := by
    intro _ _ _ _ _
    by_cases m : lane = .main
    · filter_upwards [(Cut.success m).next,film_next] with _ h e _
      rw [e]; exact h
    · exact .of_forall fun [_] me => (m me).elim

theorem note_ok : bridge.Write where
  done := by
    intro _ _ _ _ _
    by_cases m : lane = .main
    · filter_upwards [(Cut.success m).splice,film_next] with _ h e _
      rw [e]; exact h
    · exact .of_forall fun [_] me => (m me).elim

theorem after_ok : After where
  shows m := by
    have t := Cut.success m
    constructor
    · intro x hx y hy
      refine (t.twinReel.models hx hy).congr ?_
      filter_upwards [film_next] with _ e
      rw [Input.baseMist,e]
      rfl
    · intro x hx y hy
      refine (t.reel.models hx hy).congr ?_
      filter_upwards [film_next] with _ e
      rw [Input.twinMist,e]
      rfl

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Room.Station.check_ok
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Room.Station.note_ok
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Room.Station.after_ok

end

theorem screening_ok [Programmer] [Cut] : Screening where
  session m := (Cut.success m).session
  reel m := (Cut.success m).reel

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Room.Station.screening_ok

end

open Ultra ZoomCalc Stage Silo
open Cal EE.Spot Ell
open scoped Matrix.Norms.Elementwise ContDiff
open scoped FastInstances FastInstances.Elementwise
open Filter Topology

/-! ## Smooth convergence -/

def Settles (f : ℕ → FieldM) (F : FieldM) (x : V 4) : Prop :=
  ∀ j, Tendsto (fun i => iteratedFDeriv ℝ j (f i) x) atTop (𝓝 (iteratedFDeriv ℝ j F x))

section

variable {f : ℕ → FieldM} {F : FieldM}

theorem settles_exists {b : ℕ → ℝ} {k : ℕ → ℕ}
    (fold : ∀ n, Folded (f n))
    (bill : ∀ n, Ticket (f (n+1) - f n) (k n) (b n))
    (sum : Summable b) (up : Tendsto k atTop atTop) :
    ∃ F, ContDiff ℝ ∞ F ∧ ∀ x, Settles f F x := by
  let g := fun n => f (n+1) - f n
  have h (n) : Folded (g n) := (fold _).sub (fold n)
  choose z hz max using fun (j n : ℕ) => (h n).argmax j
  let v := fun j n => ‖iteratedFDeriv ℝ j (g n) (z j n)‖
  have summable (j : ℕ) (_ : (j : ℕ∞) ≤ ⊤) : Summable (v j) := by
    apply sum.of_norm_bounded_eventually_nat
    filter_upwards [up.eventually (eventually_ge_atTop j)] with n hn
    simpa [v] using bill n j hn (z j n)
  let R : FieldM := fun x => ∑' n, g n x
  have smooth : ContDiff ℝ ∞ R :=
    contDiff_tsum (fun n => (h n).cd) summable (fun j n x _ => max j n x)
  refine ⟨f 0 + R,(fold 0).cd.add smooth,fun x j => ?_⟩
  have low (n) := ((fold n).cd.of_le (lower_order j)).contDiffAt (x := x)
  have s : HasSum (fun i => iteratedFDeriv ℝ j (g i) x) (iteratedFDeriv ℝ j R x) := by
    have e : iteratedFDeriv ℝ j R x = _ :=
      iteratedFDeriv_tsum_apply (fun n => (h n).cd) summable
        (fun j n x _ => max j n x) le_top x
    rw [e]
    exact ((summable j le_top).of_norm_bounded (fun n => max j n x)).hasSum
  simp_rw [g,iteratedFDeriv_sub_apply (low _) (low _)] at s
  rw [iteratedFDeriv_add_apply (low _) (smooth.of_le (lower_order j)).contDiffAt]
  simpa only [Finset.sum_range_sub (fun n => iteratedFDeriv ℝ j (f n) x),add_sub_cancel] using
    s.tendsto_sum_nat.const_add (iteratedFDeriv ℝ j (f 0) x)

variable {x : V 4}

lemma Settles.app (h : Settles f F x) (j : ℕ) (v : Fin j → V 4) :
    Tendsto (fun n => iteratedFDeriv ℝ j (f n) x v) atTop (𝓝 (iteratedFDeriv ℝ j F x v)) :=
  ((ContinuousMultilinearMap.apply ℝ _ _ v).continuous.tendsto _).comp (h j)

lemma Settles.point (h : Settles f F x) : Tendsto (fun n => f n x) atTop (𝓝 (F x)) := by
  simpa using h.app 0 0

lemma Settles.grad (h : Settles f F x) (first : ∀ i, niceM (f i) x) (last : niceM F x) (i) :
    Tendsto (fun n => dm (f n) x i) atTop (𝓝 (dm F x i)) := by
  simp_rw [dm_real (first _),dm_real last]
  simpa only [iteratedFDeriv_one_apply,pd] using! h.app 1 (fun _ => Pi.single i 1)

private lemma entry {A : ℕ → Mat 4 4} {B} (h : Tendsto A atTop (𝓝 B)) (i j) :
    Tendsto (fun n => A n i j) atTop (𝓝 (B i j)) :=
  ((show Continuous (fun m : Mat 4 4 => m i j) by fun_prop).tendsto _).comp h

lemma Settles.connection (h : Settles f F x)
    (first : ∀ i, IsMetricAt (f i) x) (last : IsMetricAt F x) (i j k) :
    Tendsto (fun n => christ (f n) x i j k) atTop (𝓝 (christ F x i j k)) := by
  have der s := h.grad (fun i => (first i).nice) last.nice s
  have inv : Tendsto (fun n => (f n x)⁻¹) atTop (𝓝 (F x)⁻¹) :=
    (continuousAt_matrix_inv _ (by
      simpa only [Ring.inverse_eq_inv'] using continuousAt_inv₀ last.det_ne)).tendsto.comp h.point
  unfold christ EE.christ
  exact tendsto_const_nhds.mul (tendsto_finsetSum _ fun a _ => (entry inv i a).mul
    (((entry (der j) k a).add (entry (der k) j a)).sub (entry (der a) j k)))

lemma Settles.div {g G} (hf : Settles f F x) (hg : Settles g G x)
    (first : ∀ i, niceM (f i) x) (last : niceM F x)
    (start : ∀ i, IsMetricAt (g i) x) (fin : IsMetricAt G x) :
    Tendsto (fun n => divDen (g n) (f n) x) atTop (𝓝 (divDen G F x)) := by
  unfold divDen EE.divDen
  exact tendsto_pi_nhds.mpr fun i =>
    (tendsto_finsetSum _ fun a _ => entry (hf.grad first last a) a i).add
    (tendsto_finsetSum _ fun a _ => tendsto_finsetSum _ fun b _ =>
      (hg.connection start fin i a b).mul (entry hf.point a b))

end

lemma y_limit {f : ℕ → FieldM} {F : FieldM} {h} {b : ℕ → ℝ} {B}
    (settle : ∀ x, Tendsto (fun i => f i x) atTop (𝓝 (F x)))
    (cost : Tendsto b atTop (𝓝 B)) (bill : ∀ᶠ i in atTop, Y 0.01 h (b i) (f i)) :
    Y 0.01 h B F where
  bound x hx := le_of_tendsto_of_tendsto
    (tendsto_const_nhds.mul (settle x).norm) cost (bill.mono fun _ r => r.bound x hx)
  holder x hx y hy := le_of_tendsto_of_tendsto
    (tendsto_const_nhds.mul ((settle x).sub (settle y)).norm)
    (cost.mul tendsto_const_nhds) (bill.mono fun _ r => r.holder x hx y hy)

lemma y_converges {f : ℕ → FieldM} {F : FieldM} {h} {b : ℕ → ℝ}
    (settle : ∀ x, Tendsto (fun i => f i x) atTop (𝓝 (F x)))
    (cost : Summable b)
    (bill : ∀ n, Y 0.01 h (b n) (f (n+1) - f n)) :
    ∃ r : ℕ → ℝ, Tendsto r atTop (𝓝 0) ∧ ∀ i, Y 0.01 h (r i) (f i - F) := by
  let c (n : ℕ) := ∑ i ∈ Finset.range n, b i
  have t := cost.hasSum.tendsto_sum_nat
  refine ⟨fun i => (∑' n, b n) - c i, ?_,fun i => ?_⟩
  · simpa only [sub_self] using (t.const_sub (∑' n, b n))
  refine y_limit (f := fun j => f i - f j) (fun x => tendsto_const_nhds.sub (settle x))
    (t.sub_const _) ?_
  filter_upwards [eventually_ge_atTop i] with j hj
  change Y _ _ (c j - c i) _
  induction j,hj using Nat.le_induction with
  | base => rw [sub_self,sub_self]; exact Y.zero
  | succ j hj IH =>
    have e := IH.add (bill j).neg
    rw [neg_sub,sub_add_sub_cancel] at e
    rw [show c (j+1) = c j + b j from Finset.sum_range_succ _ _,add_sub_right_comm]
    exact e

/-! ## After all years -/

open Ax Matrix in
lemma sym_limit {f : ℕ → FieldM} {F : FieldM}
    (g : ∀ x, Tendsto (fun i => f i x) atTop (𝓝 (F x)))
    (s : ∀ i, SymM (f i)) : SymM F where
  symm x := tendsto_nhds_unique (((show Continuous (transpose : Mat 4 4 → _) by fun_prop).tendsto _).comp (g x))
    ((g x).congr (fun i => ((s i).symm x).symm))
  toric x := {
    time := fun _ => tendsto_nhds_unique (g _) ((g x).congr (fun i => ((s i).toric x).time _ |>.symm))
    axial := fun _ => tendsto_nhds_unique (g _)
      (((tendsto_const_nhds.mul (g x)).mul tendsto_const_nhds).congr
        (fun i => ((s i).toric x).axial _ |>.symm))
  }
  rev x := tendsto_nhds_unique (g _)
    (((tendsto_const_nhds.mul (g x)).mul tendsto_const_nhds).congr
      (fun i => ((s i).rev x).symm))

variable [Request] [Design] [Forecast] [Block] [Backdrop] [Vista]
    [Respond] [Threshold] [Script] [Play] [MainEnv] [MainLog] [DawnStock]

variable [UIdx]

def plate (n : ℕ) : Meter := yearMeter (Play.main n).mark
def filmAt (n : ℕ) : Film ℝ := (Play.main n).film (MainLog.data.state n)

structure Chronicle : Prop where
  records (n : ℕ) : Splice dawnFund (plate n) (plate (n+1)) (filmAt n) (filmAt (n+1))

namespace Chronicle

abbrev record (n : ℕ) := (filmAt n).twin
local notation "G" => dawnGround
local notation "Core" => dawnGround.cr physical
local notation "DriftOf" => fun S => dawnGround.mist physical S - dawnGround.venue
abbrev order (n : ℕ) := (plate (n+1)).page.v 220
abbrev charge (n : ℕ) := (plate (n+1)).change

variable (h : Chronicle)

section
omit [Backdrop] [Vista] [Respond] [Threshold] [MainLog] [Script] [DawnStock]

lemma sums : Summable (fun n => (plate n).X⁻¹) := by
  let a := Play.album .main
  refine Summable.of_nonneg_of_le (fun n => (inv_pos.mpr (plate n).pos).le) ?_
    (summable_geometric_of_lt_one
      (inv_pos.mpr (zero_lt_one.trans a.one_lt_start)).le (inv_lt_one_of_one_lt₀ a.one_lt_start))
  intro n
  rw [inv_pow]
  exact inv_anti₀ (pow_pos (zero_lt_one.trans a.one_lt_start) _)
    ((pow_le_pow_right₀ a.one_lt_start.le (Nat.le_succ n)).trans (a.start_pow_le_X le_rfl))

lemma charge_sum : Summable charge :=
  Summable.of_nonneg_of_le (fun n => (plate (n+1)).cost.le) (fun n => (plate (n+1)).bound)
    ((summable_nat_add_iff (f := fun i => (plate i).X⁻¹) 1).mpr sums)

lemma order_up : Tendsto order atTop atTop :=
  ((Play.album .main).sched.grow (q := 220) (by decide)).comp
    (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))

end

include h

lemma secure : Secure dawnFund := (h.records 0).toSecure

lemma saved (n) : Saved dawnFund (plate n) (record n) := (h.records n).twin

lemma edit (n) : Edit G physical (record (n+1)) physical (record n) (order n) (charge n) := by
  have k := (h.records (n+1)).change
  rw [(h.records n).link] at k
  exact k

lemma book (n) : Book G clearance physical (record n) := (h.saved n).book h.secure

lemma start : ∃ S, ContDiff ℝ ∞ S ∧ ∀ x, Settles record S x :=
  settles_exists (fun n => fold_source (h.book n).source)
    (fun n => (h.edit n).source.bound) charge_sum order_up

structure Arrival (S : FieldM) : Prop extends Book G clearance physical S where
  support : Function.support S ⊆ rawShell 0.35
  settles : ∀ x, Settles record S x

theorem arrival : ∃ S, Arrival S := by
  obtain ⟨S,cd,p⟩ := h.start
  have t (x) := (p x).point
  have k : Function.support S ⊆ rawShell 0.35 := by
    intro x ne
    by_contra out
    exact ne (tendsto_nhds_unique (t x) (tendsto_const_nhds.congr
      fun n => Eq.symm (not_not.mp fun e => out ((h.saved n).support e))))
  have s : SourceM S :=
    ⟨sym_limit t (fun n => (h.book n).source.toSymM),cd,
      fun _ e => raw_ring (raw_expand (k e) (by karith))⟩
  have y := y_limit (f := fun n => record n - dawnGround.S)
    (F := S - dawnGround.S) (fun x => (t x).sub tendsto_const_nhds) tendsto_const_nhds
    (Eventually.of_forall fun n => (h.book n).secular)
  exact ⟨S,⟨h.secure.toBacked,h.secure.cosmo,s,y⟩,k,p⟩

variable {S : FieldM} (a : Arrival S)
include a

lemma core_point {x} (hx : x ∈ belt) :
    Tendsto (fun n => Core (record n) x) atTop (𝓝 (Core S x)) := by
  obtain ⟨r,t,y⟩ := y_converges (fun x => (a.settles x).point)
    charge_sum (fun n => (h.edit n).y)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have bound : Tendsto (fun n => tax dawnGround.h * r n) atTop (𝓝 0) := by
    simpa using t.const_mul (tax dawnGround.h)
  exact squeeze_zero (fun _ => norm_nonneg _)
    (fun n => ((h.book n).perturb a.toBook (by rw [sub_self,abs_zero]; exact (y n).nonneg)
      (y n)).bound x hx) bound

lemma field_point (x) :
    Tendsto (fun n => DriftOf (record n) x) atTop (𝓝 (DriftOf S x)) := by
  by_cases hx : x ∈ rawShell 0.38
  · have g := h.core_point a (raw_belt (raw_ring (raw_expand hx (by karith))))
    exact (tendsto_const_nhds.add (tendsto_const_nhds.smul
      (g.sub tendsto_const_nhds))).sub tendsto_const_nhds
  · simp only [Pi.sub_apply,Ground.mist_dark hx]
    exact tendsto_const_nhds

omit a in
lemma folded (n) : Folded (DriftOf (record n)) := by
  change Folded (_ - dawnGround.venue)
  rw [← Ground.mist_rest (h.book n).venue]
  exact Ground.folded_mist_sub (h.book n).solid h.secure.home.solid

lemma field_settles : ∀ x, Settles (fun n => DriftOf (record n)) (DriftOf S) x := by
  have b (n) : Ticket (DriftOf (record (n+1)) - DriftOf (record n)) (order n) (charge n) := by
    simp only [sub_sub_sub_cancel_right]
    exact (h.edit n).metric.bound
  obtain ⟨F,_,p⟩ := settles_exists h.folded b charge_sum order_up
  exact (show F = DriftOf S from
    funext fun x => tendsto_nhds_unique (p x).point (h.field_point a x)) ▸ p

omit a in
lemma core_drift {x} (hx : x ∈ rawShell 0.36)
    {T} (b : Book G clearance physical T) (j : ℕ) :
    iteratedFDeriv ℝ j (Core T) x - iteratedFDeriv ℝ j dawnGround.venue x =
      iteratedFDeriv ℝ j (DriftOf T) x := by
  have xb := raw_belt (raw_ring (raw_expand hx (by karith)))
  have e : dawnGround.venue =ᶠ[𝓝 x] dawnGround.cr 0 dawnGround.S :=
    mem_of_superset (raw_nhds hx (by karith)) (fun _ hy => h.secure.venue hy)
  have cd := (niceM_real.mp (b.solid.metric x xb).nice).contDiffAt
  have cd' := (niceM_real.mp (h.secure.home.solid.metric x xb).nice).contDiffAt
  rw [← iteratedFDeriv_sub_apply (cd.of_le (lower_order j))
    ((cd'.congr_of_eventuallyEq e).of_le (lower_order j))]
  exact (((Ground.mist_in hx).symm.sub .rfl).iteratedFDeriv ℝ j).eq_of_nhds

lemma drift {x} (hx : x ∈ rawShell 0.36) (j : ℕ) (hj : j ≤ s 220) :
    ‖iteratedFDeriv ℝ j (Core S) x - iteratedFDeriv ℝ j dawnGround.venue x‖ ≤ d ^ s 799 := by
  rw [h.core_drift hx a.toBook]
  apply le_of_tendsto' (h.field_settles a x j).norm
  intro n
  have g := (h.saved n).edit.metric.bound j hj x
  rw [Ground.mist_rest h.secure.venue] at g
  exact g.trans (((plate n).cheap clearance).trans h.secure.drift)

lemma core_settles {x} (hx : x ∈ rawShell 0.36) :
    Settles (fun n => Core (record n)) (Core S) x := by
  intro j
  have g := h.field_settles a x j
  simp only [← h.core_drift hx a.toBook, ← h.core_drift hx (h.book _)] at g
  simpa using! g.add_const (iteratedFDeriv ℝ j dawnGround.venue x)
lemma div : divDen (Core S) S = 0 := by
  funext x
  have nice {T} (t : SourceM T) : niceM T x :=
    niceM_real.mpr (Eventually.of_forall fun _ => t.cd.contDiffAt)
  by_cases hx : x ∈ rawShell 0.36
  · have xb := raw_belt (raw_ring (raw_expand hx (by karith)))
    have hd := (a.settles x).div (h.core_settles a hx)
      (fun n => nice (h.book n).source) (nice a.source)
      (fun n => (h.book n).solid.metric _ xb) (a.solid.metric _ xb)
    apply tendsto_nhds_unique hd
    apply squeeze_zero_norm (a := fun n => (plate n).X⁻¹) _ sums.tendsto_atTop_zero
    exact fun n => ((h.records n).div x).trans (plate n).far_bound
  · have e : S =ᶠ[𝓝 x] 0 :=
      mem_of_superset ((raw_closed _).isOpen_compl.mem_nhds hx) fun _ hy =>
        not_not.mp fun he => hy (raw_expand (a.support he) (by karith))
    have dm (i) : dm S x i = 0 := by
      rw [dm_real (nice a.source),pd,e.fderiv_eq]; simp
    funext i
    simp [divDen,EE.divDen,dm,e.eq_of_nhds]

lemma wick {x} (hx : Ax.srad x ≤ 2.88) : S x = 0 :=
  tendsto_nhds_unique ((a.settles x).point.comp (tendsto_add_atTop_nat 1))
    (squeeze_zero_norm (fun n => (h.records n).wick x hx) charge_sum.tendsto_atTop_zero)

theorem after_run [Aperture] : AfterRun S where
  safe := a.toBook.safe
  div := h.div a
  source_inner _ := h.wick a
  gauge_inner := h.secure.inner
  base x hx := (tendsto_add_atTop_iff_nat 1).mp
    ((h.core_settles a hx).point.congr fun n => by
      change _ = dawnGround.mist physical (filmAt (n+1)).base x
      rw [(h.records n).link]; exact (Ground.mist_in hx).symm.eq_of_nhds)
  twin _ hx := (h.core_settles a hx).point.congr fun _ => (Ground.mist_in hx).symm.eq_of_nhds
  drift j hj _ hx := h.drift a hx j hj

end Chronicle

omit [UIdx]

variable [bridge.Read]

theorem chronicle : Ev Chronicle := by
  filter_upwards [MainLog.sound] with _ s
  constructor
  intro n
  have e := bridge.Read.get _ _ _ _ _ (s n (by omega)).note rfl
  have next : (Play.main n).next = Play.main (↑(n+1:ℕ)) := by
    rw [Nat.cast_add,Nat.cast_one]; rfl
  change Splice _ _ (yearMeter (Play.main n).next.mark) _
    ((Play.main n).next.film (MainLog.data.state ((n:ℤ)+1))) at e
  rw [next,← Nat.cast_add_one] at e
  exact e

variable [Aperture]

theorem a_solution : ∃ S : Hy FieldM, Ev (AfterRun S) :=
  ev_exists.mp (chronicle.mono fun h => by
    obtain ⟨S,a⟩ := h.arrival
    exact ⟨S,h.after_run a⟩)

@[instance_reducible]
def makeWink : Wink := ⟨a_solution.choose,a_solution.choose_spec⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Room.Station.makeWink

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Station
