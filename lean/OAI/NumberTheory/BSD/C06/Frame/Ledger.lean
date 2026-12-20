module

public import OAI.NumberTheory.BSD.C06.Frame.Radio
public import OAI.NumberTheory.BSD.C06.Poly.EulerAPI
public import OAI.NumberTheory.BSD.C06.Lex.Length
import OAI.NumberTheory.BSD.C06.Poly.EulerMore
import OAI.NumberTheory.BSD.AG.Widths.Rename
import OAI.NumberTheory.BSD.C06.LexCut.Grid
import OAI.NumberTheory.BSD.C06.Poly.Nonneg
import OAI.NumberTheory.BSD.C06.Poly.Topology
import OAI.NumberTheory.BSD.C06.Poly.Change
import OAI.NumberTheory.BSD.C06.LexCut.Pre
import OAI.NumberTheory.BSD.Prob.Label.Stage

noncomputable section
@[expose] public section
open scoped ComplexOrder
open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage OAI.NumberTheory.ShaFiniteness.Stage.Obj OAI.NumberTheory.RankCircuits.EC OAI.NumberTheory.HeckeWeil.AR MeasureTheory

namespace OAI.NumberTheory.BSD.C06.Frame

/-! ## Polynomial prerequisites -/

theorem wProp : WProp where
  small := dflt_small
  quarter_small := quarter_small
  pd_nonneg h := h.nonneg
  compact ad := EP.isCompact_nonneg (dflt_valid ad).pd
  secondCountable _ := inferInstance
  mono h _ _ _ _ := h.le
  ext_le {s} ad {P Q} hp hq h hz := by
    symm
    have hv := quarter_valid ad
    refine sub_eq_zero.mp ((hq.sub hp).interior_zero_good ad hv.pd hv.pd
      (U := quarter s) (by rw [EP.Poly.sub_apply, hz, sub_self]) ?_)
    intro Z hZ hlo hhi
    rw [EP.Poly.sub_apply, sub_nonneg]
    refine h _ ⟨hv.good.add hZ.1, hlo, ?_⟩
    rw [← sub_nonneg, ← sub_sub, sub_quarter]
    exact hhi.nonneg
  cut := EP.cut_apply
  restrict_real s _ h := h.restrict s
  restrict_nonneg s _ h := by rw [← pullW_proj]; exact pullW_nonneg _ h
  rename_small := rename_small
  rename_diag := renameW_diag
  rename_in := renameW_in
  rename_comp := renameW_comp
  rename_congr := renameW_congr
  rename_split f _ _ _ _ h k := renameW_split f h k
  rename_id := renameW_id

private lemma diagAffine (s : Scope) (U : Width) (p : EP.Poly) : DiagAffine s U p := by
  intro d _ i _
  have ha (r : ℝ) :
      p (U + d + r • i.sq) = p (U + d) + r * (p (U + d + i.sq) - p (U + d)) :=
    p.affine i.sqRow _ _
  have eq : 2 • i.sq = (2 : ℝ) • i.sq := by simp [two_smul]
  rw [eq, ha, add_assoc (U+d), ← add_smul, ha]
  ring

theorem cutLaw [LexLength] : CutLaw where
  join X Y h W hw := X.sup_eval Y (h W hw.gin hw.pd)
  pd {C} _ {E s L} X p r W h V hv d := by
    refine X.sub.good_of_diagAffine hv ?_
    refine (diagAffine s V (r • EP.shift (W - dflt s) • p)).congr ?_
    intro D hD
    have h' := Valid.diag (U := V) ⟨hv.1,d⟩ hD
    rw [EP.Poly.smul_apply, EP.shift_apply, add_comm (W - dflt s),
      ← winW_eq W h'.supp]
    rw [X.sub_eval_vol, h _ h']

open AG
variable {s t : Scope} {U V W : Width} {f : Axis → Axis}
variable {σ τ : Type} {u v : Pattern σ}
variable {E : Geo} {R : RankStage} {A : R.C.Obj}

lemma ext_valid (ad : AllDiv s) {p q : EP.Poly} (hp : p.On s) (hq : q.On s)
    (h : ∀ W, Valid s W → p W = q W) : p = q :=
  have := wProp
  ext_small ad hp hq fun W hw => h W hw.valid

lemma pre_graph (hf : Renames s f) (p : EP.Poly) (W) :
    EP.pre (graphW s f) p W = p (renameW s f W) :=
  EP.pre_star hf.realSubst hf.star_realSubst p W

lemma renameEq (hf : Renames u.scope f) : RenameEq u.scope (u.rename f).scope f :=
  ⟨hf,(u.scope_rename hf).symm⟩

namespace Model

variable (m : Model E R s A)

lemma on : m.euler.On s := m.lex.volEuler_on

lemma good (h : Valid s W) : m.lex.Good W := m.pd W h.gin h.pd

variable [EP.EulerAPI]

lemma euler_eval (h : Valid s W) : m.euler W = (m.lex.eval W).vol :=
  m.lex.volEuler_eval (m.good h)

lemma euler_dflt : m.euler (dflt s) = A.vol :=
  (m.euler_eval (dflt_valid m.ad)).trans m.point.vol_eq.symm

lemma nonneg : m.euler.Nonneg 0 := m.pd.volEuler_nonneg m.ad

variable [stage.GradeAPI]

lemma freeze_euler (h : t ⊆ s) (W) :
    (m.freeze h).euler W = m.euler (winW t (dflt s) W) := by
  have := wProp
  let p := EP.shift (dflt s - dflt t) • m.euler
  have ev (V) : EP.cut t p V = m.euler (winW t (dflt s) V) := by
    rw [EP.cut_apply, EP.shift_apply, add_comm, winW, pullW_proj]
  have eq : (m.freeze h).euler = EP.cut t p := by
    refine ext_valid (m.ad.mono h) (m.freeze h).on (cut_on _ _) fun V hv => ?_
    rw [ev, m.euler_eval ((tail_dflt m.ad h).win_valid hv), euler_eval _ hv]
    rfl
  rw [eq, ev]

lemma placed_euler (h : RenameEq t s f) (W) :
    (m.placed h).euler W = m.euler (renameW t f W) := by
  have eq : (m.placed h).euler = EP.pre (graphW t f) m.euler := by
    refine ext_valid (m.placed h).ad (m.placed h).on
      (EP.pre_on h.toRenames.realSubst FMat.Rows.graph _) fun V hv => ?_
    have k := hv.rename h.toRenames
    rw [h.image] at k
    rw [pre_graph h.toRenames, m.euler_eval k, euler_eval _ hv, ← placed_wt h]
    rfl
  rw [eq, pre_graph h.toRenames]

end Model

namespace Tape

section
variable [EP.EulerAPI] [stage.GradeAPI]

lemma Diagonal.freeze {m : Model E R v.scope A} (h : Diagonal v m) (k : u ≤ v) :
    Diagonal u (m.freeze (Pattern.scope_mono k)) := by
  intro x
  let y := (u.scope : Set Axis).piecewise x (fun _ => 1 / 2)
  have d := Pattern.disjoint_sdiff k
  have h₁ : Set.EqOn y x u.scope := fun _ hi => Set.piecewise_eq_of_mem _ _ _ hi
  have h₂ : Set.EqOn y (fun _ => 1 / 2) (v \ u).scope :=
    fun _ hi => Set.piecewise_eq_of_notMem _ _ _ (Finset.disjoint_right.mp d hi)
  have val : diagVal v y = diagVal u x := by
    rw [← Pattern.union_sdiff k, diagVal_union d, diagVal_congr u h₁,
        diagVal_congr _ h₂, diagVal_half, mul_one]
  have w : winW u.scope (dflt v.scope) (diagW u.scope x) = diagW v.scope y := by
    rw [winW_eq _ (diagW_in ..), ← Pattern.union_sdiff k, Pattern.scope_union d,
        dflt_union d, add_sub_cancel_left, diagW_union d, diagW_congr h₁, diagW_congr h₂]
    rfl
  rw [Model.freeze_euler, w, h, val]

lemma Diagonal.placed {m : Model E R (u.rename f).scope A}
    (h : Diagonal (u.rename f) m) (hf : Renames u.scope f) :
    Diagonal u (m.placed (renameEq hf)) := by
  intro x
  let y := x ∘ Function.invFunOn f u.scope
  have e : Set.EqOn (y ∘ f) x u.scope :=
    fun _ hi => congrArg x (hf.inj.leftInvOn_invFunOn hi)
  rw [Model.placed_euler, ← diagW_congr e, renameW_diag hf, ← Pattern.scope_rename hf,
      h, diagVal_rename hf, diagVal_congr _ e]

lemma place [EncodeAPI] [MarkAPI] (m : Model E R v.scope A) (hd : Diagonal v m)
    (hf : Renames u.scope f) (k : u.rename f ≤ v) :
    ∃ p : Model E R u.scope A, Diagonal u p ∧
      EP.shift (dflt u.scope) • p.euler =
        EP.pre (graphW u.scope f) (EP.shift (dflt v.scope) • m.euler) ∧
      ∀ e : Edge, e.scope ⊆ u.scope → p.profile e = m.profile (e.rename f) := by
  refine ⟨_,(hd.freeze k).placed hf, EP.Poly.ext fun W => ?_, fun e he => ?_⟩
  · rw [pre_graph hf, EP.shift_apply, EP.shift_apply, Model.placed_euler, Model.freeze_euler,
        renameW_add, renameW_dflt hf, Pattern.scope_rename hf,
        winW_dflt_add _ (renameW_in ..)]
  · rw [Model.placed_profile _ _ he, Model.freeze_profile]
    rw [Edge.scope_rename (hf.mono he), Pattern.scope_rename hf]
    exact Finset.image_subset_image he

end

variable {T : Tape E R σ A} {m : Model E R s A}

lemma Fits.euler [Locality] (h : T.Fits u m) (r : T.Realizes) (hs : u.scope = s) :
    m.euler = T.state u := by
  subst s
  obtain ⟨a,_⟩ := h.iso (r.fits u) rfl
  exact a.volEuler_eq.trans (r.model_euler u)

lemma Realizes.mass_state [EP.EulerAPI] (r : T.Realizes) : mass T.state = A.vol := by
  rw [mass, ev_apply, ← r.model_euler ∅]
  simpa only [Pattern.scope_empty, dflt_empty] using (r.model ∅).euler_dflt

lemma Diagonal.congr {n : Model E R s A} (h : Diagonal u m) (eq : m.euler = n.euler) :
    Diagonal u n := fun x => by rw [← eq, h]

lemma Fits.diagonal [Locality] (h : T.Fits u m) (r : T.Strong) (hs : u.scope = s) :
    Diagonal u m := by
  subst s
  obtain ⟨n,hn,d⟩ := r.diag u
  exact d.congr ((hn.euler r.realizes rfl).trans (h.euler r.realizes rfl).symm)

lemma Strong.diag_state [Locality] [EP.EulerAPI] (h : T.Strong) : Diag T.state := by
  intro u x
  rw [h.realizes.mass_state, ← h.realizes.model_euler u]
  exact (h.realizes.fits u).diagonal h rfl x

lemma Realizes.strong [EP.EulerAPI] (r : T.Realizes) (k : T.Symmetric) (d : Diag T.state) :
    T.Strong :=
  ⟨k, fun u => ⟨_, r.fits u, fun x => by rw [r.model_euler u, d, r.mass_state]⟩⟩

section
variable [stage.GradeAPI] [EncodeAPI] [MarkAPI]

lemma Fits.placed (k : T.Symmetric) (h : T.Fits (u.rename f) m)
    (hf : RenameEq t s f) (hs : u.scope ⊆ t) :
    ∃ a, T.Fits u ((m.placed hf).rebase a) := by
  have hr := hf.toRenames.mono hs
  obtain ⟨a,ha,_⟩ := k u f hr
  refine ⟨a,fun e i hi => ?_⟩
  rw [Model.rebase_profile, Model.placed_profile _ _ ((u.scope_sub hi).trans hs),
    h ((Pattern.mem_rename hr).mpr ⟨_,hi,rfl⟩)]
  symm
  exact ha hi

variable [Locality] [EP.EulerAPI]

lemma Realizes.state (r : T.Realizes) (k : T.Symmetric) : IsState T.state where
  on u := by rw [← r.model_euler]; exact (r.model u).on
  nonneg u := by rw [← r.model_euler]; exact (r.model u).nonneg
  rename {u f} hf W := by
    obtain ⟨_,h⟩ := Fits.placed k (r.fits _) (renameEq hf) (Finset.Subset.refl _)
    rw [← h.euler r rfl, Model.rebase_euler, Model.placed_euler, r.model_euler]
  freeze {u v} d W hw := by
    have hu := Pattern.le_union_left d
    have h := ((r.fits _).mono hu).freeze (Pattern.scope_mono hu) (Finset.Subset.refl _)
    rw [← h.euler r rfl, Model.freeze_euler, winW_eq _ hw, r.model_euler, Pattern.scope_union d,
        dflt_union d, add_sub_cancel_left]

end

lemma Realizes.playable [GoodCompact] [EP.EulerAPI] (r : T.Realizes)
    {μ : Measure (Good σ)} [IsFiniteMeasure μ] (h : Represents T.state μ) :
    T.Playable μ :=
  fun u => ⟨_, r.fits u, fun W hw => by
    rw [h.tilt_one, ← r.model_euler, (r.model u).euler_eval hw]⟩

end Tape

theorem publisher [stage.GradeAPI] [EncodeAPI] [MarkAPI] [Locality] [EP.EulerAPI]
    [WProp] [GoodCompact] [Played] : Publisher where
  broadcast h := by
    obtain ⟨μ,_,hm⟩ := exists_law (h.realizes.state h.symmetric) h.diag_state
    obtain ⟨x,hx,rfl⟩ := Played.witness (h.realizes.playable hm)
    exact ⟨x,hx,hm⟩

end OAI.NumberTheory.BSD.C06.Frame

end

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage OAI.NumberTheory.ShaFiniteness.Stage.Obj OAI.NumberTheory.RankCircuits.EC OAI.NumberTheory.HeckeWeil.AR MeasureTheory

namespace OAI.NumberTheory.BSD.C06.Frame

variable {E : Geo} {R : RankStage} {σ : Type} {A B : R.C.Obj}
variable {s : Scope} {T : Tape E R σ A} {p : Cell A.Cut}

@[expose] public def Tape.slice (T : Tape E R σ A) (p : Cell A.Cut) :
    Tape E R σ p.yes.sub :=
  T.pull p.yes.incl

public class SliceLaw : Prop where
  strong {E : Geo} {R : RankStage} {σ : Type} {A : R.C.Obj}
      {T : Tape E R σ A} {p} :
    T.Strong → T.Eligible p → (T.slice p).Strong

public lemma Tape.Strong.slice [SliceLaw] (t : T.Strong) (e : T.Eligible p) :
    (T.slice p).Strong :=
  SliceLaw.strong t e

public lemma Tape.maps_slice (T : Tape E R σ A) (p : Cell A.Cut) :
    (T.slice p).Maps p.yes.incl T :=
  T.pull_maps _

public lemma Tape.Strong.mass_mono [Publisher] [Station] [Countable σ]
    {U : Tape E R σ B} {f : A ⟶ₒ B}
    (t : T.Strong) (u : U.Strong) (h : T.Maps f U) (hf : Function.Injective f) :
    t.label.mass = u.label.massOn f.range :=
  (t.intertwines u h).mass_mono hf

public lemma Tape.Strong.mass_slice [SliceLaw] [Publisher] [Station] [Countable σ]
    (t : T.Strong) (e : T.Eligible p) :
    (t.slice e).label.mass = t.label.massOn p.yes := by
  rw [(t.slice e).mass_mono t (T.maps_slice p) p.yes.incl_injective, Cut.range_incl]

private lemma iso_sub_proj {P : A.Cut} {Q : B.Cut} {f g}
    (a : A ≅ₒ B) (hf : Hom.IsProj f P) (hg : Hom.IsProj g Q)
    (sq : a.hom ∘ₒ f = g ∘ₒ a.hom) :
    ∃ b : P.sub ≅ₒ Q.sub, Q.incl ∘ₒ b.hom = a.hom ∘ₒ P.incl := by
  have range : (a.hom ∘ₒ P.incl).range = Q := by
    rw [Hom.range_comp, Cut.range_incl, ← hf.range, ← Hom.range_comp, sq, Hom.range_comp,
        Hom.range_eq_top.mpr a.surjective, Hom.map_top, hg.range]
  exact ⟨Hom.subIso (a.hom ∘ₒ P.incl) (fun _ _ e => P.incl_injective (a.injective e)) range, rfl⟩

private lemma Tape.Symmetric.slice (h : T.Symmetric) (e : T.Eligible p) :
    (T.slice p).Symmetric := by
  intro u f hf
  obtain ⟨a,h₁,t,h₂⟩ := h u f hf
  obtain ⟨b,sq⟩ := iso_sub_proj a p.isProj p.isProj
    (e.2 _ ⟨t,fun i j d => (h₂ i j d).maps⟩)
  have pull {i j k} (m : (T.profile i j).Matches a.hom (T.profile i k)) :
      ((T.slice p).profile i j).Matches b.hom ((T.slice p).profile i k) := by
    change (T.profile i j).pull p.yes.incl =
      ((T.profile i k).pull p.yes.incl).pull b.hom
    unfold Profile.Matches at m
    rw [m, ← Profile.pull_comp, ← Profile.pull_comp, sq]
  exact ⟨b, fun _ _ hi => pull (h₁ hi), t, fun i j d => pull (h₂ i j d)⟩

private lemma idempotent_cut {L : LexMod (widthChart E s) R.C}
    (h : L.GoodPD) {f : L.Hom L} (hf : f.comp f = f) :
    ∃ X : L.Cut, X.sub.GoodPD ∧ ∀ W, (f.eval W).IsProj (X.eval W) := by
  let X := (L.id - f).ker
  have proj U : (f.app U).IsProj (X.obj U) := by
    have e : (f.app U).IsProj (f.app U).range :=
      ⟨congrArg (fun g => g.app U) hf,rfl⟩
    change (f.app U).IsProj (1 - f.app U).ker
    rw [e.ker_one_sub]
    exact e

  have hx : f.comap X = ⊤ :=
    LexMod.Hom.comap_eq_top.mpr fun U => (proj U).range.le
  refine ⟨X, fun W hv pd => ?_, fun W => proj _⟩
  refine LexMod.Good.of_surjective (f.restrictTo X hx) ?_ (h W hv pd)
  intro U y
  exact ⟨y.1, Subtype.ext ((proj _).fix y.property)⟩

namespace Model

variable {m : Model E R s A} {n : Model E R s B}

open Copy

private lemma Extends.matches {f : A ⟶ₒ B} {j}
    (h : m.Extends n f j) (inj : ∀ W, Function.Injective (j.eval W)) (b : Edge) :
    (m.profile b).Matches f (n.profile b) := by
  have ker {ι} [Finite ι] (r : Row ι) :
      m.kernel r = (arrow ι f).comap (n.kernel r) := by
    rw [Model.kernel, Model.kernel, ← Hom.comp_comap, ← arrow_comp, ← h.point,
        arrow_comp, Hom.comp_comap, Row.ker, Row.ker, ← Hom.ker_comp _ (arrow ι (j.eval _)),
        ← r.natural, Hom.ker_comp, Hom.ker_eq_bot.mpr (inj _)]
    rfl
  apply Profile.matches_of_cut
  intro ι _ e r
  by_cases k : e.a.color = b.a.color ∧ r.Ok E e.scope
  · rw [profile_cut _ k.1 k.2, profile_cut _ k.1 k.2, ker]
  · rw [profile_cut_bad _ k, profile_cut_bad _ k]
    rfl

variable [Locality] [EP.EulerAPI]

private lemma Extends.sliced {f} (h : m.Extends m p.proj f) :
    ∃ n : Model E R s p.yes.sub,
      (∀ W, Valid s W → n.euler W = (f.eval W).rk) ∧
      ∀ b, (n.profile b).Matches p.yes.incl (m.profile b) := by
  obtain ⟨X,hx,proj⟩ := idempotent_cut m.pd (h.idem p.proj_sq)
  obtain ⟨a,sq⟩ := iso_sub_proj m.point p.isProj (proj _) h.point.symm

  let n : Model E R s p.yes.sub := ⟨X.sub,m.ad,hx,X.isLinear m.lin,a⟩
  have ex : n.Extends m p.yes.incl X.incl := (extends_iff ..).mpr sq
  refine ⟨n, fun W hw => ?_, ex.matches fun W => X.incl_injective _⟩
  rw [n.euler_eval hw, (proj W).rk]
  exact X.sub_eval_vol W

private lemma Extends.split {f} (h : m.Extends m p.proj f) :
    ∃ (n : Model E R s p.yes.sub) (l : Model E R s pᶜ.yes.sub),
      n.euler + l.euler = m.euler ∧
      (∀ b, (n.profile b).Matches p.yes.incl (m.profile b)) ∧
      (∀ b, (l.profile b).Matches pᶜ.yes.incl (m.profile b)) := by
  have hc : m.Extends m pᶜ.proj (m.lex.id - f) := by
    rw [extends_iff, Cell.proj_compl]
    change (_ - f.eval (dflt s)) ∘ₒ _ = _
    rw [Hom.sub_comp, Hom.comp_sub, h.point]
    rfl
  obtain ⟨n,en,mn⟩ := h.sliced
  obtain ⟨l,el,ml⟩ := hc.sliced
  refine ⟨n,l,ext_valid m.ad (n.on.add l.on) m.on (fun W hw => ?_),mn,ml⟩
  rw [EP.Poly.add_apply, en W hw, el W hw, m.euler_eval hw]
  have proj : (f.eval W).IsProj (f.eval W).range :=
    ⟨congrArg (fun g => g.eval W) (h.idem p.proj_sq),rfl⟩
  change _ + (1 - f.eval W).rk = _
  rw [proj.one_sub.rk, Hom.rk_add_len_ker]

end Model

namespace Tape

variable [Locality] [EP.EulerAPI]

private lemma Realizes.split (r : T.Realizes) (e : T.Eligible p) :
    (T.slice p).Realizes ∧ (T.slice pᶜ).Realizes ∧
      (T.slice p).state + (T.slice pᶜ).state = T.state := by
  have step (u : Pattern σ) :
      ∃ (n : Model E R u.scope p.yes.sub) (l : Model E R u.scope pᶜ.yes.sub),
        n.euler + l.euler = T.state u ∧
        (T.slice p).Fits u n ∧ (T.slice pᶜ).Fits u l := by
    obtain ⟨_,h⟩ := (r.fits u).extend (r.fits u) rfl fun _ _ _ => e.1 _ _
    obtain ⟨n,l,eq,mn,ml⟩ := h.split
    refine ⟨n,l,eq.trans (r.model_euler u),fun b _ hi => ?_,fun b _ hi => ?_⟩
    · simpa only [Profile.Matches, slice, pull, r.fits u hi] using mn b
    · simpa only [Profile.Matches, slice, pull, r.fits u hi] using ml b
  choose n l eq hn hl using step
  have s : (T.slice p).Realizes := fun u => ⟨_,hn u⟩
  have t : (T.slice pᶜ).Realizes := fun u => ⟨_,hl u⟩
  refine ⟨s,t,funext fun u => ?_⟩
  rw [Pi.add_apply, ← (hn u).euler s rfl, ← (hl u).euler t rfl, eq]

end Tape

open AG

public theorem sliceLaw [Locality] [EP.EulerAPI] [stage.GradeAPI]
    [EncodeAPI] [MarkAPI] [WProp] : SliceLaw where
  strong {E R σ A T p} h e := by
    obtain ⟨r,t,eq⟩ := h.realizes.split e
    have sy := h.symmetric.slice e
    have sy' := h.symmetric.slice ((T.accept_closed _).compl e)
    refine r.strong sy (Diag.face (r.state sy) (t.state sy') ?_)
    rw [eq]
    exact h.diag_state

end OAI.NumberTheory.BSD.C06.Frame
