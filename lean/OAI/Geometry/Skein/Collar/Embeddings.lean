import OAI.Geometry.Skein.Collar.BoundaryLabels
import OAI.Geometry.Skein.PhasedTangle.Plots

/-!
Embeddings of collared regions act on collar coordinates. Composites, reflection and prism
reindexing preserve the collar conditions.
-/

namespace OAI.Geometry.Skein.Collar

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology
open EnhancedSewing PhasedTangle FramedFamily

variable {m n : ℕ} {h : PhaseMode}

namespace BandEmbedding

lemma cases_rev (d : BandEmbedding) :
    (d.rev = false ∧ StrictMono d.mapBand) ∨ (d.rev = true ∧ StrictAnti d.mapBand) := by
  have := d.strict
  cases e : d.rev <;> simp_all

lemma inj (d : BandEmbedding) : Injective d.mapBand :=
  d.cases_rev.elim (fun h => h.2.injective) (fun h => h.2.injective)

lemma ct (d : BandEmbedding) : Continuous d.mapBand :=
  continuous_iff_continuousAt.mpr fun _ => (d.localDiffeo _).continuous

lemma rev_iff (d : BandEmbedding) {t u : Band} (h : t < u) :
    d.rev = true ↔ d.mapBand u < d.mapBand t := by
  rcases d.cases_rev with ⟨e,p⟩ | ⟨e,p⟩
  · exact iff_of_false (by simp [e]) (not_lt_of_ge (p h).le)
  · exact iff_of_true e (p h)

def refl : BandEmbedding := ⟨id, fun _ => localDiffeoAt_id, false, strictMono_id⟩

def seq (d e : BandEmbedding) : BandEmbedding where
  mapBand := e.mapBand ∘ d.mapBand
  localDiffeo _ := (e.localDiffeo _).comp (d.localDiffeo _)
  rev := d.rev ^^ e.rev
  strict := by
    rcases d.cases_rev with ⟨ed,p⟩|⟨ed,p⟩ <;>
      rcases e.cases_rev with ⟨ee,q⟩|⟨ee,q⟩ <;>
      simp [ed, ee] <;> intro _ _ h <;> exact q (p h)

lemma activePlacement_activePlacement (d : BandEmbedding) (s) :
    d.activePlacement (d.activePlacement s) = s := by
  simp [activePlacement]

lemma activePlacement_seq (d e : BandEmbedding) (s) :
    (d.seq e).activePlacement s = e.activePlacement (d.activePlacement s) := by
  change (d.rev ^^ e.rev ^^ s) = _
  unfold activePlacement
  cases d.rev <;> cases e.rev <;> cases s <;> rfl

lemma activePlacement_seq' (d e : BandEmbedding) (s) :
    (d.seq e).activePlacement s = d.activePlacement (e.activePlacement s) := by
  change (d.rev ^^ e.rev ^^ s) = _
  unfold activePlacement
  cases d.rev <;> cases e.rev <;> cases s <;> rfl

lemma ext {d e : BandEmbedding} (h : d.mapBand = e.mapBand) : d = e := by
  obtain ⟨a, b, hlt⟩ := exists_pair_lt (α := Band)
  have hrev : d.rev = e.rev := Bool.eq_iff_iff.mpr (by rw [d.rev_iff hlt, e.rev_iff hlt, h])
  cases d; cases e; congr

lemma earlier {d e : BandEmbedding} (hd : ∀ x y, d.mapBand x ≠ e.mapBand y)
    {x y} (h : d.mapBand x < e.mapBand y) (z w) : d.mapBand z < e.mapBand w := by
  have : PreconnectedSpace Band :=
    isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ioo
  by_contra! hn
  obtain ⟨a, _, ha⟩ := isPreconnected_univ.intermediate_value₂
    (mem_univ (x, y)) (mem_univ (z, w))
    (d.ct.comp continuous_fst).continuousOn (e.ct.comp continuous_snd).continuousOn h.le hn
  exact hd _ _ ha

end BandEmbedding

variable {R U V W : CollaredRegion}
namespace Embedding

lemma ext {g g' : Embedding U W} (e : g.ambient.f = g'.ambient.f) : g = g' := by
  have b (x t) :
      (g.base x, (g.profile x).mapBand t) = (g'.base x, (g'.profile x).mapBand t) :=
    W.inj (by rw [← g.slot, ← g'.slot, e])
  have h := Manifold.Collars.OrientedEmbedding.ext_fun e
  have f : g.base = g'.base := funext fun x => congrArg Prod.fst (b x 0)
  have d : g.profile = g'.profile :=
    funext fun x => BandEmbedding.ext (funext fun t => congrArg Prod.snd (b x t))
  cases g; cases g'; congr

lemma e_localDiffeo (g : Embedding U W) (x) :
    LocalDiffeoAt (Inner U.chamber) (Inner W.chamber) g.ambient.f x :=
  g.ambient.preservesOrientation.regular x

def refl (W : CollaredRegion) : Embedding W W where
  ambient := .refl _
  core := mapsTo_id _
  base := id
  localDiffeo _ := localDiffeoAt_id
  profile _ := .refl
  fin := finite_range_const
  slot _ _ := rfl
  anchor x s a := by cases s <;> exact ⟨a, tendsto_id⟩

def seq (f : Embedding U V) (g : Embedding V W) : Embedding U W where
  ambient := f.ambient.comp g.ambient
  core := g.core.comp f.core
  base := g.base ∘ f.base
  localDiffeo _ := (g.localDiffeo _).comp (f.localDiffeo _)
  profile x := (f.profile x).seq (g.profile (f.base x))
  fin := (f.fin.image2 BandEmbedding.seq g.fin).subset (by
    rintro _ ⟨x, rfl⟩
    exact mem_image2_of_mem (mem_range_self _) (mem_range_self _))

  slot x t := by
    change g.ambient.f (f.ambient.f _) = _
    rw [f.slot, g.slot]
    rfl
  anchor x s a := by
    obtain ⟨a, t⟩ := f.anchor _ _ a
    obtain ⟨a, u⟩ := g.anchor _ _ a
    rw [BandEmbedding.activePlacement_seq]
    exact ⟨a, u.comp t⟩

def minus (f : Embedding U V) : Embedding U.minus V.minus :=
  ⟨f.ambient.neg, f.core, f.base, f.localDiffeo, f.profile, f.fin, f.slot, f.anchor⟩

lemma refl_seq (f : Embedding U V) : (refl _).seq f = f := ext rfl

lemma seq_refl (f : Embedding U V) : f.seq (refl _) = f := ext rfl

lemma seq_assoc (f : Embedding R U) (g : Embedding U V) (k : Embedding V W) :
    (f.seq g).seq k = f.seq (g.seq k) := ext rfl

lemma endpointMark_refl (a : BoundaryData h U) (x s) :
    (refl U).endpointMark a x s = labelField (a.sideLabels s) x := by
  cases s <;> exact send_id _ _

lemma endpointMark_seq (f : Embedding U V) (g : Embedding V W) (a : BoundaryData h U) (x s) :
    (f.seq g).endpointMark a x s =
      send (g.localDiffeo (f.base x)) (f.endpointMark a x
          ((g.profile (f.base x)).activePlacement s)) := by
  unfold endpointMark
  change send _ (labelField (a.sideLabels (((f.profile x).seq _).activePlacement s)) _) = _
  rw [send_comp, BandEmbedding.activePlacement_seq']

lemma endpointMark_forget (f : Embedding U V) (a : BoundaryData h U) (x s) :
    f.endpointMark a.forget x s = forgetMarkPhase (f.endpointMark a x s) :=
  send_forgetMarkPhase (f.localDiffeo x) (labelField (a.sideLabels
        ((f.profile x).activePlacement s)) x)

lemma leaf_unique (g : Embedding U W) {x x'} (h : g.base x = g.base x')
    {t t'} (e : (g.profile x).mapBand t = (g.profile x').mapBand t') : x = x' :=
  congrArg Prod.fst (show (x, t) = (x', t') from U.inj (g.ambient.inj
        (by rw [g.slot, g.slot, h, e])))

lemma leaf_disjoint {f : Embedding U W} {g : Embedding V W}
    (hd : Disjoint (range f.ambient.f) (range g.ambient.f))
    {x x'} (h : f.base x = g.base x') (t t') :
    (f.profile x).mapBand t ≠ (g.profile x').mapBand t' := by
  intro e
  exact disjoint_left.mp hd
    (mem_range_self (U.slot (x, t))) ⟨V.slot (x', t'), by rw [f.slot, g.slot, h, e]⟩

namespace Equivalent
variable {f f' f'' : Embedding U V} {g g' : Embedding V W}

lemma refl (f : Embedding U V) : f.Equivalent f :=
  ⟨rfl, eqOn_refl _ _, fun _ => rfl, fun _ _ _ => .rfl⟩

lemma symm (a : f.Equivalent f') : f'.Equivalent f :=
  ⟨a.f.symm, a.core.symm, fun _ => (a.rev _).symm, fun _ _ h => (a.germ _ _ h).symm⟩

lemma trans (a : f.Equivalent f') (b : f'.Equivalent f'') : f.Equivalent f'' :=
  ⟨a.f.trans b.f, a.core.trans b.core, fun _ => (a.rev _).trans (b.rev _),
   fun _ _ h => (a.germ _ _ h).trans (b.germ _ _ h)⟩

lemma activePlacement (a : f.Equivalent f') (x s) :
    (f.profile x).activePlacement s = (f'.profile x).activePlacement s :=
  congrArg (· ^^ s) (a.rev x)

lemma seq (a : f.Equivalent f') (b : g.Equivalent g') : (f.seq g).Equivalent (f'.seq g') where
  f := by change g.base ∘ f.base = g'.base ∘ f'.base; rw [a.f,b.f]
  core _ hx := (b.core (f.core hx)).trans (congrArg _ (a.core hx))
  rev x := by
    change (_ ^^ (g.profile _).rev) = (_ ^^ (g'.profile _).rev)
    rw [a.rev, b.rev, a.f]
  germ x s hx := by
    obtain ⟨hv, t⟩ := f.anchor _ _ hx
    filter_upwards [t.eventually (b.germ _ _ hv), a.germ _ _ hx] with u e eq
    exact e.trans (by rw [a.f, eq]; rfl)

lemma minus (a : f.Equivalent f') : f.minus.Equivalent f'.minus :=
  ⟨a.f, a.core, a.rev, a.germ⟩

lemma endpointMark (a : f.Equivalent f') (k : BoundaryData h U) (x s) :
    f.endpointMark k x s = f'.endpointMark k x s := by
  unfold Embedding.endpointMark
  rw [a.activePlacement]
  exact send_germ _ _ (a.f ▸ .rfl) _

end Equivalent
end Embedding

lemma BandEmbedding.earlier_iff {d e : BandEmbedding} (hd : ∀ x y, d.mapBand x ≠ e.mapBand y)
    (x y) :
    d.mapBand x < e.mapBand y ↔ d.mapBand 0 < e.mapBand 0 :=
  ⟨fun h => BandEmbedding.earlier hd h .., fun h => BandEmbedding.earlier hd h ..⟩

lemma BandEmbedding.lt_iff (d : BandEmbedding) (x y) :
    d.mapBand x < d.mapBand y ↔ if d.rev then x > y else x < y := by
  rcases d.cases_rev with ⟨e,p⟩|⟨e,p⟩ <;> simp [e]
  · exact p.lt_iff_lt
  · exact ⟨fun h => lt_of_not_ge fun a => h.not_ge (p.antitone a), fun h => p h⟩

namespace Align
variable {f f' f'' : Embedding U W} {g g' g'' : Embedding V W}

lemma refl (f : Embedding U W) (g : Embedding V W) : Align f f g g :=
  fun _ _ _ => .rfl

lemma symm (h : Align f f' g g') (hf : f.Equivalent f') (hg : g.Equivalent g') :
    Align f' f g' g :=
  fun _ _ e => (h _ _ (by rwa [hf.f, hg.f])).symm

lemma trans (h : Align f f' g g') (h' : Align f' f'' g' g'')
    (hf : f.Equivalent f') (hg : g.Equivalent g') :
    Align f f'' g g'' :=
  fun _ _ e => (h _ _ e).trans (h' _ _ (by rwa [← hf.f, ← hg.f]))

lemma minus (h : Align f f' g g') : Align f.minus f'.minus g.minus g'.minus := h

variable {S : CollaredRegion} {i i' : Embedding R U} {j j' : Embedding S V}

private lemma split (h : Align f f' g g')
    (hi : i.Equivalent i') (hj : j.Equivalent j') (x y)
    (e : f.base (i.base x) = g.base (j.base y))
    (hd : ∀ t u, (f.profile (i.base x)).mapBand t ≠ (g.profile (j.base y)).mapBand u)
    (hd' : ∀ t u, (f'.profile (i.base x)).mapBand t ≠ (g'.profile (j.base y)).mapBand u) :
    (i.seq f).height x < (j.seq g).height y ↔ (i'.seq f').height x < (j'.seq g').height y := by
  change (f.profile _).mapBand (i.height x) < (g.profile _).mapBand (j.height y) ↔
         (f'.profile _).mapBand (i'.height x) < (g'.profile _).mapBand (j'.height y)
  rw [← hi.f, ← hj.f, BandEmbedding.earlier_iff hd, BandEmbedding.earlier_iff hd']
  exact h _ _ e

lemma seq_disjoint (h : Align f f' g g') (hf : f.Equivalent f') (hg : g.Equivalent g')
    (d : Disjoint (range f.ambient.f) (range g.ambient.f))
    (d' : Disjoint (range f'.ambient.f) (range g'.ambient.f))
    (hi : i.Equivalent i') (hj : j.Equivalent j') :
    Align (i.seq f) (i'.seq f') (j.seq g) (j'.seq g') := by
  intro x y e
  exact h.split hi hj _ _ e (Embedding.leaf_disjoint d e)
    (Embedding.leaf_disjoint d' (by rw [←hf.f, ←hg.f]; exact e))

lemma seq_equivalent {k k' : Embedding S U}
    (h : Align f f' f f') (hf : f.Equivalent f') (hi : i.Equivalent i') (hk : k.Equivalent k')
    (a : Align i i' k k') (b : Align k k' i i') :
    Align (i.seq f) (i'.seq f') (k.seq f) (k'.seq f') := by
  intro x y e
  by_cases hd : i.base x = k.base y
  · change (f.profile _).mapBand (i.height x) < (f.profile _).mapBand (k.height y) ↔
           (f'.profile _).mapBand (i'.height x) < (f'.profile _).mapBand (k'.height y)
    rw [← hi.f, ← hk.f, hd, BandEmbedding.lt_iff, BandEmbedding.lt_iff, hf.rev]
    split
    · exact b _ _ hd.symm
    · exact a _ _ hd
  · exact h.split hi hk _ _ e (fun _ _ h => hd (f.leaf_unique e h))
      (fun _ _ h => hd (f'.leaf_unique (by rw [← hf.f]; exact e) h))

end Align

end

end OAI.Geometry.Skein.Collar

namespace OAI.Geometry.Skein.Collar

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology
open EnhancedSewing PhasedTangle FramedFamily

variable {m n : ℕ} {h : PhaseMode}

variable {U V W : CollaredRegion}
variable {P : OpenManifold m} {Q : OpenManifold n} {s : Set P.X} {t : Set Q.X}

namespace SmoothEmbedding

lemma minus {g : P.X → Embedding U V} (h : SmoothEmbedding P s g) :
    SmoothEmbedding P s fun p => (g p).minus where
  equivalent _ hp _ hq := (h.equivalent _ hp _ hq).minus
  fin := h.fin
  germ := h.germ
  smooth := h.smooth

lemma empty {g : P.X → Embedding U V} (he : ¬s.Nonempty) :
    SmoothEmbedding P s g := by
  have : IsEmpty s := ⟨fun x => he ⟨x, x.prop⟩⟩
  exact ⟨fun _ hp => (he ⟨_, hp⟩).elim, toFinite _,
    fun _ _ _ => Eventually.of_forall fun _ _ hp => (he ⟨_, hp⟩).elim,
    fun _ _ h => (he ⟨_, h⟩).elim⟩

lemma const (g : Embedding U V) : SmoothEmbedding P s fun _ => g where
  equivalent _ _ _ _ := .refl _
  fin := by simpa only [← range_comp] using! g.fin.image (fun d (_ : s) => d)
  germ _ _ _ := Eventually.of_forall fun _ _ _ _ _ => rfl
  smooth x z _ := ((g.profile x).localDiffeo z.2).smoothAt.comp smoothAt_snd |>.smoothGermWithin

lemma reparam {g : Q.X → Embedding U V} (hg : SmoothEmbedding Q t g)
    {r : P.X → Q.X} (hr : SmoothChangeOn P Q s t r) :
    SmoothEmbedding P s fun p => g (r p) where
  equivalent _ hp _ hq := hg.equivalent _ (hr.maps hp) _ (hr.maps hq)
  fin := by
    simpa only [← range_comp] using! hg.fin.image
      (fun f (p : s) => f ⟨_, hr.maps p.prop⟩)
  germ x b hb := (hg.germ _ _ hb).mono fun _ h _ hp _ hq => h _ (hr.maps hp) _ (hr.maps hq)
  smooth x z hz := (hg.smooth _ (prodMapLeft r z) (hr.maps hz)).comp
    ((hr.crossing _).smooth _ hz) hz ((hr.crossing _).near _)

lemma seq {f : P.X → Embedding U V} {g : P.X → Embedding V W} (hf : SmoothEmbedding P s f)
    (hg : SmoothEmbedding P s g) :
    SmoothEmbedding P s fun p => (f p).seq (g p) := by
  by_cases hs : s.Nonempty
  swap; · exact .empty hs
  obtain ⟨b, hb⟩ := hs
  have fx p (hp : p ∈ s) x : (f p).base x = (f b).base x := congrFun (hf.equivalent _ hp _ hb).f x
  refine ⟨fun _ hp _ hq => (hf.equivalent _ hp _ hq).seq (hg.equivalent _ hp _ hq), ?_, ?_, ?_⟩
  · refine (hf.fin.image2 (fun d e p => (d p).seq (e p)) hg.fin).subset ?_
    rintro _ ⟨x, rfl⟩
    refine ⟨_, mem_range_self x, _, mem_range_self ((f b).base x), ?_⟩
    funext p
    rw [← fx _ p.prop x]
    rfl
  · intro x s hx
    obtain ⟨ha, t⟩ := (f b).anchor _ _ hx
    filter_upwards [t.eventually (hg.germ _ _ ha), hf.germ _ _ hx] with u h e p hp q hq
    change ((g p).profile ((f p).base x)).mapBand (((f p).profile x).mapBand u) =
      ((g q).profile ((f q).base x)).mapBand (((f q).profile x).mapBand u)
    rw [fx p hp, fx q hq, e p hp b hb, e q hq b hb, h p hp q hq]
  · intro x z hz
    apply ((hg.smooth ((f b).base x) (z.1, ((f z.1).profile x).mapBand z.2) hz).comp
      (smoothAt_fst.smoothGermWithin.pair (hf.smooth x z hz)) hz (by filter_upwards [self_mem_nhdsWithin] using fun _ h => h)).congr
    filter_upwards [self_mem_nhdsWithin] with y hy
    simp only [comp_apply, ← fx y.1 hy]
    rfl

end SmoothEmbedding

lemma EmbeddingFamily.reparam {g : t → Embedding U V} (hg : EmbeddingFamily Q g)
    {r : s → t} (hr : Reparam P Q r) : EmbeddingFamily P (fun p => g (r p)) := by
  intro ρ hρ
  by_cases hs : s.Nonempty
  · obtain ⟨σ, hσ⟩ := exists_retract (s := t) ⟨_, (r (ρ hs.some)).property⟩
    have z := (hg σ hσ).reparam (hr ρ hρ)
    have e : (fun p => g (σ (r (ρ p)))) = fun p => g (r (ρ p)) :=
      funext fun _ => congrArg g (hσ _)
    exact (congrArg (SmoothEmbedding P s) e).mp z
  exact .empty hs

open OAI.Topology.AffinePlot

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
variable {X : Set E} {Y : Set F}

def PiecewiseEmbedding (g : X → Embedding U V) :=
  ∀ᶠ p in cover X, EmbeddingFamily (vec E) (g ∘ p.i)

lemma EmbeddingFamily.pp {g : X → Embedding U V} (hg : EmbeddingFamily (vec E) g) :
    PiecewiseEmbedding g :=
  Eventually.of_forall fun p => hg.reparam (piece_reparam p)

lemma PiecewiseEmbedding.const (g : Embedding U V) : PiecewiseEmbedding fun _ : X => g :=
  Eventually.of_forall fun _ _ _ => .const _

lemma PiecewiseEmbedding.reindex {g : X → Embedding U V}
    (hg : PiecewiseEmbedding g) {r : Y → X} (l : IsPLMap r) : PiecewiseEmbedding fun p => g
      (r p) := by
  unfold PiecewiseEmbedding at *
  filter_upwards [l.base_change hg] with p k
  obtain ⟨q, a, hq, m, e⟩ := k
  exact hq.reparam (reparam_of_affine (f := fun x => ⟨_, m x⟩) a e)

lemma PiecewiseEmbedding.seq {f : X → Embedding U V} {g : X → Embedding V W}
    (hf : PiecewiseEmbedding f) (hg : PiecewiseEmbedding g) :
    PiecewiseEmbedding fun p => (f p).seq (g p) := by
  unfold PiecewiseEmbedding at *
  filter_upwards [hf, hg] with p h k
  exact fun ρ hρ => (h ρ hρ).seq (k ρ hρ)

lemma PiecewiseEmbedding.minus {f : X → Embedding U V} (hf : PiecewiseEmbedding f) :
    PiecewiseEmbedding fun p => (f p).minus := by
  unfold PiecewiseEmbedding at *
  filter_upwards [hf] with p h
  exact fun ρ hρ => (h ρ hρ).minus

end

end OAI.Geometry.Skein.Collar
