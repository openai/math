import OAI.Geometry.Skein.WeightedTangle.PortAction.LayoutRealization

/-!
Compatible charts splice under substitution and realize the variable layout.
-/

namespace OAI.Geometry.Skein.WeightedTangle.PortAction

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open Manifold.Gluing Set Function Filter _root_.Topology FramedFamily
open PhasedTangle hiding ordinaryUnary
open TangleCategory (Frame support pullFrame)
open PortShape OAI.CategoryTheory.DG _root_.CategoryTheory Category
open SpatialAlgebra (Operation ObjectFamily Color allSignatures)

variable {M N : Manifold.Collars.CollaredPiece 2} {P Q : Topology.Prism} {I : Type}
  {L : I → Manifold.Collars.CollaredPiece 2}

open PortCharts (All)

variable {J : Type} {B : I → BareSiteFamily P} {c : BareSiteFamily P} {D : J → BareSiteFamily P}
  {x : I → PortShape} {s : PortShape} {y : J → PortShape}

variable {R : ∀ i, PortCharts (B i) (x i)} {T : PortCharts c s} {U : Operation B c}
  {F : Wiring I} {f : P → ProfileAssignment I} {t : Option ℕ} {l : List (InputPort I)}
    {w : TubeChart P c.chamber}

variable {S : ∀ j, PortCharts (D j) (y j)}

section splice
open Wiring
variable [Finite I] {V : ∀ i, Operation D (B i)} {G : I → Wiring J}

namespace AdaptedCharts
variable (b : AdaptedCharts R T U F) (k : ∀ i, AdaptedCharts S (R i) (V i) (G i))
    (a : SpatialAlgebra.DisjointUses V)

lemma site_inner {j} (v : j ∈ (U.sub V a).used)
    (k : ∀ i, AdaptedCharts S (R i) (V i) (G i)) :
    y j ≠ strand := by
  obtain ⟨⟨i, _⟩, v⟩ := v
  exact ((k i).used.mp v).2

include b k

lemma expand (o : TubeOverLine R T U F t l w) :
    TubeOverLine S T (U.sub V a) (F.sub G) t (Wiring.expand G l) w where
  line := line_expand G o.line
  enabled := o.enabled
  regular := o.regular
  root := o.root
  inlet := by
    intro j n m h u p z hz
    obtain ⟨⟨i, n'⟩, m', m⟩ := List.mem_flatMap.mp m
    have v := (k i).used.mpr
      ⟨((k i).valid.validPort (substitutedPort_line G ⟨i, n'⟩) m).1, site_inner a u k⟩
    have hx := b.valid.validPort o.line m'
    have u := b.used.mpr ⟨hx.1, (k i).site v⟩
    have ox := (k i).tubeOverLine_root hx.2

    rw [loc_sub U V a _ u v, comp_apply, ox.inlet m h v p hz]
    exact o.inlet m' hx.2 u p ((k i).reach ox.line m v hz)
  cut e p _ hz h := off_sub U V a (o.cut e p hz h)
  through := by
    intro p r hr z hz
    rw [evalAt_sub]
    exact o.through (fun i => (k i).clean hr) hz

lemma exterior_sub {i} (u : i ∈ U.used) {l w}
    (o : TubeOverLine S (R i) (V i) (G i) none l w) :
    TubeOverLine S T (U.sub V a) (F.sub G) none l (fun p => embeddingAt U p u ∘ w p) where
  line := sub_line.mpr (Or.inr ⟨rfl, i, (b.used.mp u).1, o.line⟩)
  enabled := trivial
  regular := o.regular.push (loc_plot U u)
  root := by intro _ e; cases e
  inlet := by
    intro j n m h v p z hz
    have v := (k i).used.mpr
      ⟨((k i).valid.validPort o.line m).1, site_inner a v k⟩
    rw [loc_sub U V a _ u v, comp_apply, o.inlet m h v p hz]
    rfl
  cut _ p _ hz h := off_sub_slot U V a u (o.cut rfl p hz h)
  through := by
    intro p r hr z hz
    rw [evalAt_sub]
    apply (o.regular.straightens_map hz (U.placement p u) _ (EventuallyEq.refl _ _)).mp
    rw [show (U.placement p u).f = embeddingAt U p u from rfl, loc_act]
    exact o.through hr hz

lemma splice (good : ∀ j, (S j).Good) (sep : DisjointSupports fun i => (G i).used) :
    AdaptedCharts S T (U.sub V a) (F.sub G) where
  dom := good
  cod := b.cod
  valid := b.valid.sub (fun i => (k i).valid) sep
  used := by
    intro j
    constructor
    · rintro ⟨⟨i, u⟩, v⟩
      obtain ⟨v', site⟩ := (k i).used.mp v
      exact ⟨⟨i, (b.used.mp u).1, v'⟩, site⟩
    · rintro ⟨⟨i, u, v⟩, site⟩
      have v := (k i).used.mpr ⟨v, site⟩
      exact ⟨⟨i, b.used.mpr ⟨u, (k i).site v⟩⟩, v⟩
  provide e h := by
    rcases sub_line.mp e with ⟨_,e',rfl⟩|⟨rfl,i,u,e⟩
    · obtain ⟨_, o⟩ := b.provide e' h
      exact ⟨_, b.expand k a o⟩
    · obtain ⟨_, o⟩ := (k i).provide (joinsInputs_line e) trivial
      exact ⟨_, b.exterior_sub k a (b.used.mpr ⟨u, (k i).site_joinsInputs o.line⟩) o⟩

end AdaptedCharts

namespace RealizesLayout
variable {U' : Operation B c} {V' : ∀ i, Operation D (B i)}
    {g : I → P → ProfileAssignment J}

lemma splice (r : RealizesLayout R T U F f U')
    (k : ∀ i, RealizesLayout S (R i) (V i) (G i) (g i) (V' i))
    (a : SpatialAlgebra.DisjointUses V) (a' : SpatialAlgebra.DisjointUses V')
    (good : ∀ j, (S j).Good) (sep : DisjointSupports fun i => (G i).used)
      (C : SubstitutionAdapter G) :
    RealizesLayout S T (U.sub V a) (F.sub G)
      (fun p => C.stitch (f p) (fun i => g i p))
      (U'.sub V' a') := by
  have b := fun i => (k i).toAdaptedCharts
  have scene := r.toAdaptedCharts.splice b a good sep
  have d := r.movingLayout.stitch (fun i => (k i).movingLayout) (fun i => (b i).valid) C
  refine {
    toAdaptedCharts := scene
    movingLayout := d
    cast := by
      simp only [Operation.used_sub, r.cast, fun i => (k i).cast]
      rfl
    act := by
      intro p w h
      rw [evalAt_sub, evalAt_sub, funext (fun i => (k i).act h)]
      exact r.act (fun i => (b i).clean h)
    realizesInput := ?_
  }
  rintro j ⟨⟨i, u⟩, v⟩
  have u₀ : i ∈ F.used := r.cast ▸ u
  have v₀ : j ∈ (G i).used := (k i).cast ▸ v
  refine RealizesInput.from_one scene d ?_ ?_
  · intro p z h v'
    have v₁ := (b i).used.mpr ⟨v₀, (scene.dom j).site h⟩
    have u₁ := r.used.mpr ⟨u₀, (b i).site v₁⟩
    rw [loc_sub U' V' a' p u v, comp_apply, ((k i).realizesInput v).core h v₁,
        (r.realizesInput u).core ((b i).core v₁ h) u₁, loc_sub U V a p u₁ v₁]
    rfl
  intro n hn
  obtain ⟨t, l, ol, m⟩ := (b i).valid.locate (a := ⟨j, n⟩) ⟨v₀, hn⟩
  cases t with
  | some m' =>
    cases ol
    have h := (b i).enabled ((G i).root_line m') m
    have src := (b i).tubeOverLine_root h
    obtain ⟨_, _, _, tgt, y⟩ := r.find u₀ h
    refine ⟨_, _, _, r.toAdaptedCharts.expand b a tgt, List.mem_flatMap.mpr ⟨_, y, m⟩, ?_⟩
    intro p z hz
    have t := (((k i).movingLayout.layout p) src.line).portData m hz
    rw [loc_sub U' V' a' p u v, comp_apply,
      ((k i).realizesInput v).tubeChart hn src m p hz,
      (r.realizesInput u).tubeChart h tgt y p t,
      C.combine _ _ (a := ⟨i, m'⟩) m]
    rfl
  | none =>
    have u₁ := r.used.mpr ⟨u₀, (b i).site_joinsInputs ol⟩
    obtain ⟨_, src⟩ := (b i).provide ol trivial
    refine ⟨_, _, _, r.toAdaptedCharts.exterior_sub b a u₁ src, m, ?_⟩
    intro p z hz
    have t := (((k i).movingLayout.layout p) src.line).portData m hz
    rw [loc_sub U' V' a' p u v, comp_apply,
      ((k i).realizesInput v).tubeChart hn src m p hz,
      (r.realizesInput u).core ((b i).joinsInputs_core src t) u₁,
      C.splice_right _ _ ol m]
    rfl

end RealizesLayout
end splice

section focus
open Wiring

variable {r : I → J} (hr : Injective r)

lemma PortCharts.all_extend (g : ∀ j, (S j).Good) {p a}
    (k : All (fun i => S (r i)) p a) :
    Injective r → ∃ d, All S p d ∧ (fun i => d (r i)) = a := by
  intro hr
  have fill (j) : ∃ d, (S j).Clean p d ∧
      ∀ i (e : r i = j), (e ▸ a i : BareTangle (D j) p) = d := by
    by_cases h : j ∈ range r
    · obtain ⟨i, rfl⟩ := h
      exact ⟨_, k i, fun _ e => by obtain rfl := hr e; rfl⟩
    · obtain ⟨_, v⟩ := (g j).sample
      exact ⟨_, v p, fun i e => (h ⟨i, e⟩).elim⟩
  choose d t e using fill
  exact ⟨d, t, funext fun i => (e _ i rfl).symm⟩

variable [Finite I]

def widen (hr : Injective r) (U : Operation (fun i => D (r i)) c) : Operation D c :=
  U.sub (fun i => Operation.var D (r i)) ((SpatialAlgebra.disjointUses_var D).pre hr)

variable {U V : Operation (fun i => D (r i)) c}

lemma used_widen (U : Operation (fun i => D (r i)) c) :
    (widen hr U).used = r '' U.used := by
  rw [widen, Operation.used_sub]
  exact Set.ext fun _ => exists_congr fun _ => and_congr Iff.rfl
    (mem_singleton_iff.trans eq_comm)

lemma mem_widen {i} (u : i ∈ U.used) : r i ∈ (widen hr U).used := ⟨⟨i, u⟩, rfl⟩

lemma loc_widen {i} (u : i ∈ U.used) (p) :
    embeddingAt (widen hr U) p (mem_widen hr u) = embeddingAt U p u :=
  loc_sub U (fun i => Operation.var D (r i)) ((SpatialAlgebra.disjointUses_var D).pre hr) p u rfl

lemma TubeOverLine.focus (g : ∀ j, (S j).Good)
    (o : TubeOverLine S T (widen hr U) (F.map r) t (l.map (InputPort.map r)) w)
    (e : F.Line t l) :
    TubeOverLine (fun i => S (r i)) T U F t l w where
  line := e
  enabled := o.enabled
  regular := o.regular
  root := o.root
  cut h p _ hz k _ u := by
    rw [← loc_widen hr u]
    exact o.cut h p hz k _ _
  inlet := by
    intro i n m h u p z hz
    rw [← loc_widen hr u]
    exact o.inlet (List.mem_map.mpr ⟨_, m, rfl⟩) h _ p hz
  through := by
    intro p a g' z hz
    obtain ⟨_, v, rfl⟩ := PortCharts.all_extend g g' hr
    exact o.through v hz

lemma AdaptedCharts.focus
    (b : AdaptedCharts S T (widen hr U) (F.map r))
    (v : F.Valid (fun i => y (r i)) s) :
    AdaptedCharts (fun i => S (r i)) T U F where
  dom _ := b.dom _
  cod := b.cod
  valid := v
  used := by
    intro i
    have h := b.used (i := r i)
    rw [used_widen] at h
    change _ ↔ r i ∈ r '' F.used ∧ _ at h
    rwa [hr.mem_set_image, hr.mem_set_image] at h
  provide e k := by
    obtain ⟨_, o⟩ := b.provide (line_map r e) k
    exact ⟨_,o.focus hr b.dom e⟩

lemma RealizesLayout.focus {f : P → ProfileAssignment J}
    (a : RealizesLayout S T (widen hr U) (F.map r) f (widen hr V))
    (v : F.Valid (fun i => y (r i)) s) :
    RealizesLayout (fun i => S (r i)) T U F (fun p b => f p (b.map r)) V := by
  have b := a.toAdaptedCharts.focus hr v
  have c : V.used = F.used :=
    image_injective.mpr hr ((used_widen hr V).symm.trans a.cast)
  refine {
    toAdaptedCharts := b
    movingLayout := a.movingLayout.focus
    cast := c
    act := by
      intro p a' h
      obtain ⟨_, v, rfl⟩ := PortCharts.all_extend a.dom h hr
      exact a.act v
    realizesInput := ?_
  }
  intro i u
  have t := a.realizesInput (mem_widen hr u)
  refine RealizesInput.from_one b a.movingLayout.focus ?_ ?_
  · intro p z h n
    rw [← loc_widen hr u, ← loc_widen hr n]
    exact t.core h _
  intro n h
  obtain ⟨_, _, e, m⟩ := v.locate (a := ⟨i, n⟩) ⟨c ▸ u, h⟩
  obtain ⟨_, o⟩ := a.provide (line_map r e) (b.enabled e m)
  refine ⟨_,_,_,o.focus hr a.dom e,m,?_⟩
  intro p z hz
  rw [← loc_widen hr u]
  exact t.tubeChart h o (List.mem_map.mpr ⟨_, m, rfl⟩) p hz

end focus

def Inlets (R : ∀ i, PortCharts (B i) (x i)) (U : Operation B c)
    (l : List (InputPort I)) (w : TubeChart P c.chamber) :=
  ∀ ⦃i n⦄, ⟨i, n⟩ ∈ l → ∀ (h : n < (x i).count)
    (u : i ∈ U.used) (p), ∀ z ∈ (x i).chartDomain (some n),
    embeddingAt U p u ((R i).chart h p z) = w p z

namespace CompatibleCharts
variable (b : CompatibleCharts R T U F)
include b

lemma tubeOverLine_site (site : s ≠ strand)
    (e : F.Line t l) (h : Enabled s t)
    (ww : w.Regular (s.chartDomain t))
    (root : ∀ n, t = some n → ∀ (h : n < s.count) (p),
      EqOn (w p) (T.chart h p) (s.chartDomain t))
    (inlet : Inlets R U l w)
    (cut : t = none → ∀ p, ∀ z ∈ s.chartDomain t, z.2 = 0 →
      Off U p (w p z) ∧ ∀ a, All R p a →
        w.Straightens p (frame (evalAt U p a)) z) :
    TubeOverLine R T U F t l w where
  line := e
  enabled := h
  regular := ww
  root := root _
  inlet m k u p _ := inlet m k u p _
  cut d p z hz k := (cut d p z hz k).1
  through := by
    intro p a r z hz
    by_cases k : t = none ∧ z.2 = 0
    · exact (cut k.1 _ _ hz k.2).2 a r
    obtain ⟨i, n, m, u, zn⟩ := b.find_inputPort e h site hz
      (fun i j => k ⟨i, j⟩)
    have ha := (b.valid.validPort e m).2
    apply (((b.dom i).validTube ha).straightens_map zn (U.placement p u) _
      (((chartDomain_open _ _).eventually_mem zn).mono (fun y => inlet m ha u p y))).mp
    rw [show (U.placement p u).f = embeddingAt U p u from rfl, loc_act]
    exact r i n ha z zn

lemma tubeOverLine_site_root (site : s ≠ strand)
    {n} (h : n < s.count)
    (inlet : Inlets R U (F.root n) (T.chart h)) :
    TubeOverLine R T U F (some n) (F.root n) (T.chart h) :=
  b.tubeOverLine_site site (F.root_line n) h (b.cod.validTube h)
    (by intro _ e; cases e; intro _ _ _ _; rfl)
    inlet (by intro e; cases e)

lemma adaptedCharts_strand (solo : s = strand)
    (k : ∀ p a, All R p a → T.Clean p (evalAt U p a)) :
    AdaptedCharts R T U F where
  toCompatibleCharts := b
  provide := by
    rintro (_|n) _ e h
    · exact (b.site_joinsInputs e solo).elim
    exact ⟨T.chart h, {
      line := e
      enabled := h
      regular := b.cod.validTube h
      root := by intro _ e; cases e; intro _ _ _ _; rfl
      inlet := fun _ _ u => (b.site u solo).elim
      cut := by intro e; cases e
      through := fun r _ hz => k _ _ r n h _ hz
    }⟩

end CompatibleCharts

lemma RealizesLayout.var_site (good : ∀ i, (R i).Good)
    (i : I) (site : x i ≠ strand) :
    RealizesLayout R (R i) (Operation.var B i) (Wiring.var x i)
      (fun _ _ => .refl) (Operation.var B i) := by
  have all (j) (h : j ∈ (Wiring.var x i).used) : x j ≠ strand :=
    (show j = i from h) ▸ site
  refine AdaptedCharts.realizesLayout_plain ?_ all
  have b : CompatibleCharts R (R i) (Operation.var B i) (Wiring.var x i) :=
    ⟨good, good i, Wiring.valid_var _ _, ⟨fun h => ⟨h, all _ h⟩, And.left⟩⟩
  refine ⟨b, ?_⟩
  rintro (_|n) _ e h
  · cases e
  cases e
  refine ⟨_, b.tubeOverLine_site_root site h ?_⟩
  intro j m k
  have k : (⟨j, m⟩ : InputPort I) = ⟨i, n⟩ :=
    List.mem_singleton.mp (by
      rwa [show (Wiring.var x i).root n = _ from ite_eq_left (show n < (x i).count from h)] at k)
  cases k
  intro _ _ _ _ _
  rfl

lemma RealizesLayout.var_strand {i : I} {U : Operation B (B i)}
    (solo : x i = strand)
    (b : AdaptedCharts R (R i) U (Wiring.var x i)) :
    RealizesLayout R (R i) U (Wiring.var x i)
      (fun _ _ => .refl) (Operation.var B i) where
  toAdaptedCharts := b
  movingLayout := .const (.var _ _)
  cast := rfl
  act r := (b.dom i).unique solo (r i) (b.clean r)
  realizesInput := by
    intro j v
    obtain rfl : j = i := v
    refine RealizesInput.from_one b (.const (.var _ _))
      (fun _ _ _ u => (b.site u solo).elim) ?_
    intro n h
    refine ⟨_, _, _, b.tubeOverLine_root h, ?_, fun _ _ _ => rfl⟩
    simp [Wiring.var, h]

end

end OAI.Geometry.Skein.WeightedTangle.PortAction
