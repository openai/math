module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Atlantic.Global
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Atlantic.AtlanticCat

/-!
# The windows in global point space

The point space on Γ at a prescribed window (open set and
outside pole bound) embeds as a closed subgroup in the simultaneous
completion. We also use this to word the preservation test for a family
of would-be local maps.
-/

public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.P4.Atlantic

open Depth Depth.RCat Filter Topology
open Wide Laurent

variable {V : Type} {o : V} {h : V → ℝ}
  {C : Type*} [Category* C] [Preadditive C] [RankCat C] {T : TameSys C}
  [T.Law] [T.RankComplete] [T.AllObj] [T.AllMap] {P : Pack C} [T.Packs P]
variable {A B D : Atlantic o h T P} {a b : Pole V} {R S U : C}

local notation "J" => RCat.core T Regime.L

namespace G

open RankCat

section
variable (A) (s : Finset V) (a : Pole V) (hs : o ∈ s)

private lemma gamma_cont : Continuous (Point.total (R:=R) (X:=A.Γ s a hs)) :=
  Point.continuous_total ⟨1,fun i => lt_of_le_of_lt ((A.model s a hs).Γ_nonpos i) (by decide)⟩

private def patches (R : C) : Set (Point R (A.Γ s a hs)) :=
  {x | ∃ (b : Pole V) (hb : A.wide.High b) (c : Covers s a b) (f : R ⟶ A.wide.E b),
    Point.of ((J).map f ≫ A.embed s a hs hb c) = x}

private lemma patches_dense : Dense (patches A s a hs R) := by
  let U := patches A s a hs R
  have add : Set.MapsTo (fun p => p.1 + p.2) (U ×ˢ U) U := by
    rintro ⟨x,y⟩ ⟨⟨b,hb,c,f,hx⟩,⟨d,hd,e,g,hy⟩⟩
    refine ⟨_,hb.mono le_sup_left,c.sup e,
      f ≫ A.wide.inc hb le_sup_left + g ≫ A.wide.inc hd le_sup_right,?_⟩
    rw [Functor.map_add, Preadditive.add_comp, map_add, Functor.map_comp, Category.assoc,
      A.inc_embed, Functor.map_comp, Category.assoc, A.inc_embed, hx,hy]
  intro x
  let M := A.model s a hs
  refine Point.span (P:=fun x => x ∈ closure U) x isClosed_closure ?_ ?_ ?_
  · exact subset_closure ⟨_, M.genHigh none, M.genCovers none, 0,
      by rw [Functor.map_zero,Limits.zero_comp,map_zero]⟩
  · have k := add.closure (by fun_prop)
    rw [closure_prod_eq] at k
    exact fun x y p q => @k (x,y) ⟨p,q⟩
  · intro i f
    exact subset_closure ⟨_, M.genHigh i, M.genCovers i,
      f ≫ M.gen i, by rw [Functor.map_comp, Category.assoc, A.gen_embed]⟩

variable (x : Point R (A.Γ s a hs))

private lemma lift :
    ∃ y, ∀ v, localAt v y = Point.post (A.exp s a hs v) x := by
  apply exists_global
  intro ε e
  let F z := (x-z).total
  have c : Continuous F := (gamma_cont A s a hs).comp (continuous_const.sub continuous_id)
  have p : F x < ε := by simpa [F]
  obtain ⟨_,w,b,hb,m,f,rfl⟩ := mem_closure_iff.mp (patches_dense A s a hs x) _
    (isOpen_lt c continuous_const) p
  refine ⟨plant A hb f, fun v => ?_⟩
  have k := Point.total_post (x - Point.of ((J).map f ≫ A.embed s a hs hb m)) (A.exp s a hs v)
  rw [map_sub,Point.post_of,Category.assoc,A.embed_exp] at k
  rw [localAt_plant]
  exact k.trans (le_of_lt w)

/-- Points at this window contribute to global point space. -/
def window : Point R (A.Γ s a hs) →+ A.G R where
  toFun z := (lift A s a hs z).choose
  map_zero' := localAt_injective o (by rw [Exists.choose_spec (lift A s a hs 0), map_zero,map_zero])
  map_add' x y := localAt_injective o (by
    rw [map_add, Exists.choose_spec (lift A s a hs (x+y)),
      Exists.choose_spec (lift A s a hs x), Exists.choose_spec (lift A s a hs y), map_add])

lemma localAt_window (v : V) :
    localAt v (window A s a hs x) = Point.post (A.exp s a hs v) x :=
  (lift A s a hs x).choose_spec v

lemma window_of (hb : A.wide.High b) (c : Covers s a b) (f : R ⟶ A.wide.E b) :
    window A s a hs (Point.of ((J).map f ≫ A.embed s a hs hb c)) = plant A hb f :=
  localAt_injective o (by rw [localAt_window, localAt_plant, Point.post_of,
    Category.assoc,A.embed_exp])

private lemma norm_window_le :
    ‖window A s a hs x‖ ≤ x.total := by
  rw [← total_localAt o,localAt_window]
  exact Point.total_post ..

@[fun_prop]
lemma continuous_window : Continuous (window (R:=R) A s a hs) := by
  apply continuous_of_continuousAt_zero
  rw [ContinuousAt, map_zero]
  have t := (gamma_cont (R:=R) A s a hs).tendsto 0
  rw [Point.total_zero] at t
  exact squeeze_zero_norm (norm_window_le A s a hs) t

lemma norm_window : ‖window A s a hs x‖ = x.total := by
  refine le_antisymm (norm_window_le ..) ?_
  refine closure_minimal ?_ (isClosed_le (gamma_cont ..)
    (continuous_window A s a hs).norm) (patches_dense A s a hs x)
  rintro _ ⟨b,hb,c,f,rfl⟩
  dsimp only [_root_.Set.mem_ofPred_eq]
  rw [window_of,norm_plant, ← Point.post_of, ← Point.total_of_core (T:=T) (r:=.L)]
  exact Point.total_post ..

/-- Expansion at total rank is isometric on all points at this window. -/
lemma total_exp (v : V) :
    (Point.post (A.exp s a hs v) x).total = x.total := by
  rw [← localAt_window,total_localAt,norm_window]

lemma antilip_window : AntilipschitzWith 1 (window (R:=R) A s a hs) :=
  AntilipschitzWith.of_le_mul_dist fun x y => by
    rw [dist_eq_norm_sub,dist_eq_norm_sub,← map_sub,norm_window,NNReal.coe_one,one_mul]
    exact Point.norm_le _

lemma isClosed_window : IsClosed (Set.range (window (R:=R) A s a hs)) :=
  (antilip_window A s a hs).isClosed_range
    (uniformContinuous_addMonoidHom_of_continuous (continuous_window ..))

lemma mem_window (hb : A.wide.High b) (c : Covers s a b) (f : R ⟶ A.wide.E b) :
    plant A hb f ∈ Set.range (window A s a hs) :=
  ⟨_,window_of A s a hs hb c f⟩

end

end G

open G

lemma Preserves.of_points (f : ∀ v, A.LA v ⟶ B.LA v) {s : Finset V} (hs : o ∈ s)
    (h : ∀ d (hd : A.wide.High d), Covers s a d →
      ∃ y ∈ Set.range (window B s b hs), ∀ v,
        localAt v y = Point.of (A.expand v hd ≫ f v)) :
    Preserves f s a b hs := by
  refine Preserves.of_expand fun d c hd => ?_
  obtain ⟨_,⟨x,rfl⟩,e⟩ := h d hd c
  have σext (x y : Point (A.wide.E d) (B.locals s))
      (b : ∀ v, Point.post (σπ _ v) x = Point.post (σπ _ v) y) : x = y := by
    rw [← Point.post_id x, ← Point.post_id y, ← sigma_total,Point.post_sum,Point.post_sum]
    exact Finset.sum_congr rfl fun _ _ => by rw [Point.post_comp,Point.post_comp,b]
  have w : Point.post (B.incl s b hs) x = Point.of (A.expandAll s hd ≫ localSum f s) := by
    refine σext _ _ (fun v => ?_)
    rw [← Point.post_comp,B.incl_σπ,← localAt_window,e,Point.post_of,
      Category.assoc,localSum,map_σπ,A.expandAll_σπ_assoc]
  apply Point.of_injective
  rw [← Category.assoc,← Point.post_of,← w,← Point.post_comp,B.incl_proj,Point.post_zero,map_zero]

variable (A)

/-- Expansion through a prefix is the finite-band reading there. -/
lemma expand_prefix {v : V} {k : ℤ} (hb : A.wide.High b) (hk : k ≤ -b v) (l : ℤ) :
    A.expand v hb ≫ (A.LA v).mask ((A.LA v).lt l) =
      (J).map (A.wide.read v l hb hk) ≫ A.bandIncl v k l := by
  have z : A.expand v hb ≫ (A.LA v).mask ((A.LA v).ge k) = A.expand v hb :=
    (comp_mask_eq_self_iff ..).mpr fun _ _ h => (A.expand_allows _ _ hk) h le_rfl
  rw [← z,Category.assoc,mask_comp,← A.bandProj_incl,A.expand_bandProj_assoc _ _ hk]

lemma rate_plant {v : V} {k : ℤ} (hb : A.wide.High b) (hk : k ≤ -b v) (l : ℤ)
    (f : R ⟶ A.wide.E b) :
    Point.rate l (localAt v (plant A hb f)) = RankCat.rk (f ≫ A.wide.read v l hb hk) := by
  have : IsSplitMono (A.bandIncl v k l) := ⟨⟨⟨_, A.bandIncl_proj ..⟩⟩⟩
  rw [← Point.total_prefix,localAt_plant,Point.post_of,Category.assoc,A.expand_prefix hb hk,
    ← Functor.map_comp_assoc, ← Point.post_of,Point.total_post_split,Point.total_of_core]

section

open RankCat
variable {k : ℤ} (v : V) (l : ℤ) (ha : A.wide.High a) (hk : k ≤ -a v)
    (s : SplitEpi (A.wide.read v l ha hk)) (x : (RCat.core T .L).obj R ⟶ A.LA v)

/-- Interpolate a column known to have depth ≥ k, using a chosen reading split. -/
@[expose] def interpolate : R ⟶ A.wide.E a :=
  (J).preimage (x ≫ A.bandProj v k l) ≫ s.section_

variable (hx : Point.rate k (Point.of x) = 0)
include hx

private lemma prefix_column :
    x ≫ A.bandProj v k l ≫ A.bandIncl v k l = x ≫ (A.LA v).mask ((A.LA v).lt l) := by
  rw [A.bandProj_incl, ← mask_comp _ ((A.LA v).ge k) ((A.LA v).lt l), ← Category.assoc]
  rw [show x ≫ (A.LA v).mask ((A.LA v).ge k) = x from
    Point.of_injective (by rw [← Point.post_of]; exact Point.rate_zero_tail _ hx)]

lemma rate_interpolate :
    Point.rate l (localAt v (plant A ha (A.interpolate v l ha hk s x)) - Point.of x) = 0 := by
  rw [Point.rate_sub_zero_iff, localAt_plant, Point.post_of,Category.assoc,A.expand_prefix ha hk,
    ← Functor.map_comp_assoc, interpolate, Category.assoc,s.id,Category.comp_id,
    Functor.map_preimage,Category.assoc,A.prefix_column v l x hx, Point.post_of]

lemma rk_interpolate :
    rk (A.interpolate v l ha hk s x) ≤ Point.rate l (Point.of x) := by
  refine (rk_comp_le_left ..).trans ?_
  rw [← Point.total_of_core (T:=T) (r:=.L),Functor.map_preimage,
    ← Point.total_prefix, Point.post_of, ← A.prefix_column v l x hx,
    ← Category.assoc, ← Point.post_of (f:=A.bandIncl v k l)]
  have : IsSplitMono (A.bandIncl v k l) := ⟨⟨⟨_, A.bandIncl_proj ..⟩⟩⟩
  exact (Point.total_post_split ..).ge

omit hx in
lemma zero_plant {m : ℤ} (hm : m ≤ -a v) (f : R ⟶ A.wide.E a) :
    Point.rate m (localAt v (plant A ha f)) = 0 := by
  rw [A.rate_plant ha hm, A.wide.short_read _ _ _ hm, Limits.comp_zero,rk_zero]

end

section

variable (s : Finset V) (a : Pole V) (hs : o ∈ s) {v : V}

variable {w : V} (hv : v ∈ s) (hw : w ∈ s) (n : w ≠ v)
include hv hw n

omit [RankCat C] [T.Law] [T.RankComplete] [T.Packs P] [T.AllObj] [T.AllMap] in
lemma window_interpolation {k l : ℝ} (p : k ≤ l) :
    ∃ (b : Pole V) (hb : A.wide.High b), Covers s a b ∧
      ∃ hk : k = -b v, IsSplitEpi (A.wide.read v l hb hk.le) := by
  let d := raiseTo A.wide.ceil (anchor a v l) w
  have hd : A.wide.High d := raiseTo_deg ..
  have dz : d v = -l :=
    ((raiseTo_bump ..).away n.symm).symm.trans (anchor.same ..)
  let b := anchor d v k
  have e : Bump v d b := Bump.update (dz.le.trans (neg_le_neg p))
  refine ⟨b,hd.mono e.le,?_,anchor.depth .., ⟨⟨A.frame.lift hd e (anchor.depth ..) (by rw [dz,neg_neg])⟩⟩⟩
  intro i hi
  have ni : i ≠ v := ne_of_mem_of_not_mem hv hi |>.symm
  rw [← e.away ni, show d i = (anchor a v l) i from
    ((raiseTo_bump ..).away (ne_of_mem_of_not_mem hw hi).symm).symm,
    anchor.away ni]

lemma denseRange_exp : DenseRange (Point.post (R:=R) (A.exp s a hs v)) := by
  let K := (Point.post (R:=R) (A.exp s a hs v)).range
  intro x
  change x ∈ K.topologicalClosure
  refine Point.span_prefix (P:=fun x => x ∈ K.topologicalClosure) x
    K.isClosed_topologicalClosure K.topologicalClosure.zero_mem
    (fun _ _ => K.topologicalClosure.add_mem) ?_
  intro (k : ℤ) f l
  let g := (J).map f ≫ (A.LA v).ιCore k
  rcases lt_or_ge k l with p|p
  · obtain ⟨b,hb,c,hk,⟨⟨D⟩⟩⟩ := A.window_interpolation s a hv hw n (Int.cast_le.mpr p.le)
    let u := A.interpolate v l hb hk.le D g
    refine ⟨_,K.le_topologicalClosure ⟨Point.of ((J).map u ≫ A.embed s a hs hb c),rfl⟩, ?_⟩
    rw [Point.post_of,Category.assoc,A.embed_exp, ← localAt_plant]
    refine A.rate_interpolate v l _ _ D g ?_
    rw [Point.rate_zero_iff,Point.post_of,Category.assoc,
      (A.LA v).ιCore_mask_zero ((A.LA v).lt k) (lt_irrefl _),
      Limits.comp_zero,map_zero]
  · refine ⟨0, K.topologicalClosure.zero_mem, ?_⟩
    rw [zero_sub,Point.rate_neg,← Point.total_prefix,Point.total_eq_zero,Point.post_of,
      Category.assoc,(A.LA v).ιCore_mask_zero ((A.LA v).lt l) p.not_gt,Limits.comp_zero,map_zero]

lemma epi_exp_point : Epi (A.exp s a hs v) := by
  refine ⟨fun f g e => Point.post_ext fun {R} x =>
    (A.denseRange_exp (R:=R) s a hs hv hw n).induction_on x
      (isClosed_eq (Point.continuous_post _) (Point.continuous_post _))
      (fun x => ?_)⟩
  rw [← Point.post_comp,e,Point.post_comp]

end

lemma denseRange_localAt [Nontrivial V] (v : V) :
    DenseRange (localAt (A:=A) (R:=R) v) := by
  classical
  obtain ⟨w,n⟩ := exists_ne v
  let s : Finset V := {o,v,w}
  have hs : o ∈ s := by simp [s]
  refine (A.denseRange_exp s 0 hs (by simp [s]) (by simp [s]) n).mono ?_
  rintro _ ⟨x,rfl⟩
  exact ⟨_,localAt_window ..⟩

/-! ## Generators -/

section
variable {W : RCat T .L}

lemma core_output (g : (J).obj R ⟶ W) (i) :
    g ≫ W.πCore i = (J).map (g i ()) :=
  RCat.hom_ext' (by rintro ⟨⟩ ⟨⟩; exact comp_πCore_apply ..)

lemma core_input (i) (g : W ⟶ (J).obj R) :
    W.ιCore i ≫ g = (J).map (g () i) :=
  RCat.hom_ext' (by rintro ⟨⟩ ⟨⟩; exact ιCore_comp_apply ..)
end

section
variable (v : V) (k l : ℤ) (ha : A.wide.High a) (hk : k ≤ -a v)
    (s : SplitEpi (A.wide.read v l ha hk))

/-- Interpolating the input unit column at depth k. -/
@[expose] def pin : (A.LA v).obj k ⟶ A.wide.E a :=
  (A.coords.band v).proj k l () k ≫ s.section_

lemma rate_pin :
    Point.rate l (localAt v (plant A ha (A.pin v k l ha hk s)) -
      Point.of ((A.LA v).ιCore k)) = 0 := by
  have h := A.rate_interpolate v l ha hk s ((A.LA v).ιCore k) (by
    rw [Point.rate_zero_iff,Point.post_of,(A.LA v).ιCore_mask_zero ((A.LA v).lt k) (lt_irrefl _),
      map_zero])
  rw [interpolate,core_input,Functor.preimage_map] at h
  exact h

end

end BSD.P4.Atlantic

end OAI.NumberTheory.BirchSwinnertonDyer
