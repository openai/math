module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Dedekind.Subpred
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Bracket
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.SpaceGlue
import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Away

/-!
# Brackets as classifiers

P2 rec:internal. We allow Hausdorff `M`. To adapt to the generated-topology
definition, we test for "hits" at a point via vertical flat arrows, which needn't be
finitely presented. Point lifting in pullbacks and along covers makes hits into frame
points. A map `F` from opens of `M` to predicates therefore gives natural underlying
point-set maps, by sobriety. If `F(U)` holds, that map must land in `U`. Now exploit
the fact that covers admit refinement by **open** maps to prove continuity; compact
images are then closed, so we can detect that `F(U)` holds by testing landings.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Dedekind

open Sites CategoryTheory TopologicalSpace

variable {k : Type} [CommRing k] {D : Display k} [IsSite D] {V : D.Psh}
  {X Y : D.Test} {M : Type} [TopologicalSpace M]

section Covers

open PrimeSpectrum in
-- Same finite principal refinement as Sites.locally_const.
theorem locally_lands {ι : Type*} (U : ι → Opens X.base.space)
    (h : ∀ x, ∃ i, x ∈ U i) : Locally X fun _ f => ∃ i, ∀ y, locMap f y ∈ U i := by
  choose i hi using h
  have ex (x : X.base.space) : ∃ b : X.base.unop, x ∈ basicOpen b ∧ basicOpen b ≤ U (i x) := by
    obtain ⟨_, ⟨b, rfl⟩, h', h''⟩ := isTopologicalBasis_basic_opens.exists_subset_of_mem_open
      (hi x) (U (i x)).isOpen
    exact ⟨b, h', h''⟩
  choose b hb sub using ex
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover _
    (fun x => (basicOpen (b x)).isOpen) (fun x _ => Set.mem_iUnion.mpr ⟨x, hb x⟩)
  have basic : AffBasic (fun x : t => (toAway _ (b x)).op) := by
    refine .inl ⟨fun x => b x, iSup_basicOpen_eq_top_iff.mp ?_, fun _ => principal_toAway ..⟩
    refine top_unique fun y _ => Opens.mem_iSup.mpr ?_
    obtain ⟨x, hxt, hy⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ y))
    exact ⟨⟨x, hxt⟩, hy⟩
  refine (BasicCover.lift X basic).covering.locally fun (x : t) _ g => ⟨i x, fun z => sub x ?_⟩
  rw [locMap_comp, ContinuousMap.comp_apply]
  unfold locMap
  rw [BasicCover.base_lift]
  exact (principal_toAway _ (b x)).space_range.le ⟨_, rfl⟩

theorem trivial_holds (h : ∀ _ : X.base.space, False)
    (P : Subpred V) (v : SAt V X) : P.holds v :=
  P.of_locally ((locally_lands (X := X) (fun _ : Empty => ⊤) (fun x => (h x).elim)).mono
    (fun _ _ ⟨i, _⟩ => Empty.elim i))

-- Strengthening of Sites.point_lift.
private theorem open_lift {S : Sieve X} (h : S ∈ D.J X) (x : X.base.space) :
    ∃ (Y : D.Test) (f : Y ⟶ X), S f ∧ IsOpenMap (locMap f) ∧ x ∈ Set.range (locMap f) := by
  replace h := Built.of_mem h
  induction h with
  | leaf h =>
    refine ⟨_, _, h, ?_, x, by simp⟩
    rw [locMap_id]
    exact .id
  | node c _ ih =>
    obtain ⟨i, y, rfl⟩ := c.basic.joint x
    obtain ⟨Y, f, hf, of', z, rfl⟩ := ih i y
    refine ⟨Y, f ≫ c.f i, hf, ?_, z, ?_⟩
    · rw [locMap_comp]
      exact (c.basic.space_open i).comp of'
    · rw [locMap_comp]
      rfl

end Covers

section InverseImage

variable (a : V ⟶ bracket D M)

/-- Evaluate a generalized element at a section, giving its continuous function. -/
def curve (v : SAt V X) : C(X.base.space, M) :=
  (asec a X v).down

omit [IsSite D] in
theorem curve_res (v : SAt V X) (f : Y ⟶ X) (y : Y.base.space) :
    curve a (rsec V f v) y = curve a v (locMap f y) := by
  unfold curve
  rw [← rsec_asec]
  rfl

/-- Predicate "the element lands in U". -/
def lands (U : Opens M) : Subpred V where
  holds := fun _ v => ∀ x, curve a v x ∈ U
  res := fun _ _ f v h y => by rw [curve_res]; exact h _
  of_locally := fun _ v h x => by
    obtain ⟨_, f, y, -, hv, rfl⟩ := h.point x
    exact curve_res a v f y ▸ hv y

/-- Inverse image of opens is a frame map. -/
def invImage : FrameHom (Opens M) (Subpred V) where
  toFun := lands a
  map_top' := Subpred.ext fun _ _ => ⟨fun _ => trivial, fun _ _ => trivial⟩
  map_inf' U W := Subpred.ext fun _ _ => forall_and
  map_sSup' S := by
    refine le_antisymm ?_ (sSup_le ?_)
    · intro X v h
      rw [Subpred.sSup_holds]
      refine (locally_lands (X := X) (fun U : S => Opens.comap (curve a v) U.val) ?_).mono ?_
      · intro x
        obtain ⟨U, hU, hx⟩ := Opens.mem_sSup.mp (h x)
        exact ⟨⟨U, hU⟩, hx⟩
      · rintro Y f ⟨U, hv⟩
        exact ⟨lands a U, Set.mem_image_of_mem _ U.property, fun y => by
          rw [curve_res]
          exact hv y⟩
    · rintro _ ⟨U, hU, rfl⟩ X v hv x
      exact Opens.mem_sSup.mpr ⟨U, hU, hv x⟩

theorem invImage_holds (U : Opens M) (v : SAt V X) :
    (invImage a U).holds v ↔ ∀ x, curve a v x ∈ U := .rfl

end InverseImage

section Point

/-- The predicate can hold on a vertical-flat test hitting the given point. -/
def Hit (v : SAt V X) (x : X.base.space) (P : Subpred V) : Prop :=
  ∃ (Y : D.Test) (f : Y ⟶ X) (y : Y.base.space), VFlat f ∧ locMap f y = x ∧ P.holds (rsec V f v)

variable {v : SAt V X} {P Q : Subpred V}

omit [IsSite D] in
theorem hit_of_holds (h : P.holds v) (x : X.base.space) : Hit v x P :=
  ⟨X, 𝟙 X, x, .id X, by simp, by simpa⟩

omit [IsSite D] in
theorem Hit.mono {x : X.base.space} (h : Hit v x P) (l : P ≤ Q) : Hit v x Q :=
  let ⟨_, _, _, hf, e, hv⟩ := h
  ⟨_, _, _, hf, e, l hv⟩

theorem Hit.res (f : Y ⟶ X) (y : Y.base.space) (h : Hit v (locMap f y) P) :
    Hit (rsec V f v) y P := by
  obtain ⟨Z, g, z, hg, e, hv⟩ := h
  obtain ⟨W, p, q, -, sq, sq'⟩ := hg.exists_square f
  obtain ⟨w, hw, -⟩ := space_square sq' e.symm
  refine ⟨W, p, w, hg.baseChange sq, hw, ?_⟩
  rw [← rsec_comp, sq.w, rsec_comp]
  exact P.res q hv

/-- Hits at a point respect all joins and finite meets. -/
def hits (v : SAt V X) (x : X.base.space) : FrameHom (Subpred V) Prop where
  toFun := Hit v x
  map_top' := eq_true (hit_of_holds trivial x)
  map_inf' P Q := by
    refine propext ⟨fun h => ⟨h.mono inf_le_left, h.mono inf_le_right⟩, ?_⟩
    rintro ⟨⟨Y, f, y, hf, rfl, hv⟩, h⟩
    obtain ⟨Z, g, z, hg, rfl, hv'⟩ := h.res f y
    refine ⟨Z, g ≫ f, z, hg.comp hf, by simp, ?_⟩
    rw [rsec_comp]
    exact ⟨P.res g hv, hv'⟩
  map_sSup' S := by
    rw [sSup_Prop_eq]
    refine propext ⟨?_, ?_⟩
    · rintro ⟨Y, f, y, hf, rfl, hv⟩
      obtain ⟨Z, g, z, hg, ⟨P, hP, hv'⟩, rfl⟩ := ((Subpred.sSup_holds _ _).mp hv).point y
      refine ⟨_, Set.mem_image_of_mem _ hP, Z, g ≫ f, z, hg.comp hf, ?_, ?_⟩
      · rw [locMap_comp]
        rfl
      · rwa [rsec_comp]
    · rintro ⟨_, ⟨P, hP, rfl⟩, h⟩
      exact h.mono (le_sSup hP)

end Point

variable [T2Space M]

theorem realize (p : FrameHom (Opens M) Prop) : ∃ x : M, ∀ U, x ∈ U ↔ p U := by
  let B := sSup {U | ¬p U}
  have hB : ¬p B := by
    unfold B
    rw [map_sSup, sSup_Prop_eq]
    rintro ⟨_, ⟨U, h, rfl⟩, h'⟩
    exact h h'
  have yes {x} (h : x ∉ B) (U : Opens M) (h' : x ∈ U) : p U := by
    by_contra nh
    exact h ((show U ≤ B from le_sSup nh) h')
  have exists_good (U : Opens M) (h : p U) : ∃ x ∈ U, x ∉ B := by
    by_contra! nh
    exact hB ((show p U ≤ p B from (OrderHomClass.mono p) (fun x => nh x)) h)
  obtain ⟨x, -, hx⟩ := exists_good ⊤ (by rw [map_top]; trivial)
  refine ⟨x, fun U => ⟨yes hx U, fun h => ?_⟩⟩
  obtain ⟨y, hyU, hy⟩ := exists_good U h
  suffices x = y from this ▸ hyU
  by_contra ne
  obtain ⟨l, r, ol, or', hxl, hyr, disj⟩ := t2_separation ne
  obtain ⟨_, hxy, -⟩ := exists_good (⟨l, ol⟩ ⊓ ⟨r, or'⟩)
    (by rw [map_inf]; exact ⟨yes hx _ hxl, yes hy _ hyr⟩)
  exact Set.disjoint_iff.mp disj hxy

section Realize

variable (F : FrameHom (Opens M) (Subpred V))

/-- Point-set realization on each test section, via hits. -/
def raw (v : SAt V X) (x : X.base.space) : M :=
  (realize ((hits v x).comp F)).choose

theorem raw_mem (v : SAt V X) (x : X.base.space) (U : Opens M) :
    raw F v x ∈ U ↔ Hit v x (F U) :=
  (realize ((hits v x).comp F)).choose_spec U

theorem mem_of_holds {v : SAt V X} {U : Opens M} (h : (F U).holds v) (x : X.base.space) :
    raw F v x ∈ U :=
  (raw_mem ..).mpr (hit_of_holds h x)

theorem raw_res (v : SAt V X) (f : Y ⟶ X) (y : Y.base.space) :
    raw F (rsec V f v) y = raw F v (locMap f y) := by
  by_contra ne
  let U : Opens M := ⟨{raw F (rsec V f v) y}ᶜ, isClosed_singleton.isOpen_compl⟩
  have h := (raw_mem F v (locMap f y) U).mp (Ne.symm ne)
  exact ((raw_mem ..).mpr (h.res f y)) rfl

private theorem split (v : SAt V X) (U : Opens M) {K : Set M}
    (cl : IsClosed K) (sub : K ⊆ U) :
    Locally X fun _ f => (F U).holds (rsec V f v) ∨ ∀ y, raw F v (locMap f y) ∉ K := by
  classical
  let W : Opens M := ⟨Kᶜ, cl.isOpen_compl⟩
  have eq : U ⊔ W = ⊤ := top_unique fun x _ =>
    if h : x ∈ K then Or.inl (sub h) else Or.inr h
  have h : (F U ⊔ F W).holds v := by rw [← map_sup, eq, map_top]; trivial
  refine ((Subpred.sup_holds ..).mp h).mono fun Y f => Or.imp_right fun hv y => ?_
  rw [← raw_res]
  exact mem_of_holds F hv y

theorem raw_continuous (v : SAt V X) : Continuous (raw F v) := by
  refine continuous_def.mpr fun u hu => isOpen_iff_forall_mem_open.mpr fun x hx => ?_
  have h := split F v ⟨u, hu⟩ (K := {raw F v x}) isClosed_singleton (Set.singleton_subset_iff.mpr hx)
  obtain ⟨Y, f, hf, o, y, rfl⟩ := open_lift h x
  rcases Locally.holds hf with hv | nh
  · refine ⟨_, ?_, o.isOpen_range, y, rfl⟩
    rintro _ ⟨z, rfl⟩
    rw [Set.mem_preimage, ← raw_res]
    exact mem_of_holds F hv z
  · exact (nh y rfl).elim

theorem holds_iff (v : SAt V X) (U : Opens M) :
    (F U).holds v ↔ ∀ x, raw F v x ∈ U := by
  refine ⟨mem_of_holds F, fun h => (F U).of_locally ?_⟩
  refine (split F v U (isCompact_range (raw_continuous F v)).isClosed
    (Set.range_subset_iff.mpr h)).mono ?_
  exact fun _ _ => Or.rec id (fun nh => trivial_holds (fun y => nh y ⟨_, rfl⟩) _ _)

/-- From frame hom to generalized element of the bracket. -/
def realizeMap : V ⟶ bracket D M :=
  mkAsec (fun _ v => ⟨⟨raw F v, raw_continuous F v⟩⟩) fun _ _ f v =>
    ULift.ext _ _ (ContinuousMap.ext fun y => (raw_res F v f y).symm)

end Realize

theorem raw_invImage (a : V ⟶ bracket D M) (v : SAt V X) (x : X.base.space) :
    raw (invImage a) v x = curve a v x := by
  by_contra ne
  let U : Opens M := ⟨{curve a v x}ᶜ, isClosed_singleton.isOpen_compl⟩
  obtain ⟨Y, f, y, -, e, hv⟩ := (raw_mem (invImage a) v x U).mp ne
  have h := (invImage_holds ..).mp hv y
  rw [curve_res, e] at h
  exact h rfl

variable (V M) in
/-- P2 rec:internal: maps into the continuous coefficients [M] correspond by inverse
image of opens to frame maps. The prescription on every test section is
`internalEquiv_holds`. -/
def internalEquiv : (V ⟶ bracket D M) ≃ FrameHom (Opens M) (Subpred V) where
  toFun := invImage
  invFun := realizeMap
  left_inv a := ext_asec fun _ v => ULift.ext _ _ (ContinuousMap.ext (raw_invImage a v))
  right_inv F := FrameHom.ext fun U => Subpred.ext fun _ v => (holds_iff F v U).symm

theorem internalEquiv_holds (a : V ⟶ bracket D M) (U : Opens M) (v : SAt V X) :
    (internalEquiv V M a U).holds v ↔ ∀ x, curve a v x ∈ U := .rfl

end OAI.NumberTheory.Langlands.FundamentalCurve.Dedekind
