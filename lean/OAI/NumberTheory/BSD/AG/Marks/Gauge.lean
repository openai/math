module

public import OAI.NumberTheory.BSD.AG.Marks.Bridge
public import OAI.NumberTheory.BSD.AG.Grade.API
import OAI.NumberTheory.BSD.AG.Stage.Split
import OAI.NumberTheory.BSD.AG.Stage.SubCoord
import OAI.NumberTheory.BSD.AG.Marks.Extend

/-!
# Existence of gauges

For a point y of a space over k (algebraically closed), and a chosen
origin point a, our fiber coordinate gauge should have these properties:

1. multiplicative in lines
2. compatible with rigidified line isomorphisms

On lines isomorphic to the trivial line the gauge is forced by (2),
and always exists if global regular functions are constant. Explicitly
for an everywhere nonvanishing section u of -L, the gauge of L
is `u(y) / u(a)`. We get (1) on this subgroup.

We can extend the gauge to all lines multiplicatively by injectivity
of the divisible group of units of k.

We establish gauge compatibility for encoded sections and independence
of `sections` from stage size.
-/

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BSD.AG.MarkConstruction

local notation "k" => Kalg
local notation "k'" => LR.of Kalg

private theorem trivialized_mul {X : Space} {L M : Line X} {u v : (Val X)ˣ}
    (hu : (-L).Section u.val) (hv : (-M).Section v.val) :
    (-(L + M)).Section (u*v).val := by
  rw [neg_add]
  exact hu.mul hv

/-- Lines with trivializations. -/
private def trivialized (X : Space) : AddSubgroup (Line X) where
  carrier := {L | ∃ u : (Val X)ˣ, (-L).Section u.val}
  zero_mem' := ⟨1, by rw [neg_zero]; exact Line.Section.one⟩
  add_mem' := by
    rintro L M ⟨u,hu⟩ ⟨v,hv⟩
    exact ⟨u*v, trivialized_mul hu hv⟩
  neg_mem' := by
    rintro L ⟨u,hu⟩
    exact ⟨u⁻¹, hu.inv_unit⟩

public theorem exists_gauge {X : Space} (a y : X k')
    (h : ∀ f : Val X, Reg f → f y = f a) :
    ∃ χ, IsGauge a y χ := by
  let atPoint (x : X k') : (Val X)ˣ →* kˣ := Units.map (Val.eval x).toMonoidHom
  let read : (Val X)ˣ →* kˣ := atPoint y / atPoint a
  have unique {L : Line X} {u v : (Val X)ˣ}
      (hu : (-L).Section u.val) (hv : (-L).Section v.val) :
      read u = read v := by
    have hh : (0 : Line X).Section (u/v).val := by
      simpa only [add_neg_cancel, div_eq_mul_inv, Units.val_mul] using hu.mul hv.inv_unit
    rw [← div_eq_one, ← map_div]
    exact div_eq_one.mpr (Units.ext <| h (u/v).val (Line.zero_section_iff.mp hh))
  choose t ht using show ∀ L : trivialized X, ∃ u : (Val X)ˣ, (-L.val).Section u.val from
    fun L => L.property
  let base : trivialized X →+ Additive kˣ :=
    { toFun := fun L => Additive.ofMul (read (t L))
      map_zero' := by
        apply Additive.toMul.injective
        change read (t 0) = 1
        rw [← map_one read]
        exact unique (ht 0) (by rw [AddSubgroup.coe_zero, neg_zero]; exact Line.Section.one)
      map_add' := fun L M => by
        apply Additive.toMul.injective
        change read (t (L+M)) = read (t L) * read (t M)
        rw [← map_mul]
        exact unique (ht (L+M)) (trivialized_mul (ht L) (ht M)) }
  obtain ⟨χ, hχ⟩ := extend_character (trivialized X) base
  refine ⟨χ, ?_⟩
  intro L u hu
  let L' : trivialized X := ⟨L, u, hu⟩
  have hbase : χ L = base L' := congrArg (· L') hχ
  have hval : (χ L).toMul = read u := by
    rw [hbase]
    exact unique (ht L') hu
  rw [hval]
  exact congrArg Units.val (div_mul_cancel (atPoint y u) (atPoint a u))

private theorem IsGauge.pull {X Y : Space} {a x : X k'}
    {χ : Line X →+ Additive kˣ} (h : IsGauge a x χ)
    (g : Hom X Y) :
    IsGauge (g a) (g x) (χ.comp (Line.pullHom g)) := by
  intro L u hu
  exact h (L.pull g) (Units.map g.val.toMonoidHom u)
    (by rw [← Line.neg_pull]; exact hu.pull g)

private theorem IsGauge.for_iso {X : Space} {a y : X k'}
    {χ : Line X →+ Additive kˣ} (h : IsGauge a y χ)
    {L M : Line X} (e : Line.Iso L M) :
    (χ M).toMul.val * e.val y = (χ L).toMul.val * e.val a := by
  have hu := h (L-M) e.unit (by rw [neg_sub]; exact e.isSection)
  rw [Line.Iso.unit_val] at hu
  have hv : (χ M).toMul * (χ (L-M)).toMul = (χ L).toMul :=
    calc
      _ = ((χ M) + χ (L-M)).toMul := rfl
      _ = _ := by rw [← map_add, add_sub_cancel]
  rw [← hu, ← mul_assoc, ← Units.val_mul, hv]

-- For performance of `Module Kalg` synthesis: trying restriction of
-- scalars from ℂ first can cause large failed searches.
attribute [-instance] IntermediateField.instModuleSubtypeMem
  IntermediateField.instSMulSubtypeMem Subsemiring.instModuleSubtypeMem

/-! ## Gauges for stages -/

open RankCircuits.EC (Geo)
local notation "ii" => Kalg.I

variable {E : Geo} {t : Bool} {I J : Scope}

local notation "S" => stage E k t J

private theorem sub_origin_k (E : Geo) (s : Bool) (I : Scope) (t : Bool) (J : Scope)
    (A : Width) :
    stage.sub E ii s I t J A (stage.kOrigin E s I) = stage.kOrigin E t J :=
  stage.sub_origin (R := k') (RingHom.id k)

section
variable [stage.RegAPI]

public theorem reg_const {x : S k'} (hx : x.1 = RingHom.id k) {f : Val S} (hf : Reg f) :
    f x = f (stage.kOrigin E t J) := by
  let F : O S := ⟨f,hf⟩
  have eq : F = (stage.base E k t J).reg ((stage.origin E k t J).reg F) :=
    stage.RegAPI.origin_injective rfl
  calc
    _ = f (x.1,0) := congrArg (fun G => G.val x) eq
    _ = _ := by rw [hx]

private theorem factor_gauge (p : MarkPoint) :
    IsGauge (stage.kOrigin E t J) (p.eval E t J) (factor E t J p) := by
  let a := stage.kOrigin E true p.scope
  let x := site E p.scope p.code
  let g := stage.sub E ii true p.scope t J p.coord
  have h : IsGauge a x (gauge a x) :=
    gauge_spec a x (exists_gauge a x fun _ => reg_const rfl)
  rw [← sub_origin_k E true p.scope t J p.coord, MarkPoint.eval_def]
  have eq : factor E t J p = (gauge a x).comp (Line.pullHom g) :=
    AddMonoidHom.ext fun _ => factor_def _ _ _ _ _
  rw [eq]
  exact h.pull g

variable {L M : Line (stage E k t J)}

public theorem enc_iso (e : Line.Iso L M) (f : Val S) :
    encode M (e.val * f) = (e.val (stage.kOrigin E t J) : k) • encode L f := by
  funext p
  rw [encode_apply, Pi.smul_apply, smul_eq_mul, encode_apply, Val.mul_apply,
    ← mul_assoc, (factor_gauge p).for_iso e, mul_assoc]
  exact mul_left_comm _ _ _

public theorem enc_ratio (h : stage.Rel L M) (f : Val S) :
    encode M ((stage.ratio L M).val * f) = encode L f := by
  have he : (h.iso.val (stage.kOrigin E t J) : k) = 1 := by
    rw [h.iso_val]
    exact congrArg (Val.eval (R := k') (RingHom.id k)) h.origin_one
  rw [← h.iso_val, enc_iso h.iso, he, one_smul]

private theorem realized_le_of_rel (h : stage.Rel L M) :
    realized L ≤ realized M := by
  intro s hs
  obtain ⟨f,hf,rfl⟩ := mem_realized.mp hs
  rw [← enc_ratio h]
  exact encode_mem (h.transport hf)

public theorem realized_eq_of_rel (h : stage.Rel L M) :
    realized L = realized M :=
  le_antisymm (realized_le_of_rel h) (realized_le_of_rel h.symm)

end

private theorem site_zero (E : Geo) :
    site E (0 : MarkPoint).scope (0 : MarkPoint).code =
      stage.kOrigin E true (0 : MarkPoint).scope :=
  stage.ext rfl fun _ hi => (Finset.notMem_empty _ hi).elim

public theorem eval_origin (E : Geo) (t : Bool) (J : Scope) :
    MarkPoint.eval E t J 0 = stage.kOrigin E t J := by
  rw [MarkPoint.eval_def, site_zero, sub_origin_k]

public theorem enc_origin (L : Line S) (f : Val S) :
    encode L f 0 = f (stage.kOrigin E t J) := by
  rw [encode_apply, factor_def, eval_origin, site_zero, stage.kOrigin, gauge_origin]
  exact one_mul _

/-! ## Independence of scope

For two stages `I ⊆ J`, the larger stage projects to the smaller by
`resize`. Pulling a section along this projection gives the same encoded
function.

Conversely, for a line pulled from the smaller, sections can be
restricted to the smaller by setting extra coordinates to zero.
At least for lines which literally trivialize over field points,
any section is constant as the extra coordinates vary (at fixed
k-point of I), by constancy of regular functions. Its restriction
therefore has the same encoding.
-/

private theorem enc_extend (h : I ⊆ J) (L : Line (stage E k t I))
    (f : Val (stage E k t I)) :
    encode (L.pull (stage.resize E k t J I)) ((stage.resize E k t J I).val f) =
      encode L f := by
  funext p
  rw [encode_apply, encode_apply, factor_def, factor_def,
    ← Line.pull_comp, Hom.val_apply, MarkPoint.eval_def, MarkPoint.eval_def,
    ← Hom.comp_apply, stage.resize_comp_sub_of_subset h]

open stage

/-- Slice by fixing the coordinates of I to those in x. -/
private theorem exists_slice (h : I ⊆ J) (x : S k') (hx : x.1 = RingHom.id k) :
    ∃ (slice : Hom S S) (fixed : Hom (Spec k) (stage E k t I)),
      (resize E k t J I).comp slice = fixed.comp (stage.base E k t J) ∧
      slice x = x ∧
      slice (kOrigin E t J) = resize E k t I J (resize E k t J I x) := by
  let fixed := test (resize E k t J I x)
  let const := fixed.comp (stage.base E k t J)
  refine ⟨assemble ((stage.base E k t I).comp const) (fun i _ =>
    if i ∈ I then (stage.get E k t I i).comp const else stage.get E k t J i),
    fixed, ?_, ?_, ?_⟩
  · refine hom_ext_get rfl ?_
    intro i hi
    rw [← Hom.comp_assoc, get_comp_resize hi, get_comp_assemble _ _ (h hi), ite_eq_left hi]
  · have hc : const x = resize E k t J I x := by
      change fixed x.1 = _
      rw [hx]
      exact test_id _
    apply ext_get
    · rw [assemble_fst, Hom.comp_apply, hc]
      rfl
    · intro i hi
      rw [get_assemble _ _ hi]
      by_cases hi' : i ∈ I
      · rw [ite_eq_left hi', Hom.comp_apply, hc, get_resize hi']
      · rw [ite_eq_right hi']
  · have hc : const (kOrigin E t J) = resize E k t J I x := test_id _
    apply ext_get
    · rw [assemble_fst, Hom.comp_apply, hc]
      rfl
    · intro i hi
      rw [get_assemble _ _ hi, get_resize hi]
      by_cases hi' : i ∈ I
      · rw [ite_eq_left hi', Hom.comp_apply, hc]
      · rw [ite_eq_right hi', get_of_notMem hi']
        exact get_origin (R := k') (RingHom.id k)

variable [stage.RegAPI]

private theorem realized_extend (h : I ⊆ J) (L : Line (stage E k t I))
    (trivializes : ∀ fixed : Hom (Spec k) (stage E k t I), L.pull fixed = 0) :
    realized (L.pull (resize E k t J I)) = realized L := by
  ext s
  rw [mem_realized, mem_realized]
  constructor
  · rintro ⟨f,hf,rfl⟩
    refine ⟨(resize E k t I J).val f, ?_, ?_⟩
    · have := hf.pull (resize E k t I J)
      rwa [← Line.pull_comp, resize_comp_resize (by simpa), resize_self, Line.pull_id] at this
    · rw [← enc_extend h]
      funext p
      rw [encode_apply, encode_apply, Hom.val_apply, Hom.val_apply]
      apply congrArg (_ * ·)
      obtain ⟨slice,fixed,eqn,at_x,at_zero⟩ := exists_slice h _ (p.eval_base E t J)
      have hr := hf.pull slice
      rw [← Line.pull_comp, eqn, Line.pull_comp, trivializes, Line.zero_pull,
        Line.zero_section_iff] at hr
      have he := reg_const (p.eval_base E t J) hr
      rw [Hom.val_apply, Hom.val_apply, at_x, at_zero] at he
      exact he.symm
  · rintro ⟨f,hf,rfl⟩
    exact ⟨_, hf.pull (resize E k t J I), enc_extend h L f⟩

variable [stage.GradeAPI]

private theorem realized_line_le_scope (E : Geo) (t : Bool) (h : I ⊆ J) {W : Width}
    (hi : W.In I) :
    realized (line E ii t J W) = realized (line E ii t I W) := by
  rw [← pull_line_resize E ii t J hi]
  exact realized_extend h _ (pull_line_field E ii t I W)

public theorem realized_matrix_line (E : Geo) {t : Bool} {J : Scope} {W : Width}
    (hw : RawWidth t W) (hj : W.In J) :
    realized (line E ii t J W) = sections E t W := by
  obtain ⟨I,hi,h⟩ := sections_seed E hw
  rw [← h, ← realized_line_le_scope E t (show J ⊆ I ∪ J from Finset.subset_union_right) hj,
    realized_line_le_scope E t Finset.subset_union_left hi]

end OAI.NumberTheory.BSD.AG.MarkConstruction
