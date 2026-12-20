module

public import OAI.NumberTheory.BSD.AG.Marks.Defs

/-!
# Dictionary with geometry

The `encode` and `decode` linear maps (`Marks.Encode`) are inverse
between sections and `realized`. This interface identifies
`realized` for a matrix line with `sections`, and states compatibilities
for point evaluations, substitutions and line isomorphisms.
See also the extension to line homomorphisms in
`Marks.HomBridge`.
-/

@[expose] public section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.AG

-- For performance of `Module Kalg` synthesis: trying restriction of
-- scalars from ℂ first can cause large failed searches.
attribute [-instance] IntermediateField.instModuleSubtypeMem
  IntermediateField.instSMulSubtypeMem Subsemiring.instModuleSubtypeMem

open RankCircuits.EC (Geo)
local notation "k" => Kalg
local notation "k'" => LR.of Kalg
local notation "ii" => Kalg.I

noncomputable abbrev stage.kOrigin (E : Geo) (t : Bool) (J : Scope) : stage E k t J k' :=
  (RingHom.id k, 0)

class EncodeAPI : Prop where
  eval_surj {E : Geo} {t : Bool} {J : Scope} (x : stage E k t J k')
      (hx : x.1 = RingHom.id k) : ∃ p : MarkPoint, p.eval E t J = x

  eval_zero (E : Geo) (t : Bool) (J : Scope) :
      MarkPoint.eval E t J 0 = (stage.kOrigin E t J)

  eval_sub (E : Geo) {s : Bool} {I : Scope} {t : Bool} (J : Scope)
      {A : Width} (ha : AGSubst s t A) (hi : A.Cols I) (p : MarkPoint) :
      (p.sub A).eval E t J = stage.sub E ii s I t J A (p.eval E s I)

  encode_apply_zero {E : Geo} {t : Bool} {J : Scope}
      (L : Line (stage E k t J)) (f : Val (stage E k t J)) :
      encode L f 0 = f (stage.kOrigin E t J)

  encode_in {E : Geo} {t : Bool} {J : Scope}
      (L : Line (stage E k t J)) (f : Val (stage E k t J)) :
      MarkVal.In (encode L f) J

  encode_sub {E : Geo} {s : Bool} {I : Scope} {t : Bool} {J : Scope}
      {A : Width} (ha : AGSubst s t A) (hi : A.Cols I)
      (L : Line (stage E k t J)) (f : Val (stage E k t J)) :
      encode (L.pull (stage.sub E ii s I t J A)) ((stage.sub E ii s I t J A).val f) =
        pullM A (encode L f)

  encode_resize {E : Geo} {t : Bool} (I : Scope) {J : Scope}
      (L : Line (stage E k t J)) (f : Val (stage E k t J)) :
      encode (L.pull (stage.resize E k t I J)) ((stage.resize E k t I J).val f) =
        pullM (projW I) (encode L f)

  encode_proj {E : Geo} {J : Scope} (d : ℕ+)
      (L : Line (stage E k false J)) (f : Val (stage E k false J)) :
      encode (L.pull (stage.proj E k J d)) ((stage.proj E k J d).val f) =
        pullM (lev J (d:ℚ)⁻¹) (encode L f)

  encode_step {E : Geo} {J : Scope} (d : ℕ+)
      (L : Line (stage E k false J)) (f : Val (stage E k false J)) :
      encode (L.pull (stage.step E k J d)) ((stage.step E k J d).val f) =
        pullM (lev J d) (encode L f)

  encode_ratio {E : Geo} {t : Bool} {J : Scope}
      {L M : Line (stage E k t J)} (h : stage.Rel L M)
      (f : Val (stage E k t J)) :
      encode M ((stage.ratio L M).val * f) = encode L f

  encode_iso {E : Geo} {t : Bool} {J : Scope}
      {L M : Line (stage E k t J)} (e : Line.Iso L M)
      (f : Val (stage E k t J)) :
      encode M (e.val * f) = (e.val (stage.kOrigin E t J) : k) • encode L f

  encode_inj {E : Geo} {t : Bool} {J : Scope}
      {L : Line (stage E k t J)} {f g : Val (stage E k t J)}
      (hf : L.Section f) (hg : L.Section g)
      (eqn : encode L f = encode L g) : f = g

  noBase_encode {E : Geo} {t : Bool} {J : Scope}
      {L M : Line (stage E k t J)} {f g : Val (stage E k t J)}
      (hf : L.Section f) (hg : M.Section g) :
      NoBase (encode L f) (encode M g) ↔
        ∀ ⦃R : LR⦄ (x : stage E k t J R), IsUnit (f x) ∨ IsUnit (g x)

  realized_eq {E : Geo} {t : Bool} {J : Scope}
      {L M : Line (stage E k t J)} (h : stage.Rel L M) :
      realized L = realized M

  realized_line (E : Geo) {t : Bool} {J : Scope} {W : Width}
      (hw : RawWidth t W) (hj : W.In J) :
      realized (stage.line E ii t J W) = sections E t W

  encode_rowZ (E : Geo) {t : Bool} {J : Scope} {c : Color} {x : MarkRow}
      (hx : AGRow t c x) (hj : x.support ⊆ J) :
      encode ((Curve.θ _).pull (stage.row E ii t J c x))
        ((stage.row E ii t J c x).val (Curve.Z _)) = rowZ E c x

  encode_markZ (E : Geo) (t : Bool) {J : Scope} {i : Axis} (hi : i ∈ J) :
      encode ((Curve.θ _).pull (stage.coord E k t J i))
        ((stage.coord E k t J i).val (Curve.Z _)) = markZ E i

  encode_rowX (E : Geo) {t : Bool} {J : Scope} {c : Color} {x : MarkRow}
      (hx : AGRow t c x) (hj : x.support ⊆ J) :
      encode (2 • (Curve.θ _).pull (stage.row E ii t J c x))
        ((stage.row E ii t J c x).val (Curve.X _)) = rowX E c x

  encode_markX (E : Geo) (t : Bool) {J : Scope} {i : Axis} (hi : i ∈ J) :
      encode (2 • (Curve.θ _).pull (stage.coord E k t J i))
        ((stage.coord E k t J i).val (Curve.X _)) = markX E i

  encode_rowY (E : Geo) {t : Bool} {J : Scope} {c : Color} {x : MarkRow}
      (hx : AGRow t c x) (hj : x.support ⊆ J) :
      encode (3 • (Curve.θ _).pull (stage.row E ii t J c x))
        ((stage.row E ii t J c x).val (Curve.Y _)) = rowY E c x

  encode_markY (E : Geo) (t : Bool) {J : Scope} {i : Axis} (hi : i ∈ J) :
      encode (3 • (Curve.θ _).pull (stage.coord E k t J i))
        ((stage.coord E k t J i).val (Curve.Y _)) = markY E i

export EncodeAPI
  (eval_surj eval_zero eval_sub encode_apply_zero encode_in
   encode_sub encode_resize encode_proj encode_step encode_ratio encode_iso
   encode_inj noBase_encode realized_eq realized_line
   encode_rowZ encode_rowX encode_rowY encode_markZ encode_markX encode_markY)

end OAI.NumberTheory.BSD.AG
end

/-!
## Decoding API

Additional lemmas for encode/decode on geometric sections.
For the Hom version see `Marks.HomBridge`.

The `EncodePull f A` predicate bundles compatibility of pullbacks
along f with pullback by A on marker values (on all lines and
all raw sections). It holds in particular for substitution, resize
and stage transition maps.
-/

noncomputable section
set_option autoImplicit false

-- For performance of `Module Kalg` synthesis: trying restriction of
-- scalars from ℂ first can cause large failed searches.
attribute [-instance] IntermediateField.instModuleSubtypeMem
  IntermediateField.instSMulSubtypeMem Subsemiring.instModuleSubtypeMem

public section
namespace OAI.NumberTheory.BSD.AG

open RankCircuits.EC (Geo)

variable {E : Geo} {s t : Bool} {I J : Scope}
variable {L M N : Line (stage E Kalg t J)}
variable {f g : Val (stage E Kalg t J)}
variable {a b : MarkVal}

local notation "X" => stage E Kalg t J
local notation "ii" => Kalg.I

theorem encode_pow (L : Line X) (f : Val X) (n : ℕ) :
    encode (n • L) (f ^ n) = encode L f ^ n := by
  induction n with
  | zero => rw [zero_smul, pow_zero, pow_zero, encode_one]
  | succ n ih => rw [succ_nsmul, pow_succ, encode_mul, ih, pow_succ]

theorem encode_prod {ι : Type*} (u : Finset ι) (L : ι → Line X) (f : ι → Val X) :
    encode (∑ i ∈ u, L i) (∏ i ∈ u, f i) = ∏ i ∈ u, encode (L i) (f i) := by
  classical
  induction u using Finset.induction_on with
  | empty => simp
  | @insert i u hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, encode_mul,
      ih, Finset.prod_insert hi]

theorem mul_mem_realized (ha : a ∈ realized L) (hb : b ∈ realized M) :
    a * b ∈ realized (L + M) := by
  obtain ⟨f,hf,rfl⟩ := mem_realized.mp ha
  obtain ⟨g,hg,rfl⟩ := mem_realized.mp hb
  rw [← encode_mul]
  exact encode_mem (hf.mul hg)

theorem one_mem_realized : 1 ∈ realized (0 : Line X) := by
  rw [← encode_one]
  exact encode_mem Line.Section.one

theorem pow_mem_realized (ha : a ∈ realized L) (n : ℕ) :
    a ^ n ∈ realized (n • L) := by
  obtain ⟨f,hf,rfl⟩ := mem_realized.mp ha
  rw [← encode_pow]
  exact encode_mem (hf.pow n)

variable {φ : Hom (stage E Kalg s I) (stage E Kalg t J)} {A : Width}

/-- Marker pullback compatibility. -/
@[expose] def EncodePull (φ : Hom (stage E Kalg s I) X) (A : Width) : Prop :=
  ∀ (L : Line X) (f : Val X),
    encode (L.pull φ) (φ.val f) = pullM A (encode L f)

theorem EncodePull.encode_pull (h : EncodePull φ A) (L : Line X) (f : Val X) :
    encode (L.pull φ) (φ.val f) = pullM A (encode L f) := h L f

theorem EncodePull.mem (h : EncodePull φ A) (ha : a ∈ realized L) :
    pullM A a ∈ realized (L.pull φ) := by
  obtain ⟨f,hf,rfl⟩ := mem_realized.mp ha
  rw [← h]
  exact encode_mem (hf.pull φ)

variable [EncodeAPI]

theorem decode_encode (hf : L.Section f) : decode L (encode L f) = f :=
  encode_inj (decode_section _ _) hf (encode_decode (encode_mem hf))

theorem encode_eq_zero (hf : L.Section f) : encode L f = 0 ↔ f = 0 :=
  ⟨fun h => encode_inj hf (Line.section_zero _) (by rw [h, map_zero]),
    by rintro rfl; exact map_zero _⟩

omit [EncodeAPI] in
theorem decode_eq_zero (ha : a ∈ realized L) : decode L a = 0 ↔ a = 0 :=
  ⟨fun h => (encode_decode ha).symm.trans (by rw [h, map_zero]),
    by rintro rfl; exact map_zero _⟩

/-- A useful proof pattern: decode by exhibiting the answer. -/
theorem decode_eq_of_encode_eq (hf : L.Section f) (h : encode L f = a) :
    decode L a = f :=
  h ▸ decode_encode hf

theorem encodeSections_injective (L : Line X) : Function.Injective (encodeSections L) :=
  fun f g h => Subtype.ext (encode_inj f.property g.property (by simpa using h))

/-- The encode/decode equivalence onto realized marker values. -/
def encodeEquiv (L : Line X) : L.Γ ≃ₗ[Kalg] realized L where
  toFun f := ⟨encode L f.val, encode_mem f.property⟩
  invFun a := ⟨decode L a.val, decode_section _ _⟩
  map_add' _ _ := Subtype.ext (map_add (encode L) _ _)
  map_smul' _ _ := Subtype.ext (map_smul (encode L) _ _)
  left_inv f := Subtype.ext (decode_encode f.property)
  right_inv a := Subtype.ext (encode_decode a.property)

@[simp] theorem encodeEquiv_apply (L : Line X) (f : L.Γ) :
    (encodeEquiv L f).val = encode L f.val := by rfl

@[simp] theorem encodeEquiv_symm_apply (L : Line X) (a : realized L) :
    ((encodeEquiv L).symm a).val = decode L a.val := by rfl

@[simp] theorem decode_one : decode (0 : Line X) 1 = 1 :=
  decode_eq_of_encode_eq Line.Section.one encode_one

theorem decode_mul (ha : a ∈ realized L) (hb : b ∈ realized M) :
    decode (L + M) (a*b) = decode L a * decode M b :=
  decode_eq_of_encode_eq ((decode_section _ _).mul (decode_section _ _))
    (by rw [encode_mul, encode_decode ha, encode_decode hb])

theorem decode_pow (ha : a ∈ realized L) (n : ℕ) :
    decode (n • L) (a ^ n) = decode L a ^ n :=
  decode_eq_of_encode_eq ((decode_section _ _).pow n)
    (by rw [encode_pow, encode_decode ha])

theorem decode_ratio (h : stage.Rel L M) (a : MarkVal) :
    decode M a = (stage.ratio L M).val * decode L a := by
  apply encode_inj (decode_section _ _) (h.transport (decode_section _ _))
  rw [encode_ratio h, encode_decode_project, encode_decode_project, realized_eq h]

theorem encode_ratio_unit (h : stage.Rel L M) :
    encode (M-L) (stage.ratio L M).val = 1 := by
  funext p
  have hp : encode L 1 p ≠ 0 := by simp [encode_apply]
  apply mul_right_cancel₀ hp
  rw [← Pi.mul_apply, ← encode_mul, sub_add_cancel, encode_ratio h,
    Pi.one_apply, one_mul]

theorem EncodePull.decode_pull (h : EncodePull φ A) (ha : a ∈ realized L) :
    decode (L.pull φ) (pullM A a) = φ.val (decode L a) :=
  decode_eq_of_encode_eq ((decode_section _ _).pull φ)
    (by rw [h, encode_decode ha])

theorem EncodePull.sub (E : Geo) (J : Scope) (ha : AGSubst s t A) (hi : A.Cols I) :
    EncodePull (stage.sub E ii s I t J A) A :=
  encode_sub ha hi

theorem EncodePull.resize (E : Geo) (t : Bool) (I J : Scope) :
    EncodePull (stage.resize E Kalg t I J) (projW I) :=
  encode_resize I

theorem EncodePull.proj (E : Geo) (J : Scope) (d : ℕ+) :
    EncodePull (stage.proj E Kalg J d) (lev J (d:ℚ)⁻¹) :=
  encode_proj d

theorem EncodePull.step (E : Geo) (J : Scope) (d : ℕ+) :
    EncodePull (stage.step E Kalg J d) (lev J d) :=
  encode_step d

theorem noBase_iff_decode (ha : a ∈ realized L) (hb : b ∈ realized M) :
    NoBase a b ↔ ∀ ⦃R : LR⦄ (x : X R),
      IsUnit (decode L a x) ∨ IsUnit (decode M b x) := by
  rw [← noBase_encode (decode_section _ _) (decode_section _ _),
    encode_decode ha, encode_decode hb]

theorem decode_apply_zero (ha : a ∈ realized L) :
    decode L a (stage.kOrigin E t J) = a 0 := by
  rw [← encode_apply_zero L, encode_decode ha]

theorem realized_eq_sections {W : Width} (hw : RawWidth t W) (hj : W.In J)
    (h : stage.Rel L (stage.line E ii t J W)) : realized L = sections E t W :=
  (realized_eq h).trans (realized_line E hw hj)

omit [EncodeAPI] in
theorem encode_nsmul_apply (L : Line X) (n : ℕ) (f : Val X) (p : MarkPoint) :
    encode (n • L) f p =
      (factor E t J p L).toMul.val ^ n * f (p.eval E t J) := by
  rw [encode_apply, map_nsmul]; rfl

theorem row_coords (E : Geo) {c : Color} {x : MarkRow}
    (hx : AGRow t c x) (hj : x.support ⊆ J) (p : MarkPoint) :
    ∃ u : Kalgˣ,
      rowZ E c x p = u.val * Curve.Z _ (stage.row E ii t J c x (p.eval E t J)) ∧
      rowX E c x p = u.val ^ 2 * Curve.X _ (stage.row E ii t J c x (p.eval E t J)) ∧
      rowY E c x p = u.val ^ 3 * Curve.Y _ (stage.row E ii t J c x (p.eval E t J)) := by
  rw [← encode_rowZ E hx hj, ← encode_rowX E hx hj, ← encode_rowY E hx hj,
    encode_nsmul_apply, encode_nsmul_apply, encode_apply]
  exact ⟨(factor E t J p ((Curve.θ _).pull (stage.row E ii t J c x))).toMul, rfl, rfl, rfl⟩

theorem mark_coords (E : Geo) (t : Bool) {i : Axis} (hi : i ∈ J) (p : MarkPoint) :
    ∃ u : Kalgˣ,
      markZ E i p = u.val * Curve.Z _ (stage.coord E Kalg t J i (p.eval E t J)) ∧
      markX E i p = u.val ^ 2 * Curve.X _ (stage.coord E Kalg t J i (p.eval E t J)) ∧
      markY E i p = u.val ^ 3 * Curve.Y _ (stage.coord E Kalg t J i (p.eval E t J)) := by
  rw [← encode_markZ E t hi, ← encode_markX E t hi, ← encode_markY E t hi,
    encode_nsmul_apply, encode_nsmul_apply, encode_apply]
  exact ⟨(factor E t J p ((Curve.θ _).pull (stage.coord E Kalg t J i))).toMul, rfl, rfl, rfl⟩

end OAI.NumberTheory.BSD.AG
