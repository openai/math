module

public import OAI.NumberTheory.BSD.C15.Drop.Drop
public import OAI.NumberTheory.BSD.C15.Correction.Correction
public import OAI.NumberTheory.BSD.C15.Mixed.Transfer
public import OAI.NumberTheory.BSD.AG.Marks.API
public import OAI.NumberTheory.BSD.C15.Pencil.Divisibility
public import OAI.NumberTheory.BSD.C06.Lex.Length
import OAI.NumberTheory.BSD.C15.Mixed.Weight
import OAI.NumberTheory.BSD.C15.Pencil.Alignment
import OAI.NumberTheory.BSD.C15.Drop.Descent
import OAI.NumberTheory.BSD.C15.Drop.Rectangle
import OAI.NumberTheory.BSD.Cat.Grid.CutBasic
import OAI.NumberTheory.BSD.C03.Coord.Twist
import OAI.NumberTheory.BSD.AG.FMat.Order

/-!
# Price drop: proof

Use a comparison push not dually killing the given product, then descent.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.Mixed

open ShaFiniteness Stage Obj OrderDual Horiz C15.PK


namespace Trade
variable {X : Case} {S : ArithSys} (T : Trade X) (F : Bank X S)
  [MulAPI] [TorsAPI] {p : Nat.Primes} {R s t d : ℝ}
  {U : (F.obj (T.xL T.w₁)).DCut} {V : (F.obj (T.yL T.w₂)).DCut}

lemma drop_mul [SplitAPI] [OKAPI] [Sale] [Correction] [TriangleAPI]
    (depth : ∀ {x : Pair}, x.Valid → ∀ c w (a : ℚ),
      F.origin x c w a = F.depth (x.line c w) x.z.row a)
    (hR : 0 < R) (hx : U ≤ F.H p R T.x T.c T.w₁ s)
    (hy : V ≤ F.H p R T.y T.c T.w₂ t)
    (hd : (F.sale p R T.y T.c T.v₂).SlopesGE (R*d))
    (h : ¬ (T.sw F).fiber.hom.map (F.depth T.Qw T.dz T.e) ≤ (ofDual U).cross (ofDual V)) :
    ∃ Z : (F.obj (T.xL T.v₁)).DCut, Z ≠ ⊥ ∧
      Z ≤ F.H p R T.x T.c T.v₁ (s+t-d-(1-dropCost X/R)*T.e) ∧
      ∀ {a g b}, GoodWidthIn (T.xL T.w₁).z a → OK X.E a g b →
        U ≤ (F.mul ((T.xL T.w₁).dec a) (T.xL T.w₁) g).dker →
        Z ≤ (F.mul ((T.xL T.v₁).dec a) (T.xL T.v₁) g).dker := by
  obtain ⟨f, hf, hf'⟩ := T.exists_push F _ h
  have mass : (S.coord.line T.fee).mass ≤ dropCost X * T.e := by
    rw [S.coord.mass_line, fee, Lit.Budget.degree_smul, dropCost, mul_comm]
  obtain ⟨Z, hne, hz, hz'⟩ := drop_via_ramps _ (S.n_place p) hR
    (F.origin_ramp T.hx T.c T.hv₁.le) (F.origin_ramp T.hy T.c T.hv₂.le)
    (F.origin_ramp T.hx T.c T.hw₁.le) (F.origin_ramp T.hy T.c T.hw₂.le)
    (X := ofDual U) (Y := ofDual V) (s := s) (t := t) hx hy hd mass (T.integral_push F f)
    (by
      intro i j a b hi hi' hj hj' ha hb hab
      rw [depth T.hx, depth T.hy, depth T.hx, depth T.hy]
      exact T.push_rectangle F hf hi hi' hj hj' ha.le hb.le hab) hf'
  exact ⟨toDual Z, hne, hz, fun ha hg hk => hz' _
    ((T.push_range_left F hf ha hg).trans (le_sup_of_le_left (Cut.tens_mono hk le_rfl)))⟩

open scoped ComplexOrder in
lemma aligned [MarkAPI] [Weier.Divisibility] [SplitAPI]
    (h : (T.sw F).fiber.hom.map (F.depth T.Qw T.dz T.e) ≤ (ofDual U).cross (ofDual V)) :
    F.Aligned _ _ T.x.z T.y.z U V T.e := by
  refine Bank.Aligned.of_delta (T.join ..) (T.ux _).mem (T.uy _).mem
    (F.kill_gen_of_le T.step_delta ?_ T.he ?_)
  · exact secPK_none T.wd.row.outer T.dz_row.outer.2 (FMat.outer_nonneg _)
      (rowZ_mem X.E T.wd.row T.wd.row.toBlockRow.pureRow_E)
  · have hpow := F.mulLaw.congr T.step_delta
      (ok_tors X.E T.wd.row (0 : Dyad).isOfFinAddOrder T.he.le)
      (tors_origin X.E T.wd.row.toRatRow T.he.le)
    rw [F.depth_eq T.he.le, hpow] at h
    exact ((T.sw F).fiber.hom.gc _ _).mp h

lemma origin_depth [LexLength] [ShortAPI]
    {x : Pair} (hx : x.Valid) (c w a : ℚ) :
    F.origin x c w a = F.depth (x.line c w) x.z.row a := by
  have h := hx.unary c w
  rw [Bank.origin, F.J_rat h.toValid (.axis_uniform h.mem h.unif_z), Bank.depth]

end Trade

public theorem drop_api
    [Sale] [Correction] [TriangleAPI] [SplitAPI] [MulAPI] [OKAPI] [TorsAPI]
    [MarkAPI] [Weier.Divisibility] [LexLength] [ShortAPI] [TestAPI] : Drop where
  drop {X S} F T {p R s t d U V} hR hx hy hd h := by
    obtain ⟨Z, hn, hz, hz'⟩ := T.drop_mul F (Trade.origin_depth F) hR hx hy hd
      (fun e => h (T.aligned F e))
    refine ⟨Z, hn, hz, ?_⟩
    intro a f r hk
    have hv := (T.ux T.v₁).toValid
    have hw := (T.ux T.w₁).toValid
    have hg := (hk.sec.good hw).qsmul hw.unif_z.2 r
    obtain ⟨_, ok, _⟩ := hk.sec.okAt hk.pos.le
    exact F.kill_gen_of_le (.dec hv hg) hk.sec hk.pos
      (hz' hg ok (hk.le_dker_gen (.dec hw hg)))

end OAI.NumberTheory.BSD.Mixed
