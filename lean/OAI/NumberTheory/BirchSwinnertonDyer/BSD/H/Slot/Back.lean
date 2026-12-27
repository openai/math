module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Slot.Plate
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Below
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.AbsoluteValues
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Codim

/-!
# Back substitution and exact reduction

Local spanning and row comparisons will use the inverse matrix at good
places. Apply the row criterion (`page_derive`) first to this inverse to show
the raw tests for complementary masks span the whole local box. Counting
ranks forces the reduction of a mask block to be its raw test exactly.
This gives an assembly criterion for inclusions of reductions of simplex
levels (`strict_reduce_le`).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory OrderDual
open scoped Classical

namespace BSD.H.Slot
open SharedCat P2 P2.Count P2.Primary Model

variable {σ : Scale} {F : Level} {A : Plan σ F} {t : Tariff}
  {ι : Type} {c : Coords σ} {l : Loom ι c}


open Filter

variable {p : Nat.Primes}

/-- Integral in the field of coefficients over `p`. -/
def coeffs (F : Level) (p : Nat.Primes) : Subring Qbar where
  carrier := {x | x ∈ F.toIntermediateField ∧ ∀ w : AbsPlace, w.base = .finite (ratPlace p) →
    w.abs x ≤ 1}
  zero_mem' := ⟨zero_mem _, by simp⟩
  one_mem' := ⟨one_mem _, by simp⟩
  neg_mem' hx := ⟨neg_mem hx.1, fun w h => (w.abs.map_neg _).le.trans (hx.2 w h)⟩
  mul_mem' hx hy := ⟨mul_mem hx.1 hy.1, fun w h => by
    rw [map_mul]; exact _root_.le_trans (_root_.mul_le_of_le_one_left (w.abs.nonneg _) (hx.2 w h)) (hy.2 w h)⟩
  add_mem' hx hy := ⟨add_mem hx.1 hy.1, fun w h =>
    (AbsPlace.nonarch (x := w) (by rw [AbsPlace.IsArch,h]; exact nofun) ..).trans
      (max_le (hx.2 w h) (hy.2 w h))⟩

lemma coeffs_inv {I : Type} [Fintype I] [DecidableEq I] (M : Matrix I I Qbar)
    (h : ∀ i j, M i j ∈ coeffs F p)
    (hd : ∀ w : AbsPlace, w.base = .finite (ratPlace p) → w.abs M.det = 1) (i j) :
    M⁻¹ i j ∈ coeffs F p := by
  let N : Matrix I I (coeffs F p) := .of fun i j => ⟨_, h i j⟩
  have e : (coeffs F p).subtype.mapMatrix N = M := by ext; rfl
  have hM : M.det ∈ coeffs F p := by
    rw [← e, ← RingHom.map_det]
    exact N.det.property
  rw [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul]
  refine mul_mem ⟨inv_mem hM.1, fun w hw => ?_⟩ ?_
  · rw [map_inv₀, hd w hw, inv_one]
  · rw [← e, ← RingHom.map_adjugate]
    exact (N.adjugate i j).property

lemma coeffs_mod {I J : ℕ → Type} {M : Mx I J} (h : Moderate σ F M) (p : Nat.Primes) :
    ∀ᶠ n in σ.f, ∀ i j, M n i j ∈ coeffs F p := by
  obtain ⟨_,h⟩ := h
  filter_upwards [h.bound.mem, h.entire] with n h i' i j
  exact ⟨h (i,j), fun _ he =>
    AbsPlace.abs_le_one (by rw [AbsPlace.IsArch,he]; exact nofun) (i' i j)⟩

lemma belongs_target {w : AbsPlace} {a : Route} (hw : Belongs w a.target) :
    w.base = .finite (ratPlace a.prime) := by
  cases a with
  | whole => exact hw
  | single E v g =>
    rw [← w.below E, show w.res E = _ from hw]
    refine congrArg Place.finite ?_
    change (g • v).below ℚ = ratPlace v.p
    rw [FPlace.below_rat, FPlace.p_smul]

lemma part_prime {E : Level} {he : E ≤ F} {v : FPlace F} {u : FPlace E}
    (h : Level.below he (.finite v) = .finite u) : u.p = v.p := by
  have h' := Level.below_base he (.finite v)
  rw [h] at h'
  have e : u.below ℚ = v.below ℚ := Place.finite.inj h'
  rw [FPlace.below_rat,FPlace.below_rat] at e
  exact e

/-- A generic basis that also spans at `p`. -/
structure Robust (F : Level) (p : Nat.Primes) (J : Mat c c) : Prop where
  moderate : Moderate σ F J
  inj : Inj σ J
  back : ∀ᶠ n in σ.f, ∃ M : Matrix (c n) (c n) Qbar, M * J n = 1 ∧ ∀ u z, M u z ∈ coeffs F p

variable [Fintype ι]

structure ReadyLoom (l : Loom ι c) (F : Level) (p : Nat.Primes) : Prop where
  good : l.Good F
  unit : ∀ i, (l.reel i).Unimodular σ p

def anti (l : Loom ι c) (x : l.Labels) : Mat c c :=
  l.tensor (fun i n => ((l.reel i).J (x i) n)⁻¹)

def changeBasis (l : Loom ι c) (x y : l.Labels) : Mat c c := l.basis x * anti l y

namespace ReadyLoom
variable (h : ReadyLoom l F p)
include h

lemma anti_mul (x : l.Labels) :
    ∀ᶠ n in σ.f, anti l x n * l.basis x n = 1 := by
  filter_upwards [eventually_all.mpr (fun i => (h.good i).unit (x i))] with n hn
  change (anti l x * l.basis x) n = (1 : Mat c c) n
  rw [anti, Loom.basis, ← l.tensor_mul, ← l.tensor_one]
  exact l.tensor_congr fun i => Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (hn i))

lemma coeffs_anti (x : l.Labels) :
    ∀ᶠ n in σ.f, ∀ u z, anti l x n u z ∈ coeffs F p := by
  filter_upwards [eventually_all.mpr (fun i => h.unit i (x i)),
    eventually_all.mpr (fun i => coeffs_mod ((h.good i).moderate (x i)) p)]
    with n hu hj u z
  exact prod_mem fun i _ => coeffs_inv _ (hj i) (hu i) _ _

lemma robust (x : l.Labels) : Robust F p (l.basis x) where
  moderate := h.good.moderate _
  inj := h.good.inj _
  back := by
    filter_upwards [h.anti_mul x, h.coeffs_anti x] with n h₁ h₂
    exact ⟨_,h₁,h₂⟩

lemma change_ok (x y : l.Labels) :
    ∀ᶠ n in σ.f, changeBasis l x y n * l.basis y n = l.basis x n ∧
      ∀ u z, changeBasis l x y n u z ∈ coeffs F p := by
  filter_upwards [coeffs_mod (h.good.moderate x) p, h.coeffs_anti y, h.anti_mul y]
    with n hj ha hm
  rw [changeBasis, Pi.mul_apply]
  constructor
  · rw [Matrix.mul_assoc, hm, Matrix.mul_one]
  · intro u z
    rw [Matrix.mul_apply]
    exact sum_mem fun _ _ => mul_mem (hj ..) (ha ..)

lemma change_solo (x y : l.Labels) (i : ι) (eq : ∀ j, j ≠ i → x j = y j) :
    ∀ᶠ n in σ.f, ∀ u z, changeBasis l x y n u z =
      if (∀ j, j ≠ i → l.e n z j = l.e n u j)
      then ((l.reel i).J (x i) n * ((l.reel i).J (y i) n)⁻¹) (l.e n u i) (l.e n z i)
      else 0 := by
  filter_upwards [eventually_all.mpr (fun j => (h.good j).unit (y j))] with n h u z
  have e : changeBasis l x y n =
      l.solo i (fun m => (l.reel i).J (x i) m * ((l.reel i).J (y i) m)⁻¹) n := by
    rw [changeBasis,Loom.basis,anti, ← l.tensor_mul]
    refine l.tensor_congr fun j => ?_
    by_cases he : j = i
    · subst j; rw [Function.update_self]; rfl
    · rw [Function.update_of_ne he]
      simp only [Pi.mul_apply,Pi.one_apply,eq j he]
      exact Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (h j))
  rw [e,l.solo_apply]

end ReadyLoom

/-! ## Row criterion, supplying masks with overlap -/

open Real

/-- Test rows selected by a mask, as a sheet. -/
def page (V : ℝ) (J : Mat c c) (m : Mask c) (h : ℝ) : Sheet c :=
  ⟨c,V,m.keep J,h⟩

lemma page_allowed {V : ℝ} {J : Mat c c} (hj : Allowed σ F V J) (m : Mask c) :
    Allowed σ F V (m.keep J) :=
  (hj.take m).subrow (m.keep_take J)

lemma page_ok {W V h : ℝ} (hv : W ≤ V) {J : Mat c c} (hj : Allowed σ F (V-W) J)
    (m : Mask c) (hh : 0 ≤ h) : (page V J m h).OK F W := ⟨hv,page_allowed hj m,hh⟩

variable {a : Route} {B : FreqBox} {D V V' : ℝ} {J J' : Mat c c}

/-- To derive the page at `u` on (the band of) `B`, give
row expansion coefficients for the full basis and show individual terms
are locally covered: for each nonzero coefficient there is a suitable
source block, using divisibility if that block has insufficient thickness.
A block of thickness zero gives no conditions. -/
lemma page_derive {x : Mask c} {u : ℝ} {h : ι → ℝ} {m : ι → Mask c}
    {ε : ℝ} (hε : 0 < ε)
    [Nonempty ι]
    (cover : ∀ᶠ n in σ.f, ∃ Z : Matrix (c n) (c n) Qbar,
      Z * J' n = J n ∧ (∀ row r, Z row r ∈ coeffs F a.prime) ∧
      ∀ row ∈ x n, ∀ r, Z row r ≠ 0 → ∃ i, r ∈ m i n ∧
        ∀ w : AbsPlace, Belongs w a.target → h i < u →
          w.abs (Z row r) ≤ exp (-(σ.k n : ℝ) *
            (D / exp B.x + (u - h i) * logPeriod a.prime + ε))) :
    Derive F a D B (fun i => page V' J' (m i) (h i)) (page V J x u) := by
  refine ⟨ε,hε,?_⟩
  simp only [page]
  filter_upwards [cover] with n ⟨Z,hm,hz,hc⟩ row
  by_cases hx : row ∈ x n
  · choose! pick hp using hc row hx
    let entry := fun i r => if i = pick r then Z row r else 0
    refine ⟨entry,fun k => ?_,fun i r => ?_⟩
    · suffices x.keep J n row k = ∑ i, ∑ r : c n, entry i r * (m i).keep J' n r k from this
      rw [show x.keep J n row k = J n row k from _root_.ite_eq_left hx, ← hm, Matrix.mul_apply,
        Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.sum_eq_single_of_mem (pick r) (Finset.mem_univ _)]
      · by_cases h0 : Z row r = 0
        · simp [entry,h0]
        · simp [entry,Mask.keep,(hp r h0).1]
      · intro _ _ hi
        simp [entry,hi]
    · dsimp only [entry]
      split
      · subst i
        refine ⟨(hz _ _).1, fun w hw => ⟨(hz _ _).2 _ (belongs_target hw), ?_⟩⟩
        by_cases h0 : Z row r = 0
        · simp [h0,exp_nonneg]
        · exact (hp r h0).2 w hw
      · simp [exp_nonneg]
  · refine ⟨fun _ _ => 0, ?_⟩
    simp [Mask.keep,hx,exp_nonneg]

lemma Robust.derive_full (hj : Robust F a.prime J) (m : Mask c) (u : ℝ) :
    Derive F a D B (fun b : Bool => page V J (cond b m mᶜ) u) (page V' 1 ⊤ u) := by
  apply page_derive zero_lt_one
  filter_upwards [hj.back] with n ⟨M,hm,hc⟩
  refine ⟨M,hm,hc,fun row _ r _ => ?_⟩
  by_cases h : r ∈ m n
  · exact ⟨true,h,by simp⟩
  · exact ⟨false,h,by simp⟩


/-! ## Raw tests -/

namespace Fleet
attribute [local instance] world_good

variable (S : Fleet A t) (v : FPlace F) {W : ℝ}

abbrev rawBase (D : ℝ) (c : Coords σ) (W : ℝ) (B : FreqBox) (s : Shade F) :
    A.LocalEmit v D (wire F c W) := toDual (S.eval v D c W B s)

lemma reduce_base (hd : 0 ≤ D) (c : Coords σ) (act : B.Active v.p W) (s : Shade F) :
    A.reduce v D (S.base c W B s) = S.rawBase v D c W B s :=
  congrArg toDual (S.red_eq v hd c B act s)

abbrev raw (D W : ℝ) (B : FreqBox) (s : Shade F) (T : Sheet c) :
    A.LocalEmit v D (wire F c W) := toDual (S.toLens.row v D W B s T)

lemma raw_zero (s : Shade F) {T : Sheet c} (h : T.h = 0) :
    S.raw v D W B s T = ⊥ := by
  simp [raw,Lens.row,h]

lemma raw_page (s : Shade F) (m : Mask c) {u : ℝ} (hu : 0 < u) :
    S.raw v D W B s (page V J m u) = A.travel v D (feed F W V (m.keep J))
      (S.rawBase v D c V (B.resize u hu) s) := by
  simp only [raw,Lens.row,page,_root_.dite_eq_left hu]
  rfl

lemma raw_resize (B : FreqBox) {u : ℝ} (hu : 0 < u) (s : Shade F) (T : Sheet c) :
    S.raw v D W (B.resize u hu) s T = S.raw v D W B s T := by
  rfl

lemma raw_one (hd : 0 ≤ D) (hw : 0 ≤ W) (s : Shade F) :
    S.raw v D W B s (page W (1 : Mat c c) ⊤ B.h) = S.rawBase v D c W B s := by
  have e : (⊤ : Mask c).keep (1 : Mat c c) = 1 := by ext; simp [Mask.keep]
  rw [S.raw_page _ _ _ B.pos,e]
  exact congrArg toDual (S.through_widen v hd c hw le_rfl B s)

lemma raw_le (hd : 0 ≤ D) (hw : 0 ≤ W) (ok : a.tint.Good F) (hit : InPart v a.sec)
    (T : ι → Sheet c) (U : Sheet c)
    (hT : ∀ i, (T i).OK F W) (hU : U.OK F W) (h : Derive F a D B T U) :
    S.raw v D W B (.ofTint a.tint ok) U ≤ ⨆ i, S.raw v D W B (.ofTint a.tint ok) (T i) :=
  S.row_le v hd a ok _ (lands_tint a ok) hit hw B T U hT hU h

lemma usable (act : B.Active p W) : B.μ ≤ W :=
  (mul_le_mul_of_nonneg_left (B.len_le'.trans (lt_logPeriod p).le) B.pos.le).trans act

lemma block_eq_keep (hw : 0 ≤ W) (hv : W ≤ V) (hj : Allowed σ F (V-W) J)
    (s : Shade F) (m : Mask c) :
    S.block W B s J m = A.carry (feed F W V (m.keep J)) (S.base c V B s) := by
  rw [S.base_eq _ (hw.trans hv),block,S.world.probe_keep hw hj.moderate]
  exact S.world.send_eq hw hv (page_allowed hj m) _ _

lemma raw_le_reduce (hd : 0 ≤ D) (hw : 0 ≤ W) (hv : W ≤ V) (hj : Allowed σ F (V-W) J)
    (s : Shade F) (m : Mask c) :
    S.raw v D W B s (page V J m B.h) ≤ A.reduce v D (S.block W B s J m) := by
  rw [S.raw_page _ _ _ B.pos,S.block_eq_keep hw hv hj]
  let f := feed F W V (m.keep J)
  apply le_trans (b := A.travel v D f (A.reduce v D (S.base c V B s)))
  · exact Subobject.pull_mono _ (S.red_le v hd c (hw.trans hv) B s)
  · exact A.red_pull v hd f le_rfl

section
variable (hd : 0 ≤ D) (ok : a.tint.Good F) (hit : InPart v a.sec)
  (hj : Robust F a.prime J)
include hd ok hit hj

lemma raw_cover (hw : 0 ≤ W) (hv : W ≤ V) (allow : Allowed σ F (V-W) J) (m : Mask c) :
    S.rawBase v D c W B (.ofTint a.tint ok) ≤
      S.raw v D W B (.ofTint a.tint ok) (page V J m B.h) ⊔
      S.raw v D W B (.ofTint a.tint ok) (page V J mᶜ B.h) := by
  rw [← S.raw_one v hd hw]
  have h := S.raw_le v hd hw ok hit (B := B)
    (fun b : Bool => page V J (cond b m mᶜ) B.h)
    (page W 1 ⊤ B.h)
    (fun _ => page_ok hv allow _ B.pos.le)
    (page_ok le_rfl (.one (by linarith)) _ B.pos.le)
    (hj.derive_full ..)
  rwa [iSup_bool_eq] at h

lemma raw_exact (act : B.Active v.p W)
    (hv : W ≤ V) (allow : Allowed σ F (V-W) J) (m : Mask c) :
    let s := Shade.ofTint a.tint ok
    A.reduce v D (S.block W B s J m) = S.raw v D W B s (page V J m B.h) ∧
      Disjoint (A.reduce v D (S.block W B s J m)) (A.reduce v D (S.block W B s J mᶜ)) := by
  intro s
  have hw := B.μ_pos.le.trans (usable act)
  have h := A.reduce_split v hd
    (S.block_disjoint (usable act) hj.moderate hj.inj s m)
    (S.raw_le_reduce v hd hw hv allow s m)
    (S.raw_le_reduce v hd hw hv allow s mᶜ) (by
      rw [S.block_compl hw hj.moderate hj.inj, S.reduce_base v hd _ act]
      exact S.raw_cover v hd ok hit hj hw hv allow m)
  exact ⟨h.1.symm,h.2.2⟩

end

/-! ## Reduction on simplex levels -/

lemma free_reduce_base (hd : 0 ≤ D) (act : B.Active v.p W)
    (s : ι → Shade F) (sep : Pairwise (Function.onFun (Separate v.p) s)) :
    Free (fun i => A.reduce v D (S.base c W B (s i))) := by
  simp only [S.reduce_base v hd _ act, free_iff]
  exact S.toPane.joint_univ v hd c (active_width_nonneg act)
    (fun _ => B) s ⟨⟨_, fun _ _ => band_within B _⟩, fun _ _ _ _ ne => Or.inr (sep ne)⟩
    (fun _ => act)

end Fleet

variable {f : l.Pattern F} {z : ℝ} {E : Level}

abbrev chip (he : E ≤ F) (g : F.G) : Shade F :=
  Shade.ofTint (.single E (Level.restr he g)) he

lemma chip_mem (he : E ≤ F) (g x : F.G) :
    x ∈ (chip he g).colors ↔ Level.restr he x = Level.restr he g := by
  rw [chip, Shade.colors_ofTint, Tint.mem_fiber_single he]

omit [Fintype ι] in
lemma solid_chip {he : E ≤ F} (hr : l.Resolved he f) {g} (hg : g ∈ f.tint) :
    Solid f (chip he g) (f.labels g) where
  subset x hx := (hr x g ((chip_mem ..).mp hx)).1.mpr hg
  labels x hx := ((hr g x ((chip_mem ..).mp hx).symm).2 hg).symm

namespace Fleet
variable (S : Fleet A t) (v : FPlace F) {W : ℝ}

lemma raw_step_le (hd : 0 ≤ D) (hl : l.Good F)
    (ha : f.OK W) (hz : 0 ≤ z) (hv : W ≤ V)
    {s : Shade F} {x : l.Labels} (hs : Solid f s x)
    (allow : Allowed σ F (V-W) (l.basis x))
    (q : Step f z) :
    S.raw v D W f.B s (page V (l.basis x) (l.pick q.y) q.u) ≤
      A.reduce v D ((S.score W f).strict z) :=
  le_trans
    (S.raw_le_reduce v hd (f.B.μ_pos.le.trans ha.usable) hv allow (B := q.B) s _)
    (A.reduce_mono v hd (S.step_le hl ha hz hs q le_rfl))

/-- At an active width, to contain the reduction of the strict level
it suffices to contain raw tests, separately on each shade and step. -/
lemma strict_reduce_le {he : E ≤ F} (w : FPlace E)
    (hd : 0 ≤ D) (hv : Level.below he (.finite v) = .finite w)
    (hu : E.Unram v.p)
    (hl : ReadyLoom l F w.p) (ha : f.OK W) (hr : l.Resolved he f)
    (hz : 0 ≤ z) (act : f.B.Active v.p W)
    {b : A.LocalEmit v D (wire F c W)}
    (h : ∀ g ∈ f.tint, ∀ q : Step f z, ∀ V ≥ W,
      Allowed σ F (V-W) (l.basis (f.labels g)) →
      S.raw v D W f.B (chip he g)
        (page V (l.basis (f.labels g)) (l.pick q.y) q.u) ≤ b) :
    A.reduce v D ((S.score W f).strict z) ≤ b := by
  let k := {i : E.G // ∃ g ∈ f.tint, Level.restr he g = i}
  choose g hg hi using fun i : k => i.prop
  let s := fun i => chip he (g i)
  let x := fun i => f.labels (g i)
  choose V hV allowed using fun i => (hl.robust (x i)).moderate.up W
  let a := fun i => Route.single E w (Level.restr he (g i))
  have hit (i) : InPart v (a i).sec := ⟨he,hv⟩
  refine S.strict_assembly s x (A.assembly_reduce v hd b) hl.good ha hz
    (fun i => solid_chip hr (hg i)) ?_ (S.free_reduce_base v hd act s ?_) ?_ ?_
  · intro p hp
    let i : k := ⟨_,p,hp,rfl⟩
    exact ⟨i,(chip_mem ..).mpr (hi i).symm⟩
  · intro i j ne
    refine ⟨E,he,hu,_,_,?_,rfl,rfl⟩
    rw [hi,hi]
    exact Subtype.coe_injective.ne ne
  · intro i m
    exact (S.raw_exact v hd (a := a i) he (hit i) (hl.robust (x i)) act (hV i)
      (allowed i) m).2
  · intro i q m hm
    have aq : q.B.Active v.p W :=
      (mul_le_mul_of_nonneg_right (q.u_le ha hz) (logPeriod_pos _).le).trans act
    exact (A.reduce_mono v hd (S.block_mono (active_width_nonneg act)
      (hl.robust (x i)).moderate (s i) hm le_rfl)).trans <|
      (S.raw_exact v hd (a := a i) he (hit i) (hl.robust (x i)) aq (hV i)
        (allowed i) _).1.le.trans
          (h _ (hg i) q _ (hV i) (allowed i))

end Fleet
end BSD.H.Slot

end OAI.NumberTheory.BirchSwinnertonDyer
