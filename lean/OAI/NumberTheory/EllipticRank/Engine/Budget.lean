module
public import OAI.NumberTheory.EllipticRank.Engine.Support

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Engine
open OAI.NumberTheory.RankCircuits NSA Growth
set_option synthInstance.maxSize 4096

/-- Limits for using source tags, sensors and coefficients. -/
structure Budget (G : Scale) (s : AlphabetH) where
  source : Tag s → Prop
  sense {a : Target s} : Sensor a → Prop
  pool (k : Tag s) (a : Target s) : AddSubgroup (Coef k a)
  closed {k a} {I : NSA.Obj.{0}} [G.Small I] (S : HFinset I) (z : I ⟶ᵢ coefs k a) :
    (∀ i, z i ∈ pool k a) → Coef.sum S z ∈ pool k a

namespace Budget

variable {s : AlphabetH} {a b : Target s}
variable {G : Scale} (B : Budget G s)

def OpenKey (j : Key s) := B.source j.tag ∧ G.Mod j.time

theorem openKey_rename (f : Socket s) {d} (md : G.Mod d) (j : Key s) :
    B.OpenKey (j.rename f d) ↔ B.OpenKey j := by
  simp only [OpenKey,Key.tag_rename, Key.time_rename]
  exact and_congr_right fun _ => by trop

def Fits (t : HFinset (keys s)) := G.Light t ∧ ∀ j ∈ t, B.OpenKey j

theorem fits_bot : B.Fits ⊥ := ⟨light_bot, by simp⟩

theorem fits_sup {t r} (h : B.Fits t) (k : B.Fits r) : B.Fits (t ⊔ r) :=
  ⟨light_sup h.1 k.1, fun j m => (mem_sup.mp m).elim (h.2 j) (k.2 j)⟩

theorem fits_down {t r} (h : B.Fits t) (l : r ≤ t) : B.Fits r :=
  ⟨light_mono h.1 l,fun j m => h.2 j (l m)⟩

theorem fits_splice {I : NSA.Obj} (t : HFinset I) (f : I ⟶ᵢ HFinset (keys s)) (h : G.Light t)
    (k : ∀ i ∈ t, B.Fits (f i)) : B.Fits (splice t f) := by
  refine ⟨light_splice h (fun i m => (k i m).1),fun j m => ?_⟩
  obtain ⟨i,mi,mj⟩ := mem_splice.mp m
  exact (k i mi).2 j mj

/-- Admissible expression. Includes small support and moderate times. -/
def Good (x : Expr a) :=
  B.Fits x.support ∧ ∀ k t i, x.row k t i ∈ B.pool _ _

@[simp] theorem good_zero : B.Good (0 : Expr a) := by
  simp [Good, B.fits_bot]

variable {B} {x y : Expr a}

namespace Good

theorem add (hx : B.Good x) (hy : B.Good y) : B.Good (x+y) :=
  ⟨B.fits_down (B.fits_sup hx.1 hy.1) (x.support_add y),
    fun k t i => by rw [Expr.row_add]; exact add_mem (hx.2 ..) (hy.2 ..)⟩

theorem neg (hx : B.Good x) : B.Good (-x) :=
  ⟨by rw [Expr.support_neg]; exact hx.1,
    fun k t i => by rw [Expr.row_neg]; exact neg_mem (hx.2 ..)⟩

theorem sub (hx : B.Good x) (hy : B.Good y) : B.Good (x-y) := by
  rw [sub_eq_add_neg]; exact hx.add hy.neg

theorem cut (hx : B.Good x) (U) : B.Good (cut U ⋆ₑ x) := by
  refine ⟨B.fits_down hx.1 (x.support_cut U), fun k t i => ?_⟩
  rw [Expr.row_cut]
  split
  · exact hx.2 ..
  · simp

theorem post (hx : B.Good x) (f) {d} (md : G.Mod d) : B.Good (post f d ⋆ₑ x) := by
  refine ⟨⟨light_of_card hx.1.1 (x.card_post _ _),fun j m => ?_⟩,fun k t i => ?_⟩
  · obtain ⟨u,h,rfl⟩ := (x.mem_post ..).mp m
    exact (B.openKey_rename _ md u).mpr (hx.1.2 _ h)
  by_cases h : i ∈ f.range
  · obtain ⟨_,rfl⟩ := f.mem_range.mp h
    rw [Expr.row_post]
    exact hx.2 ..
  · rw [Expr.row_post_off _ _ _ _ _ _ h]
    exact zero_mem _

theorem peek (hx : B.Good x) (f) : B.Good (peek f ⋆ₑ x) := by
  refine ⟨⟨light_of_card hx.1.1 (x.card_peek _),fun j m => ?_⟩,fun k t i => ?_⟩
  · exact (B.openKey_rename f (d := 0) (by trop) j).mp (hx.1.2 _ ((x.mem_peek _).mp m))
  · rw [Expr.row_peek]
    exact hx.2 ..

theorem map (hx : B.Good x) (w : WireMap a b)
    (h : ∀ k z, z ∈ B.pool k a → w.mapCoef z ∈ B.pool k b) : B.Good (w.map x) :=
  ⟨B.fits_down hx.1 (x.support_map w),
    fun _ _ _ => by rw [Expr.row_map]; exact h _ _ (hx.2 ..)⟩

end Good

variable (B)

theorem good_sum {I : NSA.Obj.{0}} [G.Small I] (t : HFinset I) (z : I ⟶ᵢ exprs a)
    (h : ∀ i, B.Good (z i)) : B.Good (Expr.sum t z) := by
  constructor
  · refine B.fits_down ?_ (Expr.support_sum t z)
    refine B.fits_splice _ _ inferInstance fun i _ => ?_
    rw [opack_apply]
    · exact (h i).1
    · legal
  · intro k d j
    rw [Expr.row_sum]
    apply B.closed
    intro i
    rw [opack_apply]
    · exact (h i).2 ..
    · legal

def Safe (c : Claim s) :=
  B.sense c.sensor ∧ G.Mod c.offset ∧ B.Good c.expr

@[simp] theorem safe_see (r : Sensor a) (d) (x) :
    B.Safe (see r d x) ↔ B.sense r ∧ G.Mod d ∧ B.Good x :=
  Claim.has_see (P := fun _ r d x => B.sense r ∧ G.Mod d ∧ B.Good x)

/-- Admissible guard. Includes small size and moderate offsets. -/
def Ok (g : Guard s) :=
  G.Light g ∧ ∀ c ∈ g, B.Safe c

@[simp] theorem ok_bot : B.Ok ⊥ := ⟨light_bot,by simp⟩

@[simp] theorem ok_only (c : Claim s) : B.Ok {c} ↔ B.Safe c := by
  simp [Ok, show G.Light ({c} : Guard s) from inferInstance]

variable {B} {g h : Guard s}

theorem see_ok {r : Sensor a} {d} (hr : B.sense r) (md : G.Mod d) (hx : B.Good x) :
    B.Ok {see r d x} := by
  simpa using And.intro hr (And.intro md hx)

namespace Ok

theorem sup (hg : B.Ok g) (hh : B.Ok h) : B.Ok (g ⊔ h) :=
  ⟨light_sup hg.1 hh.1,fun c m => (mem_sup.mp m).elim (hg.2 c) (hh.2 c)⟩

theorem down (hg : B.Ok g) (l : h ≤ g) : B.Ok h :=
  ⟨light_mono hg.1 l,fun c m => hg.2 c (l m)⟩

theorem load (hg : B.Ok g) (u : Op s)
    (h : ∀ a (x : Expr a), B.Good x → B.Good (u ⋆ₑ x)) :
    B.Ok (u ▷ g) := by
  refine ⟨light_of_card hg.1 ?_,fun c m => ?_⟩
  · classical
    standardize; exact Finset.card_image_le
  · obtain ⟨c,k,rfl⟩ := u.mem_load.mp m
    obtain ⟨_,_,_,_,rfl⟩ := Claim.form c
    have t := hg.2 _ k
    rw [safe_see] at t
    rw [Op.run_see,safe_see]
    exact ⟨t.1,t.2.1,h _ _ t.2.2⟩

theorem cut (hg : B.Ok g) (U) : B.Ok (cut U ▷ g) :=
  hg.load _ fun _ _ hx => hx.cut _

theorem post (hg : B.Ok g) (f) {d} (md : G.Mod d) : B.Ok (post f d ▷ g) :=
  hg.load _ fun _ _ hx => hx.post _ md

theorem shift (hg : B.Ok g) {d} (md : G.Mod d) : B.Ok (g.shift d) := by
  refine ⟨light_of_card hg.1 ?_,fun c m => ?_⟩
  · classical
    standardize; exact Finset.card_image_le
  · obtain ⟨c,k,rfl⟩ := (g.mem_shift _).mp m
    obtain ⟨_,_,_,_,rfl⟩ := Claim.form c
    have t := hg.2 _ k
    rw [safe_see] at t
    rw [shift_see,safe_see]
    exact ⟨t.1,t.2.1.add md,t.2.2⟩

theorem move (hg : B.Ok g) (f) {d} (md : G.Mod d) : B.Ok (g.move f d) :=
  (hg.post _ md).shift md

end Ok

variable (B)

theorem ok_splice {I : NSA.Obj} (t : HFinset I) (f : I ⟶ᵢ HFinset (claims s))
    (l : G.Light t) (h : ∀ i ∈ t, B.Ok (f i)) : B.Ok (splice t f) := by
  refine ⟨light_splice l (fun i m => (h i m).1),fun c m => ?_⟩
  obtain ⟨i,mi,j⟩ := mem_splice.mp m
  exact (h i mi).2 c j

theorem ok_gather {I : NSA.Obj} [G.Small I] (f : I ⟶ᵢ HFinset (claims s))
    (h : ∀ i, B.Ok (f i)) : B.Ok (gather f) := by
  have := G.small_hFinite I
  rw [gather_splice]
  exact B.ok_splice _ _ inferInstance (fun i _ => h i)

end Budget
