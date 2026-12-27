module
public import OAI.NumberTheory.BirchSwinnertonDyer.Center
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Refinement.Enter
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Refinement.Agreement

/-! # The anchored constant

Read off the reserved Witt and time action at the bare passive twist and
through the tensor unit identification. Plus-palette support implies
centrality. Its central action at any green twist then recovers the
reserved operator, by external compatibility.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory

namespace BSD.P2.Scalar
open Log

variable {A P S R : Type*} [AddCommGroup P] [PartialOrder P]
  [AddCommGroup S] [PartialOrder S] [SeamFlip S] [Ring R]
  {r : P} {G : Layout A P S r} {L : Plot R} {M : Support A R}
  (W : Scalar G L M)
  {D E F : Twist A P S} (d : G.Good D) (e : G.Good E) (hd : Disjoint (D.live r) (E.live r))
  (f : G.Good F) (eq : D.boxplus r E = F)

private theorem peel_square (u : End (W.raw f)) :
    (W.peel d e hd f eq u).coeHom ≫ W.rawMul d e hd f eq.le =
      W.rawMul d e hd f eq.le ≫ u.coeHom :=
  (W.peel_eq ..).mp rfl

private theorem peel_place {s t z} (x : Forked s t z) (u : G.On s D) (v : G.On t E)
    (w : G.On z F)
    (a : W.here u ⟶ W.here u) (b : W.here v ⟶ W.here v) (c : W.here w ⟶ W.here w)
    (h : (M.kron x).map a b ≫ W.hereMul x u v w eq.le = W.hereMul x u v w eq.le ≫ c)
    (k : End (W.raw w.good))
    (j : End (W.source u.good v.good (u.disjoint v x)))
    (hk : let m := W.rawMul u.good v.good (u.disjoint v x) w.good eq.le
          j.coeHom ≫ m = m ≫ k.coeHom)
    (hj : j.coeHom.matrix = mkron a.raw.matrix b.raw.matrix) :
    c.raw = k.coeHom := by
  have hp : W.peel u.good v.good (u.disjoint v x) w.good eq c.raw = j :=
    Proj.Hom.ext_matrix ((W.peel_here eq x u v w a b c h).trans hj.symm)
  have := W.joint_isIso u.good v.good (u.disjoint v x) w.good eq
  exact (cancel_epi (W.rawMul u.good v.good (u.disjoint v x) w.good eq.le)).mp
    (((W.peel_eq ..).mp hp).symm.trans hk)

end BSD.P2.Scalar

namespace BSD.P3.Refinement
open P2 Track SharedCat Log Common.Hodge

variable {R : Realization} [R.World] {z : ℝ} {p : Nat.Primes}
  (M : Refinement R z p p)
  (n : ℕ)

local notation "W" => (M.ordinarySide n)
local notation "G" => WideLayout (Axis z) Seam R.ref_nn

omit [R.World] in
private theorem bare (R : Realization) (z : ℝ) :
    Firm R.ref (.base (I := Axis z) R.ref) :=
  ⟨⟨by simp [Twist.Null], fun _ => by simpa using R.ref_nn⟩,by simp⟩

private theorem bareOn (R : Realization) (z : ℝ) :
    (WideLayout (Axis z) Seam R.ref_nn).On ∅ (.base R.ref) :=
  ⟨(bare R z).good _, by simp⟩

private abbrev knotIso :=
  asIso ((W).hereUnit (bareOn R z) le_rfl)

private def knotEnd (a : SeatTone p) : End ((W).here (bareOn R z)) :=
  RawOver.liftHom (shine R n ((bare R z).ready rfl a)).coeHom (by
    simpa [needs,Lamp.focus] using! M.hosts ((bare R z).ready rfl a) n)

private abbrev unitShine (a : SeatTone p) :=
  byConj (M.knotIso n).symm (M.knotEnd n a)

private abbrev anchoring :=
  (RawOver.forget _).mapIso (M.knotIso n)

def knotAll : SeatTone p →+* End (R.Wmod (p.val ^ n)) :=
  (Raw.scalar _).symm.toRingHom.comp
    ((byConj (M.anchoring n).symm).comp
      (shine_witt R (p := p) n (bare R z)).choose)

private theorem knotAll_pos (a) :
    M.knotAll n a = (M.unitShine n a).coeHom.raw.matrix () () := by
  let toScalar := (Raw.scalar (End (R.Wmod (p.val ^ n)))).symm.toRingHom.comp
    (byConj (M.anchoring n).symm)
  exact congrArg toScalar ((shine_witt R n (bare R z)).choose_spec a).symm

theorem knotAll_mem (a) : M.knotAll n a ∈ M.palettePlus n ∅ := by
  rw [knotAll_pos]
  exact (M.unitShine n a).coeHom.raw_over ..

private theorem anchoring_red {m n} (h : m ≤ n) :
    Raw.Sent (R.red (pow_dvd_pow p.val h)) (M.anchoring n).hom (M.anchoring m).hom ∧
    Raw.Sent (R.red (pow_dvd_pow p.val h)) (M.anchoring n).inv (M.anchoring m).inv := by
  let ρ := R.red (pow_dvd_pow p.val h)
  have hs : ScalarOps.Sent ρ (M.ordinarySide n).toScalarOps (M.ordinarySide m).toScalarOps :=
    (R.redBase (pow_dvd_pow p.val h)).sent.rename ..
  have ho : Raw.Sent ρ (M.anchoring n).hom (M.anchoring m).hom :=
    hs.unit (bareOn R z).good le_rfl
  have hi : Raw.Sent ρ (M.anchoring n).inv (M.anchoring m).inv := by
    simpa using Raw.Sent.inv_sent
      (RawOver.Sent.one _ (M.palettePlus n ∅) (M.palettePlus m ∅)).raw
      (hs.obj (bareOn R z).good) ho
  exact ⟨ho,hi⟩

private theorem unitShine_red {m n} (h : m ≤ n) (a) :
    Raw.Sent (R.red (pow_dvd_pow p.val h))
      (M.unitShine n a).coeHom.raw (M.unitShine m a).coeHom.raw := by
  obtain ⟨ho,hi⟩ := M.anchoring_red h
  let ρ := R.red (pow_dvd_pow p.val h)
  have ho' : RawOver.Sent ρ (M.knotIso n).hom (M.knotIso m).hom := ho
  have hi' : RawOver.Sent ρ (M.knotIso n).inv (M.knotIso m).inv := hi
  have hf : RawOver.Sent ρ (M.knotEnd n a).coeHom (M.knotEnd m a).coeHom :=
    shine_red R ((bare R z).ready rfl a) h
  exact (ho'.comp (hf.comp hi')).raw

theorem knotAll_red {m n} (h : m ≤ n) (a) :
    R.red (pow_dvd_pow p.val h) (M.knotAll n a) = M.knotAll m a := by
  have hu := M.unitShine_red h a
  rw [knotAll_pos, knotAll_pos]
  exact congrFun (congrFun (Entrywise.eq hu) ()) ()

theorem knotAllClear (s) (a) : Clear (M.knotAll n a) (M.palettePlus n s) where
  mem := (M.palettePlus n).mono (Set.empty_subset _) (M.knotAll_mem n a)
  commute hy := (M.palettePlus n).commute (by simp) _ hy _ (M.knotAll_mem n a)

private abbrev heart (s) (a) :=
  (M.knotAllClear n s a).center

private theorem beats_unit (a) :
    (M.heart n ∅ a).app ((M.palettePlus n).one ∅) = (M.unitShine n a).coeHom := by
  refine Proj.Hom.raw_ext (Proj.Hom.ext_matrix ?_)
  ext ⟨⟩ ⟨⟩
  change M.knotAll n a * (Raw.unit _).proj () () = _
  rw [knotAll_pos, show (Raw.unit (End (R.Wmod (p.val ^ n)))).proj () () = 1 from Matrix.one_apply_eq _, mul_one]

private theorem beats_bare (a) :
    (M.heart n ∅ a).app ((W).here (bareOn R z)) = (M.knotEnd n a).coeHom := by
  rw [← cancel_epi (M.knotIso n).hom]
  have g := (M.heart n ∅ a).naturality (M.knotIso n).hom
  rw [beats_unit] at g
  refine g.trans ?_
  change ((M.knotIso n).hom ≫ (M.knotEnd n a).coeHom ≫ (M.knotIso n).inv) ≫ (M.knotIso n).hom = _
  rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]

variable {s : Set (Axis z)} {d e : Plain (Axis z)}

private theorem beats_box
    (hd : Firm R.ref d) (od : (G).On s d) (he : Firm R.ref e) (oe : (G).On s e)
    (eq : Twist.boxplus R.ref (.base R.ref) d = e)
    (a : SeatTone p) :
    ((M.heart n s a).app ((W).here oe)).raw =
      (shine R n (he.ready rfl a)).coeHom := by
  subst e
  let x : Forked ∅ s s := ⟨Set.empty_subset _, .rfl, by simp⟩
  have u := bareOn R z
  let K := (M.palettePlus n).kron x
  let c := (M.heart n s a).app ((W).here oe)
  let j := (W).hereMul x u od oe le_rfl
  have t : K.map (M.knotEnd n a).coeHom (𝟙 _) ≫ j = j ≫ c := by
    have k : K.map ((M.heart n ∅ a).app ((W).here u)) (𝟙 ((W).here od)) =
        (M.heart n s a).app _ :=
      Clear.resp_right K (M.knotAllClear n ∅ a) (M.knotAllClear n s a) _ _
    rw [← beats_bare, k]
    exact ((M.heart n s a).naturality j).symm
  exact (W).peel_place (F := _) rfl x u od oe
    (M.knotEnd n a).coeHom (𝟙 _) c t (shine R n (he.ready rfl a))
    (weld R p n (bare R z) hd (u.disjoint od x)
      (shine R n (he.ready rfl a)))
    ((R.framem _).peel_square _ _ _ _ _ _)
    (weld_right R n ((bare R z).ready rfl a) hd (by simp [needs,Lamp.focus]))

theorem beats (h : Firm R.ref d) (o : (G).On s d) (a : SeatTone p) :
    ((M.knotAllClear n s a).center.app ((W).here o)).raw =
      (shine R n (h.ready rfl a)).coeHom :=
  M.beats_box n h o h o (Twist.base_boxplus R.ref d) a

open _root_.MeasureTheory MeasureTheory

/-- Specialization to Witt constants. -/
def knot : AInf p →+* End (R.Wmod (p.val ^ n)) :=
  (M.knotAll n).comp (SimpleFunc.constRingHom ℝ)

theorem knot_const (a : AInf p) :
    M.knotAll n (SimpleFunc.const ℝ a) = M.knot n a := by rfl

theorem knot_mem (a) : M.knot n a ∈ M.palettePlus n ∅ :=
  M.knotAll_mem n (SimpleFunc.const ℝ a)

theorem knot_red {m n} (h : m ≤ n) (a) :
    R.red (pow_dvd_pow p.val h) (M.knot n a) = M.knot m a :=
  M.knotAll_red h (SimpleFunc.const ℝ a)

end BSD.P3.Refinement

end OAI.NumberTheory.BirchSwinnertonDyer
