module
public import OAI.NumberTheory.BSD.C11.B.Engine
public import OAI.NumberTheory.BSD.C11.B.AtlasNice
public import OAI.NumberTheory.BSD.C11.B.Additive
public import OAI.NumberTheory.BSD.C11.B.Correct
public import OAI.NumberTheory.BSD.C11.B.PairBound
public import OAI.NumberTheory.BSD.C11.Script.Warps
import OAI.NumberTheory.BSD.C11.B.Vertical
import OAI.NumberTheory.BSD.C11.B.Surface
import OAI.NumberTheory.BSD.C11.B.BareReduce
import OAI.NumberTheory.BSD.C11.B.BoundedEnergy
import OAI.NumberTheory.BSD.Prob.Energy.Area

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C11.Atlas
open ShaFiniteness ShaFiniteness.Stage ShaFiniteness.Stage.Obj HeckeWeil.AR QHerm C10 Surge
open scoped Matrix.Norms.Frobenius

variable {G : Stage} [G.Tensor] [G.TensorFlat] [G.TensorVol] [G.Full] {X : G.Obj}
  {a ε : ℝ} {β : Set.Ioc (0:ℝ) 1} {P : Patch}

section
variable {ι : Type} {A : Atlas X ι} (w v : Word X ι) (s : Sheet w.obj)

abbrev liftHom :
    BoundedLatticeHom s.obj.Cut (spectSheet w v s).obj.Cut :=
  (s.obj.rect v.obj).left

omit [G.Full] [G.TensorFlat] [G.TensorVol] in
lemma card_spectSheet : Nat.card (spectSheet w v s).idx = Nat.card s.idx := by
  change Nat.card (s.idx × Unit) = _
  simp


lemma cylinder (hw : A.toScript.Warps) (hv : X.vol = 1) (hn : A.Nice) :
    Cylinder ((A.col w).d s)
      ((A.col (w.add v)).d (spectSheet w v s))
      (liftHom w v s) := by
  have rule (x y) : (s.obj.rect v.obj).Grid
      (((A.col w).d s).probe x)
      (((A.col v).d (.one _)).probe y)
      (((A.col (w.add v)).d (spectSheet w v s)).probe (Matrix.fromRows x y)) :=
    hw.warp w v x y s (.one _)
  have hv' : total v.obj.Cut = 1 := vol_word hv _
  constructor
  · intro U
    exact ((s.obj.rect v.obj).len_left U).trans (by rw [len_top,vol_word hv v,mul_one])
  · exact fun h => (rule 0 0).reg_left h
  · intro U hu z
    have k := (rule z.toRows₁ z.toRows₂).d_left hu
    rw [Matrix.fromRows_toRows] at k
    simp only [QDegree.d_probe, (hn.box v _).top, eval_zero, mul_zero, add_zero, hv',
      mul_one] at k
    exact k
  · intro Y hy t p hp
    exact (hn.spectPressure w v s Y hy t p hp).trans (by rw [vol_word hv v,mul_one])

end

/-! EI conversion -/

section

variable [SlopeTheorem] [QEngine]

public lemma to_bonus {ι : Type} [Fintype ι] {L : Type 1} [RankLat L]
    {D : QDegree ι L} {W : QCol ι → ℝ → Penalty L → ℝ} {e : Biform ι}
    (hb : β.val = a⁻¹) (hs : ∀ U V, e U V = e V U)
    (box : BoxField a D W) (dual : DualVariation a D W e) :
    D.BonusEI β e := by
  refine QEngine.stairs box.closed ?_ hs (hb.symm ▸ SlopeTheorem.stairs box dual)
  intro Y hy
  rw [D.view_real hy]
  exact (box.bounded_scalar _ _).finite

variable {pos row : Type} [Fintype pos] [DecidableEq pos] {S : Schedule pos row}
  {A : Atlas X (pos × Bool)}

omit [G.TensorFlat] [G.TensorVol] in
lemma raw_bonus (hn : A.Nice) (ha : A.Width a)
    (hb : β.val = a⁻¹) (hd : A.DualRaw a P S)
    (w : Word X (pos × Bool)) (s : Sheet w.obj) :
    ((A.col w).d s).BonusEI β ((Nat.card s.idx : ℝ) • P.raw a S w.coord) := by
  refine to_bonus hb (fun U V => ?_) (hn.toBase.boxField ha w s) (hd w s)
  simp [Patch.raw_symm]

end

/-! Pinning -/

lemma away {ι κ : Type} [Fintype ι] [Fintype κ]
    {L M : Type*} [RankLat L] [RankLat M]
    {D : QDegree ι L} {E : QDegree (ι ⊕ κ) M}
    {d : Biform ι} {e : Biform (ι ⊕ κ)}
    {f : BoundedLatticeHom L M}
    (h : Cylinder D E f) (hd : D.Pays d) (he : E.Pays e)
    (x y : QCol ι) :
    ∃ B, ∀ z, z.submatrix Sum.inl id = x →
      e (rankOne z) (rankOne (Matrix.fromRows y 0)) ≤ B := by
  let g : Grade 1 f :=
    ⟨zero_le_one, map_top f, OrderHomClass.mono f, fun U => by rw [one_mul,h.len]⟩
  have ht : total M = total L := by simpa using h.len ⊤
  have hc : (E.probe (Matrix.fromRows y 0)).call = (D.probe y).call := by
    funext t
    have k := h.press _ (rankOne_nonneg y) (-t) 0 (by simp)
    simpa [← rankOne_extend, Degree.pressure_zero, QDegree.scalar_rankOne] using k
  have hv : (E.probe (Matrix.fromRows y 0)).d ⊤ = (D.probe y).d ⊤ := by
    rw [QDegree.d_probe, QDegree.d_probe, ← map_top f, h.cut D.reg_top]; rfl
  refine hd.cylinder he g (fun z => z.submatrix Sum.inl id) (fun _ => h.reg) ?_
    (Matrix.fromRows y 0) ?_ x
  · intro U hu z; rw [QDegree.d_probe, QDegree.d_probe, h.cut hu]
  · refine (hd.max y).finite.energy_eq hc ?_
    funext t; rw [Degree.put_eq,Degree.put_eq,hc,hv,ht]

public theorem pin [SlopeTheorem] [QEngine]
    {A : Atlas X (Unit × Bool)}
    (hw : A.toScript.Warps) (hv : X.vol = 1) (hn : A.Nice) (ha : A.Width a)
    (hb : β.val = a⁻¹) (hd : A.DualRaw a P (Schedule.single Unit))
    (he : 0 ≤ ε) (hc : P.Close a ε)
    (hh : ∀ x, (A.bLaw (.one ..) x ⊥ ⊤).second ≤ 2 * ε * ‖x‖^4) :
    P.Pin a ε := by
  have pays (w : Word X (Unit × Bool)) (s : Sheet w.obj) (hs : Nat.card s.idx = 1) :
      ((A.col w).d s).Pays (P.raw a (Schedule.single Unit) w.coord) := by
    simpa only [hs, Nat.cast_one, one_smul] using
      QEngine.pays (hn.box w s).closed (raw_bonus hn ha hb hd w s)
  have one (w : Word X (Unit × Bool)) :
      Nat.card (Sheet.one w.obj).idx = 1 := by change Nat.card Unit = 1; simp
  refine Patch.pin_of_single he hc ?_ ?_
  · intro u x y
    exact (pays _ _ (one (u.word X))).global he (hn.toBase.energy_small ha hv he hh _) x y
  · intro u t x y
    exact away (cylinder (u.word X) (t.word X) (.one _) hw hv hn)
      (pays _ _ (one _))
      (pays _ _ ((card_spectSheet ..).trans (one _))) x y

/-! Upgrade -/

variable {pos row : Type} [Fintype pos] [DecidableEq pos] {S : Schedule pos row}
  {A : Atlas X (pos × Bool)}

abbrev stop (A : Atlas X (pos × Bool)) (w : Word X (pos × Bool)) (s : Sheet w.obj)
    (e : Biform w.axis) : Stop w.axis where
  L := s.obj.Cut
  D := (A.col w).d s
  W := A.W w s
  e := (Nat.card s.idx : ℝ) • e

abbrev ramp (A : Atlas X (pos × Bool)) (P : Patch) (a ε : ℝ) (S : Schedule pos row)
    (w : Word X (pos × Bool)) (s : Sheet w.obj) : Ramp w.axis where
  low := stop A w s (bill P a ε S w)
  up m := stop A (w.add (spectator m w)) (spectSheet w _ s) (P.raw a S (w.add (spectator m w)).coord)
  lift m := liftHom w (spectator m w) s

public theorem additive_dual [QEngine] [SlopeTheorem]
    (hw : A.toScript.Warps) (hv : X.vol = 1) (hn : A.Nice) (ha : A.Width a)
    (hb : β.val = a⁻¹) (hd : A.DualRaw a P S) (hp : P.Pin a ε) :
    A.Dual a (A.additive (S.correct a (10^9 * ε) P.q)).e := by
  intro w s
  let R := ramp A P a ε S w s
  have k : R.Climb a β := by
    refine {
      cyl := fun m => cylinder w (spectator m w) s hw hv hn
      box := fun m => hn.toBase.boxField ha (w.add (spectator m w)) _
      bonus := fun m => raw_bonus hn ha hb hd (w.add (spectator m w)) _
      tail_bound := fun y => ?_
    }
    obtain ⟨C,hC⟩ := raw_tail S w hp y
    refine ⟨Nat.card s.idx * C, fun m => ?_⟩
    change _ ≤ (Nat.card (spectSheet w (spectator m w) s).idx : ℝ) * _
    rw [card_spectSheet, ← mul_neg]
    exact mul_le_mul_of_nonneg_left (hC m) (by positivity)
  suffices hh : R.Sound a from hh.upgrade
  refine {
    dual := fun m => hd (w.add (spectator m w)) _
    pc := (hn.box w s).continuous
    pcUp := fun m => (hn.box (w.add (spectator m w)) _).continuous
    len := fun m => (k.cyl m).len
    reg := fun m => (k.cyl m).reg
    value := k.value
    vert := fun y t p hr => k.vert y p hr t
    horiz := fun p hr => ?_
    raw := fun y => ?_
  }
  · refine ⟨total s.obj.Cut * a, fun m x z t => ?_⟩
    have eq : (R.up m).W (tilt m x z) t (p.push (R.lift m)) = _ :=
      hn.spectW w (spectator m w) s x (copies m ((-(Surge.t m ^ 2)) • z)) t p hr
    rw [eq]
    exact (hn.toBase.ripple ha hv).pressure_error w s x p hr t m z
  · let n := (Nat.card s.idx : ℝ)
    refine ⟨fun x => n * ((10^9 * ε) * refund S w y x),
      ((continuous_refund ..).const_mul _).const_mul _, ?_, fun m x z => ?_⟩
    · have := refund_smul S w y 0 0
      simp at this; simp [this]
    · change n * _ + _ * (n * _) - n * _ ≤ (Nat.card (spectSheet w (spectator m w) s).idx : ℝ) * _
      rw [mul_left_comm _ n, ← mul_add, ← mul_sub, card_spectSheet]
      exact mul_le_mul_of_nonneg_left (raw_tilt m S w hp y x z) (Nat.cast_nonneg _)

end OAI.NumberTheory.BSD.C11.Atlas
