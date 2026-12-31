module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Theater

/-!
# Film lifting: transfer fading, pass guards through scenes
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP


open ArithmeticIntersections FundamentalCurve Tower Arith
open scoped Ac

namespace Deck

variable {B : Base} [B.Valid] {T : Tower B}
    [B.R.NeutralTensor] [SendAPI]
    {q : LieQuotient T.K} (e : T.Active true) [e.Valid]
    (X Y : Deck q) (hx : 0 ≤ X.w) (hy : 0 ≤ Y.w) {f : Profile T.K}

lemma dye_import (rat : X.source.Rational (X.ker f)) :
    e.m.c.sub (X.ink f) = X.dye e f :=
  X.send_sat rat
lemma dye_rank (rat : X.source.Rational (X.ker f)) :
    e.R.rk (X.dye e f).obj = B.R.rk (X.ink f).obj := by
  rw [← X.dye_import e rat]
  exact (e.R.rk_range_of_monic (e.m.exactC.map_monic (X.ink f).incl_monic)).trans
    ((e.R.rank_iso (e.m.fiber.app _)).trans (e.m.rank_eq _))

lemma dye_chi (rat : X.source.Rational (X.ker f)) (v : ℝ) :
    e.R.chi v (X.dye e f).obj = B.R.chi v (X.ink f).obj := by
  rw [chi, chi, X.dye_rank e rat, ← X.dye_import e rat]
  exact congrArg (· + _) ((e.R.deg_range_of_monic
    (e.m.exactC.map_monic (X.ink f).incl_monic)).trans (e.m.deg_eq _))

variable [MasterAPI] [T.Valid] [SecondCountableTopology T.K]
attribute [local instance] MasterAPI.ambient

include hx in
lemma dye_fade (rat : X.source.Rational (X.ker f))
    (on : OnLevel q f) (cont : Continuous f) {v : ℝ} (hv : 0 ≤ v) :
    afterimage v (X.dye e f) = afterimage v (X.ink f) := by
  rw [afterimage, afterimage, X.dye_chi e rat]
  congr 1
  let := e.tower_valid
  rw [dye, ink, ink, rat.capacity_sat, (dye_rat e rat).capacity_sat]
  let Z := X.resize v
  have h := (X.jump_J e Z hx hv f (X.J_clear Z hx hv on cont)).rank
  rw [X.J_rk Z hx hv on cont, (X.send e).J_rk (Z.send e) hx hv on cont] at h
  exact h.symm
variable [KnobAPI] {e} {d : e.Diagonal}
variable {R : Rates T.K} (t : Tariffs R)

namespace Theater

variable {X Y hy} (s : Theater d Y hy)

lemma booth {p : Pole T.K} (hp : Pole.Valid q p) :
    s.Scene hx (X.white e hx p) (X.box Y p 0) ∧
    s.Scene hx (X.soot d p) (X.box Y 0 p) := by
  rw [box,box,X.prior_zero hx,Y.prior_zero hy]
  exact ⟨s.left hx hp,s.right hx hp⟩

include s in
lemma wins {x y : Pole T.K} (vx : Pole.Valid q x) (vy : Pole.Valid q y)
    (high : Pole.width y ≤ Y.w)
    (hf : GentleAt q f) (rat : X.source.Rational (X.ker f))
    (coherent : X.white e hx x ≤ X.dye e f ⊔ X.soot d y)
    (faded : afterimage (Y.w - Pole.width y) (X.ink f) = 0) :
    X.box Y x 0 ≤ X.J Y f ⊔ X.box Y 0 y := by
  refine (s.diagonal hx hf rat).host (s.booth hx vy).2 (s.booth hx vx).1 ?_ coherent
  rwa [fade_dye d rat vy.nonneg, X.dye_fade e hx rat hf.onLevel hf.continuous (sub_nonneg.mpr high)]

end Theater

include t in
lemma Festival.lift [DeepDiagonalAPI] [d.Good] (h : Festival d) : LiftLaw T where
  split X Y hx hy a b f y ha hb hf iy jy co faded := by
    obtain ⟨s⟩ := h Y hy
    have ra := t.rational X hx ha
    have rb := t.rational X hx hb
    have rf := t.rational X hx hf
    have vy := (Pole.valid_pin _).mpr ⟨jy,iy⟩
    rw [Z_eq, inf_comm]
    refine (s.diagonal hx ha ra).host (s.diagonal hx hb rb)
      ((s.diagonal hx hf rf).inf (s.booth hx vy).2) ?_ ?_
    · have l := ha.onLevel
      have m := hb.onLevel
      have on : OnLevel _ (a ⊔ b : Profile _) := l.map₂ m max
      have rt : X.source.Rational (X.ker (a ⊔ b)) := by
        rw [X.ker_sup hx l m]
        exact ra.inf rb
      rw [← X.dye_import e ra, ← X.dye_import e rb, ← e.m.exactC.sub_inf,
        ← X.ink_sup hx l m ra rb, X.dye_import e rt,
        X.dye_fade e hx rt on (ha.continuous.sup hb.continuous) hy, faded]
    · rw [soot, ← X.send_blank d iy, ← X.dye_import e rf, ← X.dye_import e ra,
        ← X.dye_import e rb, ← e.m.exactC.sub_inf, ← e.m.exactC.sub_sup]
      exact e.m.c.sub_mono co
  pin X Y hx f x y hf ix jx iy jy high co faded := by
    have vx := (Pole.valid_pin _).mpr ⟨jx,ix⟩
    have vy := (Pole.valid_pin _).mpr ⟨jy,iy⟩
    rw [← Pole.width_pin (K := T.K)] at high faded
    obtain ⟨s⟩ := h Y (vy.width_nonneg.trans high)
    have rat := t.rational X hx hf
    refine s.wins hx vx vy high hf rat ?_ faded
    rw [X.white_pin hx ix jx, soot, ← X.send_blank d iy,
      ← X.dye_import e rat, ← e.m.exactC.sub_sup]
    exact e.m.c.sub_mono co
  plateau X Y hx f x y hf ix jx iy jy high co := by
    have vx := (Pole.valid_pin _).mpr ⟨jx,ix⟩
    have vy := (Pole.valid_pin _).mpr ⟨jy,iy⟩
    rw [← Pole.width_pin (K := T.K)] at high
    obtain ⟨s⟩ := h Y (vy.width_nonneg.trans high)
    have rat := t.rational X hx hf
    refine (s.booth hx vx).1.host (s.booth hx vy).2 (s.diagonal hx hf rat)
      (X.gate_fade d hx vx vy.nonneg high) ?_
    rw [X.white_pin hx ix jx, soot, ← X.send_blank d iy,
      ← X.dye_import e rat, grey, ← e.m.exactC.sub_sup]
    exact e.m.c.sub_mono co
  anchor {q} X Y hx f x y hf ix jx iy jy high covers faded := by
    have vx := (Pole.valid_anchor _).mpr ⟨jx,ix⟩
    have vy := (Pole.valid_anchor _).mpr ⟨jy,iy⟩
    rw [← Pole.width_anchor] at high faded
    obtain ⟨s⟩ := h Y (vy.width_nonneg.trans high)
    have rat := t.rational X hx hf
    refine s.wins hx vx vy high hf rat ?_ faded
    rw [white, X.bright_anchor hx ix, soot, coat_anchor d iy]
    refine X.reach d hx ?_ rat
    refine Filter.Eventually.of_forall fun z hz a ha ↦ ?_
    obtain ⟨u,rfl⟩ := proj_surj q a
    change y z ≤ TimeGroup.scale u *
      ((drop q (Anchor.profile ix)) (TimeGroup.map q.proj u * TimeGroup.map q.proj z) - _)
    have on : OnLevel q (Anchor.profile ix) := jx
    rw [← map_mul, on.drop_apply]
    rw [hf.onLevel.drop_apply] at ha ⊢
    exact (div_le_iff₀' (TimeGroup.scale_pos u)).mp
      (le_sub_iff_add_le'.mpr (covers u z ha hz))

end Deck
end OAI.NumberTheory.Langlands.BlochKato.TP
