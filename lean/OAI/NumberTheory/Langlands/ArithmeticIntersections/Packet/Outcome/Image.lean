module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Outcome
public import OAI.NumberTheory.Langlands.LengthRanked

/-! # Images of single-wire cuts -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Outcome

variable {R : Arith} {S : Wires R} (O : Outcome S)

/-- Single-wire image in normalized unit coordinates. -/
def image (w : Wire) (x : (S.bundle w.tag).Cut) : O.space.pred Mat.one :=
  O.put w.place x

theorem smul_image (g : Sym) (w : Wire) (x : (S.bundle w.tag).Cut) :
    g • O.image w x = O.image (g • w) x :=
  O.smul_put g w.place (a := Mat.one) x

variable (w : Wire)

@[simp] theorem image_top : O.image w ⊤ = ⊤ :=
  (O.put w.place).app_top

@[simp] theorem image_bot : O.image w ⊥ = ⊥ :=
  (O.put w.place).app_bot

@[simp] theorem image_sup (x y) : O.image w (x ⊔ y) = O.image w x ⊔ O.image w y :=
  (O.put w.place).app_sup (X := Mat.one) x y

@[simp] theorem image_inf (x y) : O.image w (x ⊓ y) = O.image w x ⊓ O.image w y :=
  (O.put w.place).app_inf (X := Mat.one) x y

theorem image_mono : Monotone (O.image w) :=
  fun _ _ h => inf_eq_left.mp (by rw [← image_inf, inf_eq_left.mpr h])

theorem len_image (x) : O.space.len (O.image w x) = rk x / (S.bundle w.tag).rank :=
  O.len_put w.place (a := Mat.one) x

theorem rk_image (x) : rk (O.image w x) = rk x / (S.bundle w.tag).rank :=
  O.len_image w x

theorem dist_image (x y) :
    dist (O.image w x) (O.image w y) = dist x y / (S.bundle w.tag).rank := by
  rw [dist_eq_rdist, rdist_eq, dist_eq_rdist, rdist_eq, ← image_sup, ← image_inf, rk_image,
    rk_image, sub_div]

theorem gauge_image (x) :
    O.gauge (O.image w x) = (S.bundle w.tag).height x / ENNReal.ofReal (S.bundle w.tag).rank :=
  O.gauge_put w.place (a := Mat.one) x

theorem gap_image {ι : Type} {D : Stations R ι} (f : D.Schedule) (d : ℝ) (x y) :
    (O.band f d).gap (O.image w x) (O.image w y) =
      f.gap d (S.bundle w.tag) x y / (S.bundle w.tag).rank :=
  O.gap_put f d w.place (a := Mat.one) x y

theorem supports_put {X : Word} (e : X.Placement) {a} (p : (S.obj X).arrayPP.pred a) :
    Supports e.range (O.put e p) := by
  intro g hg
  rw [O.smul_put]
  have : g • e = e := Word.Placement.ext (fun i => hg _ ⟨i, rfl⟩)
  rw [this]

theorem supports_image (x) : Supports {w} (O.image w x) := by
  have : w.place.range = {w} := Set.range_const
  rw [← this]
  exact O.supports_put w.place (a := Mat.one) x

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Outcome
