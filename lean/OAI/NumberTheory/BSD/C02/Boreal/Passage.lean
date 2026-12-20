module
public import OAI.NumberTheory.BSD.C02.Boreal.Prune
public import OAI.NumberTheory.BSD.C02.Boreal.GaussianLift
import OAI.NumberTheory.BSD.C02.Boreal.Playback
import OAI.NumberTheory.HeckeWeil.EN.LandSys

noncomputable section
namespace OAI.NumberTheory.BSD.C02.Boreal

open HeckeWeil G AR Ent

variable {s : Ent.Scale} {P : Type} {ν : P → ℝ} {S : Stage ν}

@[expose] public section

section

variable {F : Frame} {W : Web F} {r : Recode (frame s) F} {L : Temps r W}

/-- Full temperature lines as entropy anchors. -/
abbrev linesOf (h : IsTemps L Set.univ) : Anchors W r 1 where
  line := L
  zero := h.zero
  center A _ := h.center A trivial
  speed A _ _ := (h.speed A trivial trivial).trans (one_mul _).symm
  act g _ := h.act g trivial
  ten A B _ := h.ten A B trivial
  control f _ _ := h.control f trivial trivial

variable {D : Anchors W r 1} {H : Geo s} (d : Decode D H)
variable {A} {x y : W (r A)}

lemma decode_size (hx : D.Fits x) : size (d.get x) = size x :=
  (d.size hx).trans (by rw [inv_one, one_mul])

lemma decode_dist (hx : D.Fits x) (hy : D.Fits y) : dist (d.get x) (d.get y) = dist x y :=
  (d.dist hx hy).trans (by rw [inv_one, one_mul])

lemma decode_pair (hx : D.Fits x) (hy : D.Fits y) : pair (d.get x) (d.get y) = pair x y := by
  rw [pair, decode_size d hx, decode_size d hy, decode_dist d hx hy, pair]

lemma decode_len (hx : D.Fits x) : len (d.get x) = pair x (D.line A 1) := by
  rw [← decode_pair d hx (D.fits_line ..), d.anchor, pair_anchor, one_mul]

lemma decode_dil [Lat W] [Conic W] [Conical H] (t : ℝ)
    (hx : D.Fits x) (hy : D.Fits (dil t x)) :
    d.get (dil t x) = dil t (d.get x) := by
  rcases le_total t 0 with ht | ht
  · rw [dil_nonpos ht, dil_nonpos ht, d.zero]
  have h : pair (d.get (dil t x)) (dil t (d.get x)) = (t * size x) ^ 2 := by
    rw [pair_dil_right ht, decode_pair d hy hx, pair_dil_left ht, pair_self]
    ring
  apply eq_of_pair
  · rw [h, decode_size d hy, size_dil ht]
  · rw [h, size_dil ht, decode_size d hx]

end

/-- Decoding fitting states from an entire climate. -/
structure Ingress (c : Climate s S Set.univ) (M : Sys s ν) where
  gen : Decode (linesOf c.isTemps) M.G
  loc (v : P) : Decode (linesOf (c.loc_isTemps v)) (M.L v)
  solar (v : P) {A} {x : S.X (c.r A)} (h : (linesOf c.isTemps).Fits x) :
    (loc v).get (S.R v x) = M.R v (gen.get x)
  height {A} {x : S.X (c.r A)} (h : (linesOf c.isTemps).Fits x) : M.h (gen.get x) ≤ S.h x

end

/-! ## Quantitative control -/

section

variable {H : Geo s} {F : Frame} {W : Web F} {r : Recode (frame s) F} (e : Site H W r)

lemma disp_shot {A B : Reg s} (g : Gate (A ×ₑ B) (A ×ₑ B)) (x : H A) (y : H B) :
    g.disp (x ⊗ₑ y) = shot r g ((0 : W F.unit) ⊗ᵍ e x) (e y) := by
  rw [Gate.disp, ← e.dist, e.act, e.tensor]
  exact (shot_bare ..).symm

lemma ea {L : Temps r W} (h : IsTemps L Set.univ)
    (l : ∀ A t, e (anchor t) = L A t) : EA H where
  bound x f p t := by
    rw [disp, anch, disp_shot e, disp_shot e, l, l]
    exact h.ea _ _ _ trivial

end

lemma fullEA {M : Sys s ν} (L : GaussianLift M S) : M.FullEA where
  generic := ea L.gen L.temps (fun _ _ => rfl)
  loc v := ea (L.loc v) (L.loc_temps v) (L.loc_anchor v)

/-! ## Lift by landing -/

section

open Extract

variable {U : Upgrade S} (L : Landing s U)

lemma optim {A} (V : Finset P) (z : ∀ v, L.sys.L v A) (f : L.sys.G A) :
    L.hosting.gen (L.sys.hn V z f) = hn (aug ν U.T.R U.T.h V
      (fun v => L.hosting.loc v (z v)) (L.hosting.gen f)) := by
  obtain ⟨x, hx⟩ := L.optim ν (fun v => (S.pos v).le) le_rfl V z f
  have l : L.sys.hn V z f = x :=
    ((L.good A).aug_cost V z f).unique (fun y => hx (L.xx.val y))
  rw [l]
  exact ((U.T.arith.aug_cost ..).unique hx).symm

lemma lift (h : Weather U.T L.j L.dx.line) : Nonempty (GaussianLift L.sys U.T) := by
  have h' : Weather U.T L.j (fun _ t => L.hosting.gen (anchor t)) :=
    h.along rfl (heq_of_eq (funext fun _ => funext fun _ => (L.xx.val_anchor _).symm))
  exact ⟨{
    toHosting := L.hosting
    height_eq _ := rfl
    dil_eq _ _ := rfl
    center x := U.X.center (L.xx.mem x).1
    loc_center v _ x := (U.Y v).center ((L.yy v).mem x).1
    optim := optim L
    normal x := U.normal (L.xx.mem x).1
    roots A n hn := by
      obtain ⟨B, g, hg⟩ := U.refine_all (L.r A) n hn
      exact ⟨B, g, fun x => hg _ (L.xx.mem x).1⟩
    temps := h'.gen
    loc_temps := h'.loc
  }⟩

end

public section

variable [RescaleAPI.{1}] [ResetAPI]
  [RecognitionAPI.{1}] [CutAPI.{1}] [ScoreAPI.{1}] [StrikeAPI] [DisplAPI.{1}]

theorem passage {p : Stage ν → Prop} (stable : BorealStable p) (ok : p S)
    (ht : S.Trimmed) (c : Climate s S Set.univ) :
    ∃ (M : Sys s ν) (T : Stage ν),
      p T ∧ T.Trimmed ∧ Witnessed T.tests T.h ∧ Robust T ∧
      M.FullEA ∧ Nonempty (Ingress c M) ∧ Nonempty (GaussianLift M T) := by
  obtain ⟨U, hp, h, wit, w⟩ := cultivated stable ok (Weather.of_climate c) ht
  let L : Extract.Landing s U := {
    r := c.r
    gen := linesOf c.isTemps
    loc v := linesOf (c.loc_isTemps v)
    agree _ _ _ := rfl
    free A _ := c.free A trivial
  }
  let i : Ingress c L.sys := {
    gen := L.decodeX
    loc := L.decodeY
    solar v := L.decode_solar v
    height := L.decode_height
  }
  obtain ⟨l⟩ := lift L w
  exact ⟨_, _, hp, h, wit, U.robust, fullEA l, ⟨i⟩, ⟨l⟩⟩

end
end OAI.NumberTheory.BSD.C02.Boreal
