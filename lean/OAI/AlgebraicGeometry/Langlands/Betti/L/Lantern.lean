module

public import OAI.AlgebraicGeometry.Langlands.Betti.An.AnLocal
public import OAI.NumberTheory.Langlands.AG.QC.Line.Framing
public import OAI.NumberTheory.Langlands.AG.QC.Line.IsFrame
public import OAI.NumberTheory.Langlands.AG.QC.Sec

/-!
# Algebraic frames for a line
-/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.Betti.L

open EtaleTheory CategoryTheory NumberTheory.Langlands.AG Space
variable {X Y : Over (spec ℂ)}

structure Lantern (X : Over (spec ℂ)) where
  M : QC.Line X.left

namespace Lantern

variable (t : Lantern X)

def roof : Over (spec ℂ) := Over.mk (t.M.frames.π ≫ X.hom)

def π : t.roof ⟶ X := Over.homMk t.M.frames.π rfl

abbrev p := An.map t.π

def mkPt (x : An X) (e : t.M.Frame x.val) : An t.roof := ⟨⟨x.val, e⟩, x.over⟩

open Classical in
def r (x y : An t.roof) : ℂ :=
  if h : x.val.1 = y.val.1 then
    (((x.val.2 : t.M.Frame x.val.1).ratio (h.symm ▸ y.val.2) : complexTestˣ) : complexTest)
  else 1

lemma r_eq (x : An X) (e d : t.M.Frame x.val) :
    t.r (t.mkPt x e) (t.mkPt x d) = (e.ratio d : complexTest) := by
  unfold r
  split
  · rfl
  · rename_i h
    exact False.elim (h rfl)

lemma same (x y : An t.roof) (h : t.p x = t.p y) :
    ∃ z e d, x = t.mkPt z e ∧ y = t.mkPt z d := by
  have w : x.val.1 = y.val.1 := congrArg An.val h
  rcases x with ⟨⟨x, e⟩, wx⟩
  rcases y with ⟨⟨y, d⟩, _⟩
  change x = y at w
  subst y
  exact ⟨⟨x, wx⟩, e, d, rfl, rfl⟩

lemma r_ne (x y : An t.roof) (h : t.p x = t.p y) : t.r x y ≠ 0 := by
  obtain ⟨z, e, d, rfl, rfl⟩ := t.same x y h
  rw [r_eq]
  exact (show ℂˣ from e.ratio d).ne_zero

abbrev Sec := t.M.sheaf.Sec

def coordinate (s : t.Sec) : (QC.unit t.roof.left).Sec where
  eval x := (x.2 : t.M.Frame x.1).coeff (s.eval x.1)
  naturality := by
    rintro A B x y φ rfl
    exact ((x.2 : t.M.Frame x.1).coeff_map φ rfl _).symm.trans
      (congrArg _ (s.naturality φ rfl))

def co (s : t.Sec) (x : An t.roof) : ℂ :=
  t.coordinate s |>.eval x.val

lemma co_scale (s : t.Sec) {x y : An t.roof} (h : t.p x = t.p y) :
    t.co s x = t.r x y * t.co s y := by
  obtain ⟨z, e, d, rfl, rfl⟩ := t.same x y h
  rw [r_eq, mul_comm]
  exact (congrArg e.coeff (d.coeff_smul_vec (s.eval z.val)).symm).trans (e.coeff_smul ..)

structure Bulb (n : ℕ) where
  s : Fin n → t.Sec
  ne (x : An X) : ∃ i, (s i).eval x.val ≠ 0

structure Eye where
  s : t.Sec
  gen {A} (x : X.left A) : t.M.IsFrame (s.eval x)

variable {t}

lemma Bulb.live {n} (b : t.Bulb n) (x : An t.roof) : ∃ i, t.co (b.s i) x ≠ 0 := by
  obtain ⟨i, w⟩ := b.ne (t.p x)
  exact ⟨i, fun h => w ((x.val.2 : t.M.Frame _).coeff_injective (h.trans (map_zero _).symm))⟩

def Eye.lift (e : t.Eye) : X ⟶ t.roof := Over.homMk {
  app x := ⟨x,(e.gen x).frame⟩
  naturality φ x := ((t.M.frames.map_eq _ _ _ rfl).mpr (QC.Line.Frame.ext _ _ <| by
    simp)).symm } rfl

def Eye.bulb (e : t.Eye) : t.Bulb 1 where
  s _ := e.s
  ne x := by
    refine ⟨0, fun h => ?_⟩
    obtain ⟨d, w⟩ := e.gen x.val
    have a : (1:ℂ) = 0 :=
      (d.coeff_vec).symm.trans (by rw [w, h]; exact map_zero _)
    exact one_ne_zero a

lemma Eye.co_lift (e : t.Eye) (x : An X) : t.co e.s (An.map e.lift x) = 1 := by
  exact (congrArg (e.gen x.val).frame.coeff (e.gen x.val).vec_frame.symm).trans
    (e.gen x.val).frame.coeff_vec

variable (t) (f : Y ⟶ X)

def lower : Lantern Y := ⟨t.M.pull f.left⟩

def castFrame {A} (y : Y.left A) (e : (t.lower f).M.Frame y) :
    t.M.Frame (f.left.app y) := ⟨e.coeffL⟩

set_option backward.isDefEq.respectTransparency.types false in
def raise : (t.lower f).roof ⟶ t.roof := Over.homMk {
  app y := ⟨_, t.castFrame f _ y.2⟩
  naturality φ y := ((t.M.frames.map_eq _ _ _ (f.left.naturality φ y.1).symm).mpr <| by
    apply QC.Line.Frame.ext
    rw [QC.Line.frames_map, QC.Line.Frame.vec_map]
    exact ((y.2 : (t.lower f).M.Frame y.1).vec_map φ rfl).symm).symm
} (Space.hom_ext fun _ y => congrArg (fun g => g.app y.1) (Over.w f))

lemma cartesian : IsPullback (t.lower f).π.left (t.raise f).left f.left t.π.left := by
  apply isPullback_of_app
  · rfl
  · rintro A ⟨x, e⟩ ⟨y, d⟩ h k
    change x = y at h
    subst y
    have h : t.castFrame f x e = t.castFrame f x d := eq_of_heq (Sigma.mk.inj k).2
    have ed : e = d := congrArg (QC.Line.Frame.pull f.left) h
    rw [ed]
  · rintro A y ⟨x, e⟩ h
    change _ = x at h
    subst x
    exact ⟨⟨y, QC.Line.Frame.pull f.left e⟩, rfl, rfl⟩

lemma r_raise (x y : An (t.lower f).roof) (h : (t.lower f).p x = (t.lower f).p y) :
    t.r (An.map (t.raise f) x) (An.map (t.raise f) y) = (t.lower f).r x y := by
  obtain ⟨z, e, d, rfl, rfl⟩ := (t.lower f).same x y h
  rw [(t.lower f).r_eq]
  exact t.r_eq (An.map f z) (t.castFrame f _ e) (t.castFrame f _ d)

def restrict (s : t.Sec) : (t.lower f).Sec := s.pull f.left

lemma co_raise (s : t.Sec) (x : An (t.lower f).roof) :
    t.co s (An.map (t.raise f) x) = (t.lower f).co (t.restrict f s) x := rfl

abbrev Shade := t.M.sheaf ⟶ QC.unit X.left

def narrow (v : t.Shade) : (t.lower f).Shade := (QC.pull f.left).map v

def shade (v : t.Shade) (x : An t.roof) : ℂ := v.app _ (x.val.2 : t.M.Frame _).vec

lemma shade_raise (v : t.Shade) (x : An (t.lower f).roof) :
    t.shade v (An.map (t.raise f) x) = (t.lower f).shade (t.narrow f v) x := rfl

def image (v : t.Shade) (s : t.Sec) (x : An X) : ℂ := v.app x.val (s.eval x.val)

lemma shade_mul (v : t.Shade) (s : t.Sec) (x : An t.roof) :
    t.co s x * t.shade v x = t.image v s (t.p x) :=
  (v.app_smul ..).symm.trans
    (congrArg _ ((x.val.2 : t.M.Frame _).coeff_smul_vec (s.eval _)))

lemma shade_lift (v : t.Shade) (e : t.Eye) (x : An X) :
    t.shade v (An.map e.lift x) = t.image v e.s x := by
  have w := t.shade_mul v e.s (An.map e.lift x)
  rw [e.co_lift, one_mul] at w
  exact w

end Lantern

lemma local_split (h : IsScheme X.left) {f : Y ⟶ X} (hf : ZarSurj f.left) (x : An X) :
    ∃ (U : Over (spec ℂ)) (g : U ⟶ Y), OpenImm (g ≫ f).left ∧ x ∈ Set.range (An.map (g ≫ f)) := by
  obtain ⟨A, u, j, hj, y, rfl⟩ := An.exists_chart h x
  let b := j.left.app (𝟙 A)
  let φ : A ⟶ complexTest := y.val
  obtain ⟨s, hs, z, hz⟩ := Near.exists_away (hf b (primeMap φ An.origin))
  let U := Over.mk (ofPoint z ≫ Y.hom)
  let g : U ⟶ Y := Over.homMk (ofPoint z) rfl
  refine ⟨U, g, ?_, ?_⟩
  · have e : (g ≫ f).left = Spec.map (toAway s) ≫ j.left :=
      (ofPoint_comp ..).trans ((congrArg ofPoint hz).trans ((ofPoint_map ..).trans
        (congrArg _ (ofPoint_app_id _))))
    rw [e]
    exact (openImm_toAway s).comp hj
  · obtain ⟨ψ, hψ⟩ := exists_liftAway s φ (show IsUnit (φ s : ℂ) from isUnit_iff_ne_zero.mpr hs)
    have w : (g ≫ f).left.app ψ = (An.map j y).val := by
      change f.left.app (Y.left.map ψ z) = _
      erw [f.left.naturality, hz, ← X.left.map_comp, hψ, ← j.left.naturality]
      rfl
    exact ⟨⟨ψ, by erw [← Over.w (g ≫ f), comp_app, w, An.over]⟩, An.ext w⟩

end OAI.AlgebraicGeometry.Langlands.Betti.L
