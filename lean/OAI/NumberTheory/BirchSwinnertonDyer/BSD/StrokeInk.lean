module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Columns
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.ShoreFerry


public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory

namespace BSD

open P4 P4.Shore P4.Wide Log Depth

namespace P4.Shore

variable {R : P2.Realization} {U : Raw R.A}

lemma col_mat_map {B D : Band (Raw R.A)} (c : B.Coords) (d : D.Coords)
    (x : B.Local U) (f : B ⟶ D) :
    (c.col x).mat.comp (f.laurent c d).mat = (d.col (x.map f)).mat := by
  rw [← Band.Hom.col_laurent]; rfl

variable (X : Shore R) (q : ℝ) {a b : Caps}
variable (z : (X.X q).Global U)

lemma expand_mat_col (hb : (X.X q).High b) (hz : z.Bound b) (v) :
    ((heart R).map (z.app hb hz) ≫ (X.sea q).expand v hb).mat =
      (((X.sea q).coords.band v).col (z.view v)).mat := by
  rw [← Global.app_atBand hb hz, Coords.col_atBand]; rfl

private lemma embed_mat_col (hb : (X.X q).High b) (hz : z.Bound b) (h : Below b a) (v) :
    (((heart R).map (z.app hb hz) ≫ X.embed q a hb h) ≫ X.unfoldAt q a v).mat =
      (((X.sea q).coords.band v).col (z.view v)).mat := by
  rw [Category.assoc, embed_unfoldAt, expand_mat_col]

private lemma exists_enter (hz : z.Bound a) :
    ∃ e : (heart R).obj U ⟶ X.Γ q a, ∀ v,
      (e ≫ X.unfoldAt q a v).mat = (((X.sea q).coords.band v).col (z.view v)).mat := by
  obtain ⟨b, hb, h⟩ := (X.X q).raise a arch
  exact ⟨_, X.embed_mat_col q z hb (hz.mono h.le)
    (fun p => (h.away (finite_ne_arch p)).ge)⟩

/-- Realize an integral global column as a section. -/
def enter (hz : z.Bound a) : (heart R).obj U ⟶ X.Γ q a :=
  (X.exists_enter q z hz).choose

lemma enter_mat (hz : z.Bound a) (v) :
    (X.enter q z hz ≫ X.unfoldAt q a v).mat =
      (((X.sea q).coords.band v).col (z.view v)).mat :=
  (X.exists_enter q z hz).choose_spec v

lemma ext_unfold_arch {V : L R} {f g : V ⟶ X.Γ q a}
    (e : f ≫ X.unfoldAt q a arch = g ≫ X.unfoldAt q a arch) : f = g := by
  rw [← cancel_mono (X.β q a), β_eq, ← Category.assoc, e, Category.assoc]

lemma enter_eq (hz : z.Bound a) (hb : (X.X q).High b) (hz' : z.Bound b) (h : Below b a) :
    X.enter q z hz = (heart R).map (z.app hb hz') ≫ X.embed q a hb h := by
  apply ext_unfold_arch
  apply MatSystem.hom_ext
  rw [enter_mat, embed_mat_col]

lemma enter_beta_mat (hz : z.Bound a) :
    (X.enter q z hz ≫ X.β q a).mat =
      (X.basis.coords.col ((z.view arch).map (X.port.beta q))).mat := by
  rw [β_eq, ← Category.assoc, MatSystem.mat_comp, enter_mat]
  exact col_mat_map _ _ _ (X.port.beta q)

@[reassoc] lemma enter_residue (hz : z.Bound a)
    (p : Nat.Primes) {k} (l : ℝ) (hk : k ≤ -a (.finite p)) :
    X.enter q z hz ≫ X.residue q a p l hk =
      (heart R).map ((z.view (.finite p)).app ((hz _).mono hk) l) := by
  obtain ⟨b, hb, h⟩ := (X.X q).raise a arch
  rw [X.enter_eq q z hz hb (hz.mono h.le) (fun p => (h.away (finite_ne_arch p)).ge),
    Category.assoc, embed_residue, ← Functor.map_comp, Global.app_read']

lemma enter_sectionMap {Y : Shore R} {r : ℝ} (w : (Y.X r).Global U)
    (hz : z.Bound a) (hw : w.Bound b)
    {f : X ⟶ Y} {m : X.X q ⟶ Y.X r} (hf : f.Pays q a r b)
    (d : f.Dry m) (e : z.map m = w) :
    X.enter q z hz ≫ hf.sectionMap = Y.enter r w hw := by
  subst w
  apply ext_unfold_arch
  rw [Category.assoc, hf.sectionMap_unfoldAt d.rep, ← Category.assoc]
  apply MatSystem.hom_ext
  rw [MatSystem.mat_comp, enter_mat, enter_mat, Global.map_view]
  exact col_mat_map _ _ _ (m.localMap _)

end P4.Shore

open P4.Ribbon P3.Raw

variable {C : Context} {X X' : Ribbon}

namespace P3.Raw.Sheet

/-- The source of the markings in arithmetic depth. -/
abbrev candle (D : Sheet C) : L C.R := (heart C.R).obj D.lamp

variable (D : Sheet C) (hx : X.Valid C)

/-- Unit section. -/
def whiteΓ (q : ℝ) : D.candle ⟶ (hx.shore .unit).Γ q 0 :=
  (hx.shore .unit).enter q _ (D.white_bound hx q)

lemma whiteΓ_eq (q : ℝ) {b} (hb : ((X.prim .unit q).wide C).High b)
    (lo : 0 ≤ b) (hi : Below b 0) :
    D.whiteΓ hx q =
      (heart C.R).map ((D.white X q).app hb ((D.white_bound hx q).mono lo)) ≫
      (hx.shore .unit).embed q 0 hb hi :=
  (hx.shore .unit).enter_eq q _ (D.white_bound hx q) hb _ hi

lemma whiteΓ_mat (q : ℝ) (v) :
    (D.whiteΓ hx q ≫ (hx.shore .unit).unfoldAt q 0 v).mat =
      ((((hx.shore .unit).sea q).coords.band v).col ((D.white X q).view v)).mat :=
  Shore.enter_mat ..

lemma whiteΓ_beta_mat (q : ℝ) :
    (D.whiteΓ hx q ≫ (hx.shore .unit).β q 0).mat =
      ((hx.shore .unit).basis.coords.col
        (((D.white X q).view arch).map ((hx.shore .unit).port.beta q))).mat :=
  Shore.enter_beta_mat ..

@[reassoc]
lemma whiteΓ_residue (q : ℝ) (p : Nat.Primes) (l : ℝ) :
    D.whiteΓ hx q ≫ (hx.shore .unit).residue q 0 p (k := 0) l (by simp) =
      (heart C.R).map (((D.white X q).view (.finite p)).app (D.white_depth hx q _) l) :=
  Shore.enter_residue ..

@[reassoc]
lemma whiteΓ_beta_ferry (hx' : X'.Valid C) (h : X.Via X')
    (e : X.base = D) (e' : X'.base = D) (q r : ℝ) :
    D.whiteΓ hx q ≫ (hx.shore .unit).β q 0 ≫ (hx.ferry hx' h .unit).betti =
      D.whiteΓ hx' r ≫ (hx'.shore .unit).β r 0 := by
  have s : X.Sail X' .unit q r := .inr (Coeff.kTrivial_triv _)
  rw [β_eq, β_eq, Category.assoc,
    (hx.rep_ferry hx' h s).beta, ← Category.assoc, ← Category.assoc, ← Category.assoc]
  congr 1
  apply MatSystem.hom_ext
  rw [MatSystem.mat_comp, whiteΓ_mat, whiteΓ_mat,
    ← D.white_same hx hx' e e' h.star q r, Global.map_view]
  exact col_mat_map _ _ _ ((hx.passage hx' .unit q r).localMap _)

@[reassoc]
lemma whiteΓ_raise (e : X.base = D) {q r : ℝ} (h : q ≤ r) :
    D.whiteΓ hx q ≫ (hx.shore .unit).raise h (.refl _) = D.whiteΓ hx r := by
  rw [← cancel_mono ((hx.shore .unit).β r 0), Category.assoc, raise_β,
    ← D.whiteΓ_beta_ferry hx hx (.refl X) e e q r,
    hx.ferry_refl, id_betti, Category.comp_id]

end P3.Raw.Sheet

namespace P4.Marking

variable {Y : Primary} (B : Marking Y) (D : Sheet C) (hx : X.Valid C)

/-- Betti marking. -/
def inkB : D.candle ⟶ (hx.shore B.E).B :=
  let T := hx.shore (.template B.E.obj)
  T.enter 0 _ (B.globalInk_bound D hx) ≫ T.unfoldAt 0 0 arch

lemma inkB_mat :
    (B.inkB D hx).mat = ((hx.shore B.E).basis.coords.col (B.ink D X)).mat :=
  (hx.shore (.template B.E.obj)).enter_mat 0 _ (B.globalInk_bound D hx) arch

lemma inkB_eq {b} (hb : ((X.betti B.E.obj).wide C).High b) (lo : 0 ≤ b) :
    B.inkB D hx =
      (heart C.R).map ((B.globalInk D X).app hb ((B.globalInk_bound D hx).mono lo)) ≫
        (hx.glass B.E).expand arch hb := by
  apply MatSystem.hom_ext
  rw [inkB_mat]
  exact ((hx.shore (.template B.E.obj)).expand_mat_col 0 _ hb _ arch).symm

@[reassoc]
lemma inkB_ferry (hx' : X'.Valid C) (h : X.Via X')
    (e : X.base = D) (e' : X'.base = D) :
    B.inkB D hx ≫ (hx.ferry hx' h B.E).betti = B.inkB D hx' := by
  apply MatSystem.hom_ext
  rw [MatSystem.mat_comp, inkB_mat, inkB_mat, ← B.ink_same D hx hx' e e' h.star]
  exact col_mat_map _ _ _ (hx.spy hx' B.E)

private lemma ink_coeff_pi (q : ℝ) :
    (B.ink D X).map (hx.coeff B.π).betti =
      ((D.white X q).view arch).map ((hx.shore .unit).port.beta q) := by
  have e : (B.inkAt D X q).map ((hx.shore B.E).port.beta q) = B.ink D X :=
    B.inkAt_betti D hx q
  rw [← e, Band.Local.map_map, Calm.beta_betti (hx.coeff B.π),
    ← Band.Local.map_map, ← B.inkAt_pi D hx q]
  rfl

@[reassoc]
lemma inkB_pi (q : ℝ) :
    B.inkB D hx ≫ (hx.coeff B.π).carry.betti =
      D.whiteΓ hx q ≫ (hx.shore .unit).β q 0 := by
  apply MatSystem.hom_ext
  rw [MatSystem.mat_comp, inkB_mat, Sheet.whiteΓ_beta_mat, ← B.ink_coeff_pi D hx q]
  exact col_mat_map _ _ _ (hx.coeff B.π).betti

end P4.Marking
end BSD

end OAI.NumberTheory.BirchSwinnertonDyer
