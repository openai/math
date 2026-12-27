module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Waltz.Waltz
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.Shows
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.Ballroom
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.JetLaws
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Psi
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.PsiAccess
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Chorus

/-!
# A pair of beads on disjoint supports

On matrices: movement for two beads, characterized by the jet
columns, satisfies an exact real Betti-row formula. Also the
corresponding identity for polarized movement.
We use the hard precision calculation `Chorus`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open _root_.CategoryTheory CategoryTheory Log

namespace Tiles

variable {R S : Type*} [Ring R] [Ring S]
variable {X X' X'' Y Y' Y'' : Raw R}
variable {A B P : Subring R}

/-- Matrix tile. -/
def tile (f : X ⟶ X') (g : Y ⟶ Y') :=
  mkron f.matrix g.matrix

lemma compose (c : Cross A B P) {f : X ⟶ X'} {g : Y ⟶ Y'} {f' : X' ⟶ X''} {g' : Y' ⟶ Y''}
    (a : f.over A) (b : g'.over B) :
    tile f' g' * tile f g = tile (f ≫ f') (g ≫ g') :=
  c.mul _ _ _ _ a b

lemma push (φ : R →+* S) (f : X ⟶ X') (g : Y ⟶ Y') :
    (tile f g).map φ = tile ((Raw.baseChange φ).map f) ((Raw.baseChange φ).map g) :=
  Matrix.ext fun _ _ => map_mul φ _ _

abbrev left (g : Y ⟶ Y') :
    (X ⟶ X') →+ Matrix (X'.shape * Y'.shape : Log.Shape) (X.shape * Y.shape : Log.Shape) R :=
  AddMonoidHom.mk' (fun f => tile f g) (fun _ _ => Matrix.ext fun _ _ => add_mul ..)

abbrev right (f : X ⟶ X') :
    (Y ⟶ Y') →+ Matrix (X'.shape * Y'.shape : Log.Shape) (X.shape * Y.shape : Log.Shape) R :=
  AddMonoidHom.mk' (fun g => tile f g) (fun _ _ => Matrix.ext fun _ _ => mul_add ..)

variable {K : Type*} [Field K] [Algebra K R]

lemma smul_l (r : K) (f : X ⟶ X') (g : Y ⟶ Y') :
    tile (r • f) g = r • tile f g :=
  Matrix.ext fun _ _ => smul_mul_assoc _ _ _

lemma smul_r (r : K) (f : X ⟶ X') (g : Y ⟶ Y') :
    tile f (r • g) = r • tile f g :=
  Matrix.ext fun _ _ => mul_smul_comm _ _ _

variable {ι : Type*} [Fintype ι] {m : Type*}

lemma sum_l (f : ι → (X ⟶ X')) (g : Y ⟶ Y') :
    tile (∑ i, f i) g = ∑ i, tile (f i) g :=
  map_sum (left g) _ _

lemma sum_r (f : X ⟶ X') (g : ι → (Y ⟶ Y')) :
    tile f (∑ i, g i) = ∑ i, tile f (g i) :=
  map_sum (right f) _ _

/-- To compare after composing with the target projector, test rows. -/
lemma test_rows (c : Cross A B P) (a : X.over A)
    {r : ι → (Y ⟶ Y')} {s : ι → (Y' ⟶ Y)}
    (span : ∑ i, r i ≫ s i = 𝟙 _) (b : ∀ i, (s i).over B)
    {f g : Matrix (X.shape * Y.shape : Log.Shape) m R}
    (h : ∀ i, tile (𝟙 X) (r i) * f = tile (𝟙 X) (r i) * g) :
    tile (𝟙 X) (𝟙 Y) * f = tile (𝟙 X) (𝟙 Y) * g := by
  rw [← span, sum_r, Matrix.sum_mul, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Category.id_comp (𝟙 X), ← compose c a.id (b i), Matrix.mul_assoc, Matrix.mul_assoc, h]

/-- Likewise, test columns. -/
lemma test_cols (c : Cross A B P) (b : Y.over B)
    {r : ι → (X ⟶ X')} {s : ι → (X' ⟶ X)}
    (span : ∑ i, r i ≫ s i = 𝟙 _) (a : ∀ i, (r i).over A)
    {f g : Matrix m (X.shape * Y.shape : Log.Shape) R}
    (h : ∀ i, f * tile (s i) (𝟙 Y) = g * tile (s i) (𝟙 Y)) :
    f * tile (𝟙 X) (𝟙 Y) = g * tile (𝟙 X) (𝟙 Y) := by
  rw [← span, sum_l, Matrix.mul_sum, Matrix.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Category.id_comp (𝟙 Y), ← compose c (a i) b.id, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h]

end Tiles

open Tiles

/-- A bead, with unrestricted thickness. -/
structure Bell (C : Context) where
  b : Bead C
  n : ℕ

variable {C : Context}

namespace Bell
variable (x : Bell C)

abbrev S := x.b.S x.n
abbrev D (V : Primary) := x.b.D V x.n
abbrev jet (p : Nat.Primes) (V : Primary) :
    Columns ℚ_[p] (V.dR p) (x.S.finite p) ((x.D V).finite p) :=
  x.b.jetD V p x.n

abbrev sr := 𝟙 x.S.rational
abbrev sf (p) := 𝟙 (x.S.finite p)
abbrev sa := 𝟙 x.S.real
abbrev arng := C.R.paletteReal.live x.b.support
abbrev frng (p) := (C.R.paletteFPlus p).live x.b.support

abbrev qrng := C.R.paletteAQ.live x.b.support

lemma rat {X Y : Raw C.R.A} {f : X ⟶ Y} (h : f.over (C.R.palette.live x.b.support)) :
    f.rational.over x.qrng :=
  fun _ _ => C.R.aAQ_mem_aqSupport.mpr (h ..)

lemma fin {X Y : Raw C.R.W.AQ} {f : X ⟶ Y} (h : f.over x.qrng) (p) :
    (f.toFinite p).over (x.frng p) :=
  fun _ _ => C.R.le_paletteFPlus_live p _ ((C.R.af_mem_paletteF p _).mpr (h ..))

lemma arch {X Y : Raw C.R.W.AQ} {f : X ⟶ Y} (h : f.over x.qrng) :
    f.toReal.over x.arng :=
  fun _ _ => C.R.mem_aqSupport.mp (h ..)

lemma objQ {X : Raw C.R.A} (h : X.over (C.R.palette.live x.b.support)) :
    X.rational.over x.qrng :=
  fun i j => C.R.aAQ_mem_aqSupport.mpr (h i j)

lemma objF {X : Raw C.R.A} (h : X.over (C.R.palette.live x.b.support)) (p) :
    (X.finite p).over (x.frng p) :=
  fun i j => C.R.le_paletteFPlus_live p _ ((C.R.af_mem_paletteF p _).mpr (x.objQ h i j))

lemma objA {X : Raw C.R.A} (h : X.over (C.R.palette.live x.b.support)) :
    X.real.over x.arng :=
  fun i j => C.R.mem_aqSupport.mp (x.objQ h i j)

lemma fS (p) : (x.S.finite p).over (x.frng p) := x.objF (x.b.S_over x.n) p

lemma aS : x.S.real.over x.arng := x.objA (x.b.S_over x.n)

variable (V : Primary)

lemma fD (p) : ((x.D V).finite p).over (x.frng p) := x.objF (x.b.D_over V x.n) p

lemma aD : (x.D V).real.over x.arng := x.objA (x.b.D_over V x.n)

lemma jet_over (p) : (x.jet p V).Over (x.frng p) := x.b.jetD_over V p x.n

abbrev row (i : V.obj.ι) : (x.D V).real ⟶ x.S.real := x.b.psi V i x.n

abbrev col (i : V.obj.ι) : x.S.real ⟶ (x.D V).real := x.b.psiInv V i x.n

lemma row_over (i : V.obj.ι) : (x.row V i).over x.arng := x.b.over_psi V i x.n

lemma col_over (i : V.obj.ι) : (x.col V i).over x.arng := x.b.over_psiInv V i x.n

lemma span : ∑ i, x.row V i ≫ x.col V i = 𝟙 _ := x.b.sum_psi_psiInv V x.n

lemma col_row (i j) :
    x.col V i ≫ x.row V j = if i = j then (𝟙 _) else 0 :=
  x.b.psiInv_psi ..

end Bell

structure Twin (C : Context) where
  x : Bell C
  y : Bell C
  apart : Disjoint x.b.support y.b.support

namespace Twin
variable (t : Twin C)

private lemma union {R : Type*} [Ring R] (M : Support ℝ R) :
    Cross (M t.x.b.support) (M t.y.b.support) (M (t.x.b.support ∪ t.y.b.support)) :=
  ⟨M.mono Set.subset_union_left, M.mono Set.subset_union_right, M.commute t.apart⟩

lemma cf (p) : Cross (t.x.frng p) (t.y.frng p)
    ((C.R.paletteFPlus p).live (t.x.b.support ∪ t.y.b.support)) :=
  t.union _

lemma ca : Cross t.x.arng t.y.arng
    (C.R.paletteReal.live (t.x.b.support ∪ t.y.b.support)) :=
  t.union _

abbrev Mat (V) :=
  Matrix (t.x.S.shape * (t.y.D V).shape : Log.Shape)
    ((t.x.D V).shape * t.y.S.shape : Log.Shape) C.R.W.AQ

/-- Rational movement test. -/
structure Fits (V : Primary) (T : t.Mat V) : Prop where
  tgt : tile t.x.sr (𝟙 (t.y.D V).rational) * T = T
  src : T * tile (𝟙 (t.x.D V).rational) t.y.sr = T
  row (p u) : tile (t.x.sf p) ((t.y.jet p V).row u) * T.map (C.R.af p) =
    tile ((t.x.jet p V).row u) (t.y.sf p)

namespace Fits
variable {t} {V : Primary} {T T' : t.Mat V}


lemma tgt_f (h : t.Fits V T) (p) :
    tile (t.x.sf p) (𝟙 ((t.y.D V).finite p)) * T.map (C.R.af p) = T.map (C.R.af p) := by
  have e := congrArg (fun f => f.map (C.R.af p)) h.tgt
  rw [Matrix.map_mul, push] at e
  exact e

lemma tgt_a (h : t.Fits V T) :
    tile t.x.sa (𝟙 (t.y.D V).real) * T.map C.R.W.archAQ = T.map C.R.W.archAQ := by
  have e := congrArg (fun f => f.map C.R.W.archAQ) h.tgt
  rw [Matrix.map_mul, push] at e
  exact e

lemma src_f (h : t.Fits V T) (p) :
    T.map (C.R.af p) * tile (𝟙 ((t.x.D V).finite p)) (t.y.sf p) = T.map (C.R.af p) := by
  have e := congrArg (fun f => f.map (C.R.af p)) h.src
  rw [Matrix.map_mul, push] at e
  exact e

lemma src_a (h : t.Fits V T) :
    T.map C.R.W.archAQ * tile (𝟙 (t.x.D V).real) t.y.sa = T.map C.R.W.archAQ := by
  have e := congrArg (fun f => f.map C.R.W.archAQ) h.src
  rw [Matrix.map_mul, push] at e
  exact e

lemma unique (h : t.Fits V T) (k : t.Fits V T') : T = T' := by
  obtain ⟨p⟩ := (show Nonempty Nat.Primes from ⟨⟨2,Nat.prime_two⟩⟩)
  suffices T.map (C.R.af p) = T'.map (C.R.af p) from Matrix.ext fun i j =>
    C.R.af_injective p (congrArg (fun f => f i j) this)
  rw [← h.tgt_f p, ← k.tgt_f p]
  obtain ⟨_,_,b,span⟩ := (t.y.jet p V).span
  exact test_rows (t.cf p) (t.x.fS p) span (fun _ => (t.y.jet_over V p).col _)
    (fun i => (h.row p (b.coord i)).trans (k.row p _).symm)

lemma col (h : t.Fits V T) (p u) :
    T.map (C.R.af p) * tile ((t.x.jet p V).col u) (t.y.sf p) =
      tile (t.x.sf p) ((t.y.jet p V).col u) := by
  let g := tile (t.x.sf p) ((t.y.jet p V).col u)
  have kg : tile (t.x.sf p) (𝟙 ((t.y.D V).finite p)) * g = g := by
    unfold g
    rw [compose (t.cf p) (t.x.fS p).id (t.y.fD V p).id]
    simp only [Bell.sf, Category.comp_id]
  rw [← h.tgt_f p, Matrix.mul_assoc]
  refine Eq.trans ?_ kg
  obtain ⟨_,_,_,span⟩ := (t.y.jet p V).span
  refine test_rows (t.cf p) (t.x.fS p) span (fun _ => (t.y.jet_over V p).col _) (fun i => ?_)
  unfold g
  rw [← Matrix.mul_assoc, h.row, compose (t.cf p) ((t.x.jet_over V p).col _) (t.y.fS p).id,
    compose (t.cf p) (t.x.fS p).id ((t.y.jet_over V p).row _), Columns.col_row,
    Columns.col_row, smul_l, smul_r]
  simp only [Bell.sf, Category.id_comp]

end Fits
end Twin

namespace WX.Waltz
variable {W : WX C} (w : W.Waltz) (i : W.α) {V : Primary}

abbrev twin : Twin C :=
  ⟨⟨w.a.bead i, w.a.n⟩, ⟨w.b.bead i, w.b.n⟩, w.disjoint i⟩

lemma fits (j : w.Ticket V) : (w.twin i).Fits V (w.moveMatrix j i) where
  tgt := ((w.moveVP j).raw i).left_matrix
  src := ((w.moveVP j).raw i).right_matrix
  row := w.square j i

end WX.Waltz

namespace Twin
variable (t : Twin C)

private lemma ballroom (Q : Twin C → Prop)
    (h : ∀ {W : WX C} (w : W.Waltz) (i : W.α), Q (w.twin i)) : Q t :=
  h ((⟨t.x.b,t.y.b,t.apart⟩ : Bead.Ballroom C).waltz t.x.n t.y.n) ()

variable (V : Primary)

theorem exists_fit : ∃! T, t.Fits V T := by
  refine t.ballroom (fun t => ∃! T, t.Fits V T) (fun w i => ?_)
  obtain ⟨j⟩ := w.ticket V
  exact ⟨_, w.fits i j, fun _ h => h.unique (w.fits i j)⟩

def move : t.Mat V := (t.exists_fit V).exists.choose

lemma fits : t.Fits V (t.move V) := (t.exists_fit V).exists.choose_spec

abbrev hop := (t.move V).map C.R.W.archAQ

abbrev pitchL (k) := tile (t.x.row V k) t.y.sa
abbrev pitchR (k) := tile t.x.sa (t.y.row V k)
abbrev pitchJ (Y : Primary) (k) := tile (𝟙 (t.x.D V).real) (t.y.row Y k)
abbrev response (k) := tile (t.x.col V k) t.y.sa

abbrev gong := t.pitchR .sign () * t.hop .sign * t.response .sign ()

end Twin

namespace WX
variable {W : WX C} (i : W.α)

section
variable {X Y Z : W.vpG (Glass.rat C.R)}

private abbrev mat : W.RayHom X Y →+
    Matrix (Y.raw i).shape (X.raw i).shape (End C.R.W.arch) :=
  AddMonoidHom.mk' (fun f => (f.raw i).matrix) (fun _ _ => rfl)

private lemma mat_comp (f : W.RayHom X Y) (g : W.RayHom Y Z) :
    mat i (f ≫ g) = mat i g * mat i f := rfl

end

namespace Waltz
variable (w : W.Waltz) (i : W.α) {V : Primary}

lemma twin_move (j : w.Ticket V) : (w.twin i).move V = w.moveMatrix j i :=
  ((w.twin i).fits V).unique (w.fits i j)

private lemma m_hop (j : w.Ticket V) :
    mat i (w.hop j) = (w.twin i).hop V := by
  rw [Twin.hop, w.twin_move i j]
  rfl

private lemma m_songL (k) : mat i (w.songL V k) = (w.twin i).pitchL V k := by
  rw [Twin.pitchL, Bell.row, Bead.psi_access]
  exact w.apart.tensorReal_matrix (w.a.song V k) (𝟙 _) i

private lemma m_songR (k) : mat i (w.songR V k) = (w.twin i).pitchR V k := by
  rw [Twin.pitchR, Bell.row, Bead.psi_access]
  exact w.apart.tensorReal_matrix (𝟙 _) (w.b.song V k) i

private lemma m_songJ (Y k) : mat i (w.songJ V Y k) = (w.twin i).pitchJ V Y k := by
  rw [Twin.pitchJ, Bell.row, Bead.psi_access]
  exact w.apart.tensorReal_matrix (𝟙 _) (w.b.song Y k) i

private lemma m_lyricL (k) : mat i (w.lyricL V k) = (w.twin i).response V k := by
  rw [Twin.response, Bell.col, Bead.psiInv_access]
  exact w.apart.tensorReal_matrix (w.a.lyric V k) (𝟙 _) i

private lemma m_chime (j : w.Ticket .sign) :
    mat i (w.chime j) = (w.twin i).gong := by
  rw [chime, mat_comp, mat_comp, m_songR, m_hop, m_lyricL]

variable (Y Z : Primary) (j : w.Ticket V) (f : V.obj.tensor Y.obj ⟶ Z.obj)

abbrev polarHop := (w.wpMatrix V Y Z j f i).map C.R.W.archAQ

private lemma m_polarHop : mat i (w.hopWP Y Z j f) = w.polarHop i Y Z j f := rfl

lemma polarHop_tgt :
    tile (w.twin i).x.sa (𝟙 ((w.twin i).y.D Z).real) * w.polarHop i Y Z j f =
      w.polarHop i Y Z j f := by
  have h : tile (w.twin i).x.sr (𝟙 ((w.twin i).y.D Z).rational) * w.wpMatrix V Y Z j f i =
      w.wpMatrix V Y Z j f i :=
    ((w.wpVP V Y Z j f).raw i).left_matrix
  have e := congrArg (fun T => T.map C.R.W.archAQ) h
  rw [Matrix.map_mul, push] at e
  exact e

lemma pitch_polarHop (k) :
    (w.twin i).pitchR Z k * w.polarHop i Y Z j f =
      ∑ m : V.obj.ι × Y.obj.ι, f.matrix k m •
        ((w.twin i).pitchR V m.1 * (w.twin i).hop V * (w.twin i).pitchJ V Y m.2) := by
  have h := congrArg (mat i) (w.hopWP_song Y Z j f k)
  simp only [mat_comp, m_songR, m_polarHop, map_sum, map_zsmul, m_hop, m_songJ] at h
  exact h

end WX.Waltz

namespace Twin

variable (t : Twin C) (V : Primary)

abbrev overtone (k : V.obj.ι) :=
  ∑ m, V.obj.conj k m • t.pitchL V m

open WX in
theorem pitch_hop (k) :
    let a := t.pitchR V k * t.hop V
    a + a = t.pitchL V k + t.overtone V k + t.gong * (t.pitchL V k - t.overtone V k) := by
  induction t using ballroom with
  | _ w i =>
    obtain ⟨j⟩ := w.ticket V
    obtain ⟨u,e⟩ := j.also .sign
    have h := congrArg (mat i) (w.hop_song j u e k)
    have o : mat i (∑ m, V.obj.conj k m • w.songL V m) = (w.twin i).overtone V k := by
      simp only [map_sum, map_zsmul, Waltz.m_songL]
    rw [map_add, map_add, map_add, mat_comp, mat_comp, map_sub, o,
      Waltz.m_songL, Waltz.m_songR, Waltz.m_hop, Waltz.m_chime] at h
    exact h

theorem hop_unit (k) : t.pitchR .unit k * t.hop .unit = t.pitchL .unit k := by
  let : Unique Primary.unit.obj.ι := inferInstanceAs (Unique Unit)
  have o : t.overtone .unit k = t.pitchL .unit k := by
    cases k
    rw [overtone, Fintype.sum_unique]
    exact one_zsmul _
  have h := t.pitch_hop .unit k
  rw [o] at h
  dsimp only at h
  rw [sub_self, Matrix.mul_zero, add_zero, ← two_smul ℝ, ← two_smul ℝ] at h
  exact smul_right_injective _ (by norm_num : (2 : ℝ) ≠ 0) h

/-- Column transfer test after evaluating the pitch identity. -/
lemma tune (a : t.x.S.real ⟶ (t.x.D V).real) (b : t.y.S.real ⟶ (t.y.D V).real)
    (ha : a.over t.x.arng)
    (h : ∀ k, let v := a ≫ t.x.row V k
              let u := ∑ m, V.obj.conj k m • (a ≫ t.x.row V m)
              let z := tile t.x.sa (b ≫ t.y.row V k)
              tile v t.y.sa + tile u t.y.sa + t.gong * (tile v t.y.sa - tile u t.y.sa) = z + z) :
    t.hop V * tile a t.y.sa = tile t.x.sa b := by
  rw [hop, ← (t.fits V).tgt_a, Matrix.mul_assoc]
  refine Eq.trans (test_rows t.ca t.x.aS (t.y.span V) (t.y.col_over V) ?_)
    ((compose (g := b) t.ca t.x.aS.id (t.y.aD V).id).trans ?_)
  · intro k
    rw [compose t.ca t.x.aS.id (t.y.row_over V k), show t.x.sa ≫ t.x.sa = _ from Category.id_comp _,
      ← Matrix.mul_assoc]
    apply smul_right_injective _ (by norm_num : (2 : ℝ) ≠ 0)
    dsimp only
    rw [two_smul, ← Matrix.add_mul, two_smul]
    rw [t.pitch_hop V k, Matrix.add_mul, Matrix.add_mul, Matrix.mul_assoc t.gong,
      Matrix.sub_mul]
    have l (i) : t.pitchL V i * tile a t.y.sa = tile (a ≫ t.x.row V i) t.y.sa := by
      rw [pitchL, compose t.ca ha t.y.aS.id, Category.id_comp]
    have r : t.overtone V k * tile a t.y.sa =
        tile (∑ m, V.obj.conj k m • (a ≫ t.x.row V m)) t.y.sa := by
      rw [overtone, Matrix.sum_mul, sum_l]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Matrix.smul_mul, l]
      exact (map_zsmul (left t.y.sa) (V.obj.conj k m) (a ≫ t.x.row V m)).symm
    rw [r,l]
    exact h k
  · rw [Category.id_comp, Category.comp_id]

end Twin

namespace Bell
variable (x : Bell C) (V : Primary) (z : V.obj.ι → ℤ)

/-- Integer column. All thicknesses. -/
def chord : x.S.real ⟶ (x.D V).real :=
  ∑ i, z i • x.col V i

lemma chord_over : (x.chord V z).over x.arng := by
  intro k l
  let m := AddMonoidHom.mk' (fun f : x.S.real ⟶ (x.D V).real => f.matrix k l) (fun _ _ => rfl)
  change m (∑ i, z i • x.col V i) ∈ _
  simp only [map_sum, map_zsmul]
  exact x.arng.sum_mem fun i _ => x.arng.zsmul_mem (x.col_over V i k l) (z i)

lemma chord_row (k) :
    x.chord V z ≫ x.row V k = z k • x.sa := by
  simp [chord, Preadditive.sum_comp, col_row, sa]

end Bell

open scoped _root_.Matrix in
theorem Twin.hop_chord (t : Twin C) (V : Primary)
    (z : V.obj.ι → ℤ) (h : V.obj.conj *ᵥ z = z) :
    t.hop V * tile (t.x.chord V z) t.y.sa = tile t.x.sa (t.y.chord V z) := by
  refine t.tune V _ _ (t.x.chord_over V z) (fun k => ?_)
  have e : ∑ m, V.obj.conj k m * z m = z k := congrFun h k
  simp only [Bell.chord_row, ← mul_smul, ← Finset.sum_smul, e]
  have m : tile (z k • t.x.sa) t.y.sa = tile t.x.sa (z k • t.y.sa) :=
    (map_zsmul (left t.y.sa) (z k) t.x.sa).trans (map_zsmul (right t.x.sa) (z k) t.y.sa).symm
  rw [m, sub_self, Matrix.mul_zero, add_zero]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
