module

public import OAI.NumberTheory.BSD.RADCOM.C05.FrameBridge.Grade
import OAI.NumberTheory.BSD.RADCOM.C05.Geom.Central
import OAI.NumberTheory.BSD.RADCOM.C05.Energy.Side

/-!
# Arena room for a grading
-/

noncomputable section
open OAI.NumberTheory.BSD.RADCOM OAI.NumberTheory.HeckeWeil.AR Energy OAI.NumberTheory.ShaFiniteness Frames
open scoped RealInnerProductSpace

universe u

namespace OAI.NumberTheory.BSD.RADCOM.FrameBridge.Grade

public theorem polar {M : Type*} [RankLat M] (x y : F M) :
    dist x y ^ 2 = size x ^ 2 + size y ^ 2 - 2 * pair x y := by
  rw [pair]
  ring

private theorem sector {M : Type*} [RankLat M] (a b x : F M) :
    let D := pair a a + pair b b + 2 * pair a b + pair x x - 2 * (pair a x + pair b x)
    0 ≤ D ∧ ∀ y, pair a y + pair b y ≤ pair x y + √D * size y := by
  intro D
  have h : dist (cadd a b) x ^ 2 ≤ D := by
    unfold D
    simp only [polar, pair_self, size_sq_cadd]
    linarith [pair_cadd a b x]
  refine ⟨(sq_nonneg _).trans h, fun y ↦ (pair_cadd a b y).trans ?_⟩
  rw [← sub_le_iff_le_add']
  exact (abs_le.mp (abs_pair_sub_left ..)).2.trans
    (mul_le_mul_of_nonneg_right (Real.le_sqrt_of_sq_le h) (size_nonneg _))

public section

variable {A : Data.{u}} (G : Grade A)

abbrev Z := Weighted.Space G.c.mass
abbrev pack := Weighted.pack G.c.mass
abbrev read := Weighted.read G.c.mass

theorem positive (i) : 0 < G.c.mass i := G.usable.strict.mass_pos i

theorem nonneg (i) : 0 ≤ G.c.mass i := (G.positive i).le

theorem read_pack (s) : G.read (G.pack s) = s := Weighted.read_pack G.positive _

theorem inner_read_pack (z : G.Z) (s) :
    ⟪z, G.pack s⟫ = ∑ i, G.c.mass i * (G.read z i * s i) := by
  rw [← Weighted.inner_pack G.nonneg, Weighted.pack_read]

/-- Projection of flags to center. -/
def proj (x : F G.L) : G.Z :=
  G.pack (fun i ↦ len (WProd.get x i) / G.c.mass i)

@[expose] def embed (z : G.Z) : F G.L := G.c.center (G.read z)

theorem embed_pack (s) : G.embed (G.pack s) = G.c.center s := by
  rw [embed, G.read_pack]

theorem proj_embed (z) : G.proj (G.embed z) = z := by
  refine Eq.trans ?_ (Weighted.pack_read _ z)
  refine congrArg G.pack (funext fun i ↦ ?_)
  rw [embed, WProd.get_central, len_anchor]
  rw [rate_F]
  rw [G.c.total_layer, mul_div_cancel_left₀ _ (G.positive i).ne']

theorem pair_embed (z x) : pair (G.embed z) x = ⟪z, G.proj x⟫ := by
  rw [pair_comm, embed, G.c.pair_center, proj, G.inner_read_pack]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_left_comm, mul_div_cancel₀ _ (G.positive i).ne']

theorem size_embed_sq (z) : size (G.embed z) ^ 2 = ‖z‖ ^ 2 := by
  rw [← pair_self, G.pair_embed, G.proj_embed, real_inner_self_eq_norm_sq]

/-- Central vector degree. -/
def g : Form A.v →ₗ[ℝ] G.Z where
  toFun X := G.pack (fun i ↦ X.dot (A.d.means G.c i))
  map_add' X Y := by rw [← map_add]; congr 1; ext; simp
  map_smul' t X := by simp only [RingHom.id_apply, ← map_smul]; congr 1; ext; simp

theorem g_apply (X) : G.g X = G.pack (fun i ↦ X.dot (A.d.means G.c i)) := by rfl

theorem gram (i j z u) :
    ⟪G.g (A.test i z), G.g (A.test j u)⟫ = A.gram G.c i j z u :=
  by rw [G.g_apply, G.g_apply, Weighted.inner_pack G.nonneg]; rfl

theorem center (i z) : G.embed (G.g (A.test i z)) = A.center G.c i z :=
  by rw [G.g_apply, G.embed_pack]; rfl

theorem adm_zero : G.d.Adm 0 := G.good.toEBase.adm_zero

variable [Transport.{u}]

theorem adm_translate {x} (hx : G.d.Adm x) (z) :
    G.d.Adm (WProd.translate (G.read z) x) :=
  ((Transport.rules G.valid.good).translate G.usable _ hx).1

theorem adm_embed (z) : G.d.Adm (G.embed z) := by
  have := G.adm_translate G.adm_zero z
  rw [WProd.translate_zero] at this
  exact this

theorem dot_translate {x} (hx : G.d.Adm x) (z) (X : Form A.v) :
    X.dot (G.d.fd (WProd.translate (G.read z) x)) =
      X.dot (G.d.fd x) + ⟪G.g X, z⟫ := by
  unfold d
  rw [((Transport.rules G.valid.good).translate G.usable _ hx).2,
    map_add, map_sum, real_inner_comm, G.g_apply, G.inner_read_pack]
  simp only [map_smul, smul_eq_mul, mul_assoc]

theorem dot_embed (z) (X : Form A.v) :
    X.dot (G.d.fd (G.embed z)) = ⟪G.g X, z⟫ := by
  have h := G.dot_translate G.adm_zero z X
  rw [WProd.translate_zero, G.good.toEBase.fd_zero, map_zero, zero_add] at h
  exact h

/-- Central support equality gives residual formula. -/
theorem pair_opt_embed {X : Form A.v} (hX : 0 ≤ X) (z) :
    pair (G.d.test X).opt (G.embed z) = ⟪G.g X, z⟫ := by
  have h (w) : ⟪G.g X, w⟫ ≤ ⟪w, G.proj (G.d.test X).opt⟫ := by
    have ha := G.adm_embed w
    rw [← G.dot_embed, ← ha.fd_test, ← G.pair_embed, pair_comm]
    exact (G.good.toEGrowth.test hX).support (ha.test X)
  rw [pair_comm, G.pair_embed]
  exact le_antisymm (by simpa using h (-z)) (h z)

theorem residual_sq (i z) :
    A.residual G.c i z ^ 2 = A.centeredEnergy G.c i z := by
  rw [Data.residual, Data.centeredEnergy, ← G.center, ← G.gram]
  change dist (G.d.test _).opt _ ^ 2 = 2 * (G.d.test _).s - _
  rw [polar, G.size_embed_sq, G.pair_opt_embed (A.test_nonneg i z),
    real_inner_self_eq_norm_sq, (G.good.toEGrowth.test (A.test_nonneg i z)).size_sq_opt]
  ring

abbrev Flags := {x // G.d.Adm x}

/-- The arena room at this grading. -/
@[expose] def room : Room where
  F := G.Flags
  zero := ⟨⟨0, G.adm_zero⟩⟩
  Z := G.Z
  dot a b := pair a.val b.val
  scale t a := ⟨dil t a.val, by exact G.good.toEBase.adm_dil a.property t⟩
  proj a := G.proj a.val
  embed z := ⟨G.embed z, G.adm_embed z⟩
  shift z a := ⟨WProd.translate (G.read z) a.val, G.adm_translate a.property z⟩
  dot_self a := pair_self a.val
  dot_symm a b := pair_comm ..
  dist_sq a b := by rw [pair_self, pair_self]; exact polar ..
  cs4 a b c d := by
    refine le_trans ?_ (four_point a.val b.val c.val d.val)
    exact le_of_eq (by ring)
  sector a b x := by exact ⟨(sector ..).1, fun y ↦ (sector ..).2 _⟩
  dot_scale ht a b := pair_dil_left ht a.val b.val
  proj_embed z := G.proj_embed z
  dot_embed z a := G.pair_embed z a.val
  dot_shift z a b := by
    rw [pair_comm, WProd.pair_translate, ← G.pair_embed,
      pair_comm (G.embed z), pair_comm b.val a.val]
    rfl

theorem norm_room (a : G.room.F) : ‖a‖ = size a.1 := rfl

@[expose] def degree (a : G.room.F) : Form A.v →ₗ[ℝ] ℝ := Form.dot.flip (G.d.fd a.1)

theorem degree_apply (a X) : G.degree a X = X.dot (G.d.fd a.1) := rfl

theorem degree_scale {t : ℝ} (ht : 0 ≤ t) (a X) :
    G.degree (G.room.scale t a) X = t * G.degree a X := by
  change X.dot (G.d.fd (dil t a.1)) = _
  rw [G.good.toEBase.fd_dil ht, map_smul]
  rfl

theorem degree_shift (z a X) :
    G.degree (G.room.shift z a) X = G.degree a X + ⟪G.g X, z⟫ :=
  G.dot_translate a.2 z X

@[expose] def play (u : A.lane.U) : G.room.F :=
  ⟨G.p u, ((Transport.rules G.valid.good).grade G.usable (G.valid.adm_p u)).1⟩

theorem norm_play (u) : ‖G.play u‖ = ‖u‖ :=
  (G.c.size_gradeF _).trans (G.valid.size_p u)

theorem dist_play (u v) : dist (G.play u) (G.play v) ≤ dist u v :=
  le_trans (G.c.dist_gradeF_le _ _) (G.valid.dist_p u v).le

theorem le_degree_play (u i z) :
    ⟪A.lane.slope z, u⟫ ≤ G.degree (G.play u) (A.test i z) :=
  (G.valid.le_fd_p i z u).trans <|
    Form.monotone_dot (A.test_nonneg i z)
      ((Transport.rules G.valid.good).grade G.usable (G.valid.adm_p u)).2

variable (H : Grade A) (r : G.c.Refine H.c)

@[expose] def tr (r : G.c.Refine H.c) (a : G.room.F) : H.room.F :=
  ⟨r.trF a.1, ((Transport.rules G.valid.good).tr G.usable H.usable r a.2).1⟩

def inc (r : G.c.Refine H.c) : G.Z →ₗ[ℝ] H.Z where
  toFun z := H.pack (G.read z ∘ r.parent)
  map_add' x y := by
    change H.pack _ = H.pack _ + H.pack _
    rw [← map_add, map_add G.read]
    rfl
  map_smul' t x := by
    change H.pack _ = t • H.pack _
    rw [← map_smul, map_smul G.read]
    rfl

theorem tr_embed (z) :
    G.tr H r (G.room.embed z) = H.room.embed (G.inc H r z) := by
  refine Subtype.ext ?_
  change r.trF (G.c.center (G.read z)) = H.embed (H.pack _)
  rw [r.trF_center, H.embed_pack]

theorem tr_play (u) : G.tr H r (G.play u) = H.play u :=
  Subtype.ext (r.trF_gradeF _)

theorem degree_tr {X} (hX : 0 ≤ X) (a) :
    G.degree a X ≤ H.degree (G.tr H r a) X :=
  Form.monotone_dot hX ((Transport.rules G.valid.good).tr G.usable H.usable r a.2).2

theorem norm_tr (a) : ‖G.tr H r a‖ = ‖a‖ := by
  change size (r.trF a.1) = size a.1
  exact (sq_eq_sq₀ (size_nonneg _) (size_nonneg _)).mp
    ((r.grade_tr.size_pushF_sq _).trans (one_mul _))

theorem dot_tr (a b) : G.room.dot a b ≤ H.room.dot (G.tr H r a) (G.tr H r b) :=
  (one_mul _).symm.trans_le (r.grade_tr.le_pair_pushF a.1 b.1)

private def triple (a b c : G.room.F) : Fin 3 → F G.L :=
  ![a.1, b.1, c.1]

private theorem valid_triple (a b c) (i) : G.d.Adm (G.triple a b c i) := by
  fin_cases i
  · exact a.2
  · exact b.2
  · exact c.2

private def objective (X : Form A.v) (a b c : G.room.F) : Deg G.L ℝ :=
  G.d.side (G.triple a b c) (X, 1)

private theorem fin {X} (hX : 0 ≤ X) (a b c) :
    (G.objective X a b c).EFin :=
  G.good.toEGrowth.side _ ⟨hX, zero_le_one⟩

open scoped Classical in
def best (X : Form A.v) (a b c : G.room.F) : G.room.F :=
  if h : G.d.Adm (G.objective X a b c).opt then ⟨_, h⟩ else 0

private theorem fd_objective (X a b c y) :
    (G.objective X a b c).fd (y : G.room.F).1 =
      G.degree y X + G.room.dot a y + G.room.dot b y + G.room.dot c y := by
  rw [objective, y.2.fd_side, Fin.sum_univ_three]
  simp only [Pi.one_apply, mul_one, add_assoc]
  rfl

variable [Attainment.{u}]

private theorem attainable {X} (hX : 0 ≤ X) (a b c) :
    G.d.Adm (G.objective X a b c).opt ∧
      (G.objective X a b c).IsOpt (G.objective X a b c).opt :=
  Attainment.side G.good (a := (X, 1)) ⟨hX, zero_le_one⟩ (G.valid_triple a b c)

private theorem best_val {X} (hX : 0 ≤ X) (a b c) :
    (G.best X a b c).1 = (G.objective X a b c).opt := by
  rw [best, dite_eq_left (G.attainable hX a b c).1]

theorem score_best {X} (hX : 0 ≤ X) (a b c) :
    let y := G.best X a b c
    G.degree y X + G.room.dot a y + G.room.dot b y + G.room.dot c y = ‖y‖ ^ 2 := by
  dsimp only
  rw [← G.fd_objective, G.norm_room, G.best_val hX]
  have h := (G.attainable hX a b c).2.obj_eq
  unfold Deg.obj at h
  linarith only [h, (G.fin hX a b c).size_sq_opt]

theorem support {X} (hX : 0 ≤ X) (a b c y) :
    G.degree y X + G.room.dot a y + G.room.dot b y + G.room.dot c y ≤
      G.room.dot (G.best X a b c) y := by
  rw [← G.fd_objective]
  change _ ≤ pair (G.best X a b c).1 y.1
  rw [G.best_val hX]
  exact (G.fin hX a b c).support (y.2.side _ _)

theorem best_zero {X} (hX : 0 ≤ X) :
    (G.best X 0 0 0).1 = (G.d.test X).opt := by
  rw [G.best_val hX]
  have h0 : G.triple 0 0 0 = fun _ ↦ 0 := by funext i; fin_cases i <;> rfl
  rw [objective, h0, Deg.side]
  simp

private theorem best_tr {X} (hX : 0 ≤ X) (a b c) :
    (H.best X (G.tr H r a) (G.tr H r b) (G.tr H r c)).1 =
      (H.d.side (fun i ↦ r.trF (G.triple a b c i)) (X,1)).opt := by
  have he : H.triple (G.tr H r a) (G.tr H r b) (G.tr H r c) =
      fun i ↦ r.trF (G.triple a b c i) := by funext i; fin_cases i <;> rfl
  rw [H.best_val hX, objective, he]

variable [Zoom.{u}]

theorem refine {X} (hX : 0 ≤ X) (a b c) {ε : ℝ} (hε : 0 < ε) :
    let y := G.best X a b c
    ∃ (H : Grade A) (r : G.c.Refine H.c) (z : H.room.Z),
      let τ := G.tr H r
      dist (H.best X (τ a) (τ b) (τ c)) (τ y) ≤ ε ∧
      dist (τ y) (H.room.embed z) ≤ ε ∧
      ∀ x, H.room.dot (τ y) (τ x) ≤ G.room.dot y x + ε * ‖x‖ := by
  obtain ⟨c', r, hu, hd, ⟨s,hs⟩, hp⟩ :=
    (Zoom.zoom G.valid.good).refine G.usable
      (a := (X,1)) ⟨hX, zero_le_one⟩ (G.valid_triple a b c) hε
  let H : Grade A := ⟨c', G.valid, hu⟩
  let r : G.c.Refine H.c := r
  refine ⟨H, r, H.pack s, ?_, ?_, fun x ↦ ?_⟩
  · change dist (H.best X _ _ _).1 (r.trF (G.best X _ _ _).1) ≤ ε
    rw [G.best_tr H r hX, G.best_val hX]
    exact hd
  · change dist (r.trF (G.best X _ _ _).1) (H.embed (H.pack s)) ≤ ε
    rw [G.best_val hX, H.embed_pack]
    exact hs
  · change pair (r.trF (G.best X _ _ _).1) _ ≤ pair (G.best X _ _ _).1 _ + _
    rw [G.best_val hX]
    exact hp x.1

end
end OAI.NumberTheory.BSD.RADCOM.FrameBridge.Grade
