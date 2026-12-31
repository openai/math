module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Period.Wick
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Period.Spark

/-! The Nth power lift. -/

@[expose] public section

noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Period

open CategoryTheory Inf
namespace Wick

variable {R A B : Type} [CommRing R] [CommRing A] [CommRing B] {D : AffCoeff R}
variable {U : Spc}

open AffCoeff

structure Fuse (D : AffCoeff R) where
  val {A : Type} [CommRing A] (x : R →+* A) : un A →+ (D.val x).X 0
  coc {A : Type} [CommRing A] (x : R →+* A) (z) : (D.val x).d 0 (val x z) = 0
  nat {A B : Type} [CommRing A] [CommRing B] (x : R →+* A) (f : A →+* B) (z) :
    (D.r x f).f 0 (val x z) = val (f.comp x) (map f z)

namespace Fuse

variable (a : Fuse D)

lemma res {x : R →+* A} {y : R →+* B} (f : A →+* B) (e : f.comp x = y) (z) :
    (D.res f e).f 0 (a.val x z) = a.val y (map f z) := by subst y; exact a.nat ..

def point (u : U ⟶ spec R) (z : Gm.Section U) : (D.extend.val u).X 0 :=
  D.build _ _ (fun x => a.val _ (Gm.test x z)) (by
    intro A B _ _ x g
    have h := Gm.test_sp (ring g) x z
    rw [sp_ring] at h
    exact (a.res ..).trans (congrArg _ (ext h)))

lemma at_point (u : U ⟶ spec R) (z) (x : spec A ⟶ U) :
    (D.atPt u x).f 0 (a.point u z) = a.val _ (Gm.test x z) := by
  rw [point,at_build]

def ignite : (Gm (spec R)).one.Hom D.extend where
  app u := Cx.augment (.mk' (a.point u) fun _ _ => D.ext_pt u 0 fun _ => by
    rw [map_add, at_point, at_point, at_point, map_add, map_add]) (fun _ =>
      D.ext_pt u _ fun _ => by
        erw [← Cx.Hom.comm, a.at_point u, coc, map_zero])
  natural u v i z := by
    cases i with
    | zero =>
      change (D.extend.r u v).f 0 (a.point u z) = a.point _ _
      exact D.ext_pt _ _ fun _ => by
        rw [at_r_apply, at_point, at_point]
        rfl
    | succ i =>
      rw [show z = 0 from rfl]
      simp

set_option backward.isDefEq.respectTransparency.types false in
lemma compare {E} (b : Fuse E) (f : D.Hom E) (n : ℕ)
    (q : ∀ {A} [CommRing A] (x : R →+* A) z,
      ((f.app x).f 0 (a.val x z)) = b.val x (n • z)) :
    f.extend.comp a.ignite = b.ignite.comp (Spark.km _ n) := by
  ext U u i z
  cases i
  · change (f.extend.app u).f 0 (a.point u z) = b.point u (n • z)
    apply E.ext_pt u
    intro A _ x
    erw [f.at_app u x, a.at_point u _ x, b.at_point u _ x, map_nsmul]
    exact q ..
  · rw [show z = 0 from rfl]
    simp

lemma cmp {E} (b : Fuse E) (f : D.Hom E)
    (q : ∀ {A} [CommRing A] (x : R →+* A) z, (f.app x).f 0 (a.val x z) = b.val x z) :
    f.extend.comp a.ignite = b.ignite := by
  rw [a.compare b f 1 (by intros; rw [one_nsmul]; exact q ..)]
  ext U u i z
  cases i
  · change (b.ignite.app u).f 0 (1 • z) = _
    rw [one_smul]
  · rw [show z = 0 from rfl]
    simp

end Fuse

set_option backward.isDefEq.respectTransparency.types false in
lemma coc (L : Ladder) (z : L.cx.X 0)
    (e : L.map (.δ 1 0) z.down = L.map (.δ 1 1) z.down) :
    L.cx.d 0 z = 0 := by
  apply (L.down _).injective
  change L.map _ (L.down _ _) = L.map _ (L.down _ _) at e
  simp [L.d,Finset.sum_range_succ,sgn,e]

variable (s : R)

def raw : Fuse (redU s) where
  val x := .mk' (fun z => ⟨map (Red.mk s x) z⟩) (fun _ _ =>
    congrArg ULift.up (map_add (map (Red.mk s x)) ..))
  coc x _ := coc (pool (Red s x)) _ rfl
  nat _ _ _ := rfl

abbrev seed := (raw s).ignite

lemma seed_drop {s t : R} (h : t ∣ s) :
    (redDrop h).extend.comp (seed s) = seed t :=
  (raw s).cmp (raw t) (redDrop h) (by intros; rfl)
variable {s} (x : R →+* A) {n : ℕ} (k : s ∣ (n : R))

include k in
lemma nil (i) : (n : Env s 2 x (V i)) = 0 := by
  obtain ⟨r,e⟩ := k
  rw [← map_natCast (Env.c s 2 x (V i)), e, map_mul, Env.c_s, zero_mul]

variable (s)

def pick (z : un A) : un (Env s 2 x (V 0)) :=
  (surj (Env.tube s 1 x _) (map (Red.mk s x) z)).choose

lemma pick_red (z) :
    map (Env.red s 1 x _) (pick s x z) = map (Red.mk s x) z :=
  (surj (Env.tube s 1 x _) (map (Red.mk s x) z)).choose_spec

variable {s}

lemma face (i) (z) (g : V 0 → V i) :
    map (Env.red s 1 x _) (map (Env.face s 2 x g) (pick s x z)) = map (Red.mk s x) z := by
  rw [← pick_red]
  exact ext (DFunLike.congr_fun (Env.red_face s 1 x g) (val (pick s x z)))

lemma push (z) (f : A →+* B) :
    map (Env.red s 1 (f.comp x) _)
        (map (Env.push x (f.comp x) f (fun _ => rfl) id dvd_rfl le_rfl) (pick s x z)) =
      map (Red.mk s (f.comp x)) (map f z) := by
  suffices _ = map (Red.push x (f.comp x) f (fun _ => rfl) dvd_rfl)
      (map (Env.red s 1 x _) (pick s x z)) from this.trans (by rw [pick_red]; rfl)
  exact ext (DFunLike.congr_fun (Env.red_push x (f.comp x) f (fun _ => rfl) id
    (dvd_refl s) (le_refl 2)) (val (pick s x z)))

include k

lemma same (i) (a b : un (Env s 2 x (V i)))
    (h : map (Env.red s 1 x _) a = map (Env.red s 1 x _) b) :
    n • a = n • b :=
  power (Env.tube s 1 x _) n (nil x k i) a b h

def hot : Fuse (boxU s) where
  val x := .mk' (fun z => ⟨n • pick s x z⟩) (fun a b => congrArg ULift.up
    (show n • pick s x (a+b) = n • pick s x a + n • pick s x b by
      rw [← nsmul_add]
      exact same x k 0 _ _ (by rw [map_add,pick_red,pick_red,pick_red,map_add])))
  coc x z := coc (lamp (dg s 1 x)) _ (by
    change map (Env.face s 2 x _) (n • pick s x z) =
      map (Env.face s 2 x _) (n • pick s x z)
    rw [map_nsmul,map_nsmul]
    exact same x k 1 _ _ (by rw [face,face]))
  nat x f z := ULift.ext _ _ (by
    change map (Env.push x (f.comp x) f (fun _ => rfl) id dvd_rfl le_rfl) (n • pick s x z) =
      n • pick s (f.comp x) (map f z)
    rw [map_nsmul]
    exact same _ k 0 _ _ (by rw [push,pick_red]))

abbrev pow := (hot k).ignite

lemma pow_square :
    (projU s).extend.comp (pow k) = (seed s).comp (Spark.km _ n) :=
  (hot k).compare (raw s) (projU s) n (fun x z => ULift.ext _ _ (by
    change map (Env.red s 1 x _) (n • pick s x z) = map (Red.mk s x) (n • z)
    rw [map_nsmul,map_nsmul,pick_red]))

lemma pow_eval (z) :
    ((boxU s).ev x).f 0 (((pow k).app (sp x)).f 0 z) =
      ⟨n • pick s x (Gm.test (𝟙 _) z)⟩ :=
  (hot k).at_point (sp x) z (𝟙 _)

end Wick
end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Period
