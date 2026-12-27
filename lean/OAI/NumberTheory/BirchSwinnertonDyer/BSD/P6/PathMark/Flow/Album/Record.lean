module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Flow.Album

/-!
# Cone induction for a geometric album
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Flow

open CategoryTheory BSD.Plate Bar BSD.Common.TruncPath

universe v u

variable {C : Type u} [Category.{v} C] [ProdCat C]

namespace Album

variable {V : C ⥤ StageCat} {X : C} {a : V.obj X} (A : Album V X a) (d : ℕ) (b : V.obj X)

open Dia

lemma total_le : ((A.T.W d).ev (sing V)).LE 1 :=
  fun _ h => (A.total.map _ A.space).vanish ℂ A.rose d (by omega) (by omega)

lemma j_inj : Function.Injective (((A.T.j d).ev (sing V)).sliceMap 1 2 rfl) :=
  ((A.total.map _ A.space).j_bijective ℂ A.rose d).1

lemma i_inj : Function.Injective (((A.S b).i d).ev (sing V)) :=
  (A.ends b).i_injective ℂ A.rose d

lemma pair_i (x y) :
    A.pair (d+1) b ((((A.S b).i d).ev (sing V)) x) y =
    A.pair d b x (trunc (Nat.le_succ d) y) :=
  (A.ends b).pair_i x y

@[instance_reducible] def press :
    ((Dia.of X).eval (soap V)).Pair ((A.T.W d).eval (soap V)) ((A.T.Z d).eval (soap V)) :=
  ((soapCup V).eval _ _).post ((A.total.reach.zip d).hom.eval _)

lemma j_press (u) (du : (V.obj X).stage.dR.Deg 1 u)
    (x y) (e : (A.T.j d).eval (soap V) x = (A.total.reach.er d).eval (soap V) y) :
    (A.T.j d).eval (soap V) ((A.beat (d+1)).r u x) = -(A.press d u y) := by
  let p : ((V.obj X).stage.dR).Pair ((A.T.Z d).eval (soap V)) ((A.T.Z d).eval (soap V)) :=
    (A.T.drum (soapCup V)).eval (spans d).Z
  calc
    _ = p ((V.obj X).stage.dR.par 1 u) ((A.T.j d).eval (soap V) x) :=
      (A.T.drum (soapCup V)).eval_natural_par (spans d).step.j u x
    _ = -p u ((A.total.reach.er d).eval (soap V) y) := by simp [du.par, e]
    _ = _ := congrArg _ (A.total.reach.zip_eval d (soapCup V) u y).symm

def stair : Stair (A.beat d) (A.beat (d+1)) ((A.T.Z d).eval (soap V)) where
  i := (A.T.i d).eval _
  i_mem p := A.pull _ _ p (A.T.i d).mat
  i_act := (A.T.drum (soapCup V)).eval_natural (spans d).step.i
  j := (A.T.j d).eval _
  π := (A.total.reach.er d).eval _
  ji x := by
    erw [← DG.Hom.composeRight_apply, ← Hom.eval_post, A.T.ji, Hom.eval_zero]
    rfl
  cup := A.press d
  j_act := A.j_press d
  k x := A.T.lift (soap V) d ((A.total.reach.er d).eval _ x)
  rise p x dx c m t := by
    obtain ⟨e, h⟩ := (A.reach a).lift_spec (soap V) d (A.term.from X) rfl x c
      (t _ (A.shell d a).sp.toAddMonoidHom (A.shell d a).vanish)
    exact ⟨A.T.lift_deg _ _ (((A.total.reach.er d).eval _).deg₀ dx),
      A.pull _ _ p (A.T.k d) _ (A.pull _ _ p (A.total.reach.er d).mat x m), h, e⟩

private lemma press_per (v x) :
    A.hear.hear V _ ((A.press d).H v x) =
    (A.book.chorus A.hear A.curve_le (A.total_le d) (A.total.reach.zip d)).cup
      (A.hear.hear V _ v) (A.hear.hear V _ x) := by
  rw [press, DG.Pair.H_post]
  exact A.book.per_chorus ..

/-- From a fiber to the total classes. -/
def report : (A.T.W d).Hom ((A.S b).W (d+1)) 1 :=
  ((A.S b).j d).pre ((A.reach b).erIso d A.term).inv

lemma rep_exact (G : Theory C) :
    Function.Exact (((A.S b).i d).ev G) ((A.report d b).ev G) := by
  intro x
  rw [report, Hom.ev_pre, DG.Hom.composeLeft_apply, ←((A.S b).les G d).exact]
  constructor <;> intro h
  · rw [← ((A.reach b).erIso d A.term).ev_hom_inv G ((((A.S b).j d).ev G) x), h, map_zero]
  · rw [h, map_zero]

lemma rep_eval (G : Theory C) (w x)
    (e : (A.T.j d).eval G w = (A.total.reach.er d).eval G x) :
    (A.report d b).eval G (((A.reach b).res.w (d+1)).eval G w) = x := by
  rw [report, Hom.eval_pre, DG.Hom.composeLeft_apply,
    ← DG.Hom.composeRight_apply (((A.S b).j d).eval G), ← Hom.eval_post, Reader.Link.j_w,
    Hom.eval_pre, DG.Hom.composeLeft_apply, e,
    ← DG.Hom.composeRight_apply (((A.reach b).res.zz d).eval G), ← Hom.eval_post,
    (A.reach b).link_er _ _ _ rfl]
  exact ((A.reach b).erIso d A.term).eval_inv_hom ..

lemma through {D E : Dia C} {n} (f : D.Hom E n) (x y)
    (e : f.eval (soap V) y = x) (h k) :
    f.ev (sing V) (A.hear.hear V E ((E.eval (soap V)).cl y h)) =
    A.hear.hear V D ((D.eval (soap V)).cl x k) := by
  subst x
  rw [← A.hear.hear_f]
  simp

lemma i_eval (G : Theory C) (v) :
    ((A.S b).i d).eval G (((A.reach b).res.w d).eval G v) =
    ((A.reach b).res.w (d+1)).eval G ((A.T.i d).eval G v) := by
  rw [← DG.Hom.composeRight_apply, ← Hom.eval_post, Reader.Link.i_w,
    Hom.eval_post, DG.Hom.composeRight_apply]

def clef : Clef (A.stair d) (A.port _) (A.shell d b) (A.shell (d+1) b) where
  incl := (((A.S b).i d).ev_linear (sing V) ℂ).map
  proj := ((A.report d b).ev_linear (sing V) ℂ).map
  inj x _ h := A.i_inj d b (h.trans (map_zero _).symm)
  into x _ := (A.rep_exact d b (sing V) _).mpr ⟨x, rfl⟩
  onto y _ h := by
    obtain ⟨x, e⟩ := (A.rep_exact d b (sing V) y).mp h
    exact ⟨x, A.single d b x, e⟩
  mh := A.book.natural _
  maps y dy := ⟨((A.report d b).ev (sing V)).deg dy,
    fun p h => (A.book.natural (A.report d b)).f p h⟩
  truncation x _ := A.pair_i d b x
  pull v h k := (A.through _ _ _ (A.i_eval d b _ v) h k).symm
  push w x e := A.through _ _ _ (A.rep_eval d b _ w x e)

section
variable {I : Type} [Fintype I] (α : I → Letter A.scale)

/-- Frame construction, for a fixed set of letters. -/
def frame : Bud (A.beat d) d :=
  Nat.rec (motive:=fun i => Bud (A.beat i) i)
    (A.initial.bud α) (fun i t => t.bloom (A.stair i) α) d

lemma tuned (letters : Alphabet (A.port (Dia.of X)) α) : (A.frame d α).Tuned (A.port _) := by
  induction d with
  | zero => exact A.tuned_zero letters
  | succ d ih =>
    let j := A.T.j d
    exact Chorus.advance (A.frame d α) (A.stair d) (K:=A.port (Dia.of X))
      (A.book.chorus A.hear A.curve_le (A.total_le d) (A.total.reach.zip d))
      (j.ev_linear (sing V) ℂ).map
      (fun x dx e => congrArg Subtype.val (A.j_inj d
        (a₁:=⟨x,dx⟩) (a₂:=0) (Subtype.ext (e.trans (map_zero (j.ev (sing V))).symm))))
      (fun x dx => ⟨(j.ev (sing V)).deg dx, fun p h => (A.book.natural j).f p h⟩)
      (A.hear.hear_f V j) (A.press_per d) (A.reads _) letters ih

lemma plays (letters : Alphabet (A.port (Dia.of X)) α) :
    (A.shell d b).Plays (A.frame d α).s := by
  induction d with
  | zero => exact A.plays_zero b
  | succ d ih => exact (A.clef d b).plays (A.frame d α) ih (A.tuned d α letters)

end

open TopologicalSpace

variable {D : Opens ℂ} {p : D → V.obj X} (hp : (domain D).Smooth (V.obj X).stage p)

@[instance_reducible] def plot : Reader (StageCat.of (domain D)) (V.obj X) :=
  .std (hp.hom ≫ V.map A.T.a) hp.hom

lemma start (z) : (A.plot hp).a z = a := by
  change V.map (A.term.from X ≫ A.lift a) (p z) = a
  rw [V.map_comp]
  exact A.tip a _

lemma spread : (A.plot hp).Reach (A.T.map V A.prod) :=
  ⟨A.total.map _ A.prod, rfl⟩

@[instance_reducible] def spot (z : D) :
    ((A.S (p z)).map V A.prod).Link (A.plot hp) :=
  ⟨StageCat.const z, 𝟙 _, StageCat.ext (fun t => (A.tip a t).trans (A.start hp z).symm),
    StageCat.ext (A.tip (p z))⟩

lemma spot_spread (z) :
    (A.spot hp z).w d ≫ᵈ (A.spread hp).res.w d =
    ((A.reach (p z)).res.w d).map V := by
  rw [← Reader.Link.w_comp, (A.reach (p z)).res.map_w _ _ A.prod, (A.reach _).map_res,
    ((A.reach (p z)).map _ A.prod).link_res (A.spread hp) _ rfl]

@[instance_reducible] def sniff (z) :
    (((A.plot hp).W d).map StageCat.space).B ℂ → ((A.S (p z)).W d).ev (sing V) :=
  ((((A.spot hp z).map _ StageCat.preserves_space).w d).B ℂ)

lemma sniff_flat (cv : Convex ℝ (D : Set ℂ)) {q} (f : Flat (a:=a) hp.continuous q)
    (y z w x) :
    A.pair d _ (A.sniff d hp z y) (append (q z) x) =
      A.pair d _ (A.sniff d hp w y) (append (q w) x) := by
  have : PathConnectedSpace D :=
    isPathConnected_iff_pathConnectedSpace.mp (cv.isPathConnected ⟨z, z.2⟩)
  let r := PathQ.some z w
  let g : C(D, V.obj X) := ⟨p, hp.continuous⟩
  have e : append (send g rfl rfl r) (append (q z) x) = append (q w) x := by
    rw [send_rfl, ← f z w r, append_apply, append_apply, append_apply]
    erw [comp_assoc, comp_cls]
    rfl
  rw [← e]
  exact ((A.ends (p z)).pair_plot ((A.plot hp).map _ StageCat.preserves_space)
    (A.start hp) (b:=z) (c:=w) rfl rfl (A.ends (p w))
    ((A.spot hp z).map _ StageCat.preserves_space) (fun _ => rfl) rfl
    ((A.spot hp w).map _ StageCat.preserves_space) (fun _ => rfl) rfl
    r y (append (q z) x)).symm

lemma per_sniff (z y) :
    A.hear.per _ (((A.spot hp z).w d).ev Glob y) =
      A.sniff d hp z (A.hear.per _ y) := by
  rw [A.hear.natural, (A.spot hp z).map_w _ _ StageCat.preserves_space]
  rfl

def cable (cv : Convex ℝ (D : Set ℂ)) : Cable (A.shell d) hp where
  Y := ((A.plot hp).W d).eval Glob
  r := pump (𝟭 _) (A.plot hp) d
  assoc := pump_assoc (𝟭 _) (A.plot hp) d
  pull := ((A.spread hp).res.w d).eval Glob
  natural := pump_link (𝟭 _) _ d (A.spread hp).res
  sp z := ((A.spot hp z).w d).eval Glob
  square z x := by
    erw [← DG.Hom.composeRight_apply, ← Hom.eval_post, A.spot_spread]
    rfl
  scalar z u _ y := by
    refine (pump_link (𝟭 _) _ d (A.spot hp z) u y).trans ?_
    erw [glob_const (A.spot hp z).b z (fun _ => rfl) u, pump_const]
    rfl
  flat q h y _ z w x := by
    change A.pair d _ (A.hear.per _ (((A.spot hp z).w d).ev Glob y)) _ =
      A.pair d _ (A.hear.per _ (((A.spot hp w).w d).ev Glob y)) _
    rw [A.per_sniff, A.per_sniff]
    exact A.sniff_flat d hp cv h _ z w x

theorem band : Nonempty (Band A.scale (A.flag d)) := by
  obtain ⟨I, fin, α, h⟩ := A.letters
  exact (A.frame d α).s.band (A.shell d) (fun b => A.plays d b α h)
    fun _ _ hp cv => ⟨A.cable d hp cv⟩

end Album
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Flow
