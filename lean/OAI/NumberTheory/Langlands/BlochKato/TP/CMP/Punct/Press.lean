module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct.Stock
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct.Strat.Virtual
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct.Decode
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Album.Library

/-!
# Virtual Laurent and disk germs

Always have a retraction on the native germs at short horizon.
For tail Stone and finite-length bands we use Library.Book
(enlarging the place set). For continuity w.r.t. depth we
take only continuity of switch (in application: Affix).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct

open Function Return
open scoped ENNReal Classical

variable {E : Point}

section
variable {C : Curve E.R} (F : C.Fil)

private theorem finite_band_aux (S : Finset VPlace)
    (finite : ∀ d, Here S d → E.length (F.P S ⧸ (F.stack S (F.mer S) d).range) ≠ ⊤)
    (v : ↥S) (d d' : Holes) (h : d ≤ d') (hd : Here S d) (hd' : Here S d')
    (cold : F.reg d = ⊥) :
    wt (F.band v (d v) (d' v)) ≠ ⊤ := by
  let A := F.stack S (F.mer S) d
  let B := F.stack S (F.mer S) d'
  let f := B.range.mkQ.comp A
  let tail := (F.tail v (d v)).subtype.comp
    (LinearMap.proj (R := E.R) (φ := fun w : ↥S => F.tail w (d w)) v)
  let g := (F.tail v (d' v)).mkQ.comp tail
  have ker : f.ker ≤ g.ker := by
    intro x hx
    obtain ⟨y,e⟩ := show A x ∈ B.range from (Submodule.Quotient.mk_eq_zero _).mp hx
    have q : (fun w : ↥S => (⟨(y w).val,F.anti _ (h w) (y w).prop⟩ : F.tail w (d w))) = x :=
      F.stack_inj rfl hd cold e
    rw [← q]
    exact (Submodule.Quotient.mk_eq_zero _).mpr (y v).prop
  apply ne_top_of_le_ne_top (finite d' hd')
  have b : F.band v (d v) (d' v) ≤ g.range := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨Pi.single v ⟨x,hx⟩,by simp [g,tail]⟩
  refine (wt_mono b).trans (le_trans ?_ (E.length_submodule_le f.range))
  rw [wt,E.length_range,E.length_range]
  exact E.h_mono le_rfl ker

private theorem finite_band (good : F.Good) (S : Finset VPlace)
    (finite : ∀ d, Here S d → E.length (F.P S ⧸ (F.stack S (F.mer S) d).range) ≠ ⊤)
    {v w : VPlace} (hv : v ∈ S) (hw : w ∈ S) (ne : w ≠ v) (a b) :
    wt (F.band v a b) ≠ ⊤ := by
  obtain ⟨c,r⟩ := good.rates
  let d (x) := Finsupp.single v x + Finsupp.single w (c - min a b)
  have here (x) : Here S (d x) := by
    intro z hz
    simp [d,ne_of_mem_of_not_mem hv hz,ne_of_mem_of_not_mem hw hz]
  have val (x) : d x v = x := by simp [d,ne]
  have le : d (min a b) ≤ d b := by
    intro z
    simp only [d,Finsupp.add_apply,Finsupp.single_apply]
    split <;> simp
  have thin := finite_band_aux F S finite ⟨v,hv⟩ _ _ le (here _) (here _)
    (r.cold _ (by simp [d]))
  change wt (F.band v (d (min a b) v) (d b v)) ≠ ⊤ at thin
  rw [val,val] at thin
  exact ne_top_of_le_ne_top thin
    (wt_mono (Submodule.map_mono (F.anti v (min_le_left ..))))

end

variable {W : Nominal E.R}

/-- Local data for one place. -/
structure Press (B : Album W) extends Stock E where
  M : Coef
  a : Dye M
  v : VPlace
  other : ∃ w, w ≠ v
  S : Finset VPlace
  horizon : ℝ
  h : ℝ
  pos : 0 < h
  le : h ≤ horizon
  scene : Scene S horizon
  good : a.Good S
  L : B.Library
  book : L.Book
  cont {X Y : Test} (p : X ≤ Y) (b : ℝ) :
    ∃ t, (B.fil M Y).tail v t ≤ ((B.fil M X).tail v b).comap ((B.switch a p).loc v)
  scale : W.Scale
  wfull : T.Full (fun _ => W.val M)
  lfull (X) : T.Full (fun _ => (B.curve M X).L v)

namespace Press

variable {B : Album W} (P : Press B) {X Y Z : Test}

/-- Nominal coefficient and its transfer. -/
abbrev base := W.val P.M

abbrev seed : Ob P.target.R := Ob.of _ (Obj P.T P.base)

theorem reflects : P.split.Reflects P.base :=
  P.split.finite (P.scale.stone _) (by rw [P.scale.length]; simp)

abbrev Lc (X) := (B.curve P.M X).L P.v

def fil (X) : Strat E (P.Lc X) where
  tail := (B.fil P.M X).tail P.v
  anti := (B.fil P.M X).anti P.v
  all := (P.L.good ..).exhaust P.v

abbrev sky (X) := (P.fil X).Space P.T

theorem sky_stone (X) : P.target.Stone (P.sky X) :=
  (P.fil X).space_stone P.T (P.lfull X)

/-- Emit into virtual reading space. -/
abbrev emit (X) {Z : Type} [AddCommGroup Z] [Module E.R Z]
    (f : Z →ₗ[E.R] P.Lc X) := (P.fil X).emit P.T f

abbrev pool (X) := (P.fil X).pool P.T

abbrev sea (X) := (P.fil X).sea P.T

theorem pool_solid (X t) : Solid (P.pool X t) :=
  (P.fil X).solid_pool P.T (P.lfull X) t

theorem ready (D : ShortFan P.h) : (P.fil D.val.test).Ready where
  solid := P.book.tailStone P.M D.val P.v
  sep := (P.L.good ..).sep P.v
  finite := by
    obtain ⟨w,ne⟩ := P.other
    let s := insert w (insert P.v P.S)
    have a : P.S ⊆ s := (Finset.subset_insert ..).trans (Finset.subset_insert ..)
    have scene : Scene s P.horizon :=
      ⟨P.scene.pos,fun x => a (P.scene.arch x),
        fun q n => P.scene.avoids q (fun h => n (a h))⟩
    have good : P.a.Good s :=
      ⟨P.good.toAction,fun q n => P.good.unram q (fun h => n (a h))⟩
    exact finite_band (B.fil P.M D.val.test) (P.L.good ..) s
      ((P.book.chapter scene good).finite D.val (D.prop.mono P.le))
      (by simp [s]) (by simp [s]) ne

abbrev native := P.L.laurent P.horizon P.good.toAction P.v

abbrev disk (n : P.v ∉ P.S) := P.L.disk P.scene P.good n

theorem native_local : P.native.Local :=
  (P.book.chapter P.scene P.good).laurent _

theorem disk_local (n) : (P.disk n).Local :=
  (P.book.chapter P.scene P.good).disk n

/-- Native plain and switch maps. -/
abbrev raw (p : X ≤ Y) := (B.plain P.M p).loc P.v

abbrev dyed (p : X ≤ Y) := (B.switch P.a p).loc P.v

theorem raw_cont (p : X ≤ Y) : (P.fil Y).Cont (P.fil X) (P.raw p) :=
  P.L.plain_bound _ p _

theorem dyed_cont (p : X ≤ Y) : (P.fil Y).Cont (P.fil X) (P.dyed p) :=
  P.cont p

/-- Virtual plain and switch maps. -/
abbrev plain (p : X ≤ Y) :=
  (P.fil Y).send P.T (P.fil X) (P.raw_cont p)

abbrev move (p : X ≤ Y) :=
  (P.fil Y).send P.T (P.fil X) (P.dyed_cont p)

abbrev front (X) := (P.fil X).front P.T

theorem move_emit (p : X ≤ Y) {Z : Type} [AddCommGroup Z] [Module E.R Z]
    (f : Z →ₗ[E.R] P.Lc Y) (x) :
    P.move p (P.emit Y f x) = P.emit X ((P.dyed p).comp f) x :=
  Strat.send_emit ..

theorem plain_emit (p : X ≤ Y) {Z : Type} [AddCommGroup Z] [Module E.R Z]
    (f : Z →ₗ[E.R] P.Lc Y) (x) :
    P.plain p (P.emit Y f x) = P.emit X ((P.raw p).comp f) x :=
  Strat.send_emit ..

theorem move_front (p : X ≤ Y) (x) :
    P.move p (P.front Y x) = P.front X (map P.T (P.dyed p) x) := rfl

theorem plain_front (p : X ≤ Y) (x) :
    P.plain p (P.front Y x) = P.front X (map P.T (P.raw p) x) := rfl

theorem front_surj (X) : Surjective (P.front X) := Submodule.mkQ_surjective _

theorem move_self (X) (x) : P.move (le_refl X) x = x := by
  obtain ⟨x,rfl⟩ := P.front_surj _ x
  have e : P.dyed (le_refl X) = LinearMap.id := by
    rw [dyed,P.L.switch_id P.good.toAction]; rfl
  rw [P.move_front,e,map_id]

theorem move_move (p : X ≤ Y) (q : Y ≤ Z) (x) :
    P.move p (P.move q x) = P.move (p.trans q) x := by
  obtain ⟨x,rfl⟩ := P.front_surj _ x
  rw [P.move_front,P.move_front,P.move_front,← map_comp]
  congr 2
  rw [dyed,dyed,dyed,P.L.switch_comp P.good.toAction p q]
  rfl

inductive Kind : Type where
| laurent
| disk (n : P.v ∉ P.S)

abbrev basin : P.Kind → (X : Test) → Submodule P.target.R (P.sky X)
  | .laurent, X => P.sea X
  | .disk _, X => P.pool X 0

variable {D H : ShortFan P.h}

theorem move_mem (k : P.Kind) (p : D ≤ H) {x} (hx : x ∈ P.basin k H.val.test) :
    P.move (Fan.test_mono p) x ∈ P.basin k D.val.test := by
  cases k with
  | laurent =>
    exact (P.fil _).send_sea P.T _ (P.ready H).solid (P.dyed_cont (Fan.test_mono p)) hx
  | disk n =>
    exact (P.fil _).send_pool (a := 0) (b := 0) P.T _ (P.dyed_cont (Fan.test_mono p))
      (P.L.sw_disk P.scene P.good n (D.prop.mono P.le) (H.prop.mono P.le) p) hx

/-- Virtualization. -/
@[instance_reducible]
def germ (k : P.Kind) : Germ P.target.R P.h where
  val D := Ob.of _ (P.basin k D.val.test)
  res p := (P.move (Fan.test_mono p)).restrict (fun _ => P.move_mem k p)
  res_self x := Subtype.ext (P.move_self _ x.val)
  res_res p q x := Subtype.ext (P.move_move (Fan.test_mono p) (Fan.test_mono q) x.val)

theorem disk_loc (n D) : Loc P.target ((P.germ (.disk n)).val D) :=
  (P.pool_solid _ _).loc

/-- Native Laurent module is a retract. -/
def relay : Relay P.native (P.germ .laurent) where
  le := P.le
  up D := {
    toFun x := ⟨_,((P.fil _).recall_up P.split x).sea⟩
    map_zero' := Subtype.ext (map_zero ((P.fil D.val.test).up P.split))
    map_add' x y := Subtype.ext (map_add ((P.fil D.val.test).up P.split) x y)
  }
  back D := (P.ready D).down P.split
  left D x :=
    (P.ready D).unique P.split ((P.ready D).recall P.split _) ((P.fil _).recall_up P.split x)
  up_res p x := Subtype.ext
    ((P.fil _).send_up _ P.split (P.dyed_cont (Fan.test_mono p)) x).symm
  back_res {D H} p x := (P.ready D).unique P.split ((P.ready D).recall P.split _)
    (((P.ready H).recall P.split x).send _ (P.ready H).solid (P.dyed_cont (Fan.test_mono p)))

def diskIn (n D) : (P.germ (.disk n)).val D →ₗ[P.target.R] (P.germ .laurent).val D :=
  Submodule.inclusion ((P.fil _).pool_sea _ _)

def diskRelay (n) : Relay (P.disk n) (P.germ (.disk n)) where
  le := P.le
  up D := {
    toFun x := ⟨_,((P.fil _).echo_up P.split x.prop).pool⟩
    map_zero' := Subtype.ext (map_zero ((P.fil D.val.test).up P.split))
    map_add' x y := Subtype.ext (map_add ((P.fil D.val.test).up P.split) x.val y.val)
  }
  back D := ((P.relay.back D).comp (P.diskIn n D).toAddMonoidHom).codRestrict _ (fun x =>
    (P.ready D).tail P.split ((P.ready D).recall P.split _) x.prop)
  left D x := Subtype.ext (P.relay.left D x.val)
  up_res p x := Subtype.ext
    ((P.fil _).send_up _ P.split (P.dyed_cont (Fan.test_mono p)) x.val).symm
  back_res p x := Subtype.ext (P.relay.back_res p (P.diskIn n _ x))

/-- Lifting nominal-valued families in Laurent mode.
This is defined on the entire block, not just the ray. -/
def project (X) (f : P.base →ₗ[E.R] P.Lc X) : P.seed →ₗ[P.target.R] P.sea X :=
  (P.emit X f).codRestrict _ ((P.fil X).emit_sea P.T P.reflects.stone f)

variable {J : Finset ℕ}

/-- Lift a family of cochains to the transferred nominal. -/
def expose₀ (f : P.base →ₗ[E.R] Block P.native J) (w : P.seed) :
    Block (P.germ .laurent) J :=
  (P.germ .laurent).record J
    (fun D s => P.project _ ((P.native.read J (wide P.le D) s).comp f) w) (by
      intro D H p s l b
      refine Subtype.ext ((P.move_emit (Fan.test_mono p) _ w).trans ?_)
      have e : (P.dyed (Fan.test_mono p)).comp ((P.native.read J (wide P.le H) s).comp f) =
          (P.native.read J (wide P.le D) s).comp f :=
        LinearMap.ext fun x => P.native.res_read (wider P.le p) l b (f x)
      rw [e]; rfl)

theorem read_expose₀ (f : P.base →ₗ[E.R] Block P.native J) (w) (D s) :
    (P.germ .laurent).read J D s (P.expose₀ f w) =
      P.project _ ((P.native.read J (wide P.le D) s).comp f) w := by
  by_cases l : Live J s ∧ s ⊆ D.val.face
  · exact (P.germ _).read_record D l.1 l.2 _ _
  rw [(P.germ _).read_bad D l,P.native.read_bad (wide P.le D) l,LinearMap.zero_comp]
  exact Subtype.ext (show 0 = P.front _ (map _ 0 w) from by rw [map_zero',map_zero])

def expose (f : P.base →ₗ[E.R] Block P.native J) :
    P.seed →ₗ[P.target.R] Block (P.germ .laurent) J where
  toFun := P.expose₀ f
  map_add' x y := (P.germ _).read_ext (fun _ _ _ _ => by
    rw [map_add,P.read_expose₀,P.read_expose₀,P.read_expose₀,map_add])
  map_smul' c x := (P.germ _).read_ext (fun _ _ _ _ => by
    rw [map_smul,P.read_expose₀,P.read_expose₀,map_smul]; rfl)

theorem read_expose (f : P.base →ₗ[E.R] Block P.native J) (w) (D s) :
    (P.germ .laurent).read J D s (P.expose f w) =
      P.project _ ((P.native.read J (wide P.le D) s).comp f) w := P.read_expose₀ ..

theorem project_zero (X w) : P.project X 0 w = 0 :=
  Subtype.ext (show P.front _ (map _ 0 w) = 0 from by rw [map_zero',map_zero])

def projectAt (X) (w : P.seed) : (P.base →ₗ[E.R] P.Lc X) →+ P.sea X where
  toFun f := P.project X f w
  map_zero' := P.project_zero ..
  map_add' f g := Subtype.ext (by
    change P.front X (map _ (f+g) w) = P.front X _ + P.front X _
    rw [← map_add]
    congr 1
    rw [← sub_eq_iff_eq_add',← Return.map_sub',add_sub_cancel_left])

theorem p_expose (f : P.base →ₗ[E.R] Block P.native J) (d)
    (hf : ∀ x, (Block P.native J).p d (f x) = f x) (w) :
    (Block (P.germ .laurent) J).p d (P.expose f w) = P.expose f w :=
  (P.germ _).read_ext (fun s _ D _ => by
    rw [Sys.read_p,P.read_expose]
    split
    · rfl
    next n =>
      have e : (P.native.read J (wide P.le D) s).comp f = 0 :=
        LinearMap.ext fun x => by
          rw [LinearMap.comp_apply,← hf x,P.native.read_p,ite_eq_right n]; rfl
      rw [e,P.project_zero])

theorem d_expose (f : P.base →ₗ[E.R] Block P.native J)
    (hf : ∀ x, (Block P.native J).d (f x) = 0) (w) :
    (Block (P.germ .laurent) J).d (P.expose f w) = 0 :=
  (P.germ _).read_ext (fun s l D a => by
    let q i := (P.native.read J (wide P.le D) (s.erase i)).comp f
    have z : ∑ i ∈ s, Cell.sign s i • q i = 0 :=
      LinearMap.ext fun x => by
        simp only [LinearMap.sum_apply, LinearMap.smul_apply, q, LinearMap.comp_apply]
        rw [← P.native.read_d (wide P.le D) l a,hf,map_zero]; rfl
    rw [Sys.read_d _ D l a,map_zero]
    have e := congrArg (P.projectAt _ w) z
    rw [map_sum,map_zero] at e
    refine Eq.trans ?_ e
    exact Finset.sum_congr rfl (fun i _ => by rw [map_zsmul,P.read_expose]; rfl))

abbrev home : P.seed →+ P.base := P.split.back P.reflects

theorem back_project (f : P.base →ₗ[E.R] P.Lc D.val.test) (w) :
    P.relay.back D (P.project _ f w) = f (P.home w) :=
  (P.ready D).unique P.split ((P.ready D).recall _ _)
    ((P.fil _).recall_emit _ P.reflects.stone _ (P.split.rel_back ..))

theorem back_expose (f : P.base →ₗ[E.R] Block P.native J) (w) (D s) :
    P.relay.back D ((P.germ .laurent).read J D s (P.expose f w)) =
      P.native.read J (wide P.le D) s (f (P.home w)) := by
  rw [P.read_expose,P.back_project]
  rfl

end Press

/-- Stock is large enough for the nominal and all Laurent spaces. -/
structure Runs (B : Album W) (M : Coef) (v : VPlace) (s : Stock E) : Prop where
  wfull : s.T.Full (fun _ => W.val M)
  lfull (X) : s.T.Full (fun _ => (B.curve M X).L v)

theorem runs_large (B : Album W) (M v) :
    ∃ κ, ∀ s : Stock E, κ ≤ s.size → Runs B M v s := by
  let Y := (X : Test) × (B.curve M X).L v
  refine ⟨max (Cardinal.mk (W.val M)) (Cardinal.mk Y), fun s h => ?_⟩
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp h
  refine ⟨s.T.full (.of_forall fun _ => h₁),fun X => s.T.full (.of_forall fun _ => ?_)⟩
  have inj : Injective (fun x : (B.curve M X).L v => (⟨X,x⟩ : Y)) := by intro x y e; simpa using e
  exact le_trans (Cardinal.mk_le_of_injective inj) h₂

end OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct
