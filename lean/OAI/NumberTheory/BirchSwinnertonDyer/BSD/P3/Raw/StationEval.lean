module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Complex
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Reading
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Listen
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Emit
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.AmbientMap


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw


open _root_.CategoryTheory CategoryTheory Limits SharedCat

variable {C : P4.Context} {D E F : Sheet C}
variable {n m k : Node}

namespace Sheet

variable (D : Sheet C) (a : Wheel C n)
  {ι : Type*} {X : ModuleCat.{0} ℤ} {N : FAb}

lemma emit_zero :
    D.emit a N (fun _ => (0 : X ⟶ N.obj)) = 0 := by
  rw [emit_const, Functor.map_zero, zero_comp]

lemma emit_sum (s : Finset ι) {f : ι → Paint → (X ⟶ N.obj)}
    (hf : ∀ i ∈ s, ∀ x, n.Label a.val.face (fun p => f i p x)) :
    D.emit a N (fun p => ∑ i ∈ s, f i p) = ∑ i ∈ s, D.emit a N (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (D.emit_zero a (X := X) (N := N))
  | @insert i s hi ih =>
    rw [Finset.forall_mem_insert] at hf
    simp only [Finset.sum_insert hi]
    rw [← ih hf.2, D.emit_add a hf.1]
    intro x
    simp only [ModuleCat.hom_sum, LinearMap.sum_apply]
    exact .sum fun i hi => hf.2 i hi x

lemma emit_zsmul {f : Paint → (X ⟶ N.obj)}
    (hf : ∀ x, n.Label a.val.face (fun p => f p x)) (z : ℤ) :
    D.emit a N (fun p => z • f p) = z • D.emit a N f := by
  refine (congrArg (D.emit a N) (show (fun p => z • f p) = (fun p => (z • 𝟙 X) ≫ f p)
    from funext fun p => by rw [Preadditive.zsmul_comp, Category.id_comp])).trans ?_
  rw [← map_emit D a _ hf, D.W.map_zsmul, D.W.map_id, Preadditive.zsmul_comp, Category.id_comp]

end Sheet

variable {j : ℕ}

namespace Station
variable (X : Station n) (D : Sheet C)

/-- The labelled-cochain reading into untwisted raw sections. -/
def emit (a : Wheel C n) (u : Fin (j+1) → ℝ) :
    D.W.obj (X.ambient.X j) ⟶ (D.V a).obj X.A :=
  D.emit a X.A (X.listen a.val.face a.val.root u)

/-- Reading into the system. -/
def read (a : Wheel C n) (u : Fin (j+1) → ℝ) (_hu : ∀ k, u k ∈ a.val.face) :
    D.W.obj (X.ambient.X j) ⟶ (X.system D).obj a :=
  X.emit D a u ≫ (X.transport.split (D.venue n) a).π

lemma read_force (hx : X.seat.full = true) (D : Sheet C) (a : Wheel C n)
    (u : Fin (j+1) → ℝ) (hu : ∀ k, u k ∈ a.val.face) :
    (X.force hx).read D a u hu =
      D.emit a X.A (X.listen a.val.face a.val.root u) :=
  Category.comp_id _

end Station

variable {X : Station n} {Y : Station m}

@[reassoc] lemma Route.emit_naturality (r : Route X Y)
    (D : Sheet C) {a : Wheel C n} {b : Wheel C m} (h : a.val ≤ b.val)
    (u : Fin (j+1) → ℝ) (hu : ∀ k, u k ∈ a.val.face) :
    X.emit D a u ≫ (move (le_refl D) r.change.le h).app X.A ≫
      D.act b (r.turn b.val.face a.val.root b.val.root) =
    D.W.map (r.ambient.f j) ≫ Y.emit D b u := by
  unfold Station.emit
  have hx := X.label_listen a.val.root_mem hu
  have hy := Y.label_listen b.val.root_mem (fun k => h.1 (hu k))
  rw [Sheet.emit_move_assoc _ _ _ hx, Sheet.inc_refl, NatTrans.id_app,
    Category.id_comp,
    D.emit_act _ (fun x => (hx x).mono r.change.le h.1)
      (r.label_turn (h.1 a.val.root_mem) b.val.root_mem),
    D.map_emit _ _ hy]
  exact congrArg _ (funext (r.listen_naturality h.1 a.val.root_mem b.val.root_mem hu)).symm

@[reassoc]
lemma Route.read_naturality (r : Route X Y) (D : Sheet C) (a : Wheel C n)
    (u : Fin (j+1) → ℝ) (hu : ∀ k, u k ∈ a.val.face) :
    X.read D a u hu ≫ (r.systemMap D).app a =
      D.W.map (r.ambient.f j) ≫ Y.read D (a.up r.change.le) u hu := by
  unfold Station.read
  have e := r.emit_naturality D (a := a) (b := a.up r.change.le) le_rfl u hu
  rw [Category.assoc]
  erw [r.transport.π_app (Sheet.flow le_rfl r.change.le), ← Category.assoc,
    e, Category.assoc]

namespace Station
variable (X)

@[reassoc]
lemma read_inc (d : D ≤ E) (a : Wheel C n)
    (u : Fin (j+1) → ℝ) (hu : ∀ k, u k ∈ a.val.face) :
    X.read D a u hu ≫ (X.systemInc d).app a =
      (Sheet.inc d).app _ ≫ X.read E a u hu := by
  unfold read systemInc
  rw [Category.assoc, Transport.π_flow]
  exact Sheet.emit_move_assoc d le_rfl (le_refl a.val) (X.label_listen a.val.root_mem hu) _

variable (D : Sheet C)

@[reassoc]
lemma emit_arrow {a b : Wheel C n} (h : a ≤ b)
    (u : Fin (j+1) → ℝ) (hu : ∀ k, u k ∈ a.val.face) :
    X.emit D a u ≫ X.transport.arrow (D.venue n) h = X.emit D b u := by
  rw [Transport.arrow, Sheet.venue_res]
  refine ((Route.refl X).emit_naturality D _ u hu).trans ?_
  rw [Route.refl_ambient, HomologicalComplex.id_f, D.W.map_id, Category.id_comp]

@[reassoc]
lemma read_ι (a : Wheel C n)
    (u : Fin (j+1) → ℝ) (hu : ∀ k, u k ∈ a.val.face) :
    X.read D a u hu ≫ (X.transport.split (D.venue n) a).ι = X.emit D a u := by
  rw [read, Category.assoc, IdemSplit.π_ι, ← Transport.arrow_self]
  exact X.emit_arrow D _ u hu

@[reassoc]
lemma read_res {a b : Wheel C n} (f : a ⟶ b)
    (u : Fin (j+1) → ℝ) (hu : ∀ k, u k ∈ a.val.face) :
    X.read D a u hu ≫ (X.system D).map f =
      X.read D b u (fun k => (leOfHom f).1 (hu k)) := by
  unfold read system
  rw [Category.assoc, Transport.π_map, X.emit_arrow_assoc _ _ u hu]

lemma d_emit (a : Wheel C n)
    (u : Fin (j+2) → ℝ) (hu : ∀ k, u k ∈ a.val.face) :
    D.W.map (X.ambient.d j ↑(j+1)) ≫ X.emit D a u =
      ∑ k : Fin (j+2), ((-1 : ℤ) ^ k.val) • X.emit D a (u ∘ k.succAbove) := by
  have hl (k : Fin (j+2)) := X.label_listen (e := u ∘ k.succAbove) a.val.root_mem (fun _ => hu _)
  unfold emit
  rw [D.map_emit _ _ (X.label_listen a.val.root_mem hu), funext (X.listen_d a.val.root_mem hu), D.emit_sum]
  · exact Finset.sum_congr rfl fun k _ => D.emit_zsmul a (hl k) _
  · intro k _ x
    simp only [ModuleCat.hom_zsmul]
    exact (hl k x).map _

lemma d_read (a : Wheel C n)
    (u : Fin (j+2) → ℝ) (hu : ∀ k, u k ∈ a.val.face) :
    D.W.map (X.ambient.d j ↑(j+1)) ≫ X.read D a u hu =
      ∑ k : Fin (j+2), ((-1 : ℤ) ^ k.val) • X.read D a (u ∘ k.succAbove) (fun _ => hu _) := by
  unfold read
  rw [← Category.assoc, X.d_emit _ _ _ hu, Preadditive.sum_comp]
  exact Finset.sum_congr rfl fun k _ => Preadditive.zsmul_comp ..

abbrev reading : Reading D.W X.ambient (X.system D) where
  neg := X.neg
  read a := X.read D a
  natural v := X.read_res D v
  d a := X.d_read D a

end Station

namespace Sheet

abbrev CW (D : Sheet C) :=
  D.PW.mapHomologicalComplex (ComplexShape.up ℤ)

abbrev cinc (d : D ≤ E) : D.CW ⟶ E.CW :=
  (pinc d).mapHomologicalComplex _

lemma pinc_refl (D : Sheet C) : pinc (le_refl D) = 𝟙 _ := by
  rw [pinc, inc_refl, Functor.whiskerRight_id']

lemma pinc_trans (d : D ≤ E) (e : E ≤ F) : pinc (d.trans e) = pinc d ≫ pinc e := by
  simp only [pinc, ← inc_inc d e, Functor.whiskerRight_comp]

lemma cinc_refl (D : Sheet C) : cinc (le_refl D) = 𝟙 _ := by
  unfold cinc
  rw [pinc_refl]
  rfl

lemma cinc_trans (d : D ≤ E) (e : E ≤ F) : cinc (d.trans e) = cinc d ≫ cinc e := by
  unfold cinc
  rw [pinc_trans d e]
  rfl

end Sheet

namespace Station

variable (X)

/-- Evaluation from wired homogeneous Galois cochains to the station
complex on J. -/
def eval (D : Sheet C) (J) : D.CW.obj X.ambient ⟶ X.complex D J :=
  (X.reading D).eval (X.fold D) J

@[reassoc]
lemma eval_π (D : Sheet C) (J) (s : Faces J) (h : s.val.card = j+1) :
    (X.eval D J).f j ≫ faceCochain.π (-1) J (X.faces D) j s =
      (X.reading D).face (X.fold D) s.val (FaceRead.vertices s.val h)
        (FaceRead.mem _ _) :=
  (X.reading D).eval_π _ _ _ h

@[reassoc]
lemma eval_proj (D : Sheet C) (J) (s : Faces J) (h : s.val.card = j+1)
    (a : Wheel C n) (ha : s.val ⊆ a.val.face) :
    (X.eval D J).f j ≫ faceCochain.π (-1) J (X.faces D) j s ≫ X.proj D a ha =
      Pro.const.map (X.read D a (FaceRead.vertices s.val h)
        (fun k => ha (FaceRead.mem _ _ k))) := by
  rw [X.eval_π_assoc _ _ _ h]
  exact (X.reading D).face_proj (X.fold D) _ _ _ a ha

@[reassoc]
lemma eval_omit (D : Sheet C) {I J} (h : I ⊆ J) :
    X.eval D J ≫ X.omit D h = X.eval D I :=
  (X.reading D).eval_res (X.fold D) h

@[reassoc]
lemma eval_inc (d : D ≤ E) (J) :
    X.eval D J ≫ X.complexInc d J =
      (Sheet.cinc d).app X.ambient ≫ X.eval E J :=
  (X.reading D).eval_wire (X.fold D) (X.reading E) (X.fold E) le_rfl
    (X.systemInc d) (Sheet.inc d) (fun a => X.read_inc d a) J

end Station

@[reassoc]
lemma Route.eval_natural (r : Route X Y) (D : Sheet C) (J) :
    X.eval D J ≫ r.complexMap D J =
      D.CW.map r.ambient ≫ Y.eval D J :=
  (X.reading D).eval_natural (X.fold D) (Y.reading D) (Y.fold D) r.change.le
    (r.systemMap D) r.ambient (fun a => r.read_naturality D a) J

abbrev Dial.ambient {H Q : Type} [Group H] [TopologicalSpace H]
    [Group Q] [TopologicalSpace Q] {ι : H →ₜ* Q}
    {T : Type} [Group T] [TopologicalSpace T] (r : Dial ι T) :=
  FRep.resFunctor r.hom ⋙ FRep.incl H ⋙ Common.CRep.ambientFunctor ℤ ι

namespace Seat

variable {H Q : Type} [Group H] [TopologicalSpace H] [Group Q] [TopologicalSpace Q]
  {ι : H →ₜ* Q} {T : Type} [Group T] [TopologicalSpace T]
  (s : Seat n ι) (D : Sheet C) (r : Dial ι T)
  {L M N : FRep T}

lemma coeff_ambient (f : M ⟶ N) :
    (s.coeff r f).ambient = r.ambient.map f := rfl

abbrev eval (J) : r.ambient ⋙ D.CW ⟶ s.complex D r J where
  app N := (s.station r N).eval D J
  naturality _ _ f := ((s.coeff r f).eval_natural D J).symm

lemma eval_omit {I J} (h : I ⊆ J) :
    s.eval D r J ≫ s.omit D r h = s.eval D r I :=
  NatTrans.ext (funext fun N => (s.station r N).eval_omit D h)

variable {D}

lemma eval_inc (d : D ≤ E) (J) :
    s.eval D r J ≫ s.complexInc r d J =
      Functor.whiskerLeft _ (Sheet.cinc d) ≫ s.eval E r J :=
  NatTrans.ext (funext fun N => (s.station r N).eval_inc d J)

end Seat

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw
