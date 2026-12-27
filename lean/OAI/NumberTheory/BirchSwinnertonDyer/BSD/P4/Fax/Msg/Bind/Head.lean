module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax.Msg.Row
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax.Msg.Bind.Tape
import OAI.NumberTheory.BirchSwinnertonDyer.Tag

/-!
# Reading in a local gauge

Use a continuous section of the places at p to trivialize the
primary on a pinned axis at an away sensor. Choose the same
section for all axes, so edge packets become controlled by local
elements.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory _root_.Matrix Matrix

namespace BSD.P4.Fax.Msg.Bind

open P2 SharedCat

variable {R : Realization} [R.World] {I : Type} [Finite I] [LinearOrder I]
variable {m : Msg} {ℓ : Nat.Primes}

structure Head (_b : m.Bind ℓ) where
  h : GQ → GQ
  continuous : Continuous h
  right (g) {k} : k ∈ (Place.finite m.p).decomp → h (g*k) = h g
  covers (g) : (h g)⁻¹ * g ∈ (Place.finite m.p).decomp

namespace Head

variable {b : m.Bind ℓ} (H : b.Head)

abbrev D (g : GQ) := m.act ℓ ((H.h g)⁻¹)

abbrev red (S : Sense R ℓ I) := PadicInt.toZModPow (p := ℓ) S.n

variable {S : Sense R ℓ I}

abbrev img (S : Sense R ℓ I) (r : m.Ch ℓ) (g : GQ) :=
  (r * H.D g).map (red S)

variable (v : Page S) (t : STw ℓ I) (i : I) (c : ℝ)

def readSlot (r : m.Ch ℓ) : v.slot (m.word i c) ⟶ v.slot 1 :=
  m.tone v i _ _ (H.img S r)

def out (r) := v.read t (H.readSlot v i c r)


variable {v i}

omit [R.World] [Finite I] [LinearOrder I] in
lemma note {J K : Type} [Finite J] [Finite K] {f : GQ → Matrix J K ℤ_[ℓ]} (hf : Continuous f) :
    m.Note (fun g => (f (H.h g)).map (red S)) where
  lcd := by
    exact (IsLocallyConstant.iff_continuous _).mpr (continuous_matrix (fun i j => (PadicInt.continuous_toZModPow S.n).comp
      ((hf.comp H.continuous).matrix_elem i j)))
  right _ _ kh := by rw [H.right _ kh]

omit [R.World] [Finite I] [LinearOrder I] in
lemma note_img (r) : m.Note (H.img S r) :=
  H.note (S := S) ((continuous_const (y := r)).matrix_mul ((m.A.obj.continuous_act ℓ).comp continuous_inv))

variable (e : m.Ear v i)
include e

lemma visible {K} (r) (k : K (m.key i 0)) :
    Visible K (H.readSlot v i c r) (fun g => H.img S r (g i)) :=
  e.visible (axial ..) (by simp) (H.note_img _) k

lemma vis (r) :
    Visible (m.pinScene i) (H.readSlot v i c r) (fun g => H.img S r (g i)) :=
  H.visible c e _ (scene_pin ..)

@[reassoc]
lemma turn {u w} (e' : m.Ear w i) (k : v.Turn t w u) (r) :
    k.hom _ ≫ H.out w u i c r = H.out v t i c r ≫ k.hom 1 :=
  e.turn_hear e' (axial ..) (by simp) (H.note_img _) k


@[reassoc]
lemma cut {q} (l : c ≤ q) (r) :
    v.read t (readCoeff S v.ps (m.word i c) (m.word i q) m.cutMatrix) ≫
      H.out v t i q r = H.out v t i c r := by
  refine (Page.read_read ..).trans (congrArg _ (Visible.eq e.accurate
    ((Visible.coeff (m.cutAvail i l) (.inl rfl)).comp (H.vis q e r))
    (H.vis c e r) (fun g _ => ?_)))
  rw [cutMatrix,Matrix.castInt_one,Matrix.mul_one]

omit e in
def unwind (H : b.Head) (v : Page S) (t : STw ℓ I) (i : I) (c : ℝ) :
    v.sec t (m.word i c) ⟶ v.sec t (m.word i c) :=
  m.hear v t i _ _ fun g => (H.D g).map (red S)

lemma factor (r) :
    H.out v t i c r = H.unwind v t i c ≫ m.row v t i c (r.map (red S)) := by
  symm
  refine (Page.read_read ..).trans (congrArg _ (Visible.eq e.accurate
    ((e.visible (axial m i c) (axial m i c) (H.note
      ((m.A.obj.continuous_act ℓ).comp continuous_inv)) (scene_pin ..)).comp
      (e.patch (axial ..) (y := 1) (by simp) _))
    (H.vis c e r) (fun g _ => ?_)))
  rw [img,Matrix.map_mul]

  rfl

lemma mono_unwind : Mono (H.unwind v t i c) := by
  let f := m.hear v t i (m.word i c) (m.word i c) fun g =>
    (m.act ℓ (H.h g)).map (red S)
  have h : H.unwind v t i c ≫ f = 𝟙 _ := by
    rw [← Page.read_id]
    refine (Page.read_read ..).trans (congrArg _ (Visible.eq e.accurate
      ((e.visible (axial m i c) (axial m i c) (H.note
        ((m.A.obj.continuous_act ℓ).comp continuous_inv)) (scene_pin ..)).comp
        (e.visible (axial ..) (axial m i c) (H.note (m.A.obj.continuous_act ℓ)) (scene_pin ..)))
      .id (fun g _ => ?_)))
    rw [← Matrix.map_mul]
    simp [← map_mul]
  exact mono_of_mono_fac h

variable {t c}

lemma ext_zero {X} {x : X ⟶ v.sec t (m.word i c)}
    (h : ∀ r, x ≫ H.out v t i c r = 0) :
    x = 0 := by
  have := H.mono_unwind t c e
  rw [← cancel_mono (H.unwind v t i c), Limits.zero_comp]
  apply e.row_zero
  intro u
  let r : m.Ch ℓ := u.map (fun a => a.val)
  have : r.map (red S) = u := by
    ext; simp [r,red]
  rw [← this,Category.assoc, ← H.factor t c e,h]


lemma ext {X} {x y : X ⟶ v.sec t (m.word i c)}
    (h : ∀ r, x ≫ H.out v t i c r = y ≫ H.out v t i c r) : x = y := by
  rw [← sub_eq_zero]
  exact H.ext_zero e (fun r => by rw [Preadditive.sub_comp,h,sub_self])

def trace {X} (x : X ⟶ v.sec t (m.word i c)) : m.Ch ℓ →+ (X ⟶ v.sec t 1) where
  toFun r := x ≫ H.out v t i c r
  map_zero' := by
    rw [H.factor t c e,Matrix.map_zero _ (map_zero _),
      row,e.tap_zero t (axial ..) (by simp)]
    simp
  map_add' r s := by
    rw [H.factor t c e,H.factor t c e,H.factor t c e,
      Matrix.map_add _ (map_add _)]
    unfold row
    rw [e.tap_add t (axial ..) (by simp), Preadditive.comp_add,Preadditive.comp_add]

@[simp] lemma trace_apply {X} (x : X ⟶ v.sec t (m.word i c)) (r) :
    H.trace e x r = x ≫ H.out v t i c r := rfl


lemma through_π {X} (x y : X ⟶ v.sec t (m.word i c))
    (h : x ≫ v.read t (readCoeff S v.ps (m.word i c) (lamp i c) b.toUnit.πMatrix) =
        y ≫ v.read t (readCoeff S v.ps (m.word i c) (lamp i c) b.toUnit.πMatrix))
    (r : m.Ch ℓ) :
    x ≫ H.out v t i c (r * b.U) = y ≫ H.out v t i c (r * b.U) := by
  let f := m.tap v t i (lamp i c) 1 ((r * b.v).map (red S))
  have rel : v.read t (readCoeff S v.ps (m.word i c) (lamp i c) b.toUnit.πMatrix) ≫ f =
      H.out v t i c (r * b.U) := by
    refine (Page.read_read ..).trans (congrArg _ (Visible.eq e.accurate
      ((Visible.coeff (b.toUnit.πAvail i c) (.inl rfl)).comp
        (e.patch (by simp [lamp]) (y := 1) (by simp) _))
      (H.vis c e _) (fun g _ => ?_)))
    have : b.π.map (red S) = b.toUnit.πMatrix.castInt _ :=
      Matrix.ext fun _ _ => map_intCast (red S) _
    rw [← this, ← Matrix.map_mul, img, U,
      ← Matrix.mul_assoc r, Matrix.mul_assoc _ b.π,b.π_act]
  rw [← rel, ← Category.assoc,h,Category.assoc]


variable (t c)

lemma send {d} (paid : m.Paid d) (r : m.Ch ℓ) :
    v.read t (m.send S v.ps i c d) ≫ H.out v t i c (r * b.U) =
    v.read t (m.send S v.ps i c d) ≫ H.out v t i c r := by
  unfold out
  rw [Page.read_read,Page.read_read]
  have u := visible_send paid b.ne e.listens c (scene_pin ..)
  refine congrArg _ (Visible.eq e.accurate (u.comp (H.vis c e _))
    (u.comp (H.vis c e _)) (fun g _ => ?_))
  have eq : H.D (g i) * m.column ℓ d (g i) = d • b.v := by
    rw [b.column paid,Matrix.mul_smul, ← Matrix.mul_assoc, D, ← map_mul,b.act_v (H.covers _)]
  rw [img,img, ← Matrix.map_mul, ← Matrix.map_mul,
    Matrix.mul_assoc (r*b.U),Matrix.mul_assoc r (H.D _),eq,
    Matrix.mul_smul,Matrix.mul_smul,Matrix.mul_assoc,U,Matrix.mul_assoc,b.π_v,Matrix.mul_one]


omit e in
def shutterImg (S : Sense R ℓ I) (P : m.Sq ℓ) (g : GQ) :=
  (m.act ℓ (H.h g) * (P * H.D g)).map (red S)

omit e in
def shutter (v : Page S) (i : I) (c : ℝ) (P : m.Sq ℓ) :
    v.slot (m.word i c) ⟶ v.slot (m.word i c) :=
  m.tone v i _ _ (H.shutterImg S P)

lemma shutter_visible {K : WKey I → Prop} (k : K (m.key i 0)) (P) :
    Visible K (H.shutter v i c P) (fun g => H.shutterImg S P (g i)) := by
  have w := m.A.obj.continuous_act ℓ
  exact e.visible (axial ..) (axial ..)
    (H.note (w.mul ((continuous_const (y := P)).mul (w.comp continuous_inv)))) k

lemma shutter_out (P) (r) :
    v.read t (H.shutter v i c P) ≫ H.out v t i c r = H.out v t i c (r * P) := by
  refine (Page.read_read ..).trans (congrArg _ (Visible.eq e.accurate
    ((H.shutter_visible c e (scene_pin ..) _).comp (H.vis c e r))
    (H.vis c e _) (fun g _ => ?_)))
  rw [shutterImg,img,img, ← Matrix.map_mul,
    Matrix.mul_assoc, ← Matrix.mul_assoc (H.D _),
    D, ← map_mul, inv_mul_cancel,map_one,Matrix.one_mul,Matrix.mul_assoc]

lemma insert {X} (x : X ⟶ v.sec t (m.word i c)) {L : b.Lane}
    (dom : L.Dom (H.trace e x)) :
    x ≫ v.read t (H.shutter v i c L.P) = x :=
  H.ext e (fun r => by rw [Category.assoc,H.shutter_out t c e]; exact dom.project r)


abbrev path (g r : GQ) := (H.h r)⁻¹ * (r/g) * H.h g

/-- Read through an edge with departure `i`, arrival `j`.
By the shutter we need only know the matrix of transport
(on a lane) on that lane's domain. -/
lemma transfer {u j c'} (e' : m.Ear v j)
    {K A} (acc : S.Accurate K v.ps A) (ki : K (m.key i 0)) (kj : K (m.key j 0))
    {d} (f : Sat (v.slot (m.word i c)) (v.slot (m.word j c')) d)
    (sf : S.Shows K f (fun g => (m.act ℓ (g j / g i)).map (red S)))
    (hd : 0 ≤ d) (p : t + d ≤ u) (fee : v.Turn t v u)
    {X} (x : X ⟶ v.sec t (m.word i c)) {L : b.Lane}
    (dom : L.Dom (H.trace e x))
    (r s : m.Ch ℓ)
    (label : ∀ g, A g →
      (r * m.act ℓ (H.path (g i) (g j)) * L.P).map (red S) = (s * L.P).map (red S)) :
    x ≫ v.sendUp t u f p ≫ H.out v u j c' r =
    x ≫ H.out v t i c s ≫ fee.hom 1 := by
  have eq :
      (f.append (H.readSlot v j c' r)).prepend (H.shutter v i c L.P) =
      (Sat.ofNat (H.shutter v i c L.P ≫ H.readSlot v i c s)).relax hd := by

    have vp := H.shutter_visible c e ki L.P
    refine acc.eq (vp.prepend (Visible.append sf (H.visible c' e' r kj)))
      ((vp.comp (H.visible c e s ki)).shows.relax _) (fun g hg => ?_)
    rw [shutterImg,img,img, ← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_mul]
    have rel := congrArg (· * (H.D (g i)).map (red S)) (label g hg)
    rw [← Matrix.map_mul, ← Matrix.map_mul, path,map_mul,map_mul] at rel
    simp only [D, ← Matrix.mul_assoc] at *
    rw [rel, Matrix.mul_assoc s (m.act ℓ _), ← map_mul, inv_mul_cancel,map_one,Matrix.mul_one]
  rw [← H.insert t c e x dom]
  simp only [out,Category.assoc]
  rw [Page.sendUp_read, Page.read_sendUp, eq, Page.sendUp_relax_ofNat, ← Page.read_read,
    Category.assoc]

end Head
end BSD.P4.Fax.Msg.Bind

end OAI.NumberTheory.BirchSwinnertonDyer
