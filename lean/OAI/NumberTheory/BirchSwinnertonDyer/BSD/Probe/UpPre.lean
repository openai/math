module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Up.UpLogic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Sheafify

/-!
# Ultraproduct presheaves

Here using **total** sequences of sections. Thus, when comparing
to a partial-section convention, use presheaves with nonempty values.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Filter
open scoped ENNReal NNReal

namespace BSD.Probe

universe u
variable {P : Probe.{u}} {F : Ultrafilter ℕ} {w : ℕ → ℝ≥0}
  {U V : (P.upScale F w).C}

open Up

namespace Pre

@[instance_reducible] def ultra (F : Ultrafilter ℕ) (w : ℕ → ℝ≥0)
    (X : ℕ → P.Pre) : (P.upScale F w).Pre where
  val U := DSeq F (fun n => X n (U n))
  res f x := DSeq.mk fun n => (X n).res (run f n) (x.run n)
  res_id {U} x := by
    refine Eq.trans ?_ (DSeq.mk_run x)
    rw [DSeq.mk_eq]
    filter_upwards [run_id U] with n e
    rw [e]; simp
  res_comp f g x := by
    rw [DSeq.mk_eq]
    filter_upwards [run_comp f g,
      DSeq.run_mk F (fun n => (X n).res (run g n) (x.run n))] with n e h
    rw [e,h]; simp

variable {X Y Z : ℕ → P.Pre}

def pack (X : ℕ → P.Pre) (U : (P.upScale F w).C) (x : ∀ n, X n (U n)) :
    ultra F w X U := DSeq.mk x


def unpack (x : ultra F w X U) : ∀ n, X n (U n) := DSeq.run x

@[simp] theorem pack_eq {x y : ∀ n, X n (U n)} :
    pack X U x = pack X U y ↔ ∀ᶠ n in F, x n = y n := DSeq.mk_eq

@[simp] theorem pack_unpack (x : ultra F w X U) :
    pack X U (unpack x) = x := DSeq.mk_run x

theorem unpack_pack (X : ℕ → P.Pre) (U : (P.upScale F w).C) (x : ∀ n, X n (U n)) :
    ∀ᶠ n in F, unpack (pack X U x) n = x n := DSeq.run_mk F x

theorem pack_surj (x : ultra F w X U) : ∃ y, pack X U y = x := ⟨_,pack_unpack _⟩

theorem res_pack (X : ℕ → P.Pre) (f : V ⟶ U) (x : ∀ n, X n (U n)) :
    (ultra F w X).res f (pack X U x) = pack X V (fun n => (X n).res (run f n) (x n)) :=
  DSeq.mk_eq.mpr ((unpack_pack X U x).mono fun _ h => congrArg _ h)

@[simp] theorem res_pack_arrow (X : ℕ → P.Pre) (f : ∀ n, V n ⟶ U n) (x : ∀ n, X n (U n)) :
    (ultra F w X).res (arrow f) (pack X U x) = pack X V (fun n => (X n).res (f n) (x n)) := by
  rw [res_pack,pack_eq]
  filter_upwards [run_arrow f] with n e
  rw [e]


/-- Give a morphism by a rule on represented sections. -/
def packLift {Z : (P.upScale F w).Pre}
    (φ : ∀ U, (∀ n, X n (U n)) → Z U)
    (congr : ∀ U x y, (∀ᶠ n in F, x n = y n) → φ U x = φ U y)
    (res : ∀ {U V : (P.upScale F w).C} (f : ∀ n, V n ⟶ U n) x,
      Z.res (arrow f) (φ U x) = φ V (fun n => (X n).res (f n) (x n))) :
    Hom (ultra F w X) Z where
  app x := φ _ (unpack x)
  natural f x := by
    rw [← arrow_run f,res]
    apply congr
    rw [←pack_eq,pack_unpack,←res_pack_arrow,pack_unpack]

@[simp] theorem packLift_pack {Z : (P.upScale F w).Pre}
    (φ : ∀ U, (∀ n, X n (U n)) → Z U) (c) (r) (x : ∀ n, X n (U n)) :
    packLift φ c r (pack X U x) = φ U x :=
  c _ _ _ (unpack_pack X U x)

def ultraMap (F : Ultrafilter ℕ) (w : ℕ → ℝ≥0)
    (f : ∀ n, Hom (X n) (Y n)) :
    Hom (ultra F w X) (ultra F w Y) :=
  packLift (fun U x => pack Y U (fun n => f n (x n)))
    (fun _ _ _ h => pack_eq.mpr (h.mono fun _ e => congrArg _ e))
    (by simp)

@[simp] theorem ultraMap_pack (f : ∀ n, Hom (X n) (Y n)) (x : ∀ n, X n (U n)) :
    ultraMap F w f (pack X U x) = pack Y U (fun n => f n (x n)) := by simp [ultraMap]


theorem ultraMap_locInj {f : ∀ n, Hom (X n) (Y n)}
    (h : ∀ᶠ n in F, LocInj (f n)) :
    LocInj (ultraMap F w f) := by
  intro U x y e
  obtain ⟨x,rfl⟩ := pack_surj x
  obtain ⟨y,rfl⟩ := pack_surj y
  rw [ultraMap_pack,ultraMap_pack,pack_eq] at e
  simp only [res_pack,pack_eq]
  exact transfer_loc (fun n {_} g => (X n).res g (x n) = (X n).res g (y n))
    ((h.and e).mono fun _ a => a.1 a.2)

theorem ultraMap_locSurj_of {f : ∀ n, Hom (X n) (Y n)}
    (h : ∀ᶠ n in F, LocSurj (f n))
    (ne : ∀ n U, Nonempty (Y n U) → Nonempty (X n U)) :
    LocSurj (ultraMap F w f) := by
  intro U y
  obtain ⟨y,rfl⟩ := pack_surj y
  apply (transfer_loc (fun n {_} g => ∃ x, f n x = (Y n).res g (y n))
    (h.mono fun n hn => hn (y n))).mono
  intro V g hg
  obtain ⟨x,hx⟩ := eventually_choose
    (fun n => (ne n (V n) ⟨(Y n).res (run g n) (y n)⟩).some) hg
  exact ⟨pack X V x,by simpa [res_pack] using hx⟩

theorem ultraMap_locSurj {f : ∀ n, Hom (X n) (Y n)}
    (h : ∀ n, LocSurj (f n)) : LocSurj (ultraMap F w f) := by
  apply ultraMap_locSurj_of (Eventually.of_forall h)
  rintro n U ⟨y⟩

  obtain ⟨V,_,⟨x,_⟩,_⟩ := (h n y).small zero_lt_one
  exact ⟨(X n).res (P.k.nonempty_hom U V).some x⟩

theorem ultraMap_locIso {f : ∀ n, Hom (X n) (Y n)}
    (h : ∀ n, LocIso (f n)) : LocIso (ultraMap F w f) :=
  ⟨ultraMap_locSurj (fun n => (h n).surj),
    ultraMap_locInj (Eventually.of_forall fun n => (h n).inj)⟩

end Pre

/-! ### Abelians -/

namespace DSeq

variable {A : ℕ → Type u} [∀ n, AddCommGroup (A n)]

instance : Zero (DSeq F A) := ⟨mk (fun _ => 0)⟩
instance : Add (DSeq F A) := ⟨fun x y => mk (fun n => x.run n + y.run n)⟩
instance : Neg (DSeq F A) := ⟨fun x => mk (fun n => -x.run n)⟩

theorem add_mk (x y : ∀ n, A n) : mk (F := F) x + mk y = mk (fun n => x n + y n) := by
  apply mk_eq.mpr
  filter_upwards [run_mk F x,run_mk F y] with n a b
  rw [a,b]

theorem neg_mk (x : ∀ n, A n) : -mk (F := F) x = mk (fun n => -x n) :=
  mk_eq.mpr ((run_mk F x).mono fun _ e => congrArg Neg.neg e)


theorem zero_mk : (0 : DSeq F A) = mk (fun _ => 0) := rfl

instance : AddCommGroup (DSeq F A) where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc x y z := by
    rw [←mk_run x, ←mk_run y, ←mk_run z]
    simp only [add_mk,add_assoc]
  add_comm x y := by
    rw [←mk_run x, ←mk_run y]
    simp only [add_mk,add_comm]
  add_zero x := by
    rw [←mk_run x,zero_mk,add_mk]
    simp
  zero_add x := by
    rw [←mk_run x,zero_mk,add_mk]
    simp
  neg_add_cancel x := by
    rw [←mk_run x,zero_mk,neg_mk,add_mk]
    simp

end DSeq

namespace PreAb

@[instance_reducible] def ultra (F : Ultrafilter ℕ) (w : ℕ → ℝ≥0)
    (X : ℕ → P.PreAb) : (P.upScale F w).PreAb where
  toPre := Pre.ultra F w (fun n => (X n).toPre)
  addGroup U := (inferInstance : AddCommGroup (DSeq F (fun n => X n (U n))))
  res_add {U V} f x y := by
    change DSeq.mk (fun n => (X n).res (run f n) (DSeq.run (DSeq.mk (F := F)
        (fun m => DSeq.run x m + DSeq.run y m)) n)) =
      DSeq.mk (fun n => (X n).res (run f n) (DSeq.run x n)) +
      DSeq.mk (fun n => (X n).res (run f n) (DSeq.run y n))
    rw [DSeq.add_mk,DSeq.mk_eq]
    filter_upwards [DSeq.run_mk F (fun n => DSeq.run x n + DSeq.run y n)] with n e
    rw [e]
    simp

variable {X Y Z : ℕ → P.PreAb}

def pack (X : ℕ → P.PreAb) (U : (P.upScale F w).C) (x : ∀ n, X n (U n)) :
    ultra F w X U := DSeq.mk x


def unpack (x : ultra F w X U) : ∀ n, X n (U n) := DSeq.run x

@[simp] theorem pack_eq {x y : ∀ n, X n (U n)} :
    pack X U x = pack X U y ↔ ∀ᶠ n in F, x n = y n := DSeq.mk_eq

@[simp] theorem pack_unpack (x : ultra F w X U) :
    pack X U (unpack x) = x := DSeq.mk_run x

theorem unpack_pack (X : ℕ → P.PreAb) (U : (P.upScale F w).C) (x : ∀ n, X n (U n)) :
    ∀ᶠ n in F, unpack (pack X U x) n = x n := DSeq.run_mk F x

theorem pack_surj (x : ultra F w X U) : ∃ y, pack X U y = x := ⟨_,pack_unpack _⟩

theorem res_pack (X : ℕ → P.PreAb) (f : V ⟶ U) (x : ∀ n, X n (U n)) :
    (ultra F w X).res f (pack X U x) = pack X V (fun n => (X n).res (run f n) (x n)) :=
  DSeq.mk_eq.mpr ((unpack_pack X U x).mono fun _ h => congrArg _ h)

@[simp] theorem res_pack_arrow (X : ℕ → P.PreAb) (f : ∀ n, V n ⟶ U n) (x : ∀ n, X n (U n)) :
    (ultra F w X).res (arrow f) (pack X U x) = pack X V (fun n => (X n).res (f n) (x n)) := by
  rw [res_pack,pack_eq]
  filter_upwards [run_arrow f] with n e
  rw [e]


theorem add_pack (X : ℕ → P.PreAb) (U : (P.upScale F w).C) (x y : ∀ n, X n (U n)) :
    pack X U x + pack X U y = pack X U (fun n => x n + y n) :=
  DSeq.add_mk x y

@[simp] theorem pack_zero : pack X U (fun _ => 0) = 0 := rfl

def packAdd (X : ℕ → P.PreAb) (U : (P.upScale F w).C) :
    (∀ n, X n (U n)) →+ ultra F w X U :=
  ⟨⟨pack X U,rfl⟩, fun x y => (add_pack X U x y).symm⟩

@[simp] theorem pack_add (X : ℕ → P.PreAb) (U : (P.upScale F w).C) (x y : ∀ n, X n (U n)) :
    pack X U (fun n => x n + y n) = pack X U x + pack X U y :=
  (add_pack _ _ _ _).symm

@[simp] theorem pack_neg (X : ℕ → P.PreAb) (U : (P.upScale F w).C) (x : ∀ n, X n (U n)) :
    pack X U (fun n => -x n) = -pack X U x :=
  map_neg (packAdd X U) x

@[simp] theorem pack_sub (X : ℕ → P.PreAb) (U : (P.upScale F w).C) (x y : ∀ n, X n (U n)) :
    pack X U (fun n => x n - y n) = pack X U x - pack X U y :=
  map_sub (packAdd X U) x y


def packLift {Z : (P.upScale F w).PreAb}
    (φ : ∀ U, (∀ n, X n (U n)) → Z U)
    (congr : ∀ U x y, (∀ᶠ n in F, x n = y n) → φ U x = φ U y)
    (res : ∀ {U V : (P.upScale F w).C} (f : ∀ n, V n ⟶ U n) x,
      Z.res (arrow f) (φ U x) = φ V (fun n => (X n).res (f n) (x n)))
    (add : ∀ U x y, φ U (fun n => x n + y n) = φ U x + φ U y) :
    Hom (ultra F w X) Z where
  app x := φ _ (unpack x)
  natural f x := by
    rw [← arrow_run f,res]
    apply congr
    rw [←pack_eq,pack_unpack,←res_pack_arrow,pack_unpack]
  app_add x y := by
    rw [← add]
    apply congr
    rw [←pack_eq,pack_add]
    simp

@[simp] theorem packLift_pack {Z : (P.upScale F w).PreAb}
    (φ : ∀ U, (∀ n, X n (U n)) → Z U) (c) (r) (a) (x : ∀ n, X n (U n)) :
    packLift φ c r a (pack X U x) = φ U x :=
  c _ _ _ (unpack_pack X U x)

def ultraMap (F : Ultrafilter ℕ) (w : ℕ → ℝ≥0)
    (f : ∀ n, Hom (X n) (Y n)) :
    Hom (ultra F w X) (ultra F w Y) :=
  packLift (fun U x => pack Y U (fun n => f n (x n)))
    (fun _ _ _ h => pack_eq.mpr (h.mono fun _ e => congrArg _ e))
    (by simp) (by simp)

@[simp] theorem ultraMap_pack (f : ∀ n, Hom (X n) (Y n)) (x : ∀ n, X n (U n)) :
    ultraMap F w f (pack X U x) = pack Y U (fun n => f n (x n)) := by simp [ultraMap]


theorem ultraMap_locInj {f : ∀ n, Hom (X n) (Y n)}
    (h : ∀ᶠ n in F, LocInj (f n)) :
    LocInj (ultraMap F w f) :=
  Pre.ultraMap_locInj (f := fun n => (f n).toPre) h

theorem ultraMap_locSurj {f : ∀ n, Hom (X n) (Y n)}
    (h : ∀ᶠ n in F, LocSurj (f n)) :
    LocSurj (ultraMap F w f) :=
  Pre.ultraMap_locSurj_of (f := fun n => (f n).toPre) h (fun _ _ _ => ⟨0⟩)

theorem ultraMap_locIso {f : ∀ n, Hom (X n) (Y n)}
    (h : ∀ᶠ n in F, LocIso (f n)) :
    LocIso (ultraMap F w f) :=
  ⟨ultraMap_locSurj (h.mono fun _ => LocIso.surj),
    ultraMap_locInj (h.mono fun _ => LocIso.inj)⟩


theorem ultra_reduced (h : ∀ᶠ n in F, (X n).Reduced) :
    (ultra F w X).Reduced := by
  intro U hU
  constructor
  intro x y
  apply DSeq.eq_iff.mpr
  filter_upwards [h,(quiet_iff _).mp hU] with n a b
  exact (a b).allEq ..

end PreAb
end BSD.Probe

end OAI.NumberTheory.BirchSwinnertonDyer
