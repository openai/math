module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Count.Copies
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Count.RoomMap
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Count.Pair


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2


open _root_.CategoryTheory CategoryTheory Limits SharedCat _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Count CountCat Filter

namespace Count.Copies

variable {σ τ : Scale} (C : Copies σ τ)
variable {I : Index}

/-- Bound an error cost on repeated blocks. -/
theorem cost_zero_of_flat {A B : ℕ → Type} [∀ n, Finite (A n)]
    {x : ∀ n, I n → C.blocks n → B n} {y : ∀ n, A n → B n}
    (r : ∀ n, I n → C.blocks n → A n) (hy : cost σ y = 0)
    (he : ∀ n i j, x n i j = y n (r n i j)) : cost τ x = 0 := by
  have hh : x = fun n i => C.many y n (r n i) :=
    funext fun n => funext fun i => funext (he n i)
  rw [hh]
  exact le_antisymm ((cost_reindex_le _ _ _).trans (C.cost_many_zero hy).le) zero_le

def batches (I : Index) : Index := ⟨fun n => I n × C.blocks n⟩

def flat {A : ℕ → Type} (x : ∀ n, I n → C.blocks n → A n) :
    ∀ n, C.batches I n → A n := fun n i => x n i.1 i.2

variable {c : Coords σ} {c' : Coords τ} {F L : Level} {p p' : Pole}

theorem of_flat {A : ℕ → Type} {x : ∀ n, I n → C.blocks n → A n}
    (h : cost σ (C.flat x) = 0) : cost τ x = 0 :=
  C.cost_zero_of_flat (fun _ i b => (i,b)) h (fun _ _ _ => rfl)

/-- A list in a repeated object. -/
abbrev Multi (X : CountCat σ) (I : Index) :=
  ∀ n, I n → C.functor.obj X n

/-- Decode all blocks. -/
def dec {c : Coords σ} {p : Pole} {F : Level}
    (z : C.Multi (room c F p) I) :
    ∀ n, I n → C.blocks n → c n → Qbar :=
  fun n i b => roomLift c F p n (z n i b)

theorem flat_dec (z : C.Multi (room c F p) I) :
    C.flat (C.dec z) = roomDecode c F p (C.batches I) (C.flat z) := rfl

theorem flat_bound (hp : p.Valid F) (z : C.Multi (room c F p) I) :
    BB σ F p (C.flat (C.dec z)) :=
  roomDecode_bound hp (C.flat z)

theorem flat_read (hp : p.Valid F) (z : C.Multi (room c F p) I) :
    roomRead c F p (C.batches I) (C.flat (C.dec z)) =
      (room c F p).test (C.batches I) (C.flat z) := roomRead_decode hp _

/-- Move is a sequence of additive functions assembling blocks of
old coordinates into new-coordinates vectors. -/
abbrev Move (c : Coords σ) (c' : Coords τ) :=
  ∀ n, (C.blocks n → c n → Qbar) →+ (c' n → Qbar)

namespace Move

variable {C} (m : C.Move c c')

def act (x : ∀ n, I n → C.blocks n → c n → Qbar) : Lists I c' :=
  fun n i => m n (x n i)

theorem act_add (x y : ∀ n, I n → C.blocks n → c n → Qbar) :
    m.act (x+y) = m.act x + m.act y := by funext _ _; exact map_add ..

theorem act_sub (x y : ∀ n, I n → C.blocks n → c n → Qbar) :
    m.act (x-y) = m.act x - m.act y := by funext _ _; exact map_sub ..

structure Safe (F : Level) (p : Pole) (L : Level) (p' : Pole) : Prop where
  input : p.Valid F
  output : p'.Valid L
  act {I : Index} {x : ∀ n, I n → C.blocks n → c n → Qbar} :
    BB σ F p (C.flat x) → BB τ L p' (m.act x)

def use (L : Level) (p' : Pole) (z : C.Multi (room c F p) I) :
    (room c' L p').Test I :=
  roomRead c' L p' I (m.act (C.dec z))

def rule (I : Index) (u : (C.functor.obj (room c F p)).Test I) (v : (room c' L p').Test I) :
    Prop :=
  ∃ z, (C.functor.obj (room c F p)).test I z = u ∧ m.use L p' z = v

def arrow (F : Level) (p : Pole) (L : Level) (p' : Pole) :
    C.functor.obj (room c F p) ⟶ room c' L p' :=
  byRule m.rule

namespace Safe

variable {m} (hm : m.Safe F p L p')
include hm

theorem read_eq {x y : ∀ n, I n → C.blocks n → c n → Qbar}
    (hx : BB σ F p (C.flat x)) (hy : BB σ F p (C.flat y))
    (he : roomRead c F p (C.batches I) (C.flat x) =
      roomRead c F p (C.batches I) (C.flat y)) :
    roomRead c' L p' I (m.act x) = roomRead c' L p' I (m.act y) := by
  rw [roomRead_eq hm.input hx hy] at he
  rw [roomRead_eq hm.output (hm.act hx) (hm.act hy), ← act_sub]
  have he' : cost τ (x-y) = 0 := C.of_flat he
  exact le_antisymm ((cost_map_le τ (x-y) (fun n => m n)).trans he'.le) zero_le

theorem bound (z : C.Multi (room c F p) I) : BB τ L p' (m.act (C.dec z)) :=
  hm.act (C.flat_bound hm.input z)

theorem use_add (z z' : C.Multi (room c F p) I) :
    m.use L p' (z+z') = m.use L p' z + m.use L p' z' := by
  rw [use,use,use,← roomRead_add hm.output (hm.bound z) (hm.bound z'),← act_add]
  have hx := C.flat_bound hm.input z
  have hy := C.flat_bound hm.input z'
  apply hm.read_eq (C.flat_bound hm.input _) (hx.add hy)
  change _ = roomRead _ _ _ _ (C.flat (C.dec z) + C.flat (C.dec z'))
  rw [roomRead_add hm.input hx hy, C.flat_read hm.input,
    C.flat_read hm.input,C.flat_read hm.input, ← map_add]
  rfl

theorem use_zero : m.use L p' (0 : C.Multi (room c F p) I) = 0 := by
  simpa using hm.use_add (I := I) 0 0

theorem good : GoodRule (X := C.functor.obj (room c F p)) (Y := room c' L p') m.rule where
  total I u := by
    obtain ⟨z,rfl⟩ := Reduced.mk_surj u
    exact ⟨_,z,rfl,rfl⟩
  add := by
    rintro _ _ _ _ _ ⟨z,rfl,rfl⟩ ⟨z',rfl,rfl⟩
    exact ⟨_,map_add ..,hm.use_add z z'⟩
  nat := by
    rintro _ _ _ _ r ⟨z,rfl,rfl⟩
    exact ⟨_,rfl,(reindex_roomRead hm.output (hm.bound z) r).symm⟩
  unique := by
    rintro I _ _ _ ⟨z,rfl,rfl⟩ ⟨z',e,rfl⟩
    rw [Reduced.mk_eq_mk] at e
    have he : m.use L p' (z'-z) = 0 := by
      rw [use,← Reduced.charge_eq_zero,charge_roomRead hm.output (hm.bound _)]
      let f n (a : C.functor.obj (room c F p) n) :=
        m n (fun b => roomLift c F p n (a b))
      exact le_antisymm ((cost_map_le τ (z'-z) f).trans e.le) zero_le
    have h := hm.use_add (z'-z) z
    rw [sub_add_cancel, he, zero_add] at h
    exact h.symm

theorem spec (z : C.Multi (room c F p) I) :
    app I (m.arrow F p L p') ((C.functor.obj (room c F p)).test I z) =
      roomRead c' L p' I (m.act (C.dec z)) :=
  hm.good.spec ⟨z,rfl,rfl⟩

end Safe

def Faithful (F : Level) : Prop :=
  ∀ᶠ n in τ.f, Set.InjOn (m n) {x | ∀ b j, x b j ∈ F.toIntermediateField}

variable {m}

theorem Safe.mono (hm : m.Safe F p L p') (h : m.Faithful F) :
    Mono (m.arrow F p L p') := by
  apply mono_of_app
  intro I
  rw [injective_iff_map_eq_zero]
  intro z
  obtain ⟨z,rfl⟩ := Reduced.mk_surj z
  rw [hm.spec,← Reduced.charge_eq_zero,charge_roomRead hm.output (hm.bound _),
      Reduced.mk_eq_zero]
  intro hz
  apply le_antisymm ((cost_le_of_fibers ?_).trans hz.le) zero_le
  have hmem := (C.flat_bound hm.input z).mem
  rw [← C.same] at hmem
  filter_upwards [h,hmem] with n h hn i j e
  have ed : C.dec z n i = C.dec z n j :=
    h (fun b k => hn ((i,b),k)) (fun b k => hn ((j,b),k)) e
  exact funext fun b => roomLift_injective c F p n (congrFun ed b)

variable {d : Coords σ} {d' : Coords τ} {o : C.Move d d'}
variable {M : Mat c d} {M' : Mat c' d'} {q q' : Pole}

/-- Intertwining matrices are intertwined in the repeated counting category. -/
theorem Safe.square (h : m.Safe F p L p') (h' : o.Safe F q L q')
    (hM : MatBound σ F (q-p) M) (hM' : MatBound τ L (q'-p') M')
    (hs : ∀ n x, o n (fun b => (M n).mulVec (x b)) = (M' n).mulVec (m n x)) :
    C.functor.map (roomMap c d F p q M) ≫ o.arrow F q L q' =
      m.arrow F p L p' ≫ roomMap c' d' L p' q' M' := by
  obtain ⟨f,hf⟩ := exists_rep (roomMap c d F p q M)
  have hr : Rep (C.functor.map _) (C.many f) := C.rep_map hf
  apply hom_ext
  intro I z
  obtain ⟨z,rfl⟩ := Reduced.mk_surj z
  let w n i := C.many f n (z n i)
  let y n i b := (M n).mulVec (C.dec z n i b)
  have e : o.act y = run M' (m.act (C.dec z)) :=
    funext fun _ => funext fun _ => hs _ _
  rw [app_comp,app_comp,hr.app_test,h'.spec,h.spec,
      roomMap_read h.output h'.output hM' (h.bound z),← e]
  have hz := C.flat_bound h.input z
  apply h'.read_eq (y := y) (C.flat_bound h'.input w) (hM.run hz)
  change _ = roomRead _ _ _ _ (run M (C.flat (C.dec z)))
  rw [C.flat_read h'.input,← roomMap_read h.input h'.input hM hz,C.flat_read h.input,
      hf.app_test]
  rfl

theorem Safe.incl (h : m.Safe F p L p') (h' : m.Safe F q L q')
    (hp : p ≤ q) (hp' : p' ≤ q') :
    C.functor.map (roomIncl c F p q) ≫ m.arrow F q L q' =
      m.arrow F p L p' ≫ roomIncl c' L p' q' := by
  classical
  apply h.square h' (MatBound.one.mono (sub_nonneg.mpr hp))
    (MatBound.one.mono (sub_nonneg.mpr hp'))
  intros
  simp

end Move

include C in
/-- Changing rate scale has no effect on bounds. -/
theorem resize_bound {A : ℕ → Type} {x : ∀ n, A n → Qbar}
    (hx : Bound σ F p x) : Bound τ F p x where
  mem := C.same ▸ hx.mem
  point v ε hε := by simpa [C.same,Scale.rad,C.k] using hx.point v ε hε
  outside := C.same ▸ hx.outside

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Count.Copies
