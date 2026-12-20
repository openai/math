module
public import OAI.NumberTheory.BSD.RADCOM.C04.Wall.Ren
public import OAI.NumberTheory.BSD.RADCOM.C04.Wall.MarkBasic
public import OAI.NumberTheory.BSD.RADCOM.C04.Wall.Regular
public import OAI.NumberTheory.BSD.RADCOM.HMat.Ren.Basic
public import OAI.NumberTheory.BSD.RADCOM.EC.Tower.Ren

/-!
# Renaming axis indices
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM
open Sheet Sheet.Arr Sheet.Ob

variable {J : Type} {C : Sheet}
  {W W' W'' : WallRep C J} {D D' : WallDom}
  {A B : HMat ℕ} {p q : Wall J} {f g : HMat ℕ → C.Arr}
  {T : Tower} {P P' : HMat ℕ → Prop} {m m' m'' : MarkMap T C}

variable {r : ℕ → ℕ} {s t : Finset ℕ} {rw : Bool}

namespace WallDom

/-- The domain `D'` includes `D` renamed along `r`. -/
structure Ren (D D' : WallDom) (r : ℕ → ℕ) : Prop where
  valid {A : HMat ℕ} : D.Valid A → D'.Valid (A.ren r)
  ray {v} : D.Ray v → D'.Ray (v.renR r)
  scalar {a} : D.Scalar a → D'.Scalar a

theorem Ren.step (h : D.Ren D' r) (hp : D.Step p) : D'.Step (p.ren r) :=
  ⟨h.ray hp.ray, h.scalar hp.scalar, hp.nonneg⟩

theorem Valid.ren (h : (axes s rw).Valid A) (hr : Set.MapsTo r s t) :
    (axes t rw).Valid (A.ren r) :=
  ⟨(h.on.ren r).mono (Finset.image_subset_iff.mpr hr), h.entries.ren r⟩

theorem Ray.ren {v} (h : (axes s rw).Ray v) (hr : Set.MapsTo r s t) (hi : Set.InjOn r s) :
    (axes t rw).Ray (v.renR r) :=
  ⟨(h.cols.renR r).mono (Finset.image_subset_iff.mpr hr), h.entries.renR r,
    mt (h.cols.renR_eq_zero hi).mp h.ne⟩

theorem axes_ren (rw : Bool) (hr : Set.MapsTo r s t) (hi : Set.InjOn r s) :
    (axes s rw).Ren (axes t rw) r :=
  ⟨fun h => h.ren hr, fun h => h.ren hr hi, id⟩

theorem Step.ren (h : (axes s rw).Step p) (hr : Set.MapsTo r s t) (hi : Set.InjOn r s) :
    (axes t rw).Step (p.ren r) :=
  (axes_ren _ hr hi).step h
end WallDom

/-- Grade domain inclusion, renamed along `r`, with colors respected on support. -/
structure MarkRen (P P' : HMat ℕ → Prop) (r : ℕ → ℕ) : Prop where
  grade {H} : P H → P' (H.ren r)
  support {H} : P H → ∃ I : Finset ℕ, H.On I ∧ ∀ i ∈ I, color (r i) = color i

namespace MarkRen

theorem axes (rw : Bool) (hr : Set.MapsTo r s t) (hc : ∀ i ∈ s, color (r i) = color i) :
    MarkRen (WallDom.axes s rw).Valid (WallDom.axes t rw).Valid r :=
  ⟨fun h => h.ren hr, fun h => ⟨s, h.on, hc⟩⟩

variable (mR : MarkRen P P' r)
include mR

theorem step {H} (h : P H) (hs : H.Step) : (H.ren r).Step :=
  let ⟨_, hI, hc⟩ := mR.support h
  hs.ren_on hI hc

variable [T.BasicLaws]

theorem mem {H x} (h : P H) (hx : x ∈ T.H H) : T.ren r x ∈ T.H (H.ren r) :=
  let ⟨_, hI, hc⟩ := mR.support h
  T.ren_mem_on hx hI hc

theorem pencil {H x y} (h : P H) (hp : T.Pencil H x y) :
    T.Pencil (H.ren r) (T.ren r x) (T.ren r y) :=
  let ⟨_, hI, hc⟩ := mR.support h
  hp.ren_on hI hc

end MarkRen

namespace MarkMap

def preRen (m : MarkMap T C) (r : ℕ → ℕ) : MarkMap T C :=
  fun H A x => m (H.ren r) (A.ren r) (T.ren r x)

@[simp] theorem preRen_apply (m : MarkMap T C) (r : ℕ → ℕ) (H A : HMat ℕ) (x : T.A) :
    m.preRen r H A x = m (H.ren r) (A.ren r) (T.ren r x) := rfl

variable [T.BasicLaws]

theorem Lex.preRen (h : m.Lex D' P') (s : D.Ren D' r) (mR : MarkRen P P' r) :
    (m.preRen r).Lex D P := by
  intro A H x y hA hH hS hp
  simpa only [preRen_apply, HMat.ren_add] using
    h (s.valid hA) (mR.grade hH) (mR.step hH hS) (mR.pencil hH hp)

theorem Intertwine.preRen (h : m.Intertwine D' P' m' f) (s : D.Ren D' r) (mR : MarkRen P P' r) :
    (m.preRen r).Intertwine D P (m'.preRen r) (fun A => f (A.ren r)) := by
  intro A H x hA hH hx
  simpa only [preRen_apply, HMat.ren_add] using h (s.valid hA) (mR.grade hH) (mR.mem hH hx)

end MarkMap

namespace WallRep

theorem Typed.preRen (h : W.Typed D') (s : D.Ren D' r) : (W.preRen r).Typed D where
  on hA hp := by
    simpa only [preRen_X, preRen_d, HMat.ren_add, Wall.wt_ren] using h.on (s.valid hA) (s.step hp)

theorem Laws.preRen (h : W.Laws D') (s : D.Ren D' r) : (W.preRen r).Laws D where
  on := (h.typed.preRen s).on
  zero hA hp e := h.zero (s.valid hA) (s.step hp) e
  add hA hp hq ha := by
    simpa only [preRen_d, Wall.ren_add, HMat.ren_add, Wall.wt_ren] using
      h.add (s.valid hA) (s.step hp) (s.step hq) (ha.ren r)
  comm hA hp hq := by
    simpa only [preRen_d, HMat.ren_add, Wall.wt_ren] using h.comm (s.valid hA) (s.step hp) (s.step hq)

theorem Hom.preRen (h : W.Hom D' W' f) (s : D.Ren D' r) :
    (W.preRen r).Hom D (W'.preRen r) (fun A => f (A.ren r)) where
  on hA := h.on (s.valid hA)
  comm hA hp := by simpa only [preRen_d, HMat.ren_add, Wall.wt_ren] using h.comm (s.valid hA) (s.step hp)

theorem Iso.preRen (h : W.Iso D' W' f) (s : D.Ren D' r) :
    (W.preRen r).Iso D (W'.preRen r) (fun A => f (A.ren r)) where
  toHom := h.toHom.preRen s
  iso hA := h.iso (s.valid hA)

theorem Agree.preRen (h : W.Agree D' W') (s : D.Ren D' r) :
    (W.preRen r).Agree D (W'.preRen r) where
  X hA := h.X (s.valid hA)
  d hA hp := h.d (s.valid hA) (s.step hp)

theorem Cover.preRen (h : W.Cover D') (s : D.Ren D' r) : (W.preRen r).Cover D := by
  intro A p q hA hp hq ha nz
  simpa only [preRen_d, preRen_X, HMat.ren_add, Wall.wt_ren] using h (s.valid hA) (s.step hp) (s.step hq) (ha.ren r) nz

theorem Lex.preRen (h : W.Lex D') (s : D.Ren D' r) : (W.preRen r).Lex D := by
  intro A p q hA hp hq ha
  simpa only [preRen_d, HMat.ren_add, Wall.wt_ren] using h (s.valid hA) (s.step hp) (s.step hq) (ha.ren r)

theorem Inverts.preRen (h : W.Inverts D' (p.ren r)) (s : D.Ren D' r) : (W.preRen r).Inverts D p :=
  fun _ hA => h (s.valid hA)

theorem Kills.preRen (h : W.Kills D' (p.ren r)) (s : D.Ren D' r) : (W.preRen r).Kills D p where
  zero hA := by simpa only [preRen_d, preRen_X, HMat.ren_add, Wall.wt_ren] using h.zero (s.valid hA)
  alt hq ha := (h.alt (s.step hq) (ha.ren r)).preRen s

private theorem renN (A : HMat ℕ) (n : ℕ) : (n • A).ren r = n • A.ren r :=
  map_nsmul (HMat.renLinear r) n A

theorem Freeze.preRen (h : W.Freeze D' (p.ren r) W' f) (s : D.Ren D' r) :
    (W.preRen r).Freeze D p (W'.preRen r) (fun A => f (A.ren r)) where
  toHom := h.toHom.preRen s
  kills := h.kills.preRen s
  ker hA := by rw [preRen_im]; exact h.ker (s.valid hA)
  epi hA := by simpa only [HMat.ren_add, renN, Wall.v_ren, QMat.sq_renR] using h.epi (s.valid hA)

theorem Stabilize.preRen (h : W.Stabilize D' (p.ren r) W' f) (s : D.Ren D' r) :
    (W.preRen r).Stabilize D p (W'.preRen r) (fun A => f (A.ren r)) where
  toHom := h.toHom.preRen s
  inverts := h.inverts.preRen s
  iso hA := by simpa only [HMat.ren_add, Wall.wt_ren, renN] using h.iso (s.valid hA)

theorem Regular.preRen {ℓ : C.LocLen} (h : W.Regular D' ℓ) (s : D.Ren D' r) :
    (W.preRen r).Regular D ℓ where
  isLocal := fun _ hA => h.isLocal (s.valid hA)
  shape hA hv := by
    rcases h.shape (s.valid hA) (s.ray hv) with ⟨a,c,hc,g⟩ | g
    · left; refine ⟨a,c,hc,fun b hb => ?_⟩
      simpa only [preRen_X, HMat.ren_add, HMat.ren_smul, QMat.sq_renR] using g b (s.scalar hb)
    · right; intro b hb
      simpa only [preRen_X, HMat.ren_add, HMat.ren_smul, QMat.sq_renR] using g b (s.scalar hb)

variable [T.BasicLaws]

theorem MarkTyped.preRen (h : W.MarkTyped D' P' m) (s : D.Ren D' r) (mR : MarkRen P P' r) :
    (W.preRen r).MarkTyped D P (m.preRen r) where
  on hA hH hx := by
    rw [MarkMap.preRen_apply, preRen_X, preRen_X, HMat.ren_add]
    exact h.on (s.valid hA) (mR.grade hH) (mR.mem hH hx)

theorem MarkLaws.preRen (h : W.MarkLaws D' P' m) (s : D.Ren D' r) (mR : MarkRen P P' r) :
    (W.preRen r).MarkLaws D P (m.preRen r) where
  on := (h.typed.preRen s mR).on
  one hA := by simpa using h.one (s.valid hA)
  add hA hH hx hy := by
    simpa only [MarkMap.preRen_apply, map_add] using
      h.add (s.valid hA) (mR.grade hH) (mR.mem hH hx) (mR.mem hH hy)
  mul hA hH hK hx hy := by
    simpa only [MarkMap.preRen_apply, HMat.ren_add, T.ren_mul hy hx] using
      h.mul (s.valid hA) (mR.grade hH) (mR.grade hK) (mR.mem hH hx) (mR.mem hK hy)
  comm hA hH hx hp := by
    simpa only [MarkMap.preRen_apply, preRen_d, HMat.ren_add, Wall.wt_ren] using
      h.comm (s.valid hA) (mR.grade hH) (mR.mem hH hx) (s.step hp)

theorem MarkLinear.preRen [C.Linear KB] (h : W.MarkLinear D' m) (s : D.Ren D' r) :
    (W.preRen r).MarkLinear D (m.preRen r) := by
  intro A hA a
  have : T.ren r (algebraMap KB T.A a) = algebraMap KB T.A a := by
    rw [Algebra.algebraMap_eq_smul_one, map_smul, T.ren_one]
  simpa only [MarkMap.preRen_apply, preRen_X, this, HMat.ren_zero] using h (s.valid hA) a

theorem MarkCover.preRen (h : W.MarkCover D' P' m) (s : D.Ren D' r) (mR : MarkRen P P' r) :
    (W.preRen r).MarkCover D P (m.preRen r) := by
  intro A H x y hA hH hS hp nz
  simpa only [MarkMap.preRen_apply, preRen_X, HMat.ren_add] using
    h (s.valid hA) (mR.grade hH) (mR.step hH hS) (mR.pencil hH hp) nz

end WallRep
end OAI.NumberTheory.BSD.RADCOM
