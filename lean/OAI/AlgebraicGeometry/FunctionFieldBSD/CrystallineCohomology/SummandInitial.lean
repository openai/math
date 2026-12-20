module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.CrystallineCohomology.SummandShell
/-!
# Initiality for a direct summand
-/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence Function


namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Crystal

open AGp OAI.NumberTheory.Transcendence.PeriodRelations.MonskyWashnitzer DualNumber

variable {p : ℕ} {T D S : Type} [CommRing T] [CommRing D] [CommRing S]
  {X Y : Base p}

namespace Summand

open UVBase

variable (C : Summand X Y) {s : X.R →+* T} {t : X.R →+* S}
  {a : X.K →+* T} {b : Y.K →+* T}

def respI : Response C.shell C.H.toShell C.i where
  val _ s := C.inc s
  lin _ s := C.mI s
  nat g h φ e x := (C.inc_map g h φ e x).symm
  val_vec g s := C.inc_vec g s
  val_sp _ z e d := C.inc_sp z e d
  val_jet g s := C.inc_jet g s

def respR : Response C.H.toShell C.shell C.r where
  val := C.ret
  lin _ s := C.mR s
  nat := C.map_ret
  val_vec := C.ret_vec
  val_sp _ z d e := C.ret_sp z e d
  val_jet := C.ret_jet

def arrI (s : X.R →+* T) : Arrow X Y s (s.comp C.σ) :=
  C.i.bc s (RingHom.comp_id s) rfl

def arrR (s : X.R →+* T) : Arrow Y X (s.comp C.σ) s :=
  C.r.bc s rfl (RingHom.comp_id s)

def toI (s : X.R →+* T) : Response C.shell C.H.toShell (C.arrI s) :=
  C.respI.bc s

def toR (s : X.R →+* T) : Response C.H.toShell C.shell (C.arrR s) :=
  C.respR.bc s

lemma toR_surj (s : X.R →+* T) (g : WTest p S) (i : T →+* S) :
    Surjective ((C.toR s).val g i) :=
  fun x => ⟨C.inc _ x,C.ret_inc g _ x⟩

lemma arrRI (s : X.R →+* T) : (C.arrR s).comp (C.arrI s) = .id _ _ := by
  rw [arrR,arrI,← Arrow.bc_comp,C.ri,Arrow.bc_arrow_id]

variable {Z : Base p} (L : Shell Z) {u : Z.R →+* T}

def answer (g : WTest p T) (f : Arrow X Z s u) : Response C.shell L f := by
  have e : (f.comp (C.arrR s)).comp (C.arrI s) = f := by
    rw [Arrow.comp_assoc,arrRI,Arrow.comp_id]
  rw [← e]
  exact (C.H.answer L g _).comp (C.toI s)

lemma unique (g : WTest p T) (f : Arrow X Z s u) (r q : Response C.shell L f) :
    r = q := by
  have e := C.H.unique L g _ (r.comp (C.toR s)) (q.comp (C.toR s))
  apply Response.ext
  intro S _ h i x
  obtain ⟨y,rfl⟩ := C.toR_surj s h i x
  exact congrArg (fun z => z.val h i y) e

def initial : Initial X where
  toShell := C.shell
  answer L _ _ _ _ := C.answer L
  unique L _ _ _ _ := C.unique L

end Summand
end OAI.AlgebraicGeometry.FunctionFieldBSD.Crystal
