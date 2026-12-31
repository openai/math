module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Share
public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Warp
public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Reel.DropGate
public import OAI.NumberTheory.Langlands.Shutter.Transport

/-!
# Mating binary axes to build matching geometry
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp
open ArithmeticIntersections.Toric Shutter
variable {C : Ac} [Abel C] [Measured C] [LengthComplete C]
variable {X : C} {ι : Type} [Fintype ι]

namespace MDS
variable (a : MDS X)

def span : Strip := ⟨0,a.w,a.pos.le⟩

def line {P Q : Site} (ne : P ≠ Q) : Line X a.span where
  pre := a.flip ne
  mono _ _ h := ⟨a.mono _ h,a.mono _ (sub_le_sub_left h _)⟩
  bot := Shutter.ext (a.bot _ le_rfl) (a.top _ (sub_zero _).ge)
  top := Shutter.ext (a.top _ le_rfl) (a.bot _ (sub_self _).le)

/-- Fits to the common frequency and age. -/
structure Fit (b : BaseGeo X) : Prop where
  age (u) : a.Stable (b.age u)
  band (x) : a.External (b.band.pre x)

variable {a} {b : BaseGeo X}

def Fit.spool (f : a.Fit b) : Spool b Station where
  span := a.span
  lo := rfl
  line P := a.line P.finite
  tail _ _ _ := rfl
  keeps P _ u := (f.age u).flip P.finite _
  band P _ _ := ((f.band _).flip P.finite _).symm

end MDS

/-- Mated axes. -/
structure Mate (b : BaseGeo X) where
  v : MDS X
  h : MDS X
  cross : v.Cross h
  fv : v.Fit b
  fh : h.Fit b

namespace Mate
variable {b : BaseGeo X} (m : Mate b)

def reel : Reel b Station where
  v := m.fv.spool
  h := m.fh.spool
  cross P y Q z := (m.cross.flip P.finite y).flip Q.finite z

lemma spreads : m.reel.Spreads where
  left _ _ := m.v.stretch _ _
  fill δ pos u := (m.fv.age u).tiny δ pos

lemma commute {a c : Shutter X} (ok : m.reel.panel.allows a)
    (v : ∀ P : Station, ∀ x, (m.v.flip P.finite x).Compat c)
    (h : ∀ P : Station, ∀ x, (m.h.flip P.finite x).Compat c)
    (f : ∀ x, (b.band.pre x).Compat c) :
    a.Compat c :=
  ⟨ok _ ⟨fun p x => (v p x).1,fun p x => (h p x).1,fun _ => (f _).1⟩,
   ok _ ⟨fun p x => (v p x).2,fun p x => (h p x).2,fun _ => (f _).2⟩⟩

lemma commute_flip {a : Shutter X} (ok : m.reel.panel.allows a)
    {c : MDS X} (fit : c.Fit b) (v : m.v.Cross c) (h : m.h.Cross c)
    {P Q : Site} (ne : P ≠ Q) (x) :
    a.Compat (c.flip ne x) :=
  m.commute ok (fun p t => (v.flip p.finite t).flip ..)
    (fun p t => (h.flip p.finite t).flip ..) (fun _ => (fit.band _).flip ..)

lemma commute_band {a : Shutter X} (ok : m.reel.panel.allows a) (x) :
    a.Compat (b.band.pre x) :=
  m.commute ok (fun p t => ((m.fv.band _).flip p.finite t).symm)
    (fun p t => ((m.fh.band _).flip p.finite t).symm) (fun _ => b.band.compat ..)

def warp {κ : Type*} (M : κ → Mate b)
    (vv : Pairwise fun i j => (M i).v.Cross (M j).v)
    (vh : ∀ i j, (M i).v.Cross (M j).h)
    (hh : Pairwise fun i j => (M i).h.Cross (M j).h) :
    Warp b Station κ where
  pair i := (M i).reel
  across {i j} ne _ _ ai aj :=
    ((M j).commute aj
      (fun p x => ((M i).commute_flip ai (M j).fv (vv ne) (vh j i).symm p.finite x).symm)
      (fun p x => ((M i).commute_flip ai (M j).fh (vh i j) (hh ne) p.finite x).symm)
      (fun _ => ((M i).commute_band ai _).symm)).symm

end Mate

variable {D : Ac} [Abel D] [Measured D] [LengthComplete D] {Y : D}
  (f : RankHom (Sb X) (Sb Y))

def BaseGeo.map (b : BaseGeo X) : BaseGeo Y where
  age u := f (b.age u)
  mono := f.monotone.comp b.mono
  freq := b.freq
  positive := b.positive
  band := b.band.map f
  keeps _ _ := (b.keeps ..).map f

namespace MDS

def map (a : MDS X) : MDS Y where
  w := a.w
  pos := a.pos
  pkt P x := f (a.pkt P x)
  mono P := f.monotone.comp (a.mono P)
  mass P x := by
    rw [f.rk_apply,a.mass,mul_left_comm,←f.rk_apply,map_top]
  fill s := by rw [← f.map_iSup,a.fill,map_top]

variable {a c : MDS X} {U : Sb X} {b : BaseGeo X}

lemma Stable.map (h : a.Stable U) : (a.map f).Stable (f U) := by
  refine (a.map f).stable_of _ (fun P x => ?_)
  change rk (f (a.pkt P x) ⊓ f U) = a.rel x * rk (f U)
  rw [← map_inf,f.rk_apply,h.share,f.rk_apply,mul_left_comm]

lemma Cross.map (h : a.Cross c) : (a.map f).Cross (c.map f) :=
  fun _ _ => (h _ _).map f

lemma Fit.map (h : a.Fit b) : (a.map f).Fit (b.map f) where
  age _ := (h.age _).map f
  band _ _ _ := (h.band _ _ _).map f

variable {g : Site → Site} (k : Function.Injective g)

def changeSite (a : MDS X) (k : Function.Injective g) : MDS X where
  w := a.w
  pos := a.pos
  pkt P := a.pkt (g P)
  mono P := a.mono (g P)
  mass P := a.mass (g P)
  fill s := a.fill {s with pt := g ∘ s.pt, inj := k.comp s.inj}

lemma Stable.changeSite (h : a.Stable U) : (a.changeSite k).Stable U :=
  (a.changeSite k).stable_of U (fun _ _ => h.share ..)

lemma Cross.changeSite_right (h : a.Cross c) : a.Cross (c.changeSite k) :=
  fun _ _ => h _ _

lemma Fit.changeSite (h : a.Fit b) : (a.changeSite k).Fit b where
  age _ := (h.age _).changeSite k
  band _ _ _ := h.band _ _ _

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp.MDS
