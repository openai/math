module
public import OAI.NumberTheory.BSD.Central.Point.Core
public import OAI.NumberTheory.BSD.C03.SyncChart

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.AC.Point
open ShaFiniteness Stage Obj HeckeWeil.AR

variable {A : AC} [A.Tensor] (P : A.Point)

@[implicit_reducible] def chart : SyncChart A P.D where
  F := P.F
  obj := P.obj
  link := P.link
  spec := P.spec
  wt := len
  scale := 1

abbrev Sync (B D : A.Bundle) (f : B.fiber ⟶ₒ D.fiber)
    (g : P.obj B ⟶ₒ P.obj D) : Prop :=
  P.chart.Sync B D (P.chart.link B) (P.chart.link D) f g

def Regular (B D : A.Bundle) (f : B.fiber ⟶ₒ D.fiber) : Prop :=
  ∃ g, P.Sync B D f g

/-- Specialize the arrow, zero if impossible. -/
def rhom (B D : A.Bundle) (f : B.fiber ⟶ₒ D.fiber) : P.obj B ⟶ₒ P.obj D :=
  P.chart.rhom B D f

def Bireg (B D : A.Bundle) (e : B.fiber ≅ₒ D.fiber) : Prop :=
  ∃ g : P.obj B ≅ₒ P.obj D, P.Sync B D e.hom g.hom

variable {P} {B D : A.Bundle} {f : B.fiber ⟶ₒ D.fiber}
  {e : B.fiber ≅ₒ D.fiber} {g : P.obj B ⟶ₒ P.obj D}

theorem Sync.rhom_eq (h : P.Sync B D f g) :
    P.rhom B D f = g := SyncChart.Sync.rhom_eq h

theorem Regular.sync (h : P.Regular B D f) :
    P.Sync B D f (P.rhom B D f) :=
  SyncChart.sync_rhom h

theorem Bireg.regular (h : P.Bireg B D e) : P.Regular B D e.hom := by
  obtain ⟨g,hg⟩ := h
  exact ⟨_,hg⟩

/-- The specialized isomorphism. -/
def Bireg.redIso (h : P.Bireg B D e) : P.obj B ≅ₒ P.obj D where
  hom := P.rhom B D e.hom
  bijective := by
    obtain ⟨g,hg⟩ := h
    rw [hg.rhom_eq]
    exact g.bijective

@[simp] theorem Bireg.redIso_hom (h : P.Bireg B D e) :
    h.redIso.hom = P.rhom B D e.hom := rfl

theorem Bireg.sync (h : P.Bireg B D e) :
    P.Sync B D e.hom h.redIso.hom :=
  h.regular.sync

instance (P : A.Point) : P.chart.Good where
  respect f _ _ h := by
    simpa only [chart, (P.rel_map f).eq] using P.respect f h
  wt_rank f U := f.rank U
  wt_mod U V := (add_comm _ _).trans (len_val U V)
  wt_strictMono _ _ _ := strictMono_len
  wt_total _ := by simp [chart]
  wt_spec _ _ := by simp [chart]

theorem gen_sync (B D : A.Bundle) (f : B.fiber ⟶ₒ D.fiber) :
    A.genPoint.Sync B D f f := by
  change (((B ×ᵦ D).link).change ((B ×ᵦ D).link)).hom.map f.graph = f.graph
  simp

@[simp] theorem gen_sync_iff (f g : B.fiber ⟶ₒ D.fiber) :
    A.genPoint.Sync B D f g ↔ f = g :=
  ⟨fun h => (gen_sync B D f).unique h, by rintro rfl; exact gen_sync ..⟩

@[simp] theorem gen_regular (B D : A.Bundle) (f : B.fiber ⟶ₒ D.fiber) :
    A.genPoint.Regular B D f := ⟨_,gen_sync ..⟩

@[simp] theorem gen_rhom (B D : A.Bundle) (f : B.fiber ⟶ₒ D.fiber) :
    A.genPoint.rhom B D f = f := (gen_sync ..).rhom_eq

@[simp] theorem gen_bireg (B D : A.Bundle) (e : B.fiber ≅ₒ D.fiber) :
    A.genPoint.Bireg B D e := ⟨e,gen_sync ..⟩

@[simp] theorem gen_redIso (h : A.genPoint.Bireg B D e) :
    h.redIso = e := Iso.ext_hom (gen_rhom ..)

end OAI.NumberTheory.BSD.AC.Point
