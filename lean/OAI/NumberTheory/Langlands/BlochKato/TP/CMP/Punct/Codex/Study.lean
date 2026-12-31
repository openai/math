module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct.Codex
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct.Lantern

/-!
# Putting the panel to work
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct

namespace Codex

open Oven Studio Function
open scoped Classical

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K]
  {S : Stage K} {B : Album S.nominal} (r : Codex B)

/-- Block parameters and geometric certificate for a codex. -/
structure Study (ℓ : ℕ) (J : Finset ℕ) where
  C : Type
  [few : Finite C]
  [ne : Nonempty C]
  d : Dial C r.P.h
  row : r.F.Row J
  P : r.F.Panel J d
  H : Hue r.P.a ℓ
  paint : P.Spin H.χ

attribute [instance] Study.few Study.ne

namespace Study

variable {r} {ℓ : ℕ} {J : Finset ℕ} (R : r.Study ℓ J) (b : r.P.Kind)
  {s t : Finset ℕ} {X Y : Test} {D D' : ShortFan r.P.h}

abbrev paper (r : Codex B) (b : r.P.Kind) := r.F.folio (r.P.mode b)

theorem access {s t} (p : t = s) : paper r b s ≤ paper r b t := by rw [p]

include R in
theorem can {s t} (k : Face J s) (p : t = s) : r.F.Row t := by
  rw [p]; exact R.row.mono k.sub

def read (k : Face J s) (X : Test) (p : X.face = s) : paper r b s →ₗ[r.P.target.R] r.P.sky X :=
  (r.look b X (R.can k p)).comp (Submodule.inclusion (access b p))

theorem read_range (k : Face J s) (X p) : (R.read b k X p).range = r.P.basin b X := by
  subst s
  exact r.range b X (R.can k rfl)

theorem dark (k : Face J s) (X p x) :
    R.read b k X p x = 0 ↔ r.F.Hush X x.val :=
  r.zero b _ _ ⟨x, access b p x.2⟩

def see (k : Face J s) (D : ShortFan r.P.h) (p : D.val.face = s) :
    paper r b s →ₗ[r.P.target.R] (r.P.germ b).val D :=
  (R.read b k D.val.test p).codRestrict _ (fun _ => (R.read_range b k D.val.test p).le ⟨_,rfl⟩)

theorem see_zero (k : Face J s) (D p x) :
    R.see b k D p x = 0 ↔ r.F.Hush D.val.test x.val :=
  Subtype.coe_inj.symm.trans (R.dark b k D.val.test p x)

theorem dip (k : Face J s) (p : D.val.face = s)
    (q : X ≤ D.val.test) (e : X.face = s) (x) :
    r.P.plain q (R.see b k D p x).val = R.read b k X e x :=
  r.send b (R.can k e) (R.can k p) q (access b p x.prop) (access b e x.prop)

theorem black (k : Face J s) (p : D.val.face = s)
    (q : X ≤ D.val.test) (e : X.face = s) (x) :
    r.P.plain q (R.see b k D p x).val = 0 ↔ r.F.Hush X x.val := by
  rw [R.dip _ _ _ _ e, dark]

def e (k : Face J s) (a : ℕ → R.C) : Module.End r.P.target.R (paper r b s) :=
  (R.P.sector s a).restrict (fun _ h => R.P.stable k.sub _ a h)

theorem onto (k : Face J s) (D p) : Surjective (R.see b k D p) := by
  intro y
  obtain ⟨x,h⟩ := (R.read_range b k D.val.test p).ge y.prop
  exact ⟨x,Subtype.ext h⟩

theorem carry (i : s ⊆ t) (k : Face J s) (l : Face J t)
    (p q) (a : D ≤ D') (x) :
    r.P.plain (Fan.test_mono a) (R.see b k D' q x).val =
      (R.see b l D p ⟨x,r.F.folio_widen i x.prop⟩).val :=
  r.send b (R.can l p) (R.can k q) (Fan.test_mono a) (access b q x.prop)
    (access b p (r.F.folio_widen i x.prop))

theorem touch (k : Face J s) (D p a x)
    (h : R.see b k D p (R.e b k a x) ≠ 0) :
    R.d.Touch J a D.val := by
  subst s
  exact R.P.contact k.sub a x (r.F.laurent x.prop) (fun g =>
    h ((R.see_zero ..).mpr g))

theorem stays (k : Face J s) (D p a x)
    (h : R.see b k D p x = 0) : R.see b k D p (R.e b k a x) = 0 := by
  subst s
  exact (R.see_zero ..).mpr (R.P.quiet k.sub ((R.see_zero ..).mp h) a)

theorem tinted {Q} (dips : R.P.Dips Q) (k : Face J s)
    (p : D.val.face = s) (u) (hit : R.d.Hit J u D.val) :
    ∃ X, ∃ q : X ≤ D.val.test,
      (∀ g ∈ X.labels, Q u s g) ∧
      ∀ x, r.P.plain q (R.see b k D p x).val = 0 →
        R.see b k D p (R.e b k (baseColor u) x) = 0 := by
  subst s
  obtain ⟨Y,q,c,a,g⟩ := dips u D k.sub hit
  exact ⟨Y,q,a,fun _ hx => (R.see_zero ..).mpr (g _ ((R.black _ _ _ _ c _).mp hx))⟩

@[instance_reducible]
def lamp : Lantern r.P R.H b J R.d where
  obj s _ := Ob.of _ (paper r b s)
  arr i _ _ := Submodule.inclusion (r.F.folio_widen i)
  self _ _ := rfl
  paste _ _ _ _ _ _ := rfl
  e _ k := R.e b k
  congr _ k _ _ m := LinearMap.ext (fun _ => Subtype.ext
    (LinearMap.congr_fun (R.P.matchSector k.sub m) _))
  ortho _ k _ _ m _ := Subtype.ext (R.P.ortho k.sub m _)
  ext _ k _ _ h := Subtype.ext (R.P.ext k.sub (fun a => congrArg Subtype.val (h a)))
  select i _ l a x := Subtype.ext (R.P.select i l.sub a x)
  see _ := R.see b
  onto _ := R.onto b
  carry i k l := R.carry b i k l
  stays _ := R.stays b
  touch _ := R.touch b
  spin := R.paint.spin
  tint s k D p u hit := by
    obtain ⟨X,q,c,g⟩ := R.tinted b R.paint.dips k p u hit
    exact ⟨X,q,fun x h => c x h _ (by rw [← p]; exact D.val.rooted),g⟩

end Study
end Codex
end OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct
