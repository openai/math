module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Resolutions
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Dart.Armed
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Restrict.Concord

/-!
# Supply the resolution contracts using armed carriers

The family resolutions let us access kernel lines with the same
estimates as primal vertices, in a tame family (bounded arity).
Here we select the armed carriers (temporary gauges) for kernel
vertices, using the prescribed one at primal vertices. Compatibility
with the primary restriction arrows is via `OAI/NumberTheory/BirchSwinnertonDyer/BSD/P4/Ribbon/Restrict/Concord.lean`.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon

open _root_.CategoryTheory CategoryTheory Basecamp

variable {C : Context} {I : Type} {u : I → ℝ} {s : I → Set ℝ}

namespace ResolutionProof

private lemma restrict {X Y : Ribbon} {t} (h : Trim X Y t) :
    Restrict X Y :=
  ⟨h.le,h.root,h.coeff,h.base.le⟩

open Dart (Carrier Armed)
open Dart.Carrier (one)

private lemma concord {X Y : I → Ribbon} (hx : Camp C u s X) (hy : Camp C u s Y)
    (h : ∀ i, Restrict (X i) (Y i)) (i) :
    res C (X i) (Y i) = (one C X).arrow (one C Y) i :=
  (h i).res_eq (hx.valid i) (hy.valid i)

section Kernel

variable {X Y : I → Ribbon} {x : I → ℝ} (h : Cutover C u s X Y x)
include h

private lemma armed :
    ∃ c : Carrier C I, Armed u s (fun i => segDart (X i) (Y i) (x i)) c :=
  Dart.exists_armed h.bounded ⟨h.src.toCtrl,h.tgt.toCtrl,h.valid,h.gaps⟩ h.tgt.within

private lemma line (i) :
    Dart.Line (x i) (segDart (X i) (Y i) (x i)) (.one (X i)) (.one (Y i)) :=
  Dart.line_one _ _ (h.valid i).trim

@[instance_reducible]
private def ker
    {c : Carrier C I} (hc : Armed u s (fun i => segDart (X i) (Y i) (x i)) c) :
    KerLine C u s X Y x where
  K := c.caster
  fine := hc.fine
  ceil := hc.ceil
  floor := hc.floor
  kt := c.arrow (one C X)
  travels := hc.travels (.one h.bounded h.src) (fun i => (line h i).rel₁)
  bond := by
    have b := hc.bond (.one h.bounded h.src) (.one h.bounded h.tgt) (line h)
    rw [show (fun i => res C (X i) (Y i)) = _ from
      funext (concord h.src h.tgt (fun i => restrict (h.valid i).trim))]
    exact b.some

public theorem cutover :
    Nonempty (KerLine C u s X Y x) := by
  obtain ⟨_,hc⟩ := armed h
  exact ⟨ker h hc⟩

end Kernel

section Bridge
variable {X L R M : I → Ribbon} {x : I → ℝ} {g : I → Wide.Pole (Place ℚ)}
    (h : Valley C u s X L R M x g)
include h

public theorem valley :
    Nonempty (Bridge C u s X L R M x g) := by
  have r : Cutover C u s X R x :=
    .of_trim h.bounded h.top h.right (fun i => (h.fenced i).xr)
      (fun i => (h.fenced i).leaf)
  have m : Cutover C u s L M x :=
    .of_trim h.bounded h.left h.low (fun i => (h.fenced i).lm)
      (fun i => (h.fenced i).xl.subset (h.fenced i).leaf)
  obtain ⟨c,hc⟩ := armed r
  obtain ⟨d,hd⟩ := armed m
  obtain ⟨z,left,right,inv⟩ := hc.fence hd h.fenced h.guard
  refine ⟨{
    src := ker r hc
    tgt := ker m hd
    iso i := ⟨c.arrow d i,z i,left i,right i⟩
    square := ?_
    travels := hc.travels hd (fun i => (h.fenced i).rel_dart)
    inverse := inv
  }⟩
  intro i
  rw [concord h.top h.left (fun j => restrict (h.fenced j).xl) i]
  have xl := Dart.line_one _ _ (h.fenced i).xl
  have ox := Dart.Armed.one h.bounded h.top
  have ol := Dart.Armed.one h.bounded h.left
  exact (hc.comp ox ol (line r i).rel₁ xl.rel₂).trans
    (hc.comp hd ol (h.fenced i).rel_dart (line m i).rel₁).symm

end Bridge

section Cube

variable {ι : Type} {J : Finset ι}

/-- Internal form, allowing transport of vertices. -/
private structure Network [DecidableEq ι] (u : I → ℝ) (s : I → Set ℝ)
    (X : I → Corners J → Ribbon) (f : I → ι → ℝ) (K : Triad J → Caster C I) where
  fine (a) : Fine u s (K a)
  ceil (a i) : ((K a).wide i).ceil = (triData (X i) (f i) C a).ceil
  floor (a i) : ((K a).wide i).floor = (triData (X i) (f i) C a).floor
  map {a b : Triad J} (h : a ≤ b) (i : I) : (K a).wide i ⟶ (K b).wide i
  travels {a b} (h : a ≤ b) : Travels C u s (map h)
  id (a i) : map (le_refl a) i = 𝟙 _
  comp {a b c} (h : a ≤ b) (h' : b ≤ c) (i : I) :
    map h i ≫ map h' i = map (h.trans h') i
  primal {a b : Corners J} (h : a ≤ b) (i : I) :
    map (Triad.primal_mono h) i ≍ res C (X i a) (X i b)
  bond {j a b c} (l : Triad.Line j a b c) : Bond C u s (map l.fst) (map l.snd)

variable {X : I → Corners J → Ribbon} {f : I → ι → ℝ}

variable (h : Summit C u s X f)

include h in
private lemma supply (a : Triad J) :
    ∃ c : Carrier C I, Armed u s (fun i => dart (X i) (f i) a) c :=
  Dart.exists_armed h.bounded
    (h.gap.dart_ctrl h.positive (fun r => (h.camp r).toCtrl) a)
    (h.camp a.endpt).within

@[instance_reducible]
private def carr (a : Triad J) :=
  if a.k.card = 0 then one C (fun i => X i a.base) else (supply h a).choose

private lemma armed_carr (a : Triad J) :
    Armed u s (fun i => dart (X i) (f i) a) (carr h a) := by
  rw [carr]
  split
  · rename_i e
    rw [← Triad.primal_of_empty (Finset.card_eq_zero.mp e)]
    simp only [dart_primal,Triad.primal_base]
    exact .one h.bounded (h.camp _)
  · exact (supply h a).choose_spec

private lemma vertices_carr :
    vertices X (fun a => (carr h a).caster) = fun a => (carr h a).caster := by
  funext a
  rw [vertices]
  split
  · rename_i e
    rw [carr,ite_eq_left e]
    rfl
  · rfl

variable [DecidableEq ι]

private def net : Network u s X f (fun a => (carr h a).caster) where
  fine a := (armed_carr h a).fine
  ceil a := (armed_carr h a).ceil
  floor a := (armed_carr h a).floor
  map {a b} _ := (carr h a).arrow (carr h b)
  travels e := (armed_carr h _).travels (armed_carr h _) (fun i => (h.positive i).rel e)
  id a := (armed_carr h a).id
  comp e e' i := (armed_carr h _).comp (armed_carr h _) (armed_carr h _)
    ((h.positive i).rel e) ((h.positive i).rel e')
  primal {r t} e i := heq_of_eq (concord (h.camp r) (h.camp t)
    (fun i => restrict ((h.positive i).trim _ _ e)) i).symm
  bond l := ((armed_carr h _).bond (armed_carr h _) (armed_carr h _)
    (fun i => (h.positive i).line l)).some

private def extract {K : Triad J → Caster C I} (m : Network u s X f (vertices X K)) :
    Resolution C u s X f where
  rest := K
  fine := m.fine
  ceil := m.ceil
  floor := m.floor
  map := m.map
  travels := m.travels
  id := m.id
  comp := m.comp
  primal e i := eq_of_heq (m.primal e i)
  bond := m.bond

include h in
public theorem summit :
    Nonempty (Resolution C u s X f) :=
  ⟨extract ((vertices_carr h).symm ▸ net h)⟩

end Cube

end ResolutionProof
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon
