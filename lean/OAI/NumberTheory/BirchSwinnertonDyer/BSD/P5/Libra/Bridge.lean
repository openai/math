module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Libra.Manifest.Manifest
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Calibration
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Libra.Color
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Libra.Feather
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Libra.Validation.Tests
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Libra.Chroma.ColorMatch
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Libra.Tint

/-!
# Validation and tests
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Libra
open _root_.CategoryTheory CategoryTheory P4 Rect P4.Spec BSDSpec.Libra

variable (B : Basin) (d : Dial)
local notation "C" => B.toContext

/-- Bead on singleton live axis and chosen interval. -/
abbrev bead : Bead C :=
  ⟨⟨d.lo, d.hi, d.lt, d.short⟩, B.axis d.x, B.live d.x⟩

namespace Manifest

/-- Same sill, for calculation via inventory (scene is
literally the route of the test). -/
abbrev frame : Sill C :=
  ⟨(bead B d).toSpec, ((route B).obj d.test).val, (strut_valid B d.test).1⟩

open P3.Stars in
lemma frame_eq : frame B d = sill (bead B d) := by
  rw [frame,sill,Sill.mk.injEq]
  refine ⟨rfl,Aster.ext ?_ rfl ?_⟩
  · rw [route_face]; exact Finset.map_singleton ..
  · rw [route_test]
    funext i
    by_cases h : i ∈ Set.range B.axis
    · obtain ⟨j,rfl⟩ := h
      rw [Aster.rename_wind]
      rfl
    · exact Aster.rename_wind_of_notMem _ _ h

variable (S : Finset Nat.Primes) (hs : Guarded S) (V : menu.Entries S)
local notation "opp" => scene_opens S

include hs in
lemma width_sup (n : ℕ) :
    Wide.Supported (↑(opens S) : Set (Place ℚ)) (width n) := by
  intro v hv
  have : dyad ≠ v := fun e => hv (e ▸ hs.two_mem_opens)
  exact Finsupp.single_eq_of_ne this.symm

lemma bottom_eq (n : ℕ) (v) :
    (bottom (scene S) v n : ℝ) = -width n ((opp) v) := by
  change (_:ℝ) = -width n v.val
  rw [bottom]
  split <;> rename_i h
  · have e : v.val = dyad := (scene_range S ..).mp h
    rw [e]; simp [width]
  · have e : v.val ≠ dyad := mt (scene_range S ..).mpr h
    simp [width,e]

local notation "I" => inventory B S _ opp
local notation "A" => berth B V.obj d.test

def pages (c) {N} (high : ∀ n, N ≤ n → Far ((A) c).wide n) :
    Pages (scene S) I V d.test c
      (fun {n} (_ : N ≤ n) => sand C (((A) c).wide.E (width n))) where
  exp h v := entry C _ (high _ h).high ((opp) v)
  image {n} h p m {_} x :=
    letI : Fintype (scene S).W.V := (scene S).fintype
    visible C ((A) c) (opens S) (infinite_mem_opens ..) opp (high _ h).high
      (width_sup S hs n) _ (bottom_eq S n) p m x
  detect := detect C ((A) c) (fun n => high _ n.property)

local notation "f" => frame B d

def validate : Validation d (scene S) I V ((f).span V.obj) where
  lo := pages B d S hs V d.lo (fun _ => (f).lo_far V.obj)
  hi := pages B d S hs V d.hi (fun _ => (f).hi_far V.obj)
  asc h v :=
    move C ((A) d.lo) ((A) d.hi) _
      (convey_lifts B V.obj le_rfl (d.test.fits_self d.lt.le))
      ((f).high_lo V.obj h) ((f).high_hi V.obj h) ((f).allows V.obj _)
      ((opp) v)
  inc h g v :=
    inc C ((A) d.hi) ((f).high_hi V.obj h) (width_mono g) ((opp) v)
  mild h :=
    weigh C (TameSys.AllMap.const_map (fun _ : Unit => 0)
      (((f).rise V.obj).onE ((f).high_lo V.obj h) ((f).high_hi V.obj h) ((f).allows V.obj _)))
  tame h := weigh_inc C ((A) d.hi) _ ((f).high_hi V.obj h)

end Manifest

lemma width_north (n : ℕ) : 0 ≤ -width n Chroma.north := by simp [Chroma.north]

variable (S : Finset Nat.Primes)
local notation "e" => P4.Spec.entry B S _ (d.live (sky B))

/-- Validation and matching agreement. -/
structure Bridge (t : Sill C) where
  val (V : menu.Entries S) :
    Validation d (scene S) (inventory B S _ (scene_opens S)) V (t.span V.obj)
  arch (V W : menu.Entries S) [Subsingleton (V.obj : Primary).obj.ι] (i j U k hx hy f) :
    (val V).arch (val W) e i j U k hx hy f ↔
    ∀ m, colored C t.scene t.here t.hi _ (width_north (2*k)) V.obj W.obj
      (t.high_hi V.obj hx) (t.high_hi W.obj hy)
      i j (P3.Spec.zone (v := (scene S).arch) U) k (⟨2,Nat.prime_two⟩ : Nat.Primes) m
      (f.red (⟨2,Nat.prime_two⟩ : Nat.Primes) m)
  fin (V W : menu.Entries S) (p v n hx hy β) :
    Quilled C V.obj W.obj t.scene t.hi _
      (t.high_hi V.obj hx) (t.high_hi W.obj hy) p v β →
    (val V).fin (val W) e p v n hx hy β

open Manifest

private lemma hi_eq (hs : Guarded S) (V : menu.Entries S)
    {n} (h : ((frame B d).span V.obj).N ≤ n) (p m) :
    (validate B d S hs V).hi.exp h (scene S).arch p m =
      Chroma.archJet B S d.test d.hi V p m _ (width_north n)
        ((frame B d).high_hi V.obj h) := by
  change Manifest.entry C (berth B V.obj d.test d.hi) ((frame B d).high_hi V.obj h)
    Chroma.north p m = _
  rw [Manifest.entry, Wide.intoTotal_expand _ _ _ (width_north n), Category.assoc]

/-- The validated spans on the bead corresponding to this dial. -/
theorem bridge (hs : Guarded S) :
    Nonempty (Bridge B d S (sill (bead B d))) := by
  rw [← frame_eq]
  refine ⟨⟨validate B d S hs, ?_, ?_⟩⟩
  · intro V W hv i j U k hx hy f
    apply forall_congr'
    intro m
    dsimp only
    rw [hi_eq, hi_eq, ← Int.cast_natCast (R := ℝ)]
    exact Chroma.match_color B S _ (d.live (sky B)) d.test (d.fits (sky B)) d.hi V W
      i j U k _ m _ (width_north (2*k)) ((frame B d).high_hi V.obj hx)
      ((frame B d).high_hi W.obj hy) _
  · intro V W p v n hx hy β h
    exact tinted_of_quilled B S _ (d.live (sky B)) V W d.test
      (d.fits (sky B)) _ _ ((frame B d).high_hi V.obj hx)
      ((frame B d).high_hi W.obj hy) p v β h

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Libra
