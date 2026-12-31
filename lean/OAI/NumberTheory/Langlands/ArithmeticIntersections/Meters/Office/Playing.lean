module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Office.Orchestra
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Office.Balance
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Sustain

/-!
# Songs at all scales
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

variable {rawFog : UFrame ℕ} [RawFree rawFog]

open Arith Measurements Entropy.Comparison _root_.Filter
open scoped PF.PrimeCentral _root_.Topology

variable {B : Base} [SlopeTensor B.R] [∀ v : B.ground, v.val.Central]

variable [Full B.R] {d : Press B}

open Press
variable {p : Nat.Primes}

variable [HaveSun]

namespace Office
open Decks

variable {o : Office d}

variable (o)

lemma canon_good (rd : d.Ready) (x : o.Lats p) :
    (Crate.canonical x).Good := by
  obtain ⟨i⟩ := (d.c.mean p).nonempty
  exact (rd.voice o.n i).lens.canonical (A := o.A) x

variable {o}

lemma of_resonates (rd : d.Ready)
    (x : ℕ → o.Lats p) {r : o.StringSet p} {a : o.P} {δ : ℕ → ℝ}
    (hδ : Tendsto δ haze.f (𝓝 0)) (ha : IsScalarBound 0 a)
    (near : ∀ s,
      let y := (B.prime p).canSun a
      (x s).pt ∈ Set.Icc (shift y (-δ s)) (shift y (δ s)))
    (hr : ∀ s, (Crate.canonical (x s)).Resonates (r s)) : GoodSong r a := by
  obtain ⟨y,hy⟩ := lattice a ha p
  have close (i : d.c.Sky p) : (d.c.harp i).Close (A := o.A) y r := by
    refine ⟨fun s => Crate.canonical (x s), δ, hδ, .of_forall fun s =>
      ⟨o.canon_good rd _,hr s, ?_⟩⟩
    rw [← Place.Lat.pt_le, ← Place.Lat.pt_le, Place.Lat.pt_shift, Place.Lat.pt_shift, hy]
    exact near s
  choose v hv using fun i => (rd.voice o.n i).lift (close i)
  refine ⟨fun s => ⟨(hr s).rings.ok,(hr s).hears.ok⟩,v,fun i => ?_⟩
  unfold ray
  rw [←hy]
  exact hv i

lemma of_plain (rd : d.Ready) {x : ℕ → o.Lats p} {a : o.P} (ha : IsScalarBound 0 a)
    (hx : ∀ s, (x s).pt = (B.prime p).canSun a) :
    GoodSong (fun s => (Crate.canonical (x s)).reed) a := by
  apply of_resonates rd x (δ := fun _ => 0) tendsto_const_nhds ha
  · intro s; simp [hx]
  · intro s
    have g := o.canon_good rd (x s)
    exact ⟨⟨g,fun _ {_} _ => rfl⟩,⟨g,fun _ {_} _ => rfl⟩⟩

omit [HaveSun] in
lemma mesh_pos (s) : 0 < mesh s := by unfold mesh; positivity

omit [HaveSun] in
lemma mesh_lim (z : ℝ) :
    Tendsto (fun s => mesh s * z) haze.f (𝓝 0) := by
  have m : Tendsto mesh haze.f (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.mono_left haze_free
  simpa using m.mul_const z

namespace Orchestra

variable [VerticalSystem] {u : o.Orchestra}
variable (g : u.Plays) (a : o.Authorized) (rd : d.Ready)
variable (p)
include g a rd

lemma Plays.low {h} (hh : 0 ≤ h) : GoodSong (u.plainLow p h) (dilate h o.f) :=
  of_plain rd (dil_bound (split_bound a.f) hh) (fun s => (g.hit s).plain p hh)

lemma Plays.zero : GoodSong (u.plainLow p 0) 0 :=
  zero_dilate o.f ▸ g.low p a rd le_rfl

lemma Plays.high : GoodSong (u.plainHigh p) o.y :=
  of_plain rd (split_bound a.y) (fun s =>
    (g.aim s).plain p zero_le_one |>.trans (by rw [one_dilate]))

variable [LocalSingAPI B.R]

lemma Plays.low_bass : GoodSong (u.bassLow p) (o.plus o.f) := by
  refine of_resonates rd (fun s => (u.T s).s.bass p o.g.z) (mesh_lim o.g.z)
    (o.plus_bound (split_bound a.f)) (fun s => (g.hit s).bass p o.g.zpos.le) (fun s => ?_)
  have hd := (g.sound s).feeds p o.g.zpos.le
  refine ⟨⟨hd.good,?_⟩,⟨o.canon_good rd _, fun _ {_} _ => rfl⟩⟩
  obtain ⟨i,hi,e⟩ := hd.epic
  intro v P f
  dsimp only [bassLow]
  rw [e, Mor.seq_assoc]
  exact Sustain.pre _ i v hi _

lemma Plays.high_bass : GoodSong (u.bassHigh p) (o.plus o.y) := by
  refine of_resonates rd (fun s => (u.T s).t.bass p o.g.z) (mesh_lim o.g.z)
    (o.plus_bound (split_bound a.y)) (fun s => (g.aim s).bass p o.g.zpos.le) (fun s => ?_)
  have hd := (g.sound s).reads p o.g.zpos.le
  refine ⟨⟨o.canon_good rd _, fun _ {_} _ => rfl⟩,⟨hd.good,?_⟩⟩
  obtain ⟨i,hi,e⟩ := hd.sat
  intro v P f
  dsimp only [bassHigh]
  rw [e, ←Mor.seq_assoc]
  exact Sustain.post _ i v hi _

end Orchestra

lemma Authorized.orchestra [VerticalSystem] [B.Regular] [StereoAPI] (a : o.Authorized) :
    ∃ u : o.Orchestra, u.Plays := by
  choose T st lo hi using fun s =>
    StereoAPI.speakers (spec B) a.f a.y o.Rpos (mesh_pos s)
  exact ⟨⟨T⟩,st,lo,hi⟩

end Office
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
