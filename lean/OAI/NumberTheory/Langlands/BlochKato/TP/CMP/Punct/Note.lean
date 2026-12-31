module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct.Echo
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct.Oven.Pluck

/-!
# Sector projectors and duration marks
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct
namespace Octave

open Real (exp)
open Studio Set Filter Function
open scoped _root_.Topology NNReal Classical

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  {v : Place ℚ} (O : Octave K v)

namespace Tile

variable {O} {T : O.Tile}

theorem Carries.smul {w} (h : T.Carries w) (s : ℝ≥0) : T.Carries (s • w) :=
  fun n z y => h n z (pos_of_mul_pos_right y s.coe_nonneg)

/-- The unit mark, over all lanes. -/
def drum (T : O.Tile) :=
  T.dewy (O.single T.hue) (.const (1 / v.period) (one_div_nonneg.mpr O.pos.le))

theorem drum_high (n z) : T.drum n z ≤ 1 / v.period := dew_le ..

theorem drum_carries (T : O.Tile) : T.Carries T.drum := dew_carries _ _ _ fun _ h => h

end Tile
end Octave

namespace Oven

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] (F : Oven K)

class Oiled : Prop where
  oil : F.Oil

abbrev oil [F.Oiled] := Oiled.oil (F := F)

end Oven

namespace Octave

open Real (exp)
open Studio Set Filter Function
open scoped _root_.Topology NNReal Classical
open Oven _root_.MeasureTheory Fringe

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K]
  {F : Oven K} [F.Oiled] {O : Octave K F.v}

namespace Tile

/-- Generic drum variant (e.g., a lane). -/
structure Note (T : O.Tile) (w : Track K) : Prop where
  carries : T.Carries w
  tight : w.Tight
  cost : w.Cost (1 / Fintype.card (O.Bit T.level))
  buys (s : ℝ≥0) : 0 < s → ∀ᶠ n in atTop, F.Pays (s • w n) (F.b F.z) s

theorem note_of (T : O.Tile) (D : ShadeSet) (hD : ∀ x ∈ D, O.color x = T.hue)
    {l : ℝ} (h : 0 < l)
    (fee : ∀ w, (Rail.voice K D w).mass = w.mass / (Fintype.card O.G * l)) :
    let w := T.dewy D (.const (l / F.v.period) (div_nonneg h.le O.pos.le))
    (∀ (s : ℝ≥0) n, F.Exact (s • w n) (F.v.period / l)) →
    T.Note w := by
  let g := Rise.const (l / F.v.period) (div_nonneg h.le O.pos.le)
  have L := O.pos
  intro w ex
  have c := T.dew_carries D g hD
  refine ⟨c, T.dew_tight D g, ?_, fun s hs => ?_⟩
  · convert T.dew_cost D g _ fee using 1
    simp only [Bit, Fintype.card_prod,Fintype.card_fin,g,Rise.const,setIntegral_const,zone,
      Real.volume_real_Icc_of_le T.lt.le,smul_eq_mul,T.length,step]
    push_cast
    field_simp
  · apply (c.smul s).pay F.oil (F.pos _).le hs _ (ex s)
    intro n z _
    rw [Pi.smul_apply,Rail.smul_apply]
    calc
      _ ≤ F.v.period / l * (s * ((1 - mist n) * g (tick n z))) := by
        gcongr
        exact T.dew_bound ..
      _ = _ := by
        simp only [g,Rise.const]
        field_simp
        exact mul_comm ..

theorem beat (T : O.Tile) : T.Note T.drum := by
  apply T.note_of _ (fun _ h => h) zero_lt_one (by simpa using O.price T.hue)
  intro s n
  rw [div_one]
  exact (T.drum_carries.smul s).exact n

variable (O)

def concert {n} (d) (f : O.Bit n → Track K) (h : ∀ b, (mk n b d).Note (f b)) :
    F.Score (O.Bit n) where
  oil := F.oil
  play := f
  tight b := (h b).tight
  share _ := 1 / Fintype.card (O.Bit n)
  nn _ := by positivity
  total := by simp; field_simp
  cost b := (h b).cost
  skew {b c} e := (h b).carries.skew (h c).carries (apart e d).base
  buys b := (h b).buys

def music (n : ℕ) :=
  concert O 0 (fun b => (mk n b 0).drum) fun _ => beat _

variable {O}

def key (T : O.Tile) (i : ℕ) : F.Key := (music O T.level).key i T.bit

variable {T U : O.Tile} {A : Finset ℕ} {i : ℕ} {d : ℕ → Paint K}
  (ax : F.OpenAxis i) (m : F.Flag A d i)

@[simp] theorem key_base : T.base.key i = T.key i := rfl
@[simp] theorem key_shift (k) : (T.shift k).key i = T.key i := rfl

theorem tuned (T : O.Tile) (h : F.OpenAxis i) (hi : i ∈ A) : (T.key i).Tuned A :=
  (music O _).tuned h hi _

include m in
theorem fits (T : O.Tile) : (T.key i).Fits A :=
  T.tuned m.axis m.here Finset.Subset.rfl m.perm

include m in
theorem keeps (T : O.Tile) : (T.key i).Keeps (F.box A d) := T.fits m m.toGood

section
include ax

theorem sum (O : Octave K F.v) (n d) (x) :
    ∑ b : O.Bit n, ((mk n b d).key i).op x = x :=
  (music O n).sum ax _

theorem Apart.zero (g : T.Apart U) : T.key i * U.key i = 0 :=
  (music O _).orthogonal _ ax
    (U.base.drum_carries.skew T.base.drum_carries g.symm.base)

theorem Sub.le (g : T.Sub U) : T.key i ≤ U.key i :=
  (music O _).under ax _ _ fun _ h =>
    ((apart (Ne.symm h) U.deck).of_sub g).symm.zero ax

theorem Note.extend {w} (f : T.Note w) :
    ∃ S : F.Score (O.Bit T.level), S.play T.bit = w ∧ S.key i T.bit = T.key i := by
  obtain ⟨n,b,d⟩ := T
  let p := fun x => if x = b then w else (Tile.mk n x d).drum
  have h (x) : (Tile.mk n x d).Note (p x) := by
    unfold p
    split
    · subst x; exact f
    exact beat _
  let S := concert O d p h
  let R := music O n
  refine ⟨S,show p b = _ by simp [p],
    le_antisymm (R.under ax (S.key i b) b ?_) (S.under ax (R.key i b) b ?_)⟩
  · intro x e
    exact S.orthogonal R ax ((h b).carries.skew (Tile.mk n x 0).drum_carries
      (apart (Ne.symm e) 0))
  · intro x e
    exact R.orthogonal S ax ((Tile.mk n b 0).drum_carries.skew (h x).carries
      (apart (Ne.symm e) 0))

end

section
include m

theorem Note.cover {w s} (f : T.Note w) (hs : 0 < s) :
    (T.key i).part (F.damp A d i w s) ≤ F.box A (d - F.nail i s) := by
  obtain ⟨S,rfl,e⟩ := f.extend m.axis
  rw [← e]
  exact S.cover m hs _

omit [F.Oiled] in
theorem Note.mute {w} {s : ℝ≥0} (f : T.Note w) (hs : 0 < s) :
    F.box A (d - F.nail i s) ≤ F.damp A d i w s :=
  m.toGood.buys m.here m.perm m.ne (f.buys s hs)

theorem off {w} (h : Track.Tight w) (g : F.Skew T.drum w) :
    (T.key i).part (F.box A d) ≤ F.muff A d i w := by
  obtain ⟨S,y,e⟩ := T.beat.extend m.axis
  rw [← e]
  exact S.off m h (by rwa [y])

theorem null {x} (h : x ∈ F.hole A d i T.drum) : (T.key i).op x = 0 := by
  obtain ⟨S,y,e⟩ := T.beat.extend m.axis
  rw [← e]
  exact (S.null_iff m _ (F.hole_box h)).mpr (by rwa [y])

end

variable {x : F.Y} {p : F.Site}

include ax

theorem subtiles {n} (hn : T.level ≤ n)
    (h : ∀ U : O.Tile, U.Sub T → U.level = n → (U.key i).op x ∈ p) :
    (T.key i).op x ∈ p := by
  rw [← sum ax O n T.deck ((T.key i).op x)]
  refine Submodule.sum_mem p fun b _ => ?_
  let U := mk n b T.deck
  change (U.key i).op _ ∈ p
  rcases refine (T := U) (U := T) rfl hn with g|g
  · rw [Key.through (g.le ax)]
    exact h U g rfl
  rw [←Key.mul_apply,g.zero ax]
  exact p.zero_mem

theorem patch
    (h : ∀ t ∈ T.zone, ∃ V ∈ 𝓝 t, ∀ U : O.Tile, U.Sub T → U.zone ⊆ V → (U.key i).op x ∈ p) :
    (T.key i).op x ∈ p := by
  obtain ⟨_,hn,g⟩ := small (P := fun U => (U.key i).op x ∈ p) h
  exact subtiles ax hn g

end Tile

end Octave
end OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct
