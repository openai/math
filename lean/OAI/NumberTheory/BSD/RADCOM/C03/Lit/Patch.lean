module
public import OAI.NumberTheory.BSD.RADCOM.C03.Lit.PatchDefs
public import OAI.NumberTheory.BSD.RADCOM.C03.Lit.Glue
public import OAI.NumberTheory.BSD.RADCOM.C03.Lit.ZoneShadow
import OAI.NumberTheory.BSD.RADCOM.Tactic.Chase

/-! # Patch via global models

* For any global model the patch equals the zoned part of its
  specialization (independence).
* For masked models (also modeling zero off zone), it equals
  the specialization.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM
open Sheet Budget Mold Mold.Mat

variable {X Y Z T : Mold} {r : RP} {S : Zone r} {h k c d : ℝ} {A B : X.Mat Y}

namespace Mold.Mat

structure Masked (S : Zone r) (h c : ℝ) (A B : X.Mat Y) : Prop extends Models S h c A B where
  away : ∀ v ∉ S, Low v (c-h) (entries B)

lemma Local.masked (ha : A.Local S c) (p : 0 ≤ h) :
    ∃ B, Masked S h c A B := by
  obtain ⟨D,l,s,t⟩ := ha.mask (sub_le_self _ p)
  have m := l.models h
  refine ⟨_, (m.shrink le_top).congr s.low, fun v hv => ?_⟩
  simpa using ent_sub (t.low v hv) (m.err v (by simp))

lemma Masked.down (m : Masked S h c A B) (le : k ≤ h) : Masked S k c A B :=
  ⟨m.toModels.down le, fun v hv => (m.away v hv).mono (by gcongr)⟩

lemma Masked.mono (m : Masked S h c A B) (le : c ≤ d) : Masked S h d A B :=
  ⟨m.toModels.mono le, fun v hv => (m.away v hv).mono (by gcongr)⟩

lemma Masked.add {C D : X.Mat Y} (m : Masked S h c A B) (n : Masked S h c C D) :
    Masked S h c (A+C) (B+D) :=
  ⟨m.toModels.add n.toModels, fun v hv => ent_add (m.away v hv) (n.away v hv)⟩

lemma Masked.comp {C D : Z.Mat X} (m : Masked S h c A B) (n : Masked S h d C D) (p : 0 ≤ h) :
    Masked S h (c+d) (A ⊚ₘ C) (B ⊚ₘ D) := by
  refine ⟨m.toModels.comp n.toModels p, fun v hv => ?_⟩
  rw [add_sub_assoc]
  exact ent_comp (m.loc.low_all v) (n.away v hv) m.gl.src

lemma Masked.ten {C D : Z.Mat T} (m : Masked S h c A B) (n : Masked S h d C D) (p : 0 ≤ h) :
    Masked S h (c+d) (A.ten C) (B.ten D) := by
  refine ⟨m.toModels.ten n.toModels p, fun v hv => ?_⟩
  rw [add_sub_assoc]
  exact ent_ten (m.loc.low_all v) (n.away v hv)

end Mold.Mat

namespace Coh
variable (W : Coh) [W.Coords]

attribute [wt] patch_src patch_tgt

lemma patch_of_model {g : W.C.Arr} (m : Models S h c A B)
    (s : (W.place r).Specializes h (W.lit.obj X) ((W.place r).shift c (W.lit.obj Y))
      (W.lit.map B) g) :
    W.patch S h c A =
      W.project S ((W.place r).red h ((W.place r).shift c (W.lit.obj Y))) ⊚ g := by
  have p := s.nonneg
  have m' : Models S h c A (A.model S h c) := Classical.epsilon_spec ⟨B,m⟩
  have t := (W.lit_specializable p m'.gl m'.loc).specializes
  have d := t.sub s (W.extended r)
  rw [← W.lit.map_sub m'.gl m.gl] at d
  have k := W.lit_shadow_killed S p (m'.gl.sub m.gl) (m'.loc.sub m.loc) (m'.diff m)
  dsimp only at k
  rw [d.shadow] at k
  unfold patch
  chase only [k, t.on', s.on', W.project_on S
    ((W.place r).red h ((W.place r).shift c (W.lit.obj Y)))]

lemma specializes_patch (p : 0 ≤ h) (m : Masked S h c A B) :
    (W.place r).Specializes h (W.lit.obj X) ((W.place r).shift c (W.lit.obj Y))
      (W.lit.map B) (W.patch S h c A) := by
  have s := (W.lit_specializable p m.gl m.loc).specializes
  rw [W.patch_of_model m.toModels s]
  have k := W.lit_shadow_killed Sᶜ p m.gl m.loc m.away
  dsimp only at k
  let D := (W.place r).red h ((W.place r).shift c (W.lit.obj Y))
  have l : (W.place r).Local D := ((W.place r).killed_red p _).isLocal
  rw [W.ker_project _ l, compl_compl] at k
  have a : (W.project S D).Proj D := ⟨W.project_on ..,W.project_idem l S⟩
  rw [(a.comp_eq_iff s.on'.tgt).mpr k]
  exact s

lemma patch_eq {g : W.C.Arr} (m : Masked S h c A B)
    (s : (W.place r).Specializes h (W.lit.obj X) ((W.place r).shift c (W.lit.obj Y))
      (W.lit.map B) g) :
    W.patch S h c A = g :=
  (W.specializes_patch s.nonneg m).unique s

lemma specializes_patch_top (p : 0 ≤ h) (ha : A.Global ⊤)
    (hl : A.Local (⊤ : Zone r) c) :
    (W.place r).Specializes h (W.lit.obj X) ((W.place r).shift c (W.lit.obj Y))
      (W.lit.map A) (W.patch (⊤ : Zone r) h c A) :=
  W.specializes_patch p ⟨Models.self ha hl, by simp⟩

lemma specializes_patch_zero (p : 0 ≤ h) (ha : A.Global ⊤)
    (hl : A.Local (⊤ : Zone r) 0) :
    (W.place r).Specializes h (W.lit.obj X) (W.lit.obj Y)
      (W.lit.map A) (W.patch (⊤ : Zone r) h 0 A) := by
  simpa using W.specializes_patch_top p ha hl

lemma patch_congr (p : 0 ≤ h) (ha : A.Local S c)
    (err : ∀ v ∈ S, Low v (c-h) (entries (A-B))) :
    W.patch S h c A = W.patch S h c B := by
  obtain ⟨D,m⟩ := ha.masked p
  exact (W.patch_eq ⟨m.congr err,m.away⟩ (W.specializes_patch p m)).symm

lemma patch_same (p : 0 ≤ h) (ha : A.Local S c) (e : A ≈ₘ B) :
    W.patch S h c A = W.patch S h c B :=
  W.patch_congr p ha fun _ _ => ent_same ent_zero (by simpa using (Same.refl A).sub e)

lemma project_patch (p : 0 ≤ h) (S : Zone r) (c : ℝ) (A : X.Mat Y) :
    W.project S ((W.place r).red h ((W.place r).shift c (W.lit.obj Y))) ⊚ W.patch S h c A =
      W.patch S h c A := by
  unfold patch
  rw [← Arr.comp_assoc, W.project_idem ((W.place r).killed_red p _).isLocal]

lemma patch_project (p : 0 ≤ h) (S : Zone r) (c : ℝ) (A : X.Mat Y) :
    W.patch S h c A ⊚ W.project S ((W.place r).red h (W.lit.obj X)) =
      W.patch S h c A := by
  rw [← W.project_natural S ((W.place r).killed_red p _).isLocal
    ((W.place r).killed_red p _).isLocal (W.patch_on ..), W.project_patch p]

lemma patch_shrink (p : 0 ≤ h) (ha : A.Local S c) {R : Zone r} (le : R ≤ S) :
    W.patch R h c A =
      W.project R ((W.place r).red h ((W.place r).shift c (W.lit.obj Y))) ⊚ W.patch S h c A := by
  obtain ⟨B,m⟩ := ha.masked p
  exact W.patch_of_model (m.shrink le) (W.specializes_patch p m)

lemma patch_shrink' (p : 0 ≤ h) (ha : A.Local S c) {R : Zone r} (le : R ≤ S) :
    W.patch R h c A =
      W.patch S h c A ⊚ W.project R ((W.place r).red h (W.lit.obj X)) := by
  rw [W.patch_shrink p ha le, W.project_natural R ((W.place r).killed_red p _).isLocal
    ((W.place r).killed_red p _).isLocal (W.patch_on ..)]

lemma patch_shrink_zero (p : 0 ≤ h) (ha : A.Local S 0) {R : Zone r} (le : R ≤ S) :
    W.patch R h 0 A =
      W.project R ((W.place r).red h (W.lit.obj Y)) ⊚ W.patch S h 0 A := by
  simpa using W.patch_shrink p ha le

end Coh
end OAI.NumberTheory.BSD.RADCOM
