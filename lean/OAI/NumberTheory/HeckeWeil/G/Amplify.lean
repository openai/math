module
public import OAI.NumberTheory.HeckeWeil.G.Diagonal
public import OAI.NumberTheory.HeckeWeil.G.UStage
public import OAI.NumberTheory.HeckeWeil.G.DupStage
public import OAI.NumberTheory.HeckeWeil.G.DupSplit

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.G

open OAI.NumberTheory.Transcendence.Schanuel.CAT UL
open Filter

namespace Ultra

variable {ι : Type 1} (U : Ultrafilter ι)

section
open Dup

lemma pad_ae {F : ι → Frame} {S T : frame U F} (h : ∀ᶠ i in U, S i ≤ T i) : S ≤ T := by
  classical
  let X : frame U F := fun i =>
    if h : Nonempty (Pad (S i) (T i)) then (Classical.choice h).rest else (F i).unit
  let p : Patch U := ⟨_, h⟩
  exact ⟨X, gate p (fun i (hi : Nonempty _) => by
    change (S i ▣ X i) ⟶ᵍ T i
    dsimp [X]
    rw [dite_eq_left hi]
    exact (Classical.choice hi).via)⟩

instance [Free U] {F : ι → Frame} : Rich (frame U F) where
  bound S := by
    obtain ⟨n, hn⟩ := Free.exists_tendsto (U := U)
    have b (i : ι) : ∃ T, ∀ k ≤ n i, S k i ≤ T := by
      obtain ⟨T, h⟩ := ((Set.finite_Iic (n i)).image (fun k => S k i)).bddAbove
      exact ⟨T, fun k hk => h ⟨k, hk, rfl⟩⟩
    choose T h using b
    exact ⟨T, fun k => pad_ae U ((hn.eventually (eventually_ge_atTop k)).mono fun i => h i k)⟩

end

variable {F G : Frame} {A : F} (W : Web F)

abbrev large := web U (fun _ => W)

lemma lim_const (x : W A) : Lim (fun _ => x)
    (UL.point U 0 (fun _ => x) : large U W (constReg U A)) :=
  Near.lim_point ⟨dist x 0, Eventually.of_forall fun _ => le_refl _⟩

def diagonal : Emb W (back (large U W)) where
  map x := UL.point U 0 (fun _ => x)
  zero _ := (lim_const U W _).unique lim_zero
  dist x y := tendsto_nhds_unique ((lim_const U W x).dist (lim_const U W y)) tendsto_const_nhds
  ten x y := (lim_const U W _).unique ((lim_const U W x).gten (lim_const U W y))
  act g x := (lim_const U W _).unique ((lim_const U W x).gact (fun _ => g))

lemma law_diagonal [Lat W] [Free U] : (diagonal U W).Law where
  inf x y := (lim_const U W _).unique ((lim_const U W x).inf (lim_const U W y))
  sup x y := (lim_const U W _).unique ((lim_const U W x).sup (lim_const U W y))
  shift x s := (lim_const U W _).unique ((lim_const U W x).shiftConst s)

abbrev amp := back (Dup.web (large U W))

abbrev inc : Emb W (amp U W) :=
  (diagonal U W).trans (backEmb (Dup.inject _))

variable {W} {V : Web G} {r : Recode F G}

lemma extend_inc (j : Emb W (V.pull r)) :
    ∃ k : Emb (amp U W) ((amp U V).pull r),
      ∀ {A} (x : W A), k.run (inc U W x) = inc U V (j.run x) := by
  let e := embRecode U (fun _ => r) (fun _ => j)
  let v := Dup.inject (large U V)
  refine ⟨backRec (Dup.lift (e.trans (v.pull _))), ?_⟩
  intro A x
  let a : large U W (constReg U A) := diagonal U W x
  refine (Dup.lift_inject _ a).trans ?_
  exact congrArg v.map (((lim_const U W x).grun (r := fun _ => r) (fun _ => j)).unique
    (lim_const U V (j.run x)))

variable [Free U]

@[implicit_reducible] def amplifier : Amplifier where
  amp := amp U
  inc := inc U
  curved _ := inferInstance
  cat _ := inferInstance
  factor _ := factor_back _ Dup.factor
  extend := extend_inc U
  lat _ := inferInstance
  law W := (law_diagonal U W).trans (law_backEmb Dup.inject_law)
  blocks _ := inferInstance

variable [ResetAPI] {P : Type} {ν : P → ℝ} (S : Stage ν)

abbrev wide := stage U (fun _ => S)

local instance : Dup.Rich (wide U S).F :=
  (inferInstance : Dup.Rich (frame U fun _ => S.F))

def generic : Emb S.X (back (wide U S).X) where
  map x := ⟨diagonal U S.X x, ((law_diagonal U S.X).tight x).mpr (AllTight.tight _)⟩
  zero A := AR.Region.ext ((diagonal U S.X).zero A)
  dist := (diagonal U S.X).dist
  ten x y := AR.Region.ext ((diagonal U S.X).ten x y)
  act g x := AR.Region.ext ((diagonal U S.X).act g x)

lemma law_generic : (generic U S).Law where
  inf x y := AR.Region.ext ((law_diagonal U S.X).inf x y)
  sup x y := AR.Region.ext ((law_diagonal U S.X).sup x y)
  shift x s := AR.Region.ext ((law_diagonal U S.X).shift x s)

def outWide : Emb (wide U S).X (large U S.X) where
  map x := x.val
  zero _ := rfl
  dist _ _ := rfl
  ten _ _ := rfl
  act _ _ := rfl

lemma law_outWide : (outWide U S).Law where
  inf _ _ := rfl
  sup _ _ := rfl
  shift _ _ := rfl

variable {D : S.F}

abbrev gen (x : S.X D) : (wide U S).X (constReg U D) :=
  generic U S x

lemma height_gen (x : S.X D) : (wide U S).h (gen U S x) ≤ S.h x :=
  stage_le (x := fun _ => x) (lim_const U S.X x) (.of_forall fun _ => le_rfl)

lemma R_gen (v) (x : S.X D) :
    (wide U S).R v (gen U S x) = diagonal U (S.Y v) (S.R v x) :=
  (lim_beam U (fun _ => S.toBare) v (A := constReg U D) (lim_const U S.X x)).unique
    (lim_const U (S.Y v) (S.R v x))

lemma wide_factor : HeightFactor (Dup.stage (wide U S)) := by
  have : Dup.Rich (Dup.stage (wide U S)).F := (inferInstance : Dup.Rich (wide U S).F)
  have : Dup.Idempotent (Dup.stage (wide U S)).X :=
    (inferInstance : Dup.Idempotent (Dup.web (wide U S).X))
  intro A B
  exact Dup.height_factor (Dup.stage (wide U S))

abbrev dupSetup : Setup (Dup.web (wide U S).X)
    (fun v => Dup.web (large U (S.Y v))) ν :=
  (Dup.stage (wide U S)).setup

def exhibit : @Exhibit _ _ (amplifier U) S :=
  letI := amplifier U
  {
    X := back (Dup.web (wide U S).X)
    setup := backSetup (dupSetup U S)
    gen := (generic U S).trans (backEmb (Dup.inject (wide U S).X))
    gen_law := (law_generic U S).trans (law_backEmb Dup.inject_law)
    out := backEmb (Dup.lift ((outWide U S).trans (Dup.inject _)))
    out_law := law_backEmb (Dup.lift_law ((law_outWide U S).trans Dup.inject_law))
    triangle x := Dup.lift_inject ((outWide U S).trans (Dup.inject _)) (gen U S x)
    R_gen v x := (Dup.R_inject (wide U S) v (gen U S x)).trans
      (congrArg (Dup.inject (large U (S.Y v))).map (R_gen U S v x))
    height x := (Dup.height_inject (wide U S) (gen U S x)).le.trans (height_gen U S x)
    factor := heightFactor_back (dupSetup U S) (wide_factor U S)
  }

end Ultra

def Ultra.standard : Ultrafilter (ULift.{1} ℕ) :=
  Ultrafilter.of (Filter.map ULift.up atTop)

lemma Ultra.down : Tendsto (ULift.down : ULift.{1} ℕ → ℕ) standard atTop :=
  Tendsto.mono_left (by simp [Tendsto, map_map, Function.comp_def]) (Ultrafilter.of_le _)

instance : Free Ultra.standard := ⟨⟨_, Ultra.down⟩⟩

/-- Spectator API, using the reset operation for the UL step. -/
@[implicit_reducible] def spectatorAPI [ResetAPI] : SpectatorAPI where
  toAmplifier := Ultra.amplifier Ultra.standard
  exhibit := Ultra.exhibit Ultra.standard

end OAI.NumberTheory.HeckeWeil.G
