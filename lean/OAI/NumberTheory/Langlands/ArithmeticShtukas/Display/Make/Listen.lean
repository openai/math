module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Display.Make.Crossing
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Display.Make.Style

/-!
The choir of a shot. Cuts respect thickness links and crossings.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Display.Make

open scoped Ac
open Cloud Wires

open Filter
open scoped Topology
variable [Serre.Available.{0}] [Brew]
variable {B : Cloud} [B.Central] {D : DiskChart} {P : Pod B D} {a : Band D}
variable {J : Type} {V : UFrame J} {S : Slots B D V} (l : S.Valid P)

local notation "H" => V.brew fun _ => B
local notation "W" => Cloud.W H
local notation "ac" => Running.active (Cloud.R H)
local notation "wr" => Active.wr ac
local notation "wl" => Active.wl ac

variable {I : Type} {U : UFrame I}
local notation "bb" => fun _ : I => B
local notation "hh" => fun _ : I => H
local notation "E" => U.brew bb
local notation "Sea" => U.brew hh
local notation "see" => U.pass bb
local notation "seeH" => U.pass hh
local notation "T" => U.tint B V

variable {K : I → (V.brew fun _ => B).N} (s t : Shot S a U K)
variable {X Y : (U.brew fun _ => B).N} {d : ℝ}
local notation "Tcell" s:arg i:arg => S.T (Shot.t s i)

def reed (i : I) : Reed a := ⟨s.z i, s.t i, s.tpos i⟩

@[instance_reducible]
def hear : Choir P a U H where
  row i := Reed.row B V (K i ⊗ₒ (Tcell s i))
  read i := (reed s i).pad l (K i)
  wt i := (W).rank (K i ⊗ₒ (Tcell s i))
  scale := s.scale
  pos := s.pos
  tends := s.tends
  voice i := (reed s i).pad_voice l (K i)

variable [Blend]

lemma hear_F : (hear l s).F = s.F := rfl

local notation "k" => hear l s

section
omit [B.Central] [Blend]

private lemma bmat_left (X Y Z : (Sea).N)
    (f : ∀ i, (W).Mat (seeH i X) (seeH i Y)) :
    (Sea).R.active.wl Z (U.bmat hh X Y f) =
      U.bmat hh (Z ⊗ₒ X) (Z ⊗ₒ Y) fun i => wl (seeH i Z) (f i) := by
  rw [Active.wl]
  erw [← U.bmat_wire, ← U.bmat_wire, ← U.bmat_wr, ← U.bmat_seq, ← U.bmat_seq]
  rfl

private lemma gap_limit (X : (Sea).N) (u v : U.RawCut hh d X) :
    Tendsto (fun i => gap (u i) (v i)) U.f
      (𝓝 (gap (U.bsub hh d X u) (U.bsub hh d X v))) := by
  rw [gap, ← U.bsub_inf]
  exact (U.bsub_len hh d X u).sub (U.bsub_len ..)

end

variable [ExtensionKit.{0,0}]

lemma value_whisk (f : Panel P U X d) (Z : (E).N) :
    (k).value (f.cyl Z) =
      (((Sea).W.eval d).map (tAssoc s.wire ((T).F X) ((T).F Z)).hom).push
        ((Sea).R.cyl ((T).F Z) ((k).value f)) := by
  unfold Choir.value
  erw [← U.bedge_map, ← U.bsub_cyl, ← U.bsub_push]
  exact congrArg _ (funext fun i => (reed s i).cyl_pad l (K i) (f.cell i) (see i Z))

def link (m : ∀ i, (W).Mat (Tcell s i) (Tcell t i)) : (Sea).W.Mat s.wire t.wire :=
  U.bmat hh s.wire t.wire fun i => wl (K i) (m i)

lemma value_cross (m : ∀ i, (W).Mat (Tcell s i) (Tcell t i))
    (h : ∀ i, Reed.Admissible (S := S) (reed s i) (reed t i) d (m i))
    (f : Panel P U X d) (hf : f.Fixed a) :
    ((Sea).W.coeff ((Sea).R.active.wr (link s t m) ((T).F X)) d).push ((k).value f)
      ≤ (hear l t).value f := by
  by_cases hd : 0 < d
  · apply gap_eq_zero.mp
    apply le_antisymm _ (gap_nonneg ..)
    rw [link, ← U.bmat_wr, ← U.bedge_coeff]
    unfold Choir.value
    erw [← U.bsub_push]
    refine le_of_tendsto_of_tendsto' (gap_limit ..) ((k).tax_limit hf) ?_
    intro i
    have e := Reed.pad_cross l (f.cell i) (K i) hd (h i)
    exact e
  · apply le_trans le_top
    exact (eq_of_le_of_rk_ge le_top (by
      rw [Sb.rk_top, len_eval, max_eq_right (le_of_not_gt hd), zero_mul]
      exact (len _).sb_nonneg _)).ge

namespace Hall
variable [U.CI] (M : Hall P a U)

def slot : M.stage.Spree Sea s.F := M.spell (hear l s)

lemma slot_move (m : I → B.S.Move) :
    (M.slot l s).Move (U.bmove bb m)
      (U.bmove hh fun i => V.bmove _ fun _ => m i) := by
  refine M.spell_move (k) m _ ?_
  intro X d f
  unfold Choir.value
  rw [← U.bsub_move]
  exact congrArg _ (funext fun i => (reed s i).move_pad l (K i) (f.cell i) (m i))

lemma slot_whisk (Z : (E).N) :
    (M.slot l s).Whisk Z ((T).F Z)
      (fun X => tAssoc s.wire ((T).F X) ((T).F Z)) :=
  M.spell_whisk (k) _ _ _ (fun f => value_whisk l s f Z)

private def step (g : (E).W.Mat X Y) : (Sea).W.Mat (s.F X) (s.F Y) :=
  (Sea).R.active.wl s.wire ((T).mat g)

lemma slot_static (f : (E).W.Mat X Y) (d : ℝ) :
    (M.slot l s).Rel d (M.stage.W.coeff (M.steady.mat f) d)
      ((Sea).W.coeff ((Sea).R.active.wl s.wire ((T).mat f)) d) := by
  refine M.spell_static (k) (step s)
    ?_ ?_ ?_ f d
  all_goals unfold step
  · intro X; rw [Emb.mat_aid, Active.wl_aid]; rfl
  · intro X Y Z u v; rw [Emb.mat_seq, Active.wl_seq]
  · intro X Y g
    rw [U.tint_bmat, bmat_left, Choir.mat]
    exact congrArg _ (funext fun i => ((reed s i).padMat_const l (K i) (g i)).symm)

lemma slot_scalar : (M.slot l s).Scalar := by
  intro d u X
  have h := M.slot_static l s ((E).W.scalar u X) d
  rw [M.steady_central u X, coeff_scalar, U.tint_central B V u X,
    Dress.scalar_wl, coeff_scalar] at h
  exact h

lemma slot_cross (m : ∀ i, (W).Mat (Tcell s i) (Tcell t i))
    (h : ∀ i, Reed.Admissible (S := S) (reed s i) (reed t i) d (m i))
    (p : Sb (M.W.eval d X)) :
    ((Sea).W.coeff ((Sea).R.active.wr (link s t m) ((T).F X)) d).push ((M.slot l s).sp p)
      ≤ (M.slot l t).sp p := by
  obtain ⟨f,n,e⟩ := M.has_level p
  unfold slot
  rw [M.specializes (k) n e, M.specializes (hear l t) n e]
  exact value_cross l s t m h f n.fixed

end Hall
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Display.Make
