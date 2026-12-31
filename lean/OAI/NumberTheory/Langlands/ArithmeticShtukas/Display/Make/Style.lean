module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Display.Make.Spell
import OAI.NumberTheory.Langlands.Cloud.Spree.SpreeArrows
import OAI.NumberTheory.Langlands.Cloud.Emb.EmbExtension

/-!
Tests for Move, Whisk, static for a specialization. Endpoints.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Display.Make

open scoped Ac
open Cloud Wires

open Filter bip
open scoped Topology
variable [Serre.Available.{0}] [Brew]

variable {B : Cloud} {D : DiskChart}

variable [B.Central] {P : Pod B D} {a : Band D}
variable {I : Type} {U : UFrame I}
local notation "bb" => fun _ : I => B
local notation "E" => U.brew bb
local notation "see" => U.pass bb

variable {X Y Z : (U.brew fun _ => B).N} {d ε δ : ℝ}
variable {H : Cloud} [H.Central]
local notation "hh" => fun _ : I => H
local notation "K" => U.brew hh
local notation "K0" => Choir.dewning P a U

variable [ExtensionKit.{0,0}]

namespace Panel
variable {f : Panel P U X d}

lemma Level.move (l : f.Level a) (m : I → B.S.Move) : (f.move m).Level a := by
  obtain ⟨e,t,h⟩ := level_iff.mp l
  apply level_iff.mpr
  refine ⟨_, t, h.mono fun i hi => ?_⟩
  constructor
  · intro z y
    simp only [Panel.move, Form.bill_move]
    exact hi.bill _ _
  · intro z y
    simp only [Panel.move, Form.gross_move]
    exact hi.gross _ _

lemma Level.cyl (l : f.Level a) (Z : (E).N) : (f.cyl Z).Level a := by
  obtain ⟨e,t,h⟩ := level_iff.mp l
  apply level_iff.mpr
  refine ⟨fun i => e i * B.W.rank (see i Z), ?_, h.mono fun i hi => ?_⟩
  · simpa using t.mul (U.tendsto_brew_rank bb Z)
  constructor
  · intro z y
    simp only [Panel.cyl, Form.bill_cyl, ← add_mul]
    exact mul_le_mul_of_nonneg_right (hi.bill z y) (B.W.rank_nonneg _)
  · intro z y
    simp only [Panel.cyl, Form.gross_cyl, ← add_mul]
    exact mul_le_mul_of_nonneg_right (hi.gross z y) (B.W.rank_nonneg _)

end Panel

namespace Hall
variable (M : Hall P a U)
local notation "λ₀" => M.room.mm

local notation "F" => Choir.F K0

open Wires.MatMap.Extension

variable [U.CI]

open Wires.MatMap

variable (k : Choir P a U H)
local notation "R" => k.F.seq (Wires.eval (Cloud.W K) d)

variable [Blend]

lemma spell_move (m : I → B.S.Move) (n : (K).S.Move)
    (h : ∀ {X d} (f : Panel P U X d), k.value (f.move m) = (K).R.moveSb n (k.value f)) :
    (M.spell k).Move (U.bmove bb m) n := by
  intro d X p
  obtain ⟨f,l,s⟩ := M.has_level p
  rw [M.specializes k l s, ← h]
  apply M.specializes k (l.move m)
  rw [Panel.fog_move, s, ← M.lift_sub, ← M.lift_sub]
  exact ((M.lift_move _).sub p).symm

lemma spell_whisk (Z : (E).N) (T : (K).N)
    (g : ∀ X, IsoA (k.F X ⊗ₒ T) (k.F (X ⊗ₒ Z)))
    (h : ∀ {X d} (f : Panel P U X d),
      k.value (f.cyl Z) =
        (((K).W.eval d).map (g X).hom).push ((K).R.cyl T (k.value f))) :
    (M.spell k).Whisk Z T g := by
  intro d X p
  obtain ⟨f,l,s⟩ := M.has_level p
  rw [M.specializes k l s, ← h]
  apply M.specializes k (l.cyl Z)
  rw [Panel.fog_cyl, s, ← M.lift_sub, ← M.lift_sub]
  have u := M.liftUp.sub_cyl Z p
  have w : (M.liftUp.F.mul X Z).hom = aid _ := rfl
  rw [w, AF.map_aid, Mor.aid_push] at u
  exact u.symm

variable (P U) in
def monoRiff (X Y : (E).N) (f : ∀ i, B.W.Mat (see i X) (see i Y)) :
    Riff P U X Y :=
  fun i => .const (f i)

lemma spell_static
    (op : ∀ {X Y}, (E).W.Mat X Y → (K).W.Mat (k.F X) (k.F Y))
    (aid' : ∀ X, op (aid ((E).W.wire X)) = aid _)
    (seq' : ∀ {X Y Z} (f : (E).W.Mat X Y) (g : (E).W.Mat Y Z),
      op (f ≫ₐ g) = op f ≫ₐ op g)
    (raw : ∀ X Y f, op (U.bmat bb X Y f) = k.mat (monoRiff P U X Y f))
    (f : (E).W.Mat X Y) (d : ℝ) :
    (M.spell k).Rel d (M.stage.W.coeff (M.steady.mat f) d) ((K).W.coeff (op f) d) := by
  let ok {X Y} (g : (E).W.Mat X Y) : Prop := (M.spell k).Rel d
      (M.stage.W.coeff (M.steady.mat g) d) ((K).W.coeff (op g) d)
  have hit X Y g : ok (U.bmat bb X Y g) := by
    unfold ok
    rw [raw]
    apply M.riff_rel k
    rw [M.steady_mat, U.tint_bmat]
    rfl
  obtain ⟨u,v,⟨z,rz,lz⟩,h⟩ := U.bmat_clear bb X Y f
  let q := U.bmat bb X X u
  have inv : ok z := by
    let j : IsoA _ _ := ⟨M.stage.W.coeff (M.steady.mat q) d, M.stage.W.coeff (M.steady.mat z) d,
      by rw [← coeff_seq, ← Emb.mat_seq, rz, Emb.mat_aid, coeff_aid],
      by rw [← coeff_seq, ← Emb.mat_seq, lz, Emb.mat_aid, coeff_aid]⟩
    let t : IsoA _ _ := ⟨(K).W.coeff (op q) d, (K).W.coeff (op z) d,
      by rw [← coeff_seq, ← seq', rz, aid', coeff_aid],
      by rw [← coeff_seq, ← seq', lz, aid', coeff_aid]⟩
    exact Obs.Rel.inv (o := (M.spell k).obs d) (a := j) (b := t) (hit X X u)
  have eqf : f = z ≫ₐ U.bmat bb X Y v := by rw [← h, ← Mor.seq_assoc, lz, Mor.aid_seq]
  rw [eqf, seq', Emb.mat_seq, coeff_seq, coeff_seq]
  exact Spree.Rel.seq inv (hit X Y v)

def endpoint (z : a.Ends I) : Spree M.stage E (.id _) := M.spell (Choir.ends M.law z)

lemma endpoint_static (z : a.Ends I) (f : (E).W.Mat X Y) (d : ℝ) :
    (M.endpoint z).Rel d (M.stage.W.coeff (M.steady.mat f) d) ((E).W.coeff f d) :=
  M.spell_static (Choir.ends M.law z) (fun g => g) (fun _ => rfl)
    (fun _ _ => rfl) (fun _ _ _ => rfl) f d

lemma endpoint_scalar (z : a.Ends I) : (M.endpoint z).Scalar := by
  intro d s X
  have h := M.endpoint_static z ((E).W.scalar s X) d
  rw [M.steady_central s X, coeff_scalar, coeff_scalar] at h
  exact h

lemma endpoint_move (z : a.Ends I) (m : (E).S.Move) : (M.endpoint z).Move m m := by
  obtain ⟨m,rfl⟩ := U.cls_surjective m
  refine M.spell_move (Choir.ends M.law z) m (U.bmove bb m) ?_
  intro X d f
  unfold Choir.value
  rw [← U.bsub_move]
  exact congrArg _ (funext fun i => (f.cell i).val_move (m i) (z i))

lemma endpoint_whisk (z : a.Ends I) (Z : (E).N) :
    (M.endpoint z).Whisk Z Z (fun _ => IsoA.refl _) := by
  refine M.spell_whisk (Choir.ends M.law z) Z Z (fun _ => IsoA.refl _) ?_
  intro X d f
  change _ = (((E).W.eval d).map (aid _)).push _
  rw [AF.map_aid, Mor.aid_push]
  exact f.spots_cyl Z (fun i => z i)

end Hall
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Display.Make
