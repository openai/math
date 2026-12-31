module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Display.Make.Orchard
import OAI.NumberTheory.Langlands.Wires.Free
import OAI.NumberTheory.Langlands.Active.ActiveBasic
import OAI.NumberTheory.Langlands.AcReassociation

/-!
Cancel a padded spectator by a fresh iso.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Display.Make

open scoped Ac
open Cloud Wires

section
variable {E : Cloud} {d : ℝ} {Q T : E.N}
local notation "L" => E.W.eval d
local notation "A" => E.R.activeAt d


lemma reset {r : E.S.Region} (tiny : E.S.Tiny r) (size : E.W.rank Q * E.W.rank T = 1) :
    ∃ e : ∀ X, IsoA ((L) ((Q ⊗ₒ X) ⊗ₒ T)) ((L) X),
      ∀ {X Y} (f : Mor ((L) X) ((L) Y)), (E.R.storedAt d).Supports r f →
        (A).wr ((A).wl Q f) T ≫ₐ (e Y).hom = (e X).hom ≫ₐ f := by
  have rank : E.W.rank (Q ⊗ₒ T) = E.W.rank (tUnit E.N) := by
    rw [E.R.rank_tensor, E.R.rank_unit, size]
  obtain ⟨j⟩ := E.W.iso_of_rank_eq rank
  let i : IsoA ((L) (Q ⊗ₒ T)) ((L) (tUnit E.N)) := (E.W.win d).iso j
  obtain ⟨k,hk⟩ := (E.R.storedAt d).exists_iso (E.S.bank_top.sdiff tiny) i
  refine ⟨fun X =>
    ((A).wrIso ((L).iso (tBraid Q X)) T).trans <|
      ((L).iso (tAssoc X Q T)).trans <|
      ((A).wlIso X k).trans <| (L).iso (tRUnit X), ?_⟩
  intro X Y f hf
  have h := hf.commute hk disjoint_sdiff_self_right
  simp only [IsoA.trans_hom, AF.iso_hom, Active.wrIso_hom, Active.wlIso_hom, Mor.seq_assoc]
  rw [← raₐ% Active.wr_seq, Active.wl_braid, raₐ% Active.wr_seq, raₐ% Active.wr_assoc,
    raₐ% h.eq, Active.wr_unit]
end

section
open Filter bip
open scoped Topology
variable [Serre.Available.{0}] [Brew]

variable {B : Cloud} {D : DiskChart}

variable [B.Central] {P : Pod B D} {a : Band D}
variable {I : Type} {U : UFrame I}
local notation "bb" => fun _ : I => B
local notation "E" => U.brew bb
local notation "see" => U.pass bb

namespace Orchard
variable {S : Slots B D U}
variable {X Y : B.N} {c d t ε δ : ℝ}
local notation "G" => U.bconst B
local notation "L" => Wires.eval (Cloud.W E) d
local notation "A" => Running.activeAt (Cloud.R E) d


local notation "K" => Wires.coeff (Cloud.W E)
local notation "WR" => Active.wr (Running.active (Cloud.R E))

omit [B.Central] in
lemma patchReset (l : P.Law) (m : Ink P X Y) {n} (j : D.patch n)
    {Q T : (E).N} (size : (E).W.rank Q * (E).W.rank T = 1) :
    ∃ e : ∀ Z, IsoA ((L) ((Q ⊗ₒ Z) ⊗ₒ T)) ((L) Z),
      ∀ z, (A).wr ((A).wl Q ((patch a l m d n).test U j z)) T ≫ₐ (e _).hom =
        (e _).hom ≫ₐ (patch a l m d n).test U j z := by
  obtain ⟨r,tiny,hm⟩ := m.poly.tiny
  have t : (E).S.Tiny (U.cls fun _ => r) := show ∀ᶠ _ in U.f, _ from .of_forall fun _ => tiny
  obtain ⟨e,h⟩ := reset (d := d) t size
  refine ⟨e, fun z => h _ ?_⟩
  rw [patch_test]
  exact (E).R.supports_coeff (U.supports_bmat _ _ _ _ _ (.of_forall fun _ => hm _)) d

end Orchard
end

section
variable {H : Cloud} [ExtensionKit.{0,0}] {T R X Y Q : H.N} {d : ℝ}
local notation "L" => H.W.eval d
local notation "A" => H.R.activeAt d

abbrev Tag (H : Cloud) (d : ℝ) (Q T : H.N) :=
  ∀ Z, IsoA (H.W.eval d ((Q ⊗ₒ Z) ⊗ₒ T)) (H.W.eval d Z)

def prism (e : Tag H d Q T) (f : Mor ((L) R) ((L) Q)) (X) :
    Mor ((L) ((R ⊗ₒ X) ⊗ₒ T)) ((L) X) :=
  (A).wr ((A).wr f X) T ≫ₐ (e X).hom

open Splitter

lemma err_prism (e : Tag H d Q T) (f : Mor ((L) R) ((L) Q))
    (m : Mor ((L) (R ⊗ₒ X)) ((L) (R ⊗ₒ Y))) (n : Mor ((L) X) ((L) Y))
    (sq : (A).wr ((A).wl Q n) T ≫ₐ (e Y).hom = (e X).hom ≫ₐ n) :
    rk (err ((A).wr m T) n (prism e f X) (prism e f Y)).range ≤
      rk (err m ((A).wl Q n) ((A).wr f X) ((A).wr f Y)).range * H.W.rank T := by
  let g := err m ((A).wl Q n) ((A).wr f X) ((A).wr f Y)
  have h : err ((A).wr m T) n (prism e f X) (prism e f Y) =
      (A).wr g T ≫ₐ (e Y).hom := by
    unfold prism g err
    rw [Mor.seq_assoc, ← sq, ← Mor.seq_assoc, ← Mor.seq_assoc, ← Mor.sub_seq]
    simp only [← Active.wr_seq, sub_eq_add_neg, Active.wr_add, Active.wr_neg]
  rw [h, Mor.range_seq, ← Running.cyl_range]
  exact (rk_push_le ..).trans_eq (H.R.sb_cyl T _)

lemma cyl_inf {J : Type} (s : Finset J) (p : J → Sb ((L) R)) (T : H.N) :
    H.R.cyl T (s.inf p) = s.inf (fun j => H.R.cyl T (p j)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s _ ih =>
    rw [Finset.inf_insert, Finset.inf_insert, Running.cyl_inf, ih]

lemma null_prism {J : Type} [Fintype J] {Q : J → H.N} (e : ∀ j, Tag H d (Q j) T)
    (f : ∀ j, Mor ((L) R) ((L) (Q j))) (X : H.N) :
    rk (null Finset.univ (fun j => prism (e j) (f j) X)) =
      rk (Finset.univ.inf fun j => (f j).ker) * H.W.rank X * H.W.rank T := by
  have h : null Finset.univ (fun j => prism (e j) (f j) X) =
      H.R.cyl T (H.R.cyl X (Finset.univ.inf fun j => (f j).ker)) := by
    rw [cyl_inf, cyl_inf]
    unfold null
    refine congrArg _ (funext fun j => ?_)
    dsimp only [prism]
    rw [Mor.ker_seq, H.R.cyl_ker X, Running.cyl_ker]
    rw [(e j X).hom_monic.ker, Mor.pull_bot]
  simp only [h, Sb.rk_eq, Running.sb_cyl]

end
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Display.Make
