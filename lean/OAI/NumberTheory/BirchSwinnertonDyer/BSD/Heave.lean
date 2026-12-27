module
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Height
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Cabin.Capstan
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Cross
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Deck
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Flare
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.LocalAccess

/-!
# Raising the cutoff in place

Calculate on the anchored notes. Also same-root restrictions and compatibility of both changes with local shift.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory
namespace BSD.P4.Primary
open P2 P3 SharedCat

variable (A : Primary) (p : Nat.Primes) {I : Type}

abbrev fifth (i : I) (c : ℝ) : Wrd I :=
  .ins (.plus A) i c

abbrev raiseOp (i j : I) (c d : ℝ) :=
  (WAtom.coeff (A.fifth i c) (A.fifth j d) 1).op

abbrev raiseMatrix (c d : ℝ) :=
  ((A.obj.localRep p).phaseTau c d).map (Brume.ofMist p)

variable {p} {R : Realization} [R.World] [Finite I] [LinearOrder I]
variable (S : Sense R p I)

abbrev raiseNote (i : I) (ps) (c d : ℝ) :=
  (((A.raiseOp i i c d).eval S ps).relax (by simp [raiseOp])).nat

lemma tints_raise (i ps) {c d : ℝ} (h : c ≤ d) :
    S.Tints i (A.raiseNote S i ps c d) (A.raiseMatrix p c d) := by
  apply S.tints_prism i ps (𝟙 A.obj) h _ none
  simpa using (A.height_spec.localRep p).prism_phaseTau h

lemma raise_self (i ps c) (m : S.Moored ps i) :
    A.raiseNote S i ps c c = 𝟙 _ := by
  apply Sense.Tints.unique _ .id m
  exact (S.dyed_one i _).coeff _ ((WOp.coeffHom_avail (𝟙 A.obj) i le_rfl).ready S)

end BSD.P4.Primary

namespace BSD.P4.Pin.Tape.Performs
open P2 SharedCat Log

variable {α I : Type} {R : Realization} [R.World] {u : Budget α}
variable {B : α → AxBlock ℝ I}
variable [Finite I] [LinearOrder I] {s : Sonde R u B}
variable {ps qs : List (Cut (STw s.p I))}
variable {a b : STw s.p I} {A : Primary} {c : ℝ} {i j : I}
variable {X Y : R.sat.RAb}

lemma raise_recites
    {r : Tape s ((s.sense.slot (A.fifth i c) ps).obj a) X}
    {q : Tape s ((s.sense.slot (A.fifth j c) qs).obj b) Y}
    {g} (h : r.Performs q (A.raiseOp i j c c) g)
    (e : i = j) (m : s.sense.Moored qs j) : r.Recites q g := by
  subst j
  have e : a ≤ b := by simpa [Primary.raiseOp] using h.fee
  refine ⟨rfl, h.restr.step e, ?_⟩
  have t := h.says
  have f := A.raise_self s.sense i qs c m
  change r.Says q ((h.restr.step e).hom _) g
  rw [Sense.Step.hom_res_map _ h.restr, ← Category.id_comp ((s.sense.slot _ _).map _),
    ← NatTrans.id_app, ← f]
  rw [Primary.raiseNote,Sat.nat_app,Sat.relax_app,Sat.post]
  exact t

end BSD.P4.Pin.Tape.Performs

namespace BSD.P4.Sense.Step
open P2 SharedCat

variable {R : Realization} [R.World] {p : Nat.Primes}
variable {I : Type} [Finite I] [LinearOrder I] {S : Sense R p I}
variable {ps qs : List (Cut (STw p I))} {a b : STw p I}
variable {x y : Wrd I} {i j : I}

lemma write_brume (h : S.Step ps a qs b) (e : x = y) (r : S.Restr ps qs)
    (m : S.Moored ps i) (n : S.Moored qs j) (e' : i = j) (c) :
    (S.brume x m c).app a ≫ h.write e = h.write e ≫ (S.brume y n c).app b := by
  subst y j
  change (S.brume x m c).app a ≫ h.hom x = h.hom x ≫ (S.brume x n c).app b
  rw [h.hom_res_map r, Category.assoc,NatTrans.naturality, ← Category.assoc,← Category.assoc]
  exact congrArg (· ≫ _) (NatTrans.congr_app (S.res_brume x m r c).symm a)

end BSD.P4.Sense.Step

namespace BSD.P3.Raw.Cabin
open P4 Pin Wide Band.Hom

variable {C : Context} {b : Cabin C} {D E : Sheet C} {a a' : Spokes}
variable (A : Primary) {c d : ℝ} (p : Nat.Primes) (n : ℕ)

abbrev raiseTune (b : Cabin C) (p n a) (A : Primary) (c d : ℝ) :
    b.Tune p n a (A.pitch c) (A.pitch d) :=
  fun _ => A.raiseNote (b.radio p n) _ _ _ _

abbrev patch (D E : Sheet C) (a a' : Spokes) (A : Primary) (c d : ℝ) (p n) :
    cord D a (A.pitch c) p n ⟶ cord E a' (A.pitch d) p n :=
  (D.deckRes E a a' A c d p n).localMap (.finite p)

namespace Covers

variable (h : b.Covers D a) (j : b.Covers E a')
variable (de : D ≤ E) (aa : a ≤ a') (r : a.root = a'.root)
include h j de aa r

lemma patch_fits (cd : c ≤ d) : (patch D E a a' A c d p n).Fits 1 :=
  fun t => by simpa using (h.relay_same j A p n t (dialB (.finite p) 0 0).cap de aa r cd).stop

lemma patch_recites {t cap k l} (x : Dial (.finite p) t cap k l) :
    let f := h.patch_fits A p n j de aa r (le_refl c)
    let g := (patch D E a a' A c c p n).app (f.refl k) (f.refl l)
    (h.tapeD (A.pitch c) p n x).Recites (j.tapeD (A.pitch c) p n x) g ∧
    (b.radio p n).Restr (b.notes p a (.finite p) t) (b.notes p a' (.finite p) t) := by
  obtain ⟨xc,rfl⟩ := x
  have u := (h.relay_same j A p n l xc de aa r (le_refl c)).performs
  exact ⟨Tape.Performs.raise_recites u (congrArg b.axis r) (b.anchor p n a' _), u.restr⟩

@[reassoc] lemma sheen_patch_self (k) :
    h.sheen p n (A.pitch c) k ≫ patch D E a a' A c c p n =
      patch D E a a' A c c p n ≫ j.sheen p n (A.pitch c) k := by
  have i := h.sheen_tunes p n (A.pitch c) k
  have i' := j.sheen_tunes p n (A.pitch c) k
  have f := h.patch_fits A p n j de aa r (le_refl c)
  refine ext_strict (i.fits.trans f) (f.trans i'.fits) fun u v => ?_
  let x := dialB (.finite p) u v
  obtain ⟨z,m⟩ := h.patch_recites A p n j de aa r (c := c) x
  have e := ((i.played x).comp z.says).unique (z.says.comp (i'.played x))
    (z.step.write_brume z.word m (b.anchor ..) (b.anchor ..) (congrArg b.axis r) _)
  rwa [app_app, app_app] at e

omit j de aa r

lemma raise_tunes (cd : c ≤ d) :
    h.Tunes (b.raiseTune p n a A c d) (patch D D a a A c d p n) where
  fits := h.patch_fits A p n h le_rfl le_rfl rfl cd
  played {t cap k l} x := by
    obtain ⟨xc,rfl⟩ := x
    exact (h.relay_same h A p n l xc le_rfl le_rfl rfl cd).performs.says_eval

@[reassoc] lemma sheen_raise (k) (cd : c ≤ d) :
    h.sheen p n (A.pitch c) k ≫ patch D D a a A c d p n =
      patch D D a a A c d p n ≫ h.sheen p n (A.pitch d) k :=
  let z := h.raise_tunes A p n cd
  ((h.sheen_tunes p n _ k).comp z).unique
    (z.comp (h.sheen_tunes p n _ k)) fun _ =>
      (A.tints_raise (b.radio p n) _ _ cd).comm (b.anchor ..) _

include j de aa r

lemma patch_factors (cd : c ≤ d) :
    patch D E a a' A c d p n =
      patch D D a a A c d p n ≫ patch D E a a' A d d p n := by
  unfold patch
  rw [← Wide.Hom.localMap_comp, Sheet.deckRes_deckRes (Pass.refl D h.valid)
    ⟨de,aa,h.valid,j.valid⟩ (Stars.Aster.canSwitch_same rfl cd)
    (Stars.Aster.canSwitch_same r le_rfl)]

lemma sheen_patch (k) (cd : c ≤ d) :
    h.sheen p n (A.pitch c) k ≫ patch D E a a' A c d p n =
      patch D E a a' A c d p n ≫ j.sheen p n (A.pitch d) k := by
  rw [h.patch_factors A p n j de aa r cd, h.sheen_raise_assoc A p n k cd,
    h.sheen_patch_self A p n j de aa r, Category.assoc]

lemma capstan_patch (k) (cd : c ≤ d) :
    (h.capstan p n (A.pitch c) k).hom ≫ patch D E a a' A c d p n =
      patch D E a a' A c d p n ≫ (j.capstan p n (A.pitch d) k).hom := by
  rw [capstan_hom,capstan_hom,h.sheen_patch A p n j de aa r _ cd]

end Covers
end BSD.P3.Raw.Cabin

end OAI.NumberTheory.BirchSwinnertonDyer
