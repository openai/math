module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Icing
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coefficient

/-!
# Arch Betti operations

The criterion applies to the Betti comparison arrows (to/from the
Betti template), also rows/columns.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
namespace Ribbon

open _root_.CategoryTheory CategoryTheory

abbrev call (X Y : Ribbon) := signal X Y (identity X Y)

variable (X : Ribbon) (A : Primary) (c : ℝ)

abbrev callOut := call (X.prim A c) (X.betti A.obj)
abbrev callIn := call (X.betti A.obj) (X.prim A c)

def callRow (i : A.obj.ι) : Signal (X.prim A c) (X.tag 1) :=
  fun ℓ g =>
    color (X.betti A.obj) (X.tag 1) (Matrix.single () i 1) ℓ g * X.callOut A c ℓ g

def callCol (i : A.obj.ι) : Signal (X.tag 1) (X.prim A c) :=
  fun ℓ g =>
    X.callIn A c ℓ g * color (X.tag 1) (X.betti A.obj) (Matrix.single i () 1) ℓ g

open P2

private lemma denormalize_color (Y : Ribbon) f :
    (normalize X Y).symm (color X Y f) = signal X Y f :=
  (normalize X Y).symm_apply_apply _

private lemma calc_align {a : Shape} {ℓ : Nat.Primes}
    (A B : Matrix a a ℤ_[ℓ]) :
    A * B = A * (align a a).castInt _ * B := by
  rw [align_self,Matrix.castInt_one,Matrix.mul_one]

variable {I : Type} (e : I → ℝ) (a : I) (root : e a = X.star.root)
include root

lemma callOut_eq (s ℓ g) :
    (WOp.prismOut A a c s).mat ℓ (g ∘ e) =
      (normalize _ _).symm (X.callOut A c) ℓ g := by
  rewrite [WOp.denorm_prismOut,Function.comp_apply,root,denormalize_apply,
    callOut,call,signal_apply,identity]
  exact calc_align (a := A.obj.ι) _ _

lemma callIn_eq (s ℓ g) :
    (WOp.prismIn A a c s).mat ℓ (g ∘ e) =
      (normalize _ _).symm (X.callIn A c) ℓ g := by
  rewrite [WOp.denorm_prismIn,Function.comp_apply,root,denormalize_apply,
    callIn,call,signal_apply,identity]
  exact calc_align (a := A.obj.ι) _ _

lemma callRow_eq (i s ℓ g) :
    (WOp.prismRow A a c s i).mat ℓ (g ∘ e) =
      (normalize _ _).symm (X.callRow A c i) ℓ g := by
  unfold callRow
  rewrite [denormalize_mul _ (X.betti A.obj),denormalize_color]
  dsimp only
  rewrite [← X.callOut_eq A c e a root s,WOp.mat_prismOut]
  rfl

lemma callCol_eq (i s ℓ g) :
    (WOp.prismCol A a c s i).mat ℓ (g ∘ e) =
      (normalize _ _).symm (X.callCol A c i) ℓ g := by
  unfold callCol
  rewrite [denormalize_mul _ (X.betti A.obj),denormalize_color]
  dsimp only
  rewrite [← X.callIn_eq A c e a root s,WOp.mat_prismIn]
  rfl

end Ribbon

variable {C : Context}

namespace WX.Pose.Lays
variable {W : WX C} [Nonempty W.α]
variable {p : W.Pose} {X : W.α → Ribbon} {A : Primary} {c : W.α → ℝ}

variable (hx : p.Lays (fun i => (X i).prim A (c i)))
variable (hb : p.Lays (fun i => (X i).betti A.obj))
variable (hs : p.Lays (fun i => (X i).tag 1))
variable (t : W.Depth)

lemma frostingOut :
    hx.Frosting hb (fun i => (X i).callOut A (c i)) t
      (p.flashOut A c (W.span t)) :=
  ⟨W.works_prismOut hx.primary_light _ _ hx.primary_lin _,
    fun i => (X i).callOut_eq A (c i) (W.k i) p.root (hx.root i) _⟩

lemma frostingIn (short : W.FlashShort c t) :
    hb.Frosting hx (fun i => (X i).callIn A (c i)) t
      (p.flashIn A c (W.span t)) :=
  ⟨W.works_prismIn hx.primary_light _ _ hx.primary_lin _ short,
    fun i => (X i).callIn_eq A (c i) (W.k i) p.root (hx.root i) _⟩

lemma frostingRow (j : A.obj.ι) :
    hx.Frosting hs (fun i => (X i).callRow A (c i) j) t
      (p.flashRow A c (W.span t) j) :=
  ⟨W.works_prismRow hx.primary_light _ _ hx.primary_lin _ j,
    fun i => (X i).callRow_eq A (c i) (W.k i) p.root (hx.root i) j _⟩

lemma frostingCol (j : A.obj.ι) (short : W.FlashShort c t) :
    hs.Frosting hx (fun i => (X i).callCol A (c i) j) t
      (p.flashCol A c (W.span t) j) :=
  ⟨W.works_prismCol hx.primary_light _ _ hx.primary_lin _ short j,
    fun i => (X i).callCol_eq A (c i) (W.k i) p.root (hx.root i) j _⟩

end WX.Pose.Lays

lemma WX.flashShort_single (W : WX C) [Subsingleton W.α] [Nonempty W.α] (c t) :
    W.FlashShort c t :=
  (show ∀ f, Bound.Poly W.b.u f from fun f =>
    (Bound.Poly.const _ (f Classical.ofNonempty)).congr fun _ => congrArg f (Subsingleton.elim ..)) _

namespace Ribbon

variable (C) (X : Ribbon) (A : Primary) (c : ℝ)

lemma bakedOut : Baked C X (X.prim A c).coeff (X.betti A.obj).coeff (X.callOut A c) := by
  intro W _ _ p hx hb t
  exact ⟨_, hx.frostingOut hb t⟩

lemma bakedIn : Baked C X (X.betti A.obj).coeff (X.prim A c).coeff (X.callIn A c) := by
  intro W _ _ p hb hx t
  exact ⟨_, hx.frostingIn hb t (W.flashShort_single _ _)⟩

lemma bakedRow (j : A.obj.ι) : Baked C X (X.prim A c).coeff 1 (X.callRow A c j) := by
  intro W _ _ p hx hs t
  exact ⟨_, hx.frostingRow hs t j⟩

lemma bakedCol (j : A.obj.ι) : Baked C X 1 (X.prim A c).coeff (X.callCol A c j) := by
  intro W _ _ p hs hx t
  exact ⟨_, hx.frostingCol hs t j (W.flashShort_single _ _)⟩

open _root_.CategoryTheory CategoryTheory

variable {C X}
variable (hx : X.Valid C)
include hx

lemma litOut :
    BLink C (X.prim A c) (X.betti A.obj) ∧ (bres C (X.prim A c) (X.betti A.obj)).Fits 1 :=
  let ⟨w,s⟩ := Baked.claim (X.bakedOut C A c) hx
  ⟨w.link rfl,s⟩

lemma litIn :
    BLink C (X.betti A.obj) (X.prim A c) ∧ (bres C (X.betti A.obj) (X.prim A c)).Fits 1 :=
  let ⟨w,s⟩ := Baked.claim (X.bakedIn C A c) hx
  ⟨w.link rfl,s⟩


lemma litRow (j) :
    bsend C _ _ (X.callRow A c j) =
      bres C (X.prim A c) (X.betti A.obj) ≫ (bettiRow C X A.obj j).localMap _ :=
  ((litOut A c hx).1.writes.comp
    (paints_to_scalar hx A.obj _).writes.band).eq_send.symm

lemma litCol (j) :
    bsend C _ _ (X.callCol A c j) =
      (bettiCol C X A.obj j).localMap _ ≫ bres C (X.betti A.obj) (X.prim A c) :=
  ((paints_of_scalar hx A.obj _).writes.band.comp (litIn A c hx).1.writes).eq_send.symm

end Ribbon

namespace WX.Pose.Lays
open Ribbon _root_.CategoryTheory CategoryTheory
variable {W : WX C} [Nonempty W.α]
variable {p : W.Pose} {X : W.α → Ribbon} {A : Primary} {c : W.α → ℝ}

variable (hx : p.Lays (fun i => (X i).prim A (c i)))
variable (hb : p.Lays (fun i => (X i).betti A.obj))
variable (hs : p.Lays (fun i => (X i).tag 1))
variable {a : W.Cap} {k : W.Depth} (l : W.Depth)
variable (ha : W.north.get a = -k)

lemma onR_litOut :
    hx.OnR hb W.north l l ha ha
      (fun i => bres C ((X i).prim A (c i)) ((X i).betti A.obj))
      (hx.frostR hb W.north a (l-k) (p.flashOut A c (W.span (l-k)))) := by
  have h := (hx.frostingOut hb _).onR (l := l)
    (fun i => (X i).bakedOut C A (c i)) ha
  exact h

lemma onR_litIn (short : W.FlashShort c (l-k)) :
    hb.OnR hx W.north l l ha ha
      (fun i => bres C ((X i).betti A.obj) ((X i).prim A (c i)))
      (hb.frostR hx W.north a (l-k) (p.flashIn A c (W.span (l-k)))) := by
  have h := (hx.frostingIn hb _ short).onR (l := l)
    (fun i => (X i).bakedIn C A (c i)) ha
  exact h

lemma onR_litRow (j : A.obj.ι) :
    hx.OnR hs W.north l l ha ha
      (fun i => bres C ((X i).prim A (c i)) ((X i).betti A.obj) ≫ (bettiRow C (X i) A.obj j).localMap _)
      (hx.frostR hs W.north a (l-k) (p.flashRow A c (W.span (l-k)) j)) := by
  have h := (hx.frostingRow hs _ j).onR (l := l)
    (fun i => (X i).bakedRow C A (c i) j) ha
  exact (funext fun i => litRow A (c i) (show (X i).Valid C from (hx.valid i).tag _) j) ▸ h

lemma onR_litCol (j : A.obj.ι) (short : W.FlashShort c (l-k)) :
    hs.OnR hx W.north l l ha ha
      (fun i => (bettiCol C (X i) A.obj j).localMap _ ≫ bres C ((X i).betti A.obj) ((X i).prim A (c i)))
      (hs.frostR hx W.north a (l-k) (p.flashCol A c (W.span (l-k)) j)) := by
  have h := (hx.frostingCol hs _ j short).onR (l := l)
    (fun i => (X i).bakedCol C A (c i) j) ha
  exact (funext fun i => litCol A (c i) (show (X i).Valid C from (hx.valid i).tag _) j) ▸ h

end WX.Pose.Lays
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
