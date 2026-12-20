module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.BendWeil
import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.PairSpec
import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.PairAdj
import Mathlib.AlgebraicGeometry.Sites.Fpqc
import Mathlib.CategoryTheory.Limits.Shapes.KernelPair

/-!
# Divisibility from an extension lift

If the row at y splits over A[n], y is n-divisible.

With a chosen bend, we single out a unique root d by asking
that the bend d×A[n] give the ink of the splitting.
Over any noetherian affine test scheme with a provisional root,
the discrepancy defines a character on A[n].
Changing the root by a torsion section changes the discrepancy
by the Weil pairing. Hence unique existence by perfection.
Now descend from a finite locally free cover admitting a root.
-/

noncomputable section
open CategoryTheory _root_.AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.PeriodRelations.PadicHeights.SBend

open AGp OAI.NumberTheory.Transcendence.PeriodRelations.ModularPeriods Depot

variable {k : Type} [CommRing k] {D A K : AGp (Sp k)}
  {B : Biext D A} {n : ℕ}
  (σ : SBend B B (n • 𝟙 D) (n • 𝟙 A))
  (i : K ⟶ A) {y : D.ratPt} {E : Skein B y} (f : K ⟶ E.G)

section

variable {R S : Type} [CommRing R] [CommRing S] [IsLocalRing R] [IsLocalRing S]
  {s : (Sp k).pt R} {t : (Sp k).pt S}

def diff (d : D.pt s) (x : K.pt s) : Ink R :=
  σ.val d (i.pt s x) - E.ink (f.pt s x)

variable {i f} (hi : IsKernel i (n • 𝟙 A)) (hf : f ≫ E.p = i)

include hi

omit [IsLocalRing R] in
lemma killed (x : K.pt s) :
    (n • 𝟙 A).pt s (i.pt s x) = 0 :=
  congr_pt hi.comp x

lemma shift (d e : D.pt s) (he : (n • 𝟙 D).pt s e = 0) (x : K.pt s) :
    σ.diff i f (d+e) x = σ.diff i f d x + σ.val e (i.pt s x) := by
  rw [diff,σ.left,killed hi,he,diff]
  simp; abel

variable {d : D.pt s} (hd : (n • 𝟙 D).pt s d = D.ratMap s y)
include hf hd

lemma diff_map (φ : R →+* S) (h : s.map φ = t) (x : K.pt s) :
    σ.diff i f (D.map φ h d) (K.map φ h x) = Ink.map φ (σ.diff i f d x) := by
  have e : E.p.pt s (f.pt s x) = i.pt s x := congr_pt hf x
  rw [diff, i.naturality, σ.move, killed hi, hd, f.naturality, E.ink_map, e]
  simp [diff]

lemma diff_add (x z : K.pt s) :
    σ.diff i f d (x+z) = σ.diff i f d x + σ.diff i f d z := by
  have e (x : K.pt s) : E.p.pt s (f.pt s x) = i.pt s x := congr_pt hf x
  rw [diff, map_add, map_add, σ.right, killed hi, killed hi, hd, E.ink_add, e, e]
  simp [diff]
  abel

end

variable {T U : Scheme} {u : T ⟶ Sp k} {v : U ⟶ Sp k}

structure Correct (z : Sec D u) : Prop where
  root : n • z = Sec.res u (Sec.ofRat y)
  eq_zero {R : Type} [CommRing R] [IsLocalRing R]
    (s : T.pt R) (x : K.pt (u.pt s)) :
      σ.diff i f (Sec.atPt s rfl z) x = 0

lemma Correct.pull {σ : SBend B B (n • 𝟙 D) (n • 𝟙 A)} {i : K ⟶ A} {f : K ⟶ E.G}
    {z : Sec D u} (hz : σ.Correct i f z)
    (g : U ⟶ T) (e : g ≫ u = v) :
    σ.Correct i f (Sec.pull g e z) where
  root := by rw [← map_nsmul, hz.root, Sec.pull_res]
  eq_zero {R} _ _ s x := by
    rw [Sec.atPt_pull]
    have aux {q : (Sp k).pt R} (hq : u.pt (g.pt s) = q) (w : K.pt q) :
        σ.diff i f (Sec.atPt _ hq z) w = 0 := by
      subst q; exact hz.eq_zero _ _
    exact aux _ _

lemma rat {R : Type} [CommRing R] (z : D.ratPt) (s : (Sp k).pt R)
    {q : (Sp k).pt R} (hq : Scheme.Hom.pt (𝟙 (Sp k)) s = q) :
    Sec.atPt s hq (Sec.ofRat z) = D.ratMap q z := by
  obtain rfl : s = q := s.pt_id.symm.trans hq
  apply pt.ext
  rw [Sec.atPt_val, Sec.ofRat_hom, val_ratMap, ← Scheme.pt.pt_hom, Sp.pt_toRingHom]

variable {L : Type} [CommRing L] [IsLocallyNoetherian (Sp L)]
  {i f} (hi : IsKernel i (n • 𝟙 A)) (hf : f ≫ E.p = i)
include hi hf

lemma char {w : Sp L ⟶ Sp k} {H : AGp (Sp L)} (b : Cart w H K)
    (z : Sec D w) (hz : n • z = Sec.res w (Sec.ofRat y)) :
    ∃ c : H ⟶ GmGroup L,
      ∀ {R : Type} [CommRing R] [IsLocalRing R] (s : (Sp L).pt R) (x : H.pt s),
        σ.diff i f (Sec.atPt s rfl z) (b.pt rfl x) = Ink.toric s (c.pt s x) := by
  have h {R : Type} [CommRing R] (s : (Sp L).pt R) :
      (n • 𝟙 D).pt _ (Sec.atPt s rfl z) = D.ratMap (w.pt s) y := by
    change n • Sec.atPt s rfl z = _
    rw [← map_nsmul, hz, Sec.res, Sec.atPt_pull, rat]
  obtain ⟨c,hc⟩ := exists_hom_of_local
    (fun s x => (Ink.toric s).symm (σ.diff i f (Sec.atPt s rfl z) (b.pt rfl x)))
    (fun φ x => by
      rw [Ink.map_toric_symm, ← σ.diff_map hi hf (h _) φ (along w φ rfl),
        b.pt_map _ _ φ _ (along w φ rfl), Sec.map_atPt])
    (fun s _ _ => by rw [map_add, σ.diff_add hi hf (h _), map_add])
  exact ⟨c,fun s x => by rw [hc, AddEquiv.apply_symm_apply]⟩

variable [RigidTheory] [DualTheory]
  (p : DualPair A D B.pic.swap) (hn : n ≠ 0)
include p hn

lemma spec {w : Sp L ⟶ Sp k}
    (z : Sec D w) (hz : n • z = Sec.res w (Sec.ofRat y)) :
    ∃! z' : Sec D w, σ.Correct i f z' := by
  let b := K.cart w
  let d := D.cart w
  let a := A.cart w
  obtain ⟨c,hc⟩ := σ.char hi hf b z hz
  have wd := d.comm_id.natural_multiple n
  have wa := a.comm_id.natural_multiple n
  have wi := comm_baseChange i w
  let τ := σ.base wd wa
  have pd : DualPair _ _ (B.base d a).pic.swap := by
    rw [Biext.base_pic, Bi.swap_base]
    exact p.base a d
  have sol := τ.weil pd hn (hi.of_cart wi wa) c
  let add := Sec.ofRat.trans (Sec.cart d (Category.id_comp w))
  have ev {R : Type} [CommRing R] (s : (Sp L).pt R) (t) :
      Sec.atPt s rfl (add t) = d.pt rfl ((D.baseChange w).ratMap s t) := by
    rw [AddEquiv.trans_apply,Sec.atPt_cart,rat]
    apply pt.ext
    rw [d.pt_val,d.pt_val,s.pt_id]
  have adj {R : Type} [CommRing R] [IsLocalRing R] {s : (Sp L).pt R}
      (t : (D.baseChange w).ratPt) (ht : n • t = 0) (x : (K.baseChange w).pt s) :
      σ.diff i f (Sec.atPt s rfl (z + add t)) (b.pt rfl x) = 0 ↔
      -τ.val ((D.baseChange w).ratMap s t) ((i.baseChange w).pt s x) = Ink.toric s (c.pt s x) := by
    have killed : (n • 𝟙 D).pt _ (Sec.atPt s rfl (add t)) = 0 := by
      change n • (Sec.atPt s rfl (add t)) = 0
      rw [← map_nsmul, ← map_nsmul, ht, map_zero,map_zero]
    rw [map_add, σ.shift hi _ _ killed, hc, ev, base_val _ _ _ rfl, wi.pt]
    exact ⟨fun h => (eq_neg_of_add_eq_zero_left h).symm, fun h => h ▸ neg_add_cancel _⟩
  obtain ⟨t, ⟨ht,et⟩, uniq⟩ := sol
  refine ⟨z + add t, ⟨by rw [smul_add,hz,← map_nsmul,ht,map_zero,add_zero], ?_⟩, ?_⟩
  · intro R _ _ s x
    obtain ⟨x,rfl⟩ := (b.pt rfl).surjective x
    exact (adj t ht x).mpr (et x)
  · rintro z' ⟨hz',ez'⟩
    obtain ⟨m,hm⟩ := add.surjective (z'-z)
    have k : n • m = 0 := add.injective (by rw [map_nsmul,hm,smul_sub,hz',hz,map_zero,sub_self])
    rw [← uniq m ⟨k, fun x => (adj m k x).mp (by rw [hm,add_sub_cancel]; exact ez' _ _)⟩,
      hm, add_sub_cancel]

open Limits
variable [IsLocallyNoetherian (Sp k)]

include σ

lemma descend [IsFinite u] [Flat u] [Surjective u]
    (z : Sec D u) (hz : σ.Correct i f z) :
    ∃ x : D.ratPt, n • x = y := by
  let X := pullback u u
  let v := pullback.fst u u ≫ u
  have : IsAffine X := isAffine_of_isAffineHom v
  let j : Sp Γ(X, ⊤) ⟶ X := X.isoSpec.inv
  have : IsIso j := by unfold j; infer_instance
  have := LocallyOfFiniteType.isLocallyNoetherian (j ≫ v)
  have w : pullback.fst u u ≫ z.hom = pullback.snd u u ≫ z.hom := by
    have h := (hz.pull _ (show pullback.fst u u ≫ u = v from rfl)).pull j rfl
    have e := (σ.spec hi hf p hn _ h.root).unique h ((hz.pull _ pullback.condition.symm).pull j rfl)
    exact (cancel_epi j).mp (congrArg Sec.hom e)
  obtain ⟨g,hg⟩ := IsRegularEpi.exists_of_isKernelPair u (IsPullback.of_hasPullback _ _) z.hom w
  let d : Sec D (𝟙 _) := ⟨g, (cancel_epi u).mp (by rw [← Category.assoc,hg,z.over,Category.comp_id])⟩
  have e : n • d = Sec.ofRat y := by
    have e' : Sec.res u d = z := Sec.ext hg
    have e'' : Sec.res u (n • d) = Sec.res u (Sec.ofRat y) := by rw [map_nsmul,e',hz.root]
    exact Sec.ext ((cancel_epi u).mp (congrArg Sec.hom e''))
  exact ⟨Sec.ofRat.symm d, Sec.ofRat.injective (by rw [map_nsmul, AddEquiv.apply_symm_apply, e])⟩

public lemma divide :
    ∃ x : D.ratPt, n • x = y := by
  let m := (n • 𝟙 D).alg.hom
  obtain ⟨fm,am,sm⟩ := DualTheory.mul p.right n hn
  change IsFinite m at fm
  change Flat m at am
  change Surjective m at sm
  let t := Sec.ofRat y
  let S := pullback m t.hom
  let v := pullback.snd m t.hom
  have : IsAffine S := isAffine_of_isAffineHom v
  let j : Sp Γ(S, ⊤) ⟶ S := S.isoSpec.inv
  have : IsIso j := by unfold j; infer_instance
  have := LocallyOfFiniteType.isLocallyNoetherian (j ≫ v)
  have over : m ≫ D.alg.π = D.alg.π := (n • 𝟙 D).alg.over
  let d : Sec D (j ≫ v) := ⟨j ≫ pullback.fst m t.hom, by
    rw [Category.assoc, ← over, pullback.condition_assoc, t.over, Category.comp_id]⟩
  have root : n • d = Sec.res (j ≫ v) (Sec.ofRat y) := by
    apply Sec.ext
    rw [Sec.nsmul_hom]
    change (j ≫ pullback.fst m t.hom) ≫ m = (j ≫ v) ≫ t.hom
    rw [Category.assoc, pullback.condition, Category.assoc]
  obtain ⟨z,hz,-⟩ := σ.spec hi hf p hn d root
  exact σ.descend hi hf p hn z hz

end OAI.NumberTheory.Transcendence.PeriodRelations.PadicHeights.SBend
