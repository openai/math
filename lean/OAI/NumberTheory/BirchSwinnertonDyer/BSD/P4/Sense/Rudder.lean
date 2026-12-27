module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.ReelAccessor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Flash
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Water
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.SurfPrism
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Puff
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.WaterAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Flare

/-!
# Transport columns in white coordinates

For an arrow between two insertion slots at bare parameters,
if in white coordinates it is computed by a seam transport
matrix, compute the image of a white column.

A match between columns (before/after transport) on an event
therefore gives agreement post-projecting to this event.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory

namespace BSD.P4.Sense
open P2 P3 Surf SharedCat LegTwist

variable {R : Realization} [R.World] {p : Nat.Primes} {I J : Type}
variable [Finite I] [LinearOrder I]
variable {S : Sense R p I}
variable {x y : I} {A : Primary} {cx cy : ℝ} {ps : List (Cut (SBase p I))}
variable {t t' : SBase p I} {P : Cut (SBase p I)} {E : Cut Seam}
variable (mx : S.Moored (shallow ps) x) (my : S.Moored (shallow ps) y)
variable (le : t + P.val ≤ t')
variable {g : (S.slot (A.printAt y cy) (shallow ps)).obj (plain t) ⟶
  (S.slot (A.printAt x cx) (shallow ps)).obj (plain t')}

@[reassoc]
lemma feather_voyage
    (M : Matrix A.obj.ι A.obj.ι (Sat (S.pond ps) (S.pond ps) P.val))
    (rule : ∀ i k, (S.tuft A cy my t).ι k ≫ g ≫ (S.tuft A cx mx t').π i =
      (M i k).app t t' le) (v i) :
    (S.feather A cy my v).app (plain t) ≫ g ≫ (S.tuft A cx mx t').π i =
      (S.lagoonAt ps t).inv ≫
        (∑ k, (M i k).prepend (S.pondAct y my.pond (v k))).app t t' le := by
  rw [(S.tuft A cy my t).via, Sat.sum_app, Preadditive.comp_sum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [feather_tuft,rule,Category.assoc]
  rfl

section

variable {a : J ↪ I} (hp : S.Lit 1 (shallow ps) a)

lemma feather_arrival
    (M : Matrix A.obj.ι A.obj.ι (Sat (S.pond ps) (S.pond ps) P.val))
    (rule : ∀ i k, (S.tuft A cy my t).ι k ≫ g ≫ (S.tuft A cx mx t').π i =
      (M i k).app t t' le)
    (f : plain t ⟶ (plain t' : STw p I))
    (s : Set (J → Phase p)) (pr : End (S.pond ps))
    (cut : (hp.dawn.mask t').cut s = pr.app t') (u v)
    (arr : ∀ i, (∑ k, (M i k).prepend (S.pondAct y my.pond (v k))).append pr =
      ((Sat.ofNat (S.pondAct x mx.pond (u i))).relax P.2).append pr) :
    let proj := ((S.mural A cx x).masking.mask _ a (plain t')).cut s
    (S.feather A cy my v).app (plain t) ≫ g ≫ proj =
      (S.slot _ _).map f ≫ (S.feather A cx mx u).app (plain t') ≫ proj := by
  dsimp only
  refine (S.tuft A cx mx t').π_ext fun i => ?_
  rw [Category.assoc, Category.assoc, Category.assoc, Category.assoc,
    S.mural_mask_π A cx mx hp, cut]
  rw [feather_voyage_assoc mx my le M rule,
    feather_tuft_assoc, map_lagoon_inv_assoc, NatTrans.naturality_assoc]
  exact congrArg ((S.lagoonAt ps t).inv ≫ ·) (congrArg (fun r => Sat.app r t t' le) (arr i))

end

variable {P : Pole}
variable (S)

lemma tuft_tran
    (ne : x ≠ y) (hf : Forward E.val cx cy) (fee : Pays A E.val true P)
    (kill : S.Killed (shallow ps) (edgeCut x y E))
    (paid : plain t + STw.ofTT p (WAtom.tran A x y cx cy E true P).cost ≤ plain t') (i k) :
    (S.tuft A cy my t).ι k ≫
      ((WAtom.tran A x y cx cy E true P).eval S (shallow ps)).app _ _ paid ≫
      (S.tuft A cx mx t').π i =
    (S.walk x y E ps (A.job p .toX cx cy) (SBase.ordPin p x ⟨P,fee.nonneg⟩) i k).app
      t t' ((paid_plain ..).mp paid) := by
  rw [tuft_ι,tuft_π, ← Category.assoc, ← Category.assoc, Iso.comp_inv_eq,
    Category.assoc,Category.assoc]
  exact S.walk_tran ne hf fee kill mx my i k paid

variable {ps : List (Cut (STw p I))} {t t' : STw p I} {N D : ℕ}
variable {vx vy : A.DC p}

lemma maskingIns_eq (A : Primary) (x : I) (c : ℝ) :
    S.maskingIns A x c = (S.mural A c x).masking := by
  rw [maskingIns,reel_eq]
  rfl

lemma beam_eq (m : S.Moored ps x) (A : Primary) (c : ℝ) (u) :
    S.reel.beam ps A x c u = S.feather A c m (Mist.red p S.n ∘ u) := by
  rw [reel_eq]
  exact S.quill_eq A c m u

lemma beam_tran_aux
    (hc : Forward E.val cx cy) (fee : Pays A E.val true P)
    (hN : E.val.Horizon p D N)
    (a : Bool ↪ I)
    (bare : STw.Bare ps)
    (kill : S.Killed ps (edgeCut (a false) (a true) E))
    (hx : S.Flood ps (a false) D) (hy : S.Moored ps (a true))
    {u v}
    (hu : (A.obj.localRep p).Shines cx D vx u)
    (hv : (A.obj.localRep p).Shines cy N vy v)
    (ht : t.leg = 0) (ht' : t'.leg = 0) (le : t ≤ t')
    (paid : t + STw.ofTT p (WAtom.tran A (a false) (a true) cx cy E true P).cost ≤ t') :
    let proj := ((S.maskingIns A (a false) cx).mask ps a t').cut
      {z | (z false,z true) ∈ (A.obj.localRep p).sync E.val vx vy}
    (S.reel.beam ps A (a true) cy v).app t ≫
      ((WAtom.tran A (a false) (a true) cx cy E true P).eval S ps).app t t' paid ≫ proj =
      (S.slot 1 ps).map (homOfLE le) ≫
        (S.reel.beam ps A (a false) cx u).app t' ≫ proj := by
  dsimp only
  rw [S.beam_eq hy,S.beam_eq hx.moored,maskingIns_eq]
  obtain ⟨qs,rfl⟩ := bare.exists_shallow
  obtain ⟨t,rfl⟩ := STw.exists_plain ht
  obtain ⟨t',rfl⟩ := STw.exists_plain ht'
  have ne : false ≠ true := by decide
  have ne' := a.injective.ne ne
  have hp : S.Lit 1 (shallow qs) a := by
    refine S.lit_one bare ?_
    rintro (_|_)
    · exact hx.moored
    · exact hy
  have m := (A.obj.localRep p).measurableSet_sync E.val vx vy
  have w := S.go_walk ne' hc fee kill hx.moored hy
  exact feather_arrival hx.moored hy _ hp _
    (S.tuft_tran hx.moored hy ne' hc fee kill paid)
    _ _ _ (hp.dawn.cut_pair ne m t') _ _
    (w.shines hx.pond hN m (Set.Subset.refl _) hu hv)

open scoped _root_.Matrix

lemma puff_feather (m : S.Moored ps x) (A : Primary) (c : ℝ) (v) :
    S.puff (A.printAt x c) none (by simp) m v =
      S.feather A c m (Brume.red p S.n ∘ v) := by
  refine (S.plume A c m).π_ext fun i => ?_
  refine Eq.trans ?_ (S.feather_π A c m _ i).symm
  exact S.puff_π (A.printAt x c) none (by simp) m v i

lemma beam_puff (m : S.Moored ps x) (A : Primary) (c : ℝ) (v) :
    S.reel.beam ps A x c v =
      S.puff (A.printAt x c) none (by simp) m (Brume.ofMist p ∘ v) := by
  rw [S.beam_eq m, puff_feather]
  congr 1
  exact funext fun _ => (Brume.red_ofMist ..).symm

variable {B : Primary} {c d : ℝ}

lemma beam_coeff_aux (h : S.Moored ps x) (le : c ≤ d)
    (f : A.obj ⟶ B.obj)
    {F} (g : (A.obj.localRep p).Prism (B.obj.localRep p) c d (f.matrix.castInt _) F)
    (u) (ht : t ≤ t') :
    (S.reel.beam ps A x c u).app t ≫
      ((WAtom.coeff (A.printAt x c) (B.printAt x d) f.matrix).eval S ps).app t t' (by simpa) =
      (S.slot 1 ps).map (homOfLE ht) ≫ (S.reel.beam ps B x d (F *ᵥ u)).app t' := by
  let z := (WAtom.coeff (A.printAt x c) (B.printAt x d) f.matrix).eval S ps
  rw [← z.post (by simp) (homOfLE ht), ← Category.assoc, NatTrans.naturality]
  congr 1
  rw [S.beam_puff h,S.beam_puff h]
  exact NatTrans.congr_app (S.puff_prism h f le g none u) t

end BSD.P4.Sense

end OAI.NumberTheory.BirchSwinnertonDyer
