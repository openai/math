module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CharacterClass
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.WeilLaws
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Biext.BiextSpace
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.TorsionScheme
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.HomDescent
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Bichar

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

open CategoryTheory

/-! ## Weil pairing as a bicharacter -/

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]

namespace FrameGrid

variable {A B : Type} [AddCommGroup A] [AddCommGroup B]
variable (P : FrameGrid R A B) {x y : P.E} {n : ℕ}

/-- The frame over (na,b) induced from any frame over (a,b), for b
an n-torsion point: horizontally multiply, but then correct by
the inverse of the corresponding vertical multiple. -/
def splitFrame (n : ℕ) (x : P.E) : P.E :=
  (P.ratio (P.v.mul n x) (P.v.zero (P.fst x)))⁻¹ • P.h.mul n x

lemma splitFrame_eq {r : Rˣ} (h : P.v.mul n x = r • P.v.zero (P.fst x)) :
    P.splitFrame n x = r⁻¹ • P.h.mul n x := by
  rw [splitFrame, ← P.eq_ratio _ h.symm]

lemma splitFrame_congr (h : n • P.snd x = 0)
    (a : P.fst x = P.fst y) (b : P.snd x = P.snd y) :
    P.splitFrame n x = P.splitFrame n y := by
  obtain ⟨t,rfl⟩ := (P.torsor a.symm b.symm).exists
  obtain ⟨r,e⟩ := P.v_mul_unit h
  rw [P.splitFrame_eq e,P.splitFrame_eq (r := t ^ n * r) (by simp [e,mul_smul])]
  simp [mul_inv_rev,mul_smul]

lemma splitFrame_add (e : P.snd x = P.snd y) (h : n • P.snd x = 0) :
    P.splitFrame n (P.h.add x y) = P.h.add (P.splitFrame n x) (P.splitFrame n y) := by
  obtain ⟨r,a⟩ := P.v_mul_unit h
  obtain ⟨s,b⟩ := P.v_mul_unit (show n • P.snd y = 0 by rwa [← e])
  rw [P.splitFrame_eq a,P.splitFrame_eq b,P.h_add_smul _ _ (by simpa),
    P.splitFrame_eq (r := r*s) ?_,P.h.mul_add _ e,mul_inv]
  rw [P.vmul_hadd _ e,a,b]
  simp [e,P.h_add_smul]

lemma splitFrame_weil (a : n • P.fst x = 0) :
    P.splitFrame n x = P.weil n x • P.h.zero (P.snd x) := by
  rw [splitFrame,weil,div_eq_mul_inv,mul_comm,mul_smul,P.ratio_smul (by simp [a]) (by simp)]

end FrameGrid

variable {G H : GS R} {f : R →+* S} {g : R →+* T}

lemma GS.pt_ext_on_local (G : GS R) {x y : G.pt f}
    (h : ∀ {T : Type} [CommRing T] [IsLocalRing T] (i : S →+* T),
      G.map (g := i.comp f) i rfl x = G.map i rfl y) :
    x = y := Sch.pt_ext_local (X := G.space) h

namespace Biext
open GS

variable (P : Biext G H) {n : ℕ}

lemma map_splitFrame (i : S →+* T) (w : i.comp f = g)
    {x : (P.obj f).E} (h : n • (P.obj f).snd x = 0) :
    P.map i w ((P.obj f).splitFrame n x) = (P.obj g).splitFrame n (P.map i w x) := by
  simp only [FrameGrid.splitFrame]
  rw [P.map_smul,map_inv,P.map_ratio i w (by simp) (by simp [h])]
  simp

lemma proj_fpqcEpi : Sch.FpqcEpi P.proj := by
  rw [← P.framesIso_proj]
  exact Sch.FpqcEpi.comp
    (Sch.FpqcEpi.of_surjective (fun f =>
      ((Sch.isIso_iff_app _).mp inferInstance f).2))
    P.line.framesFpqcEpi

def splitGraph (n : ℕ) : Sch.PartialGraph (G.space.prod (H.tors n).space) P.space where
  rel f z y := ∃ x, (P.obj f).fst x = z.1 ∧ (P.obj f).snd x = z.2.1 ∧
    y = (P.obj f).splitFrame n x
  uniq := by
    rintro S _ f z _ _ ⟨x,a,b,rfl⟩ ⟨x',c,d,rfl⟩
    exact (P.obj f).splitFrame_congr (by rw [b]; exact z.2.2)
      (a.trans c.symm) (b.trans d.symm)
  map := by
    rintro S T _ _ f g i w z _ ⟨x,a,b,rfl⟩
    exact ⟨P.map i w x,by rw [fst_map,a]; rfl,by rw [snd_map,b]; rfl,
      P.map_splitFrame i w (by rw [b]; exact z.2.2)⟩
  cover := by
    intro _ _ f z
    obtain ⟨_,_,i,hi,x,hx⟩ := P.proj_fpqcEpi (f := f) (z.1,z.2.1)
    exact ⟨_,_,i,hi,_,x,congrArg Prod.fst hx,congrArg Prod.snd hx,rfl⟩

def split (x : G.pt f) (y : (H.tors n).pt f) : (P.obj f).E :=
  (P.splitGraph n).hom.app f (x,y)

lemma split_eq {x : G.pt f} {y : (H.tors n).pt f} {a : (P.obj f).E}
    (l : (P.obj f).fst a = x) (r : (P.obj f).snd a = y.val) :
    P.split x y = (P.obj f).splitFrame n a :=
  (P.splitGraph n).hom_app ⟨a,l,r,rfl⟩

variable (x x' : G.pt f) (y : (H.tors n).pt f)

lemma map_split (i : S →+* T) (w : i.comp f = g) :
    P.map i w (P.split x y) = P.split (G.map i w x) ((H.tors n).map i w y) :=
  ((P.splitGraph n).hom.naturality i w (x,y)).symm

lemma split_local [IsLocalRing S] :
    P.split x y = (P.obj f).splitFrame n (P.pick x y.val) :=
  P.split_eq (by simp) (by simp)

@[simp] lemma fst_split : (P.obj f).fst (P.split x y) = n • x := by
  apply G.pt_ext_on_local
  intro _ _ _ i
  rw [← fst_map,map_split,split_local]
  simp [FrameGrid.splitFrame]

@[simp] lemma snd_split : (P.obj f).snd (P.split x y) = y.val := by
  apply H.pt_ext_on_local
  intro _ _ _ i
  rw [← snd_map,map_split,split_local]
  simp [FrameGrid.splitFrame]
  rfl

lemma split_add_local [IsLocalRing S] :
    P.split (x+x') y = (P.obj f).h.add (P.split x y) (P.split x' y) := by
  rw [P.split_eq (a := (P.obj f).h.add (P.pick x y.val) (P.pick x' y.val))
    (by simp) (by simp),P.split_local,P.split_local]
  exact (P.obj f).splitFrame_add (by simp) (by simp)

lemma split_add :
    P.split (x+x') y = (P.obj f).h.add (P.split x y) (P.split x' y) := by
  apply Sch.pt_ext_local (X := P.space)
  intro _ _ _ i
  simp [map_split,split_add_local]

  rw [map_h _ _ _ (by simp),map_split,map_split]

def torsSplitting : (P.bc f).Splitting (n • 𝟙 _) y.val where
  val := fun {T} _ {i} x =>
    P.split (f := i.comp f) x ((H.tors n).map i rfl y)
  fst _ := P.fst_split ..
  snd _ := P.snd_split ..
  naturality := by
    intro T U _ _ i _ j w x
    subst_vars
    exact (P.map_split (f := i.comp f) x _ j rfl).trans
      (congrArg _ ((H.tors n).map_map ..))
  add _ _ := P.split_add ..

end Biext

namespace Biext
open GS

variable (P : Biext G H) {n : ℕ}
variable (x x' : (G.tors n).pt f) (y y' : (H.tors n).pt f)

def weilVal : (Gm R).pt f :=
  Additive.ofMul ((P.obj f).ratio (P.split x.val y) ((P.obj f).h.zero y.val))

lemma weilVal_split :
    (Additive.toMul (P.weilVal x y) : Sˣ) • (P.obj f).h.zero y.val = P.split x.val y :=
  (P.obj f).ratio_smul (by simp) (by simp)

lemma map_weilVal (i : S →+* T) (w : i.comp f = g) :
    (Gm R).map i w (P.weilVal x y) =
      P.weilVal ((G.tors n).map i w x) ((H.tors n).map i w y) := by
  change Additive.ofMul (Units.map i.toMonoidHom ((P.obj f).ratio _ _)) = _
  rw [P.map_ratio i w (by simp) (by simp),map_split,P.map_h_zero]
  rfl

lemma weilVal_local [IsLocalRing S] :
    P.weilVal x y = Additive.ofMul (P.weil f n x.val y.val) := by
  unfold weilVal
  congr 1
  symm
  apply (P.obj f).eq_ratio
  rw [P.split_local,(P.obj f).splitFrame_weil (by simp),snd_pick]
  rfl

lemma weilVal_left : P.weilVal (x+x') y = P.weilVal x y + P.weilVal x' y := by
  apply (Gm R).pt_ext_on_local
  intro _ _ _ i
  rw [map_add,map_weilVal,map_add,map_weilVal,map_weilVal,
    weilVal_local,weilVal_local,weilVal_local]
  exact congrArg Additive.ofMul (P.weil_add_left (tors_val_nsmul _) (tors_val_nsmul _) (tors_val_nsmul _))

lemma weilVal_flip : P.flip.weilVal y x = -P.weilVal x y := by
  apply (Gm R).pt_ext_on_local
  intro _ _ _ i
  rw [map_neg,map_weilVal,map_weilVal,weilVal_local,weilVal_local,
    weil_flip P (tors_val_nsmul _) (tors_val_nsmul _)]
  rfl

lemma weilVal_right : P.weilVal x (y+y') = P.weilVal x y + P.weilVal x y' := by
  rw [← neg_inj, neg_add, ← P.weilVal_flip, ← P.weilVal_flip, ← P.weilVal_flip,weilVal_left]

def weilPair (n : ℕ) : Bichar (G.tors n) (H.tors n) where
  app _ := AddMonoidHom.mk'
    (fun x => AddMonoidHom.mk' (P.weilVal x) (P.weilVal_right x))
    (fun _ _ => AddMonoidHom.ext fun _ => P.weilVal_left ..)
  naturality _ _ _ _ := (P.map_weilVal ..).symm

lemma torsSplitting_on :
    (P.torsSplitting y).On (torsι (G.bc f) n) ((P.weilPair n).flip.char f y) := by
  intro _ _ i z
  exact (P.weilVal_split (f := i.comp f) z ((H.tors n).map i rfl y)).symm

/-- For a torsion point y, its associated line bundle class is
the character class of its Weil character on G[n]. -/
lemma weil_class (h : FpqcExact (torsι (G.bc f) n) (n • 𝟙 _)) :
    h.charClass ((P.weilPair n).flip.char f y) = (P.bc f).pointClass y.val :=
  (P.torsSplitting y).char_eq h (P.torsSplitting_on y)

variable {P} {G' H' : GS R} {Q : Biext G' H'} {u : G ⟶ G'} {v : H' ⟶ H}

lemma IsAdjoint.related (h : P.IsAdjoint Q u v) (n : ℕ) :
    (P.weilPair n).Related (Q.weilPair n) (torsMap n u) (torsMap n v) := by
  intro S _ f x y
  change P.weilVal _ _ = Q.weilVal _ _
  apply (Gm R).pt_ext_on_local
  intro _ _ _ i
  rw [map_weilVal,map_weilVal,← (torsMap n v).naturality,← (torsMap n u).naturality,
    weilVal_local,weilVal_local]
  exact congrArg Additive.ofMul (h.weil (tors_val_nsmul _) (tors_val_nsmul _)).symm

end Biext
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
