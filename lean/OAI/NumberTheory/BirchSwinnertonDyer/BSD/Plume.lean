module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Prism
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.White
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Parts.PartsMatrix

/-!
# White coordinates on the primary slot

At cuts mooring the root, display the primary slot as copies of the
scalar slot. On bare cuts and twists one can express this as copies
of the pond. The fresco thus obtained gives the mask actions in
white coordinates.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory

namespace BSD.SharedCat.Parts

variable {C : Type*} [Category* C] [Preadditive C]
variable {ι : Type*} {X Y : ι → C} {Z : C}

def foamAcross (e : ∀ i, X i ≅ Y i) (p : Parts Y Z) : Parts X Z where
  ι i := (e i).hom ≫ p.ι i
  π i := p.π i ≫ (e i).inv
  ι_π _ := by simp
  ι_π_ne ne := by simp [p.ι_π_ne_assoc ne]
  sum_id := by simpa using p.sum_id

end BSD.SharedCat.Parts

namespace BSD.P4.Sense

open P2 P3 SharedCat LegTwist

variable {R : Realization} [R.World] {p : Nat.Primes} {I J : Type}
variable [Finite I] [LinearOrder I]
variable (S : Sense R p I) (A : Primary) (c : ℝ)
variable {ps qs : List (Cut (STw p I))} {x : I}

abbrev plume (m : S.Moored ps x) :
    Parts (fun _ : A.obj.ι => S.slot 1 ps) (S.slot (A.printAt x c) ps) :=
  S.white (A.printAt x c) none (by simp) m

@[reassoc] lemma res_plume_π (m : S.Moored ps x) (r : S.Restr ps qs) (i) :
    S.res _ r ≫ (S.plume A c (m.res r)).π i =
      (S.plume A c m).π i ≫ S.res _ r :=
  S.res_white_π (A.printAt x c) none (by simp) m r i

@[reassoc] lemma res_plume_π_app (m : S.Moored ps x) (r : S.Restr ps qs) (t i) :
    (S.res _ r).app t ≫ ((S.plume A c (m.res r)).π i).app t =
      ((S.plume A c m).π i).app t ≫ (S.res _ r).app t :=
  NatTrans.congr_app (S.res_plume_π A c m r i) t

variable {ps qs : List (Cut (SBase p I))}

abbrev tuft (m : S.Moored (shallow ps) x) (t : SBase p I) :
    Parts (fun _ : A.obj.ι => (S.pond ps).obj t)
      ((S.slot (A.printAt x c) (shallow ps)).obj (plain t)) :=
  Parts.foamAcross (fun _ => S.lagoonAt ps t) ((S.plume A c m).app (plain t))

lemma tuft_π (m : S.Moored (shallow ps) x) (t i) :
    (S.tuft A c m t).π i =
      ((S.plume A c m).π i).app (plain t) ≫ (S.lagoonAt ps t).inv := rfl

lemma tuft_ι (m : S.Moored (shallow ps) x) (t i) :
    (S.tuft A c m t).ι i =
      (S.lagoonAt ps t).hom ≫ ((S.plume A c m).ι i).app (plain t) := rfl

@[reassoc] lemma res_tuft_π (m : S.Moored (shallow ps) x)
    (r : S.Restr (shallow ps) (shallow qs)) (t i) :
    (S.res _ r).app (plain t) ≫ (S.tuft A c (m.res r) t).π i =
      (S.tuft A c m t).π i ≫ (QSlot.res _ _ _ r.pond).app t := by
  rw [tuft_π, tuft_π, S.res_plume_π_app_assoc A c m, res_lagoon_inv,
    Category.assoc]

@[reassoc] lemma map_tuft_π (m : S.Moored (shallow ps) x)
    {t u : SBase p I} (f : plain t ⟶ (plain u : STw p I)) (i) :
    (S.slot (A.printAt x c) (shallow ps)).map f ≫ (S.tuft A c m u).π i =
      (S.tuft A c m t).π i ≫ (S.pond ps).map (homOfLE (show t ≤ u from (leOfHom f).1)) := by
  rw [tuft_π, tuft_π, NatTrans.naturality_assoc, map_lagoon_inv,
    Category.assoc]

def mural (x : I) : S.Fresco (A.printAt x c) A.obj.ι where
  parts h := S.tuft A c (h x (by simp))
  map_π h _ _ f i := S.map_tuft_π A c _ f i
  res_π h r t i := S.res_tuft_π A c (h x (by simp)) r t i

variable {a : J ↪ I}

@[reassoc] lemma mural_mask_π (m : S.Moored (shallow ps) x) (h : S.Lit 1 (shallow ps) a)
    (t s i) :
    ((S.mural A c x).masking.mask (shallow ps) a (plain t)).cut s ≫
        (S.tuft A c m t).π i =
      (S.tuft A c m t).π i ≫ (h.dawn.mask t).cut s :=
  (S.mural A c x).mask_π (h.ins m) t s i

open Surf Patch

variable {ps qs : List (Cut (STw p I))}

abbrev lather (w : Wrd I) (m : S.Moored ps x) :
    Spume p S.n →+* End (S.slot w ps) :=
  (S.sky w).act x (m.live w)

@[reassoc] lemma res_lather (w : Wrd I) (m : S.Moored ps x) (r : S.Restr ps qs) (a) :
    S.res w r ≫ S.lather w (m.res r) a =
      S.lather w m a ≫ S.res w r :=
  TowerEnd.res_slot _ _ _ (m.live w) (r w)

@[reassoc] lemma lather_comm (w : Wrd I) {y} (m : S.Moored ps x) (n : S.Moored ps y) (a b) :
    S.lather w m a ≫ S.lather w n b =
      S.lather w n b ≫ S.lather w m a :=
  ((S.sky w).joint y x b a ps (n.live _) (m.live _)).eq

@[reassoc] lemma lather_plume_π {y} (m : S.Moored ps x) (n : S.Moored ps y) (a i) :
    S.lather _ n a ≫ (S.plume A c m).π i =
      (S.plume A c m).π i ≫ S.lather _ n a :=
  ((S.addOn (A.printAt x c) none).strip _ (S.unary_basis _ _ (by simp))).act_π
    (m.live _) (m.live _) _ (n.live _) (n.live _) _ _

/-- Phasewise column on a moored slot at the given precision. -/
def feather (m : S.Moored ps x) :
    (A.obj.ι → Spume p S.n) →+ (S.slot 1 ps ⟶ S.slot (A.printAt x c) ps) where
  toFun u := (S.plume A c m).lift (fun i => S.lather 1 m (u i))
  map_zero' := (S.plume A c m).π_ext fun _ => by
    rw [Limits.zero_comp, Parts.lift_π, Pi.zero_apply]
    exact map_zero _
  map_add' _ _ := (S.plume A c m).π_ext fun _ => by
    rw [Preadditive.add_comp, Parts.lift_π, Parts.lift_π, Parts.lift_π, Pi.add_apply]
    exact map_add ..

@[reassoc]
lemma feather_π (m : S.Moored ps x) (u i) :
    S.feather A c m u ≫ (S.plume A c m).π i = S.lather 1 m (u i) :=
  (S.plume A c m).lift_π _ i

@[reassoc]
lemma feather_π_app (m : S.Moored ps x) (u t i) :
    (S.feather A c m u).app t ≫ ((S.plume A c m).π i).app t = (S.lather 1 m (u i)).app t :=
  NatTrans.congr_app (S.feather_π A c m u i) t

@[reassoc]
lemma res_feather (m : S.Moored ps x) (r : S.Restr ps qs) (u) :
    S.res 1 r ≫ S.feather A c (m.res r) u =
      S.feather A c m u ≫ S.res (A.printAt x c) r := by
  refine (S.plume A c (m.res r)).π_ext fun _ => ?_
  rw [Category.assoc, Category.assoc, feather_π, S.res_plume_π A c m, feather_π_assoc, S.res_lather 1 m]

@[reassoc]
lemma lather_feather {y} (m : S.Moored ps x) (n : S.Moored ps y) (u b) :
    S.lather 1 n b ≫ S.feather A c m u =
      S.feather A c m u ≫ S.lather _ n b := by
  refine (S.plume A c m).π_ext fun _ => ?_
  rw [Category.assoc, Category.assoc, feather_π, lather_plume_π, feather_π_assoc, lather_comm]

lemma feather_smul (m : S.Moored ps x) (u) (a : Spume p S.n) :
    S.feather A c m (a • u) = S.feather A c m u ≫ S.lather _ m a := by
  refine (S.plume A c m).π_ext fun _ => ?_
  rw [Category.assoc, lather_plume_π, feather_π_assoc, feather_π, Pi.smul_apply, smul_eq_mul]
  exact map_mul (S.lather 1 m) _ _

end BSD.P4.Sense

end OAI.NumberTheory.BirchSwinnertonDyer
