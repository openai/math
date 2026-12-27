module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Viewport.Pair
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Lat.Adic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Adic.Linear
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Adic.FlatTowerLimit


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Category Opposite

namespace BSD.P3.Viewport

open SharedCat Adic

variable {C : Type*} [Category* C] [Abelian C]

-- Similar construction in `OAI/NumberTheory/BirchSwinnertonDyer/BSD/P3/Vol/HatSES.lean`.
def towerArrow (p : ℕ) {X Y : C} (f : X ⟶ Y) : tower p X ⟶ tower p Y where
  app _ := Red.map _ f
  naturality _ _ a := (Red.map_restrict f (pow_dvd_pow p (leOfHom a.unop))).symm

open Vol

variable {P : Probe} (V : Bool → Lat P)

attribute [local instance] Abelian.hasFiniteBiproducts

abbrev fiber (m : ℕ) (b : Bool) := Red m (V b).disc
abbrev levels (p : ℕ) (b : Bool) := tower p (V b).disc

lemma levels_flat (p : Nat.Primes) (b : Bool) : FlatTower p (levels V p b) :=
  ((V b).tf_disc p p.property.pos).flatTower

variable (f : V false ⟶ V true)

def redLeg (m : ℕ) : Red m f.Dom ⟶ ⨁ fiber V m :=
  leg _ (Red.map _ f.left) (Red.map _ f.right)

def redGraph (m : ℕ) : Subobject (⨁ fiber V m) :=
  imageSubobject (redLeg V f m)

@[reassoc (attr := simp)]
lemma redLeg_fst (m : ℕ) :
    redLeg V f m ≫ biproduct.π _ false = Red.map m f.left :=
  leg_fst ..

@[reassoc (attr := simp)]
lemma redLeg_snd (m : ℕ) :
    redLeg V f m ≫ biproduct.π _ true = Red.map m f.right :=
  leg_snd ..

open FM in
instance (m : ℕ) : Mono (redLeg V f m) := by
  rw [FM.mono_iff_injective, injective_iff_map_eq_zero, (surjective_ap (Adic.mk m f.Dom)).forall]
  intro x h
  have hl := congrArg (ap (biproduct.π _ false)) h
  have hr := congrArg (ap (biproduct.π _ true)) h
  rw [map_zero, ← ap_comp, redLeg_fst, Red.ap_map, ap_mk_iff] at hl
  rw [map_zero, ← ap_comp, redLeg_snd, Red.ap_map, ap_mk_iff] at hr
  obtain ⟨l, hl⟩ := hl
  obtain ⟨r, hr⟩ := hr
  rw [ap_mk_iff]
  rcases Nat.eq_zero_or_pos m with rfl|hm
  · exact ⟨0, injective_ap f.left (by rw [← hl]; simp)⟩
  have tf : TF m (V true).arch.obj := by
    have : IsIso (m • 𝟙 (V true).arch.obj) :=
      (Frac.isLocal_none_iff _).mp (V true).toQ.local_arch m hm
    unfold TF; infer_instance
  have h : ap ((V false).incl ≫ f.arch.hom) l = ap (V true).incl r := by
    apply tf.inj
    rw [← map_nsmul, ← map_nsmul, hl, hr, ← ap_comp, ← ap_comp, f.right_incl]

  obtain ⟨z, hz, -⟩ : ∃ z, ap f.left z = l ∧ ap f.right z = r :=
    pullback_ex _ _ l r h
  exact ⟨z, injective_ap f.left (by rw [map_nsmul, hz, hl])⟩

lemma redGraph_pure (p : Nat.Primes) :
    PureBlocks (mount (levels V p) (levels_flat V p)) (fun n => redGraph V f (p.val^n)) :=
  leg_pure (levels V p) (levels_flat V p)
    (Adic.TF.of_mono ((V false).tf_disc p p.property.pos) f.left).flatTower
    (towerArrow p f.left) (towerArrow p f.right)
    (fun n => inferInstanceAs (Mono (redLeg V f (p.val^n))))

end BSD.P3.Viewport

end OAI.NumberTheory.BirchSwinnertonDyer
