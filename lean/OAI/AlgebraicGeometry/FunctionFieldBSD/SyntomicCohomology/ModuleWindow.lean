module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.SyntomicCohomology.Modules
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SelmerComplexes.CospanLow
public import OAI.AlgebraicGeometry.FunctionFieldBSD.DworkTrace.WinCmp

/-!
# Window cohomology

The module coefficient cohomology is concentrated in degree 1. Each
operation is computed on the quotient of pairs of local sections by the
sum of globals and deep local sections. This quotient is canonically
identified with a window of Laurent coefficients.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Syn
open _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence La Crystal Sel

variable {p : ℕ} [Fact p.Prime] [EtIntegralBC.{0}]


open Cx Function

/-! ## Low degrees -/

namespace Dossier
variable (F : Dossier p)

abbrev here (v) := F.c.obj (localProbe p v)
abbrev sections := F.c.obj (globalProbe p)
abbrev sides := ∀ v, F.here v
abbrev restr (v) : F.sections →+ F.here v := F.c.map (ιProbe p v)

abbrev C := F.geo.diagram

def hG : F.sections ≃+ F.C.U.H 0 :=
  (F.valid.secs (globalLift p)).trans F.geo.U.hZero
def hL (v) : F.here v ≃+ (F.C.L v).H 0 :=
  (F.valid.secs (localLift p v)).trans (F.geo.L v).hZero
def hD (v) : F.deep v ≃+ (F.C.D v).H 0 :=
  (single.HEquiv 0 _).symm

def hS : F.sides ≃+ F.C.allL.H 0 :=
  (AddEquiv.piCongrRight F.hL).trans (pi.HEquiv _ _).symm

def δ : F.sides →+ F.tot.H 1 :=
  (fiber.δ F.C.diffMap rfl).comp F.hS.toAddMonoidHom

lemma π_hS (x) (v) : (pi.π _ v).H 0 (F.hS x) = F.hL v (x v) :=
  congrFun ((pi.HEquiv _ _).apply_symm_apply _) v

lemma res_hG (v) (g) : (F.C.res v).H 0 (F.hG g) = F.hL v (F.restr v g) :=
  ((F.geo.res v).H_hZero _).trans (congrArg (F.geo.L v).hZero
    (F.valid.global_secs (globalLift p) (localLift p v) (ιProbe p v) g))

lemma inc_hD (v) (x) : (F.C.inc v).H 0 (F.hD v x) = F.hL v x.val :=
  AbSh.coaugFrom_H (F.geo.inc v) x

def overlap : F.sections × (∀ v, F.deep v) ≃+ F.C.src.H 0 :=
  (F.hG.prodCongr ((AddEquiv.piCongrRight F.hD).trans (pi.HEquiv _ _).symm)).trans
    (prod.HEquiv _ _ _).symm

lemma overlap_fst (x) : F.C.fst 0 (F.overlap x) = F.hG x.1 :=
  congrArg Prod.fst ((prod.HEquiv _ _ _).apply_symm_apply _)

lemma overlap_snd (x) (v) : F.C.snd v 0 (F.overlap x) = F.hD v (x.2 v) := by
  change (pi.π _ v).H 0 ((prod.HEquiv F.C.U F.C.allD 0) (F.overlap x)).2 = _
  rw [overlap, AddEquiv.trans_apply, AddEquiv.apply_symm_apply]
  exact congrFun ((pi.HEquiv _ _).apply_symm_apply _) v

lemma diff_overlap (x) :
    F.C.diffMap.H 0 (F.overlap x) = F.hS (fun v => F.restr v x.1 - (x.2 v).val) :=
  pi.H_ext (fun v => by
    rw [π_hS, F.C.diffMap_H, overlap_fst, overlap_snd, res_hG, inc_hD, map_sub])

lemma δ_zero (y) : F.δ y = 0 ↔ ∃ g, ∀ v, y v - F.restr v g ∈ F.deep v := by
  change fiber.δ F.C.diffMap rfl (F.hS y) = 0 ↔ _
  rw [(fiber.les _).right]
  constructor
  · rintro ⟨x,e⟩
    obtain ⟨⟨g,d⟩,rfl⟩ := F.overlap.surjective x
    rw [diff_overlap, EmbeddingLike.apply_eq_iff_eq] at e
    subst y
    refine ⟨g, fun v => ?_⟩
    dsimp only
    rw [sub_right_comm, sub_self, zero_sub]
    exact AddSubgroup.neg_mem _ (d v).property
  · rintro ⟨g,h⟩
    refine ⟨F.overlap ⟨g,fun v => -⟨_,h v⟩⟩,?_⟩
    rw [diff_overlap]
    refine congrArg F.hS (funext fun v => ?_)
    change F.restr v g - -(y v - F.restr v g) = y v
    abel

lemma injective_diff (h : ∀ g, (∀ v, F.restr v g ∈ F.deep v) → g = 0) :
    Injective (F.C.diffMap.H 0) := by
  rw [injective_iff_map_eq_zero]
  intro x e
  obtain ⟨⟨g,d⟩,rfl⟩ := F.overlap.surjective x
  rw [diff_overlap, AddEquiv.map_eq_zero_iff] at e
  have k (v) : F.restr v g = (d v).val := sub_eq_zero.mp (congrFun e v)
  obtain rfl : g = 0 := h g (fun v => by rw [k]; exact (d v).property)
  obtain rfl : d = 0 := funext fun v => Subtype.ext ((k v).symm.trans (map_zero _))
  exact map_zero _

variable {F} {G : Dossier p}

private lemma natural_δ (f : F.geo.Arrow G.geo) (x y)
    (h : ∀ v, (f.L v).onGlobal (F.valid.secs (localLift p v) (x v)) =
      G.valid.secs (localLift p v) (y v)) :
    f.diagram.tot.H 1 (F.δ x) = G.δ y := by
  have e : f.diagram.allL.H 0 (F.hS x) = G.hS y := by
    refine pi.H_ext fun v => ?_
    rw [π_hS, ← AddMonoidHom.comp_apply, ← Cx.Hom.comp_H]
    change ((f.diagram.L v).comp (pi.π _ v)).H 0 _ = _
    rw [Cx.Hom.comp_H, AddMonoidHom.comp_apply, π_hS]
    exact ((f.L v).H_hZero _).trans (congrArg (G.geo.L v).hZero (h v))
  exact (fiber.naturality _ _ f.diagram.expanded.square (show (0:ℤ)+1=1 from rfl)
    (F.hS x)).symm.trans (congrArg _ e)

lemma Hom.tot_δ (f : F.Hom G) (x) :
    f.tot.H 1 (F.δ x) = G.δ (fun v => f.val.app (localProbe p v) (x v)) :=
  natural_δ f.arrow _ _ fun v => f.val.global_secs (localLift p v) F.valid G.valid _

variable (F)

lemma Φ_δ (x) :
    F.Φ.H 1 (F.δ x) = F.δ (fun v => F.c.map (localφ p v) (x v)) :=
  natural_δ F.frob _ _ fun v => F.valid.global_secs (localLift p v) (localLift p v) (localφ p v) _

lemma ss_src {i : ℤ} (hi : i ≠ 0) (hu : Subsingleton (F.C.U.H i)) :
    Subsingleton (F.C.src.H i) := by
  refine ⟨fun _ _ => F.C.fst_snd_ext (hu.elim ..) fun v => ?_⟩
  have : Subsingleton ((F.C.D v).E i) := single.subsingleton hi
  exact Subsingleton.elim ..

lemma surj_δ (hu : Subsingleton (F.C.U.H 1)) : Surjective F.δ :=
  (surj_of_exact_zero ((fiber.les F.C.diffMap).left (show (0:ℤ)+1=1 from rfl))
    (F.ss_src (by decide) hu)).comp F.hS.surjective

lemma vanish (h : ∀ g, (∀ v, F.restr v g ∈ F.deep v) → g = 0)
    (hu : ∀ i : ℤ, i ≠ 0 → Subsingleton (F.C.U.H i))
    (hl : ∀ v (i : ℤ), i ≠ 0 → Subsingleton ((F.C.L v).H i))
    (i : ℤ) (hi : i ≠ 1) :
    Subsingleton (F.tot.H i) := by
  have e : i - 1 + 1 = i := sub_add_cancel _ _
  have ss : Subsingleton (F.C.allL.H (i-1)) :=
    ⟨fun _ _ => pi.H_ext fun v => (hl v _ (by omega)).elim ..⟩
  refine zero_of_exact_surj_inj ((fiber.les F.C.diffMap).right e)
    ((fiber.les _).left e) ((fiber.les _).mid i) (fun _ => ⟨0,ss.elim ..⟩) ?_
  by_cases h0 : i = 0
  · subst i; exact F.injective_diff h
  · exact fun _ _ _ => (F.ss_src h0 (hu _ h0)).elim ..

end Dossier

/-! ## Window identification -/

open Index ModPower

variable [QCEt] {A : AGp (Sp (G p))} {U : A.UVE}
  (m : Model p (rGW p) U) (n j : ℕ)

namespace Modules

lemma zero_sections (hj : 0 < j) (g)
    (h : ∀ v, (mFile m n j).restr v g ∈ (mFile m n j).deep v) : g = 0 :=
  funext fun k => eq_zero_of_ltail p n j hj (g k) (fun v => h v k)

lemma acyclic {S : Type} [CommRing S] {r : G p →+* S} (Y : EulerLift (coordBase p) r)
    (i : ℤ) (hi : i ≠ 0) :
    Subsingleton (((valid m n).ab Y).H i) :=
  (lt_or_gt_of_ne hi).elim (fun e => AbSh.H_neg _ e) ((ok m n Y).vanish i)

lemma concentrated (hj : 0 < j) (i : ℤ) (hi : i ≠ 1) :
    Subsingleton ((mFile m n j).tot.H i) :=
  (mFile m n j).vanish (zero_sections m n j hj) (acyclic m n (globalLift p))
    (fun v => acyclic m n (localLift p v)) i hi

lemma surj_δ : Surjective (mFile m n j).δ :=
  (mFile m n j).surj_δ (acyclic m n (globalLift p) _ (by decide))

def read : (mFile m n j).sides →+ Slot p m.Idx n j where
  toFun x i := proj p n j (fun v => x v i.1) i.2
  map_add' _ _ := funext fun _ => congrFun (map_add (proj p n j) _ _) _
  map_zero' := funext fun _ => congrFun (map_zero (proj p n j)) _

lemma read_apply (x) (i) (k) :
    read m n j x (i,k) = proj p n j (fun v => x v i) k := rfl

lemma read_surjective : Surjective (read m n j) := by
  intro x
  choose a ha using fun i => proj_surjective p n j (fun k => x (i,k))
  exact ⟨fun v i => a i v, funext fun b => congrFun (ha b.1) b.2⟩

lemma read_zero (x) : read m n j x = 0 ↔ (mFile m n j).δ x = 0 := by
  rw [Dossier.δ_zero]
  constructor
  · intro h
    choose g hg using fun i =>
      (proj_eq_zero p n j (fun v => x v i)).mp (funext fun k => congrFun h (i,k))
    exact ⟨g,fun v i => hg i v⟩
  · rintro ⟨g,hg⟩
    exact funext fun b => congrFun
      ((proj_eq_zero p n j (fun v => x v b.1)).mpr ⟨g b.1,fun v => hg v b.1⟩) b.2

lemma existsWindow : ∃ e : (mFile m n j).tot.H 1 ≃+ Slot p m.Idx n j,
    ∀ x, e ((mFile m n j).δ x) = read m n j x := by
  let f := (mFile m n j).δ.liftOfSurjective (surj_δ m n j)
    ⟨read m n j, fun x => (read_zero m n j x).mpr⟩
  have h (x) : f ((mFile m n j).δ x) = read m n j x :=
    by simp [f]
  refine ⟨AddEquiv.ofBijective f ⟨(injective_iff_map_eq_zero _).mpr ?_,?_⟩, h⟩
  · intro x
    obtain ⟨a,rfl⟩ := surj_δ m n j x
    rw [h, read_zero]
    exact id
  · intro x
    obtain ⟨a,rfl⟩ := read_surjective m n j x
    exact ⟨_, h a⟩

def window : (mFile m n j).tot.H 1 ≃+ Slot p m.Idx n j :=
  (existsWindow m n j).choose

lemma window_δ (x) :
    window m n j ((mFile m n j).δ x) = read m n j x :=
  (existsWindow m n j).choose_spec x

lemma window_Φ (x) (k) :
    window m n j ((mFile m n j).Φ.H 1 x) k = φWn p n (window m n j x k) := by
  obtain ⟨a,rfl⟩ := surj_δ m n j x
  rw [Dossier.Φ_δ, window_δ, window_δ]
  exact proj_φ p n j (fun v => a v k.1) k.2

/-!
A coordinate formula on a module coefficient endomorphism
gives a window coefficient formula on the induced H¹-map.
-/

variable {m n j} (f : (mFile m n j).Hom (mFile m n j))
  (P : m.Idx → m.Idx → GW p) (D : m.Idx → ℕ)
  (hf : ∀ v (a : m.Idx → Lc p) (i),
    f.val.app (localProbe p v) (vmk p n a) i =
      mk p n (D i • a i - ∑ k, ιc p v (cGW p (P i k)) * σLc p (a k)))

include hf in
private lemma formula (v) (a) (i) :
    f.val.app (localProbe p v) a i =
      D i • a i - ∑ k, mk p n (ιc p v (cGW p (P i k))) * ModPower.map p n (σLc p) (a k) := by
  obtain ⟨a,rfl⟩ := vmk_surjective p n a
  rw [hf, map_sub, map_sum, map_nsmul]
  simp only [vmk_apply, map_mk, map_mul]

include hf in
lemma rule {b : ℕ} (hs : ∀ i k, (P i k).Support b) (hj : b*n ≤ j)
    (h : Slot p m.Idx n j →+ Slot p m.Idx n j)
    (hh : ∀ x, h (window m n j x) = window m n j (f.tot.H 1 x)) :
    Slot.Rule p (fun i k => (P i k).coeff) D h := by
  intro x i l
  obtain ⟨x,rfl⟩ := (window m n j).surjective x
  obtain ⟨a,rfl⟩ := surj_δ m n j x
  rw [hh, Dossier.Hom.tot_δ, window_δ, window_δ, read_apply]
  have e : (fun v => f.val.app (localProbe p v) (a v) i) =
      D i • (fun v => a v i) - ∑ k, (fun v => mk p n (ιc p v (cGW p (P i k))) *
        ModPower.map p n (σLc p) (a v k)) := by
    funext v
    rw [formula f P D hf, Pi.sub_apply, Finset.sum_apply]
    rfl
  rw [e, map_sub, map_nsmul, map_sum, Pi.sub_apply, Finset.sum_apply]
  exact congrArg (_ - ·) (Finset.sum_congr rfl fun k _ =>
    proj_mul_σ p n j _ (hs i k) hj (fun v => a v k) l)

end Modules
end OAI.AlgebraicGeometry.FunctionFieldBSD.Syn
