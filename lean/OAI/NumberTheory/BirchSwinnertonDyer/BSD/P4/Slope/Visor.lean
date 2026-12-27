module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Slope.Parade
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.MeromorphicMap
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Slope.Runoff
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.PortExposure
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.FullSteady
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.FaceLimit.Stabilize

/-!
# Reduction to the mesh

Given a parade and quilt, reduce the path bound to three systems.

* Boundary: in range, R cohomology is a quotient of Z cohomology.
* Devissage: positive V via G, L and R.
* Testing: formal G, L and Z inject on cohomology into the corresponding
  systems on a common firm mesh.

Thus we need the estimates for g, lv and z on the quilt.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open scoped BSD.P4.Rect.BottomWeight

namespace BSD.P4.Slope
open SharedCat Rect P3.Stars

variable {n : ℕ} {K : Ridge n} {p : Cfg} {C : Type*} [Category* C] [Abelian C]
variable {r : Rate p}

namespace Parade

variable (P : Parade K C r) (Q : Quilt K p)

abbrev link {i j} (a : i ⟶ j) : Between (P.x i) (P.x j) :=
  (P.x i).hom (P.x j) (P.raw.map a)

abbrev g : Sweep Q (IP C) :=
  Q.sweep (fun i => (P.x i).g) (fun a => (P.x _).ghom (P.x _) (P.raw.map a))

abbrev lv (v : p.V) : Sweep Q (IP C) :=
  Q.sweep (fun i => (P.x i).lv v) (fun a => (P.x _).lvhom (P.x _) (P.raw.map a) v)

abbrev z : Sweep Q (IP C) :=
  Q.sweep (fun i => (P.x i).z) (fun a => (P.x _).zhom (P.x _) (P.raw.map a))

end Parade

open Category _root_.HomologicalComplex HomologicalComplex

attribute [local instance] Abelian.hasFiniteBiproducts

open BinSum in
private lemma snow_binary {d e : ℕ} {m : ℤ}
    {X Y A B : Pan K C} (f : X ⟶ A) (g : X ⟶ B) (h : A ⟶ Y) (k : B ⟶ Y)
    (b : ∀ {i} (s : K.Look i), BinarySES (f.app s) (g.app s) (h.app s) (k.app s))
    (x : Snow d m X) (y : Snow e m A) (z : Snow e m B) :
    Snow (e+d) (m-1) Y := by
  let c {i} (s : K.Look i) := std ((A.node i).obj s) ((B.node i).obj s)
  let row i : K.Look i ⥤ C :=
    ⟨fun s => (c s).pt, fun u => (c _).map (c _) ((A.node i).map u) ((B.node i).map u),
      fun s => by simp,
      fun u v => by rw [map_map, (A.node i).map_comp, (B.node i).map_comp]⟩
  let Z : Pan K C :=
    ⟨row, fun a => ⟨fun s => (c _).map (c s) (A.drop a s) (B.drop a s),
      fun _ _ u => by
        dsimp [row]
        erw [map_map, map_map, A.move, B.move]⟩⟩
  have hZ : Snow e m Z := .of_pair y z
    ⟨fun s => (c s).fst, fun _ => map_fst .., fun _ _ => map_fst ..⟩
    ⟨fun s => (c s).snd, fun _ => map_snd .., fun _ _ => map_snd ..⟩
    (fun s => ⟨(c s).isBilimit.isLimit⟩)
  exact x.quotient hZ
    ⟨fun s => (c s).lift (f.app s) (g.app s),
      fun u => by
        dsimp [Z, row]
        rw [comp_lift, lift_map, f.commute, g.commute],
      fun a s => by
        dsimp [Z, Pan.drop]
        rw [comp_lift, lift_map, f.jump, g.jump]⟩
    ⟨fun s => (c s).desc (h.app s) (k.app s),
      fun u => by
        dsimp [Z, row]
        rw [desc_comp, map_desc, h.commute, k.commute],
      fun a s => by
        dsimp [Z, Pan.drop]
        rw [desc_comp, map_desc, h.jump, k.jump]⟩
    (fun s => b s (c s))

private lemma pull_H
    (S : Zig n → Finset ℝ ⥤ C) (w : ∀ {i j}, (i ⟶ j) → (S i ⟶ S j))
    (k : ℤ) {i j} (a : i ⟶ j) :
    (H (K.pull S w).route k).map a =
      (resH (K.le a) k).app (S i) ≫ (coH (K.list j) k).map (w a) :=
  homologyMap_comp ((faceRes 0 (K.le a)).app (S i)) ((co _).map (w a)) k

private lemma pull_back
    (S : Zig n → Finset ℝ ⥤ C) (w : ∀ {i j}, (i ⟶ j) → (S i ⟶ S j))
    (k : ℤ)
    (h : ∀ i, IsIso ((resH (K.le (.back i)) k).app (S (.both i))))
    (g : ∀ i, IsIso ((coH (K.list (.left i)) k).map (w (Zig.Edge.back i)))) :
    Back (H (K.pull S w).route k) := by
  intro i
  rw [pull_H]
  exact @IsIso.comp_isIso _ _ _ _ _ _ _ (h i) (g i)

private lemma coH_iso {X Y : Finset ℝ ⥤ C}
    (f : X ⟶ Y) (J : Finset ℝ) (k : ℤ) (h : ∀ s, s ⊆ J → IsIso (f.app s)) :
    IsIso ((coH J k).map f) := by
  have : IsIso (Functor.whiskerLeft (faceIncl J) f) :=
    (NatTrans.isIso_iff_isIso_app _).mpr fun s => h s s.property.1
  exact (((simplex J).offset 0).cochainFunctor ⋙ homologyFunctor C _ k).map_isIso
    (Functor.whiskerLeft (faceIncl J) f)

namespace Parade

variable (P : Parade K C r) (Q : Quilt K p) {m k : ℤ} {d : ℕ}

private lemma link_iso (i : Fin n) (s) (h : s ⊆ K.list (.left i)) :
    (P.link (.back i)).IsoOn s :=
  fun j e => P.iso i j (e.le.trans h)

private abbrev G : Pan K (PIP C) :=
  K.pull (fun i => (P.x i).G.diagram) (fun a => (P.x _).Ghom (P.x _) (P.raw.map a))

private abbrev L : Pan K (PIP C) :=
  K.pull (fun i => (P.x i).L.diagram) (fun a => (P.x _).Lhom (P.x _) (P.raw.map a))

private abbrev Z : Pan K (PIP C) :=
  K.pull (fun i => (P.x i).Z.diagram) (fun a => (P.x _).Zhom (P.x _) (P.raw.map a))

private abbrev R : Pan K (PIP C) :=
  K.pull (fun i => (P.x i).R) (fun a => (P.x _).Rhom (P.x _) (P.raw.map a))

private lemma snow_V (g : Snow 1 (m+1) P.G) (l : Snow 2 (m+1) P.L) (r : Snow 4 (m+1) P.R) :
    Snow 5 m P.V := by
  let gl : P.G ⟶ P.L :=
    ⟨fun {i} s => (P.x i).GL.app s, fun {i} _ _ u => (P.x i).GL.naturality _,
      fun a s => (P.link a).GMap_GL s⟩
  let gr : P.G ⟶ P.R :=
    ⟨fun {i} s => (P.x i).GR.app s, fun {i} _ _ u => (P.x i).GR.naturality _,
      fun a s => (P.link a).GMap_GR s⟩
  let lv : P.L ⟶ P.V :=
    ⟨fun {i} s => (P.x i).LV.app s, fun {i} _ _ u => (P.x i).LV.naturality _,
      fun a s => ((P.link a).LV_VMap s).symm⟩
  let rv : P.R ⟶ P.V :=
    ⟨fun {i} s => (P.x i).RV.app s, fun {i} _ _ u => (P.x i).RV.naturality _,
      fun a s => ((P.link a).RV_VMap s).symm⟩
  exact (snow_binary gl gr lv rv (fun {i} s => (P.x i).V_app s) g (l.longer (by decide)) r).earlier
    (by omega)

/-! ### Using the boundary -/

private lemma back_R (w : K.Long m) (hk : k ≤ m+1) :
    Back (H P.R.route k) := by
  refine pull_back _ _ _ (fun i => ?_) (fun i => ?_)
  · have := w (.left i)
    exact ((P.x _).R_steady (P.stable _) _ (by omega) (by omega)).iso
  · exact coH_iso _ _ _ (fun s h => (P.link (.back i)).RMap_iso _ (P.link_iso i s h))

private lemma paste {D : Type*} [Category* D] {A B C A' B' C' : D}
    {f : A ⟶ B} {f' : A' ⟶ B'} {g : B ⟶ C} {g' : B' ⟶ C'}
    {x : A ⟶ A'} {y : B ⟶ B'} {z : C ⟶ C'}
    (a : x ≫ f' = f ≫ y) (b : y ≫ g' = g ≫ z) :
    (f ≫ g) ≫ z = x ≫ f' ≫ g' := by
  rw [← assoc x, a, assoc, assoc, b]

private lemma snow_R (w : K.Long m) (z : Snow d (m+1) P.Z) :
    Snow d (m+1) P.R := by
  intro k hk
  obtain ⟨l,rfl⟩ : ∃ l, k = l+1 := ⟨k-1, by omega⟩
  let f : H P.Z.route l ⟶ H P.R.route (l+1) :=
    ⟨fun i => (P.x i).δR _ _, fun a => by
      unfold Z R
      rw [pull_H, pull_H]
      exact paste ((P.x _).δR_res (K.le a) l)
        ((P.x _).δR_natural (P.x _) (P.raw.map a) _ l)⟩
  exact (z l (by omega)).of_epi (P.back_R w hk) f
    (fun i => (P.x i).δR_epi (P.stable _) l (by have := w i; omega))

/-! ### Mesh comparison -/

private lemma sample_mono {D : Type*} [Category* D] [Abelian D]
    {X : Raw p C} {U : p.Plays ⥤ D}
    (F : FaceLimit (U ⋙ Pro.const)) (test : StarTests X U)
    {J} (M : Tests p.Ok J) (firm : M.val.Firm p.span p.bw)
    (s : StableOn X r (J : Set ℝ)) (k : ℤ) (hk : k+1 ≤ J.card) :
    Mono (homologyMap (F.eval 0 ⟨J, M⟩) k) := by
  have t := test.post Pro.const
  have h := t.stable s
  let H := FaceLimit.chosen h.stage.domain h.regular.subdiv
  let A : Sample (p.patch J) :=
    ⟨J, M.val, fun f =>
      ⟨⟨by rw [M.val.face]; exact f.property.1,
        (M.property f).1.2⟩, (M.property f).2⟩⟩
  change Mono (homologyMap (F.eval 0 (A.relax (p.patch_ok J))) k)
  erw [← F.reduceHom_eval _ H, homologyMap_comp]
  have b := block_isoH F J H t.toSubdivision (le_refl (J : Set ℝ)) k
  have g := H.mono_eval h A firm 0 k (by simpa [A] using hk)
  exact @mono_comp _ _ _ _ _ _
    (inferInstanceAs (Mono ((coH J k).map (F.reduceHom (p.patch_ok J) H)))) _ g

private lemma snow_test
    (S : Zig n → p.Plays ⥤ IP C)
    (t : ∀ {i j}, (i ⟶ j) → (S i ⟶ S j))
    (F : ∀ i, FaceLimit (S i ⋙ Pro.const))
    (test : ∀ i, StarTests (P.raw.obj i) (S i))
    (u : ∀ {i j}, (i ⟶ j) → ((F i).diagram ⟶ (F j).diagram))
    (comp : ∀ {i j} (a : i ⟶ j),
      u a = (F i).map (F j) (Functor.whiskerRight (t a) Pro.const))
    (w : K.Long m)
    (b : ∀ i k, k ≤ m+1 → IsIso ((coH (K.list (.left i)) k).map (u (Zig.Edge.back i))))
    (h : Snow d (m+1) (Q.sweep S t).pan) :
    Snow d (m+1) (K.pull (fun i => (F i).diagram) u) := by
  let A (i) : Sample p.Ok := ⟨_, Q.test i⟩
  let f : (K.pull (fun i => (F i).diagram) u) ⟶ (Q.sweep S t).pan.post Pro.const :=
    ⟨fun {i} s => ((F i).atSample (A i)).app s,
      fun {i} _ _ a => ((F i).atSample (A i)).naturality a,
      fun {i j} a s => by
        change (u a).app _ ≫ _ = _
        rw [comp]
        exact (F i).map_app_proj ..⟩
  intro k hk
  refine (h.post Pro.const k hk).of_mono ?_ (onH f.route k) (fun i => ?_)
  · exact pull_back _ _ _
      (fun i => (star_steady (F _) (test _) (P.stable _) _ k
        (by have := w (.left i); omega)).iso)
      (fun i => b i k hk)
  · exact sample_mono (F i) (test i) (Q.test i) (Q.test_firm i) (P.stable i)
      k (by have := w i; omega)

private lemma snow_G (w : K.Long m) (h : Snow d (m+1) (P.g Q).pan) :
    Snow d (m+1) P.G :=
  P.snow_test Q _ (fun a => (P.x _).ghom (P.x _) (P.raw.map a))
    (fun i => (P.x i).G) (fun _ => (P.x _).g_tests) _
    (fun _ => Valid.Ghom_eq ..) w
    (fun i _ _ => coH_iso _ _ _ (fun s h =>
      (P.link (.back i)).GMap_iso _ (P.link_iso i s h))) h

private lemma fanParts {I : Type} {X : I → C} {A} (p : Parts X A) :
    Nonempty (IsLimit (Fan.mk A p.π)) :=
  ⟨Fan.IsLimit.mk _ (fun s => p.lift s.proj)
    (fun _ _ => p.lift_π ..) (fun _ _ h =>
      p.π_ext (fun i => (h i).trans (p.lift_π ..).symm))⟩

private lemma snow_L (w : K.Long m) (h : ∀ v, Snow d (m+1) (P.lv Q v).pan) :
    Snow d (m+1) P.L := by
  let X := Q.sweep _ (fun a => (P.x _).lhom (P.x _) (P.raw.map a))
  suffices g : Snow d (m+1) X.pan from
    P.snow_test Q _ (fun a => (P.x _).lhom (P.x _) (P.raw.map a))
      (fun i => (P.x i).L) (fun _ => (P.x _).l_tests) _
      (fun _ => Valid.Lhom_eq ..) w
      (fun i _ _ => coH_iso _ _ _ (fun s h =>
        (P.link (.back i)).LMap_iso _ (P.link_iso i s h))) g
  exact Snow.of_fan _ (fun v => X.map (P.lv Q v)
    (fun i s => ((P.x i).lparts (Q.star s)).π v)
    (fun i _ _ u => ((P.x i).lParts.π v).naturality (Q.stars.map u))
    (fun a _ => (P.link a).lMap_π v _))
    (fun {i} _ => fanParts ((P.x i).lparts _)) h

private lemma snow_Z (w : K.Long m) (h : Snow d (m+1) (P.z Q).pan) :
    Snow d (m+1) P.Z :=
  P.snow_test Q _ (fun a => (P.x _).zhom (P.x _) (P.raw.map a))
    (fun i => (P.x i).Z) (fun _ => (P.x _).z_tests) _
    (fun _ => Valid.Zhom_eq ..) w
    (fun i _ _ => coH_iso _ _ _ (fun s h =>
      (P.link (.back i)).ZMap_iso _ (P.link_iso i s h))) h

/-- Five-link reduction from the three systems on the mesh. -/
theorem visor (w : K.Long m)
    (g : Snow 1 (m+1) (P.g Q).pan)
    (l : ∀ v, Snow 2 (m+1) (P.lv Q v).pan)
    (z : Snow 4 (m+1) (P.z Q).pan) :
    Snow 5 m P.V :=
  P.snow_V (P.snow_G Q w g) (P.snow_L Q w l) (P.snow_R w (P.snow_Z Q w z))

end Parade
end BSD.P4.Slope

end OAI.NumberTheory.BirchSwinnertonDyer
